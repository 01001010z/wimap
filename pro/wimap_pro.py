"""
WiMap Pro
=========
Planificador de cobertura Wi-Fi para viviendas.

Dibuja (o importa, o recorre con el teléfono) el plano de la casa, ubica el
router y los extensores, y estima la señal y la velocidad en cada punto con un
modelo de pérdida por trayecto log-distancia más atenuación por obstáculos:

    S = Ptx − FSPL(1 m) − 20·log10(d) − f·(K·muros + objetos + L·losas) + ajuste    [dBm]

donde f depende de la banda (2.4 / 5 / 6 GHz) y el ajuste se calibra con
mediciones reales de velocidad.
"""

from __future__ import annotations

import base64
import copy
import datetime
import io
import json
import math
import os
import queue
import secrets
import socket
import ssl
import subprocess
import threading
from dataclasses import dataclass, asdict
from enum import IntEnum
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

import numpy as np
import tkinter as tk
from tkinter import ttk, messagebox, filedialog, simpledialog
import tkinter.font as tkfont
from PIL import Image, ImageOps, ImageTk
from matplotlib import colormaps
from matplotlib.figure import Figure
from matplotlib.backends.backend_tkagg import FigureCanvasTkAgg
from matplotlib.backends.backend_pdf import PdfPages
from matplotlib.cm import ScalarMappable
from matplotlib.colors import ListedColormap, BoundaryNorm, Normalize
from matplotlib.collections import LineCollection
from matplotlib.patches import Rectangle, FancyBboxPatch, Circle, Ellipse


# ═════════════════════════════ Datos ═════════════════════════════

class Celda(IntEnum):
    LIBRE = 0
    MURO = 1
    MICROONDAS = 2
    REFRIGERADOR = 3
    ESPEJO = 4
    ACUARIO = 5


TAM_CELDA = 0.25          # metros por celda
CELDAS_METRO = 4
ALTO_PISO = 3.0           # metros

MATERIALES_MURO = {"Ladrillo": 10, "Hormigón": 14, "Tabique / volcanita": 4, "Vidrio": 3, "Adobe": 12}
MATERIALES_LOSA = {"Hormigón": 18, "Madera": 8}

# Objetos que interfieren: tipo de celda, pérdida (dB), color
OBJETOS = {"Microondas": (Celda.MICROONDAS, 6, "#9ca3af"),
           "Refrigerador": (Celda.REFRIGERADOR, 12, "#cbd5e1"),
           "Espejo grande": (Celda.ESPEJO, 8, "#bae6fd"),
           "Acuario": (Celda.ACUARIO, 15, "#5eead4")}

# Pérdida en espacio libre a 1 m y multiplicador de atenuación por obstáculos
BANDAS = {"2.4 GHz": {"fspl": 40.0, "factor": 1.0},
          "5 GHz": {"fspl": 46.4, "factor": 1.5},
          "6 GHz": {"fspl": 48.0, "factor": 1.7}}

# Potencia de transmisión (dBm) y velocidad máxima de enlace por banda (Mbps). Valores aproximados.
MODELOS = {
    "Router genérico Wi-Fi 5 (AC1200)": {"tx": 20, "bandas": {"2.4 GHz": 300, "5 GHz": 867}},
    "Router de la compañía (Wi-Fi 5)": {"tx": 18, "bandas": {"2.4 GHz": 300, "5 GHz": 867}},
    "Router genérico Wi-Fi 6 (AX1800)": {"tx": 20, "bandas": {"2.4 GHz": 574, "5 GHz": 1201}},
    "TP-Link Archer AX55 (AX3000)": {"tx": 20, "bandas": {"2.4 GHz": 574, "5 GHz": 2402}},
    "ASUS RT-AX86U (AX5700)": {"tx": 22, "bandas": {"2.4 GHz": 861, "5 GHz": 4804}},
    "Router Wi-Fi 6E (AXE5400)": {"tx": 20, "bandas": {"2.4 GHz": 574, "5 GHz": 2402, "6 GHz": 2402}},
    "Router Wi-Fi 4 antiguo (N300)": {"tx": 18, "bandas": {"2.4 GHz": 300}},
}

# Equipos: factor de velocidad, si dependen de la señal del router (backhaul inalámbrico) y precio aprox.
ROLES = {"Principal": {"factor": 1.0, "backhaul": False, "precio": "—"},
         "Repetidor": {"factor": 0.5, "backhaul": True, "precio": "$20.000 – $35.000"},
         "Nodo mesh": {"factor": 0.8, "backhaul": True, "precio": "$80.000 – $150.000 (kit)"},
         "Punto de acceso por cable": {"factor": 1.0, "backhaul": False, "precio": "$35.000 – $60.000 + cable"}}
EXTENSORES = [r for r in ROLES if r != "Principal"]

# Uso de cada zona → velocidad mínima necesaria (Mbps)
PERFILES = {"Navegación y redes sociales": 5, "Videollamadas / teletrabajo": 15, "Streaming HD": 25,
            "Streaming 4K": 50, "Gaming online": 75}
PERFIL_DE = {v: k for k, v in PERFILES.items()}

# Niveles de calidad (dBm): límite inferior, nombre, color
NIVELES = [(-55, "Excelente", "#16a34a"),
           (-67, "Buena", "#84cc16"),
           (-75, "Regular", "#f59e0b"),
           (-200, "Mala", "#ef4444")]

# Fracción de la velocidad máxima alcanzable según la señal (curva MCS simplificada)
CURVA_TASA = ([-90, -82, -77, -72, -67, -62, -57, -52], [0, 0.03, 0.1, 0.22, 0.38, 0.55, 0.75, 1.0])
EFICIENCIA = 0.6          # velocidad real ≈ 60 % de la velocidad de enlace


@dataclass
class Parametros:
    modelo: str = "Router genérico Wi-Fi 5 (AC1200)"
    banda: str = "2.4 GHz"
    plan: float = 600.0     # plan de internet contratado (Mbps)
    muro: str = "Ladrillo"
    losa: str = "Hormigón"
    ajuste: float = 0.0     # calibración con mediciones (dB)
    umbral: float = -67.0   # mínimo para considerar buena señal

    @property
    def k_muro(self) -> float:
        return MATERIALES_MURO[self.muro]

    @property
    def l_losa(self) -> float:
        return MATERIALES_LOSA[self.losa]

    @property
    def factor(self) -> float:
        return BANDAS[self.banda]["factor"]

    def p0(self) -> float:
        """Potencia recibida a 1 m del equipo."""
        return MODELOS[self.modelo]["tx"] - BANDAS[self.banda]["fspl"] - 20

    def mbps_max(self) -> float:
        return MODELOS[self.modelo]["bandas"][self.banda]

    def perdidas(self) -> dict:
        return {Celda.MURO: self.k_muro} | {v[0]: v[1] for v in OBJETOS.values()}


class Plano:
    """Vivienda: estructura (muros/objetos), zonas de uso, equipos, adornos, imágenes y mediciones."""

    def __init__(self, pisos: int, filas: int, columnas: int):
        self.grid = np.zeros((pisos, filas, columnas), dtype=np.int8)
        self.req = np.zeros((pisos, filas, columnas), dtype=np.float32)   # Mbps requeridos (0 = sin zona)
        self.aps: list[list] = []          # [piso, fila, columna, rol]
        self.adornos: list[list[list]] = [[] for _ in range(pisos)]
        self.fondos: list[np.ndarray | None] = [None] * pisos
        self.mediciones: list[list] = []   # [piso, fila, columna, mbps]

    @property
    def pisos(self) -> int:
        return self.grid.shape[0]

    @property
    def forma(self) -> tuple[int, int]:
        return self.grid.shape[1], self.grid.shape[2]

    @property
    def principal(self) -> list | None:
        return next((ap for ap in self.aps if ap[3] == "Principal"), None)

    def dentro(self, f: int, c: int) -> bool:
        F, C = self.forma
        return 0 <= f < F and 0 <= c < C

    def es_muro(self, p: int, f: int, c: int) -> bool:
        return self.dentro(f, c) and self.grid[p, f, c] == Celda.MURO

    # ── edición ──
    def rectangulo(self, p: int, a: tuple, b: tuple, herramienta: str, requerido: float = 0) -> None:
        f0, f1 = sorted((a[0], b[0]))
        c0, c1 = sorted((a[1], b[1]))
        zona = (p, slice(f0, f1 + 1), slice(c0, c1 + 1))
        dentro = lambda e: e[0] == p and f0 <= e[1] <= f1 and c0 <= e[2] <= c1
        if herramienta == "zona":
            self.req[zona] = requerido
        elif herramienta == "borrar":
            self.grid[zona] = Celda.LIBRE
            self.req[zona] = 0
            self.aps = [ap for ap in self.aps if not dentro(ap)]
            self.mediciones = [m for m in self.mediciones if not dentro(m)]
        else:  # pieza: sólo el contorno
            celdas = self.grid[zona]
            borde = np.zeros_like(celdas, dtype=bool)
            borde[[0, -1], :] = True
            borde[:, [0, -1]] = True
            celdas[borde] = Celda.MURO

    def puerta(self, p: int, f: int, c: int) -> bool:
        if not self.es_muro(p, f, c):
            return False
        horizontal = self.es_muro(p, f, c - 1) or self.es_muro(p, f, c + 1)
        for k in range(CELDAS_METRO):
            ff, cc = (f, c + k) if horizontal else (f + k, c)
            if self.es_muro(p, ff, cc):
                self.grid[p, ff, cc] = Celda.LIBRE
        return True

    def objeto(self, p: int, f: int, c: int, tipo: Celda) -> None:
        self.grid[p, f:f + 3, c:c + 3] = tipo

    def colocar_principal(self, p: int, f: int, c: int) -> None:
        self.aps = [ap for ap in self.aps if ap[3] != "Principal"]
        self.aps.insert(0, [p, f, c, "Principal"])

    def agrandar(self, filas: int, columnas: int) -> None:
        F, C = self.forma
        self.redimensionar(F + filas, C + columnas)

    def redimensionar(self, filas: int, columnas: int) -> None:
        f, c = min(filas, self.forma[0]), min(columnas, self.forma[1])
        for nombre in ("grid", "req"):
            viejo = getattr(self, nombre)
            nuevo = np.zeros((self.pisos, filas, columnas), dtype=viejo.dtype)
            nuevo[:, :f, :c] = viejo[:, :f, :c]
            setattr(self, nombre, nuevo)
        self.aps = [ap for ap in self.aps if self.dentro(ap[1], ap[2])]
        self.mediciones = [m for m in self.mediciones if self.dentro(m[1], m[2])]

    # ── historial ──
    def copia(self):
        return (self.grid.copy(), self.req.copy(), copy.deepcopy(self.aps), copy.deepcopy(self.adornos),
                list(self.fondos), copy.deepcopy(self.mediciones))

    def restaurar(self, estado) -> None:
        grid, req, aps, adornos, fondos, mediciones = estado
        self.grid, self.req = grid.copy(), req.copy()
        self.aps, self.adornos = copy.deepcopy(aps), copy.deepcopy(adornos)
        self.fondos, self.mediciones = list(fondos), copy.deepcopy(mediciones)

    # ── archivo ──
    def a_dict(self) -> dict:
        def png(arr):
            if arr is None:
                return None
            buf = io.BytesIO()
            Image.fromarray(arr).save(buf, "PNG")
            return base64.b64encode(buf.getvalue()).decode()
        return {"grid": self.grid.tolist(), "req": self.req.tolist(), "aps": self.aps, "adornos": self.adornos,
                "fondos": [png(f) for f in self.fondos], "mediciones": self.mediciones}

    @classmethod
    def desde_dict(cls, d: dict) -> "Plano":
        grid = np.array(d["grid"], dtype=np.int8)
        plano = cls(*grid.shape)
        plano.grid = grid
        plano.req = np.array(d.get("req", np.zeros(grid.shape)), dtype=np.float32)
        plano.aps = d.get("aps", [])
        plano.adornos = d.get("adornos", [[] for _ in range(plano.pisos)])
        plano.mediciones = d.get("mediciones", [])
        plano.fondos = [np.asarray(Image.open(io.BytesIO(base64.b64decode(f))).convert("L")) if f else None
                        for f in d.get("fondos", [None] * plano.pisos)]
        return plano


# ═══════════════════════════ Propagación ═══════════════════════════

def linea(f0: int, c0: int, f1: int, c1: int):
    """Celdas atravesadas por el segmento (algoritmo de Bresenham)."""
    df, dc = abs(f1 - f0), abs(c1 - c0)
    sf, sc = (1 if f1 > f0 else -1), (1 if c1 > c0 else -1)
    err = dc - df
    while (f0, c0) != (f1, c1):
        e2 = 2 * err
        if e2 > -df:
            err -= df
            c0 += sc
        if e2 < dc:
            err += dc
            f0 += sf
        yield f0, c0


def obstaculos(piso: np.ndarray, perdidas: dict, origen: tuple, ff: np.ndarray, cc: np.ndarray):
    """Pérdida por obstáculos desde `origen` hasta cada destino (ff, cc), vectorizado.
    Un obstáculo grueso cuenta una sola vez. Devuelve (dB totales, número de muros)."""
    F, C = piso.shape
    of, oc = origen
    total, muros = np.zeros(ff.size), np.zeros(ff.size, dtype=int)
    if ff.size == 0:
        return total, muros
    muestras = max(int(math.ceil(float(np.max(np.hypot(ff - of, cc - oc))) * 2)) + 2, 2)
    t = np.linspace(0, 1, muestras)
    bloque = max(1, 2_000_000 // muestras)
    for i in range(0, ff.size, bloque):
        f = np.rint(of + (ff[i:i + bloque, None] - of) * t).astype(np.int32)
        c = np.rint(oc + (cc[i:i + bloque, None] - oc) * t).astype(np.int32)
        dentro = (f >= 0) & (f < F) & (c >= 0) & (c < C)
        v = np.where(dentro, piso[f.clip(0, F - 1), c.clip(0, C - 1)], 0)
        v[(f == of) & (c == oc)] = 0          # el equipo no se atenúa a sí mismo
        for tipo, db in perdidas.items():
            es = v == tipo
            n = (es[:, 1:] & ~es[:, :-1]).sum(1) + es[:, 0]
            total[i:i + bloque] += db * n
            if tipo == Celda.MURO:
                muros[i:i + bloque] = n
    return total, muros


def componentes(plano: Plano, ap: list, prm: Parametros, p: int, ff: np.ndarray, cc: np.ndarray) -> dict:
    """Desglose del cálculo de señal desde un equipo hacia los puntos (p, ff, cc)."""
    rp, rf, rc = ap[0], ap[1], ap[2]
    perd = prm.perdidas()
    obs, muros = obstaculos(plano.grid[p], perd, (rf, rc), ff, cc)
    if p != rp:
        o2, m2 = obstaculos(plano.grid[rp], perd, (rf, rc), ff, cc)
        obs, muros = obs + o2, muros + m2
    d = np.maximum(np.sqrt(((p - rp) * ALTO_PISO) ** 2 + ((ff - rf) * TAM_CELDA) ** 2
                           + ((cc - rc) * TAM_CELDA) ** 2), 1.0)
    k = {"p0": prm.p0(), "d": d, "dist_db": 20 * np.log10(d), "muros": muros,
         "muros_db": prm.factor * prm.k_muro * muros, "obj_db": prm.factor * (obs - prm.k_muro * muros),
         "losas": abs(p - rp), "losas_db": prm.factor * prm.l_losa * abs(p - rp), "ajuste": prm.ajuste}
    k["total"] = k["p0"] - k["dist_db"] - k["muros_db"] - k["obj_db"] - k["losas_db"] + k["ajuste"]
    return k


def velocidad(dbm, prm: Parametros, rol: str):
    frac = np.interp(dbm, *CURVA_TASA)
    return np.minimum(prm.mbps_max() * EFICIENCIA * frac * ROLES[rol]["factor"], prm.plan)


@dataclass
class Resultado:
    dbm: np.ndarray      # mejor señal en cada celda (P, F, C)
    mbps: np.ndarray     # mejor velocidad estimada
    equipo: np.ndarray   # índice del equipo que da esa velocidad


def calcular(plano: Plano, prm: Parametros, aps: list | None = None) -> Resultado | None:
    aps = plano.aps if aps is None else aps
    principal = next((ap for ap in aps if ap[3] == "Principal"), None)
    if principal is None:
        return None
    P, (F, C) = plano.pisos, plano.forma
    ff, cc = (a.ravel().astype(float) for a in np.mgrid[0:F, 0:C])
    dbms, vels = [], []
    for ap in aps:
        dbm = np.stack([componentes(plano, ap, prm, p, ff, cc)["total"].reshape(F, C) for p in range(P)])
        vel = velocidad(dbm, prm, ap[3])
        if ROLES[ap[3]]["backhaul"]:   # un extensor inalámbrico no puede superar lo que recibe del router
            enlace = componentes(plano, principal, prm, ap[0], np.array([ap[1]], float), np.array([ap[2]], float))
            vel = np.minimum(vel, velocidad(enlace["total"][0], prm, "Principal") * ROLES[ap[3]]["factor"])
        dbms.append(dbm)
        vels.append(vel)
    vels = np.stack(vels)
    return Resultado(np.max(dbms, axis=0), vels.max(0), vels.argmax(0))


def senal_en_punto(plano: Plano, prm: Parametros, p: int, x: float, y: float) -> tuple[float, float]:
    """Mejor señal y velocidad en un punto arbitrario (también fuera de la casa)."""
    mejor = (-200.0, 0.0)
    for ap in plano.aps:
        dbm = componentes(plano, ap, prm, p, np.array([y]), np.array([x]))["total"][0]
        mejor = max(mejor, (dbm, float(velocidad(dbm, prm, ap[3]))), key=lambda t: (t[1], t[0]))
    return mejor


def estadisticas(plano: Plano, res: Resultado, prm: Parametros) -> dict:
    zonas = plano.req > 0
    interior = plano.grid != Celda.MURO
    s = {"usa_zonas": bool(zonas.any()), "perfiles": []}
    if s["usa_zonas"]:
        ok = res.mbps >= plano.req
        s["cobertura"] = 100 * float(ok[zonas].mean())
        base = zonas
        for nombre, req in PERFILES.items():
            m = plano.req == req
            if m.any():
                s["perfiles"].append((nombre, req, 100 * float(ok[m].mean()), m.sum() * TAM_CELDA ** 2))
    else:
        s["cobertura"] = 100 * float((res.dbm[interior] >= prm.umbral).mean())
        base = interior
    s["promedio"] = float(res.dbm[base].mean())
    s["peor"] = float(res.dbm[base].min())
    s["mbps"] = float(res.mbps[base].mean())
    s["puntaje"] = s["cobertura"] + 0.01 * (s["promedio"] + 100)
    return s


def candidatos(plano: Plano, limite: int = 90):
    P, (F, C) = plano.pisos, plano.forma
    paso = max(CELDAS_METRO // 2, int(math.sqrt(P * F * C / limite)) + 1)
    return [(p, f, c) for p in range(P) for f in range(paso // 2, F, paso) for c in range(paso // 2, C, paso)
            if plano.grid[p, f, c] == Celda.LIBRE], paso


def optimizar(plano: Plano, prm: Parametros, aps_fijos: list, rol: str, progreso=None):
    """Busca la mejor ubicación para un equipo `rol`, dejando fijos `aps_fijos`. Búsqueda gruesa + refinamiento."""
    lista, paso = candidatos(plano)
    principal_fijo = any(ap[3] == "Principal" for ap in aps_fijos)

    def evaluar(pos):
        aps = aps_fijos + [[*pos, rol]] if principal_fijo else [[*pos, "Principal"]] + aps_fijos
        res = calcular(plano, prm, aps)
        return estadisticas(plano, res, prm)["puntaje"]

    mejor, puntaje = None, -1e9
    for i, pos in enumerate(lista):
        sc = evaluar(pos)
        if sc > puntaje:
            mejor, puntaje = pos, sc
        if progreso:
            progreso((i + 1) / (len(lista) + 9))
    if mejor:
        p, f0, c0 = mejor
        r = max(paso // 2, 1)
        for df in (-r, 0, r):
            for dc in (-r, 0, r):
                pos = (p, f0 + df, c0 + dc)
                if (df or dc) and plano.dentro(*pos[1:]) and plano.grid[pos] == Celda.LIBRE:
                    sc = evaluar(pos)
                    if sc > puntaje:
                        mejor, puntaje = pos, sc
    if progreso:
        progreso(1.0)
    return mejor


def calidad(dbm: float) -> tuple[str, str]:
    for limite, nombre, color in NIVELES:
        if dbm >= limite:
            return nombre, color
    return NIVELES[-1][1:]


# ═════════════════════════════ Dibujo ═════════════════════════════

C_PASTO, C_MURO = "#e8ece4", "#1f2937"
CMAP_SENAL = ListedColormap([n[2] for n in reversed(NIVELES)])
NORM_SENAL = BoundaryNorm([-200] + [n[0] for n in reversed(NIVELES[:-1])] + [0], 4)
NIVELES_MBPS = [0, 5, 25, 50, 100, 100000]
CMAP_MBPS = ListedColormap(["#ef4444", "#f59e0b", "#84cc16", "#22c55e", "#15803d"])
NORM_MBPS = BoundaryNorm(NIVELES_MBPS, 5)
CMAP_CONT = colormaps["RdYlGn"]
MARGEN = 3 * CELDAS_METRO


@dataclass
class Vista:
    estilo: str = "niveles"    # niveles | degradado
    metrica: str = "dbm"       # dbm | mbps


def escala(vista: Vista, prm: Parametros):
    """Colormap, normalización y etiqueta según lo que se esté mostrando."""
    if vista.metrica == "dbm":
        if vista.estilo == "niveles":
            return CMAP_SENAL, NORM_SENAL, "Señal (dBm)"
        return CMAP_CONT, Normalize(-85, -40), "Señal (dBm)"
    if vista.estilo == "niveles":
        return CMAP_MBPS, NORM_MBPS, "Velocidad (Mbps)"
    return CMAP_CONT, Normalize(0, max(min(prm.plan, prm.mbps_max() * EFICIENCIA), 10)), "Velocidad (Mbps)"


def dibujar_equipo(ax, f, c, rol, numero=None):
    t = 0.8 * CELDAS_METRO
    z = 12
    if rol == "Principal":
        for s in (-1, 1):
            ax.plot([c + s * 0.3 * t, c + s * 0.42 * t], [f, f - 0.55 * t], color="#111827", lw=3, zorder=z)
        ax.add_patch(FancyBboxPatch((c - 0.5 * t, f - 0.05 * t), t, 0.35 * t, fc="#1f2937", ec="#030712", zorder=z,
                                    boxstyle="round,pad=0.02,rounding_size=0.12"))
        for k, color in enumerate(["#22c55e", "#22c55e", "#3b82f6"]):
            ax.add_patch(Circle((c + (k - 1) * 0.25 * t, f + 0.12 * t), 0.05 * t, color=color, zorder=z + 1))
    elif rol == "Nodo mesh":
        ax.add_patch(Circle((c, f), 0.38 * t, fc="white", ec="#1f2937", lw=2, zorder=z))
        ax.add_patch(Circle((c, f), 0.14 * t, fc="#3b82f6", zorder=z + 1))
    elif rol == "Repetidor":
        ax.add_patch(FancyBboxPatch((c - 0.25 * t, f - 0.3 * t), 0.5 * t, 0.6 * t, fc="white", ec="#1f2937", lw=2,
                                    zorder=z, boxstyle="round,pad=0.02,rounding_size=0.1"))
        ax.add_patch(Circle((c, f - 0.1 * t), 0.07 * t, fc="#f59e0b", zorder=z + 1))
    else:
        ax.add_patch(Circle((c, f), 0.42 * t, fc="#1f2937", zorder=z))
        ax.text(c, f, "AP", color="white", ha="center", va="center", fontsize=7, fontweight="bold", zorder=z + 1)
    if numero:
        ax.text(c + 0.45 * t, f - 0.45 * t, str(numero), fontsize=7, fontweight="bold", color="white", zorder=z + 2,
                ha="center", va="center", bbox=dict(boxstyle="circle,pad=0.2", fc="#2563eb", ec="none"))


def dibujar_muros(ax, plano: Plano, p: int):
    F, C = plano.forma
    segmentos = []
    for f, c in np.argwhere(plano.grid[p] == Celda.MURO):
        if plano.es_muro(p, f, c + 1):
            segmentos.append([(c, f), (c + 1, f)])
        if plano.es_muro(p, f + 1, c):
            segmentos.append([(c, f), (c, f + 1)])
        if not any(plano.es_muro(p, f + df, c + dc) for df, dc in ((1, 0), (-1, 0), (0, 1), (0, -1))):
            segmentos.append([(c - 0.3, f), (c + 0.3, f)])
    ax.add_collection(LineCollection(segmentos, colors=C_MURO, linewidths=4, capstyle="projecting", zorder=5))
    ax.add_patch(Rectangle((0, 0), C - 1, F - 1, fill=False, ec=C_MURO, lw=4, zorder=5))


def dibujar_objetos(ax, plano: Plano, p: int):
    for tipo, _, color in OBJETOS.values():
        mascara = plano.grid[p] == tipo
        if mascara.any():
            ff, cc = np.nonzero(mascara)
            ax.scatter(cc, ff, marker="s", s=28, c=color, edgecolors="#475569", linewidths=0.4, zorder=4)


def dibujar_entorno(ax, F, C):
    ax.add_patch(Rectangle((-5000, -5000), 10000, 10000, color=C_PASTO, zorder=-3))
    ax.add_patch(Rectangle((0.2 * CELDAS_METRO, 0.3 * CELDAS_METRO), C - 1, F - 1, color="black", alpha=0.1, zorder=-2))
    for paso, color in ((1, "#f3f4f6"), (CELDAS_METRO, "#d1d5db")):
        lineas = [[(c - 0.5, -0.5), (c - 0.5, F - 0.5)] for c in range(0, C + 1, paso)]
        lineas += [[(-0.5, f - 0.5), (C - 0.5, f - 0.5)] for f in range(0, F + 1, paso)]
        ax.add_collection(LineCollection(lineas, colors=color, linewidths=0.5, zorder=1))


def dibujar_adorno(ax, tipo, x, y, x2=None, y2=None):
    m = CELDAS_METRO
    if tipo == "arbol":
        r = 1.2 * m
        ramas = [[(x, y), (x + 0.75 * r * np.cos(a), y + 0.75 * r * np.sin(a))] for a in np.arange(0, 6.28, 0.785)]
        ax.add_patch(Circle((x + 0.2 * m, y + 0.2 * m), r, color="black", alpha=0.1, zorder=2))
        ax.add_patch(Circle((x, y), r, fc="#b9c9ad", ec="#7d9470", zorder=2))
        ax.add_collection(LineCollection(ramas, colors="#7d9470", lw=0.6, zorder=2))
    elif tipo == "piscina":
        ax.add_patch(FancyBboxPatch((x - 2 * m, y - m), 4 * m, 2 * m, fc="#8fd0ea", ec="#4a90b0", lw=2, zorder=2,
                                    boxstyle=f"round,pad=0,rounding_size={0.3 * m}"))
        ax.add_patch(Rectangle((x - 1.7 * m, y - 0.7 * m), 3.4 * m, 1.4 * m, fill=False, ec="#c8ecf7", zorder=2))
    elif tipo == "animal":
        ax.add_patch(Ellipse((x, y), 0.8 * m, 0.4 * m, color="#a1887f", zorder=2))
        ax.add_patch(Circle((x + 0.45 * m, y), 0.17 * m, color="#8d6e63", zorder=2))
        for s in (-1, 1):
            ax.add_patch(Ellipse((x + 0.42 * m, y + s * 0.17 * m), 0.15 * m, 0.08 * m, color="#5d4037", zorder=2))
        ax.plot([x - 0.4 * m, x - 0.6 * m], [y, y - 0.1 * m], color="#8d6e63", lw=2, zorder=2)
    elif tipo == "cerca":
        n = max(int(math.hypot(x2 - x, y2 - y) / (0.5 * m)), 1)
        ax.plot([x, x2], [y, y2], color="#8d6e63", lw=2, zorder=2)
        ax.scatter(np.linspace(x, x2, n + 1), np.linspace(y, y2, n + 1), marker="s", s=10, c="#5d4037", zorder=2)


def etiqueta(ax, x, y, texto, color="#0f172a"):
    ax.text(x, y, texto, fontsize=7.5, color=color, ha="center", va="center", zorder=15,
            bbox=dict(boxstyle="round,pad=0.35", fc="white", ec="#cbd5e1", lw=0.6, alpha=0.95))


def dibujar_piso(ax, plano: Plano, p: int, res: Resultado | None, prm: Parametros, vista: Vista):
    """Dibuja un piso completo (plano o mapa de cobertura) en `ax`."""
    F, C = plano.forma
    dibujar_entorno(ax, F, C)
    extent = (-0.5, C - 0.5, F - 0.5, -0.5)
    if res is None:
        ax.imshow(np.ones((F, C)), cmap="gray", vmin=0, vmax=1, extent=extent, zorder=0)
        if plano.fondos[p] is not None:
            ax.imshow(plano.fondos[p], cmap="gray", vmin=0, vmax=255, alpha=0.45, zorder=0.5, extent=extent)
        zonas = np.ma.masked_where(plano.req[p] == 0, plano.req[p])
        ax.imshow(zonas, cmap="Blues", vmin=-40, vmax=90, alpha=0.55, zorder=0.6, extent=extent)
    else:
        cmap, norm, _ = escala(vista, prm)
        datos = res.dbm[p] if vista.metrica == "dbm" else res.mbps[p]
        ax.imshow(datos, cmap=cmap, norm=norm, alpha=0.85, zorder=0, extent=extent,
                  interpolation="bilinear" if vista.estilo == "degradado" else "nearest")
        zonas = plano.req[p] > 0
        if zonas.any():
            ok = res.mbps[p] >= plano.req[p]
            for mascara, color in ((zonas & ok, "#1d4ed8"), (zonas & ~ok, "#b91c1c")):
                zf, zc = np.nonzero(mascara)
                ax.scatter(zc, zf, marker="s", s=16, facecolors="none", edgecolors=color, lw=0.7, zorder=3)
    ax.set_aspect("auto")
    dibujar_muros(ax, plano, p)
    dibujar_objetos(ax, plano, p)
    for a in plano.adornos[p]:
        dibujar_adorno(ax, *a)
        if res is not None and a[0] != "cerca":
            dbm, mbps = senal_en_punto(plano, prm, p, a[1], a[2])
            etiqueta(ax, a[1], a[2] + 1.8 * CELDAS_METRO, f"{mbps:.0f} Mbps · {dbm:.0f} dBm", calidad(dbm)[1])
    for i, ap in enumerate(plano.aps):
        if ap[0] == p:
            dibujar_equipo(ax, ap[1], ap[2], ap[3], i + 1 if len(plano.aps) > 1 else None)
    for m in plano.mediciones:
        if m[0] == p:
            ax.scatter([m[2]], [m[1]], marker="v", s=70, c="#7c3aed", edgecolors="white", lw=1, zorder=13)
            texto = f"{m[3]:.0f} Mbps medido"
            if res is not None:
                texto += f"\n{res.mbps[p, m[1], m[2]]:.0f} estimado"
            etiqueta(ax, m[2], m[1] - 1.6 * CELDAS_METRO, texto, "#5b21b6")


def barra_color(ax, vista: Vista, prm: Parametros):
    cmap, norm, nombre = escala(vista, prm)
    cax = ax.inset_axes([0.03, 0.05, 0.3, 0.022])
    cb = ax.figure.colorbar(ScalarMappable(norm=norm, cmap=cmap), cax=cax, orientation="horizontal")
    if vista.estilo == "niveles":
        if vista.metrica == "dbm":
            cb.set_ticks([-200, -75, -67, -55, 0], labels=["", "−75", "−67", "−55", ""])
        else:
            cb.set_ticks(NIVELES_MBPS[:-1] + [100000], labels=["0", "5", "25", "50", "100", "+"])
    cb.ax.tick_params(labelsize=7, length=2, colors="#334155")
    cb.outline.set_edgecolor("#94a3b8")
    cax.set_title(nombre, fontsize=8, color="#334155", loc="left", pad=3)
    return cax


def limites_equilibrados(ax, plano: Plano):
    F, C = plano.forma
    ax.set_xlim(-0.5 - MARGEN, C - 0.5 + MARGEN)
    ax.set_ylim(F - 0.5 + MARGEN, -0.5 - MARGEN)
    ax.set_aspect("equal")
    ax.axis("off")


class VistaPiso:
    """Lienzo matplotlib de un piso, con ajuste automático al tamaño de la ventana."""

    def __init__(self, padre, indice: int, app):
        self.fig = Figure(figsize=(7, 5), facecolor=C_PASTO)
        self.fig.subplots_adjust(0, 0, 1, 1)
        self.ax = self.fig.add_subplot(111)
        self.canvas = FigureCanvasTkAgg(self.fig, master=padre)
        self.canvas.get_tk_widget().configure(highlightthickness=0)
        self.canvas.get_tk_widget().pack(fill="both", expand=True)
        self.limites = (0, 1, 0, 1)
        self.cax = None
        self.canvas.mpl_connect("resize_event", lambda e: self.ajustar())
        self.canvas.mpl_connect("button_press_event", lambda e: app.al_presionar(e, indice))
        self.canvas.mpl_connect("motion_notify_event", lambda e: app.al_mover(e, indice))
        self.canvas.mpl_connect("button_release_event", lambda e: app.al_soltar(e, indice))
        self.seleccion = self.guia = None

    def ajustar(self):
        caja = self.ax.get_window_extent()
        if caja.height <= 1:
            return
        x0, x1, y0, y1 = self.limites
        ancho, alto = x1 - x0, y1 - y0
        ancho2 = max(ancho, alto * caja.width / caja.height)
        alto2 = max(alto, ancho * caja.height / caja.width)
        cx, cy = (x0 + x1) / 2, (y0 + y1) / 2
        self.ax.set_xlim(cx - ancho2 / 2, cx + ancho2 / 2)
        self.ax.set_ylim(cy + alto2 / 2, cy - alto2 / 2)
        self.canvas.draw_idle()

    def render(self, plano: Plano, p: int, res, prm, vista):
        if self.cax is not None:
            self.cax.remove()
            self.cax = None
        ax = self.ax
        ax.clear()
        ax.axis("off")
        F, C = plano.forma
        self.limites = (-0.5 - MARGEN, C - 0.5 + MARGEN, -0.5 - MARGEN, F - 0.5 + MARGEN)
        dibujar_piso(ax, plano, p, res, prm, vista)
        if res is not None:
            self.cax = barra_color(ax, vista, prm)
        self.seleccion = ax.add_patch(Rectangle((0, 0), 0, 0, fc="#2563eb", alpha=0.25, ec="#2563eb",
                                                lw=1.5, visible=False, zorder=20))
        self.guia = ax.plot([], [], color="#8d6e63", lw=2, ls="--", zorder=20)[0]
        self.ajustar()


ALTO_MURO = 1.0      # muros cortados a 1 m (vista "casa de muñecas") para ver el interior
SEPARACION_3D = 4.0  # distancia vertical entre pisos en la vista 3D (separados para verlos todos)


def tramos_de_muro(piso: np.ndarray):
    """Agrupa las celdas de muro en tramos rectos: horizontales primero y el resto verticales.
    Devuelve rectángulos (fila0, col0, fila1, col1) en celdas, inclusivos."""
    muro = piso == Celda.MURO
    usado = np.zeros_like(muro)
    tramos = []
    F, C = muro.shape
    for f in range(F):
        c = 0
        while c < C:
            if muro[f, c]:
                c0 = c
                while c + 1 < C and muro[f, c + 1]:
                    c += 1
                if c - c0 >= 2:   # tramos cortos se dejan para el barrido vertical (muros dobles)
                    tramos.append((f, c0, f, c))
                    usado[f, c0:c + 1] = True
            c += 1
    for c in range(C):
        f = 0
        while f < F:
            if muro[f, c] and not usado[f, c]:
                f0 = f
                while f + 1 < F and muro[f + 1, c] and not usado[f + 1, c]:
                    f += 1
                tramos.append((f0, c, f, c))
            f += 1
    return tramos


def caja(x0, x1, y0, y1, z0, z1):
    """Caras (laterales y techo) de un prisma rectangular."""
    a, b, c, d = (x0, y0), (x1, y0), (x1, y1), (x0, y1)
    caras = [[(*p, z0), (*q, z0), (*q, z1), (*p, z1)] for p, q in ((a, b), (b, c), (c, d), (d, a))]
    caras.append([(*a, z1), (*b, z1), (*c, z1), (*d, z1)])
    return caras


class Vista3D:
    """Casa en 3D: muros con altura, mapa de cobertura en el suelo, equipos y medidas (se gira con el mouse)."""

    def __init__(self, padre):
        self.barra = tk.Frame(padre, bg="white", padx=10, pady=8)
        self.barra.pack(fill="x")
        self.ver = tk.StringVar(value="todos")
        self.botones_piso = 0
        self.fig = Figure(figsize=(7, 5), facecolor="white")
        self.canvas = FigureCanvasTkAgg(self.fig, master=padre)
        self.canvas.get_tk_widget().configure(highlightthickness=0)
        self.canvas.get_tk_widget().pack(fill="both", expand=True)
        self.angulo = (42, -60)
        self.ultimo = None

    def selector(self, pisos: int):
        """Botones para ver todos los pisos o uno solo."""
        if self.botones_piso == pisos:
            return
        for w in self.barra.winfo_children():
            w.destroy()
        seg = tk.Frame(self.barra, bg="#f1f5f9", padx=3, pady=3)
        seg.pack(side="left")
        for valor, texto in [("todos", "Todos los pisos")] + [(str(p), f"Piso {p + 1}") for p in range(pisos)]:
            Boton(seg, texto, lambda: self.ultimo and self.render(*self.ultimo), estilo="claro", sobre="#f1f5f9",
                  alto=28, variable=self.ver, valor=valor).pack(side="left")
        self.botones_piso = pisos

    def render(self, plano: Plano, res, prm, vista):
        from mpl_toolkits.mplot3d.art3d import Poly3DCollection
        self.ultimo = (plano, res, prm, vista)
        self.selector(plano.pisos)
        visibles = range(plano.pisos) if self.ver.get() == "todos" else [int(self.ver.get())]
        if self.fig.axes and hasattr(self.fig.axes[0], "elev"):
            self.angulo = (self.fig.axes[0].elev, self.fig.axes[0].azim)   # conserva el giro del usuario
        self.fig.clear()
        ax = self.fig.add_axes([0, 0.06, 0.86 if res is not None else 1, 0.94], projection="3d", computed_zorder=False)
        P, (F, C) = plano.pisos, plano.forma
        ancho, largo = C * TAM_CELDA, F * TAM_CELDA
        cmap, norm, nombre = escala(vista, prm)
        s = max(1, max(F, C) // 70)
        yy, xx = np.mgrid[0:F + 1:s, 0:C + 1:s] * TAM_CELDA

        for p in visibles:
            z = p * SEPARACION_3D
            # suelo: mapa de cobertura o color neutro
            if res is not None:
                datos = (res.dbm if vista.metrica == "dbm" else res.mbps)[p, ::s, ::s]
                colores = cmap(norm(datos))
            else:
                colores = np.ones((*plano.grid[p, ::s, ::s].shape, 4)) * (0.96, 0.95, 0.92, 1)
                colores[plano.req[p, ::s, ::s] > 0] = (0.75, 0.86, 0.99, 1)
            colores[..., 3] = 0.95 if p == 0 else 0.8
            ax.plot_surface(xx, yy, np.full(xx.shape, z), facecolors=colores, rstride=1, cstride=1,
                            shade=False, linewidth=0, antialiased=False, zorder=p * 10)
            # muros extruidos
            caras = []
            for f0, c0, f1, c1 in tramos_de_muro(plano.grid[p]):
                caras += caja(c0 * TAM_CELDA, (c1 + 1) * TAM_CELDA, f0 * TAM_CELDA, (f1 + 1) * TAM_CELDA,
                              z, z + ALTO_MURO)
            if caras:
                ax.add_collection3d(Poly3DCollection(caras, facecolors="#f8fafc", edgecolors="#475569",
                                                     linewidths=0.5, alpha=0.95, zorder=p * 10 + 1))
            # contorno de la casa y nombre del piso
            ax.plot([0, ancho, ancho, 0, 0], [0, 0, largo, largo, 0], [z] * 5, color="#334155", lw=1.2, zorder=p * 10 + 2)
            ax.text(-0.8, largo + 0.8, z, f"Piso {p + 1}", fontsize=10, fontweight="bold", color="#0f172a",
                    zorder=p * 10 + 5, ha="right")
            # valores en cada zona de uso
            if res is not None:
                for nombre_zona, req in PERFILES.items():
                    zf, zc = np.nonzero(plano.req[p] == req)
                    if len(zf):
                        mbps = float(res.mbps[p][zf, zc].mean())
                        ok = mbps >= req
                        ax.text(zc.mean() * TAM_CELDA, zf.mean() * TAM_CELDA, z + 0.3,
                                f"{nombre_zona.split(' ')[0]}\n{mbps:.0f} Mbps {'✓' if ok else '✕'}",
                                fontsize=7.5, ha="center", color="#166534" if ok else "#991b1b", zorder=p * 10 + 6,
                                bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="none", alpha=0.85))

        # equipos con su señal
        for i, ap in enumerate(plano.aps):
            if ap[0] not in visibles:
                continue
            x, y, z = ap[2] * TAM_CELDA, ap[1] * TAM_CELDA, ap[0] * SEPARACION_3D
            capa = ap[0] * 10 + 7   # el piso de arriba tapa a los equipos de abajo
            ax.plot([x, x], [y, y], [z, z + 1.2], color="#1e3a8a", lw=2, zorder=capa)
            ax.scatter([x], [y], [z + 1.2], s=110, c="#2563eb", edgecolors="white", linewidths=1.5,
                       depthshade=False, zorder=capa)
            ax.text(x, y, z + 1.7, f"{i + 1}. {ap[3]}", fontsize=8, ha="center", fontweight="bold", color="#1e3a8a",
                    zorder=capa, bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#bfdbfe", alpha=0.95))

        # medidas de la casa
        ax.plot([0, ancho], [largo + 0.8] * 2, [0, 0], color="#475569", lw=1)
        ax.text(ancho / 2, largo + 1.4, 0, f"{ancho:.2f} m", fontsize=9, ha="center", color="#0f172a")
        ax.plot([ancho + 0.8] * 2, [0, largo], [0, 0], color="#475569", lw=1)
        ax.text(ancho + 1.4, largo / 2, 0, f"{largo:.2f} m", fontsize=9, ha="center", color="#0f172a")

        alto = (P - 1) * SEPARACION_3D + ALTO_MURO + 1.8
        ax.set_xlim(0, ancho)
        ax.set_ylim(largo, 0)
        ax.set_zlim(0, alto)
        ax.set_box_aspect((ancho, largo, alto))
        ax.set_axis_off()
        ax.view_init(*self.angulo)
        if res is not None:
            cax = self.fig.add_axes([0.88, 0.25, 0.022, 0.5])
            cb = self.fig.colorbar(ScalarMappable(norm=norm, cmap=cmap), cax=cax)
            cb.set_label(nombre, fontsize=9, color="#334155")
            cb.ax.tick_params(labelsize=8, colors="#334155")
            if vista.estilo == "niveles" and vista.metrica == "dbm":
                cb.set_ticks([-200, -75, -67, -55, 0], labels=["", "−75", "−67", "−55", ""])
            elif vista.estilo == "niveles":
                cb.set_ticks(NIVELES_MBPS[:-1] + [100000], labels=["0", "5", "25", "50", "100", "+"])
        self.fig.text(0.02, 0.02, "Arrastra para girar  ·  clic derecho y arrastra para acercar", fontsize=8, color="#64748b")
        self.canvas.draw_idle()


# ═══════════════════════════ Interfaz ═══════════════════════════

BG, CARD, BORDE = "#f1f5f9", "#ffffff", "#e2e8f0"
TEXTO, TENUE = "#0f172a", "#64748b"
ACENTO, ACENTO_OSC, ACENTO_SUAVE = "#2563eb", "#1d4ed8", "#eff6ff"
CABECERA, CABECERA_2 = "#0f172a", "#1e293b"
EXITO, ERROR = "#16a34a", "#dc2626"
FUENTE = "TkDefaultFont"   # se eligen en aplicar_estilo según lo instalado
ICONOS = None              # fuente Nerd Font para iconos (opcional)

def aplicar_estilo(raiz):
    global FUENTE, ICONOS
    familias = set(tkfont.families(raiz))
    FUENTE = next((f for f in ("Inter", "Noto Sans", "Cantarell", "DejaVu Sans") if f in familias), "TkDefaultFont")
    nerd = sorted(f for f in familias if "Nerd Font" in f)
    ICONOS = next((f for f in nerd if "Propo" in f), nerd[0] if nerd else None)

    st = ttk.Style(raiz)
    st.theme_use("clam")
    raiz.configure(bg=BG)
    st.configure(".", background=BG, foreground=TEXTO, font=(FUENTE, 10), bordercolor=BORDE,
                 focuscolor=ACENTO, lightcolor=BORDE, darkcolor=BORDE)
    st.configure("Card.TFrame", background=CARD)
    st.configure("Card.TLabel", background=CARD)
    st.configure("Tenue.TLabel", background=CARD, foreground=TENUE)
    st.configure("Seccion.TLabel", background=CARD, foreground=TENUE, font=(FUENTE, 8, "bold"))
    st.configure("Titulo.TLabel", background=CARD, font=(FUENTE, 22, "bold"))
    st.configure("Grande.TLabel", background=CARD, foreground=ACENTO, font=(FUENTE, 32, "bold"))
    st.configure("Cab.TFrame", background=CABECERA)
    st.configure("Cab.TLabel", background=CABECERA, foreground="white", font=(FUENTE, 12, "bold"))
    st.configure("CabTenue.TLabel", background=CABECERA, foreground="#94a3b8")
    for w in ("TEntry", "TSpinbox", "TCombobox"):
        st.configure(w, padding=7, fieldbackground="white", arrowsize=14, arrowcolor=TENUE)
        st.map(w, bordercolor=[("focus", ACENTO)], lightcolor=[("focus", ACENTO)])
    st.map("TCombobox", fieldbackground=[("readonly", "white")], selectbackground=[("readonly", "white")],
           selectforeground=[("readonly", TEXTO)])
    st.configure("TNotebook", background=BG, borderwidth=0, tabmargins=0)
    st.configure("TNotebook.Tab", padding=(18, 7), background=BG, foreground=TENUE)
    st.map("TNotebook.Tab", background=[("selected", CARD)], foreground=[("selected", ACENTO)])
    st.configure("Estado.TFrame", background=CARD)
    st.configure("Estado.TLabel", background=CARD, foreground=TENUE, padding=(12, 6))
    st.configure("Exito.TLabel", background=CARD, foreground=EXITO, padding=(12, 6), font=(FUENTE, 10, "bold"))
    st.configure("Error.TLabel", background=CARD, foreground=ERROR, padding=(12, 6), font=(FUENTE, 10, "bold"))
    st.configure("Horizontal.TProgressbar", background=ACENTO, troughcolor=BORDE, bordercolor=BORDE,
                 lightcolor=ACENTO, darkcolor=ACENTO, thickness=8)


def redondeado(cv, x0, y0, x1, y1, r, **kw):
    r = max(0, min(r, (x1 - x0) / 2, (y1 - y0) / 2))
    pts = [x0 + r, y0, x1 - r, y0, x1, y0, x1, y0 + r, x1, y1 - r, x1, y1,
           x1 - r, y1, x0 + r, y1, x0, y1, x0, y1 - r, x0, y0 + r, x0, y0]
    return cv.create_polygon(pts, smooth=True, **kw)


# fondo, hover, texto, borde, fondo seleccionado, texto seleccionado
ESTILOS_BOTON = {
    "primario": (ACENTO, ACENTO_OSC, "white", None, None, None),
    "secundario": (CARD, "#f8fafc", TEXTO, BORDE, None, None),
    "oscuro": (CABECERA_2, "#334155", "#e2e8f0", None, None, None),
    "herramienta": (CARD, "#f1f5f9", "#334155", None, ACENTO_SUAVE, ACENTO_OSC),
    "segmento": (CABECERA_2, "#334155", "#94a3b8", None, ACENTO, "white"),
    "claro": ("#f1f5f9", "#e2e8f0", TENUE, None, CARD, ACENTO_OSC),
}


class Boton(tk.Canvas):
    """Botón dibujado: esquinas redondeadas, hover, icono, atajo y estado seleccionado."""

    def __init__(self, padre, texto, comando=None, icono="", estilo="secundario", sobre=CARD, alto=36,
                 ancho=None, variable=None, valor=None, atajo=None, alinear="center", negrita=False):
        super().__init__(padre, height=alto, bg=sobre, highlightthickness=0, bd=0, cursor="hand2")
        self.texto, self.comando, self.atajo = texto, comando, atajo
        self.icono = icono if ICONOS else ""
        self.estilo, self.colores = estilo, ESTILOS_BOTON[estilo]
        self.variable, self.valor, self.alinear = variable, valor, alinear
        self.hover = self.presionado = False
        self.fuente = tkfont.Font(family=FUENTE, size=10, weight="bold" if negrita or estilo == "primario" else "normal")
        if ancho is None:
            ancho = self.fuente.measure(texto) + (24 if self.icono else 0) + (34 if atajo else 0) + 34
        self.configure(width=ancho)
        self.bind("<Enter>", lambda e: self._cambiar(hover=True))
        self.bind("<Leave>", lambda e: self._cambiar(hover=False, presionado=False))
        self.bind("<ButtonPress-1>", lambda e: self._cambiar(presionado=True))
        self.bind("<ButtonRelease-1>", self._soltar)
        self.bind("<Configure>", lambda e: self.dibujar())
        if variable is not None:
            traza = variable.trace_add("write", lambda *a: self.dibujar())
            self.bind("<Destroy>", lambda e: variable.trace_remove("write", traza))

    def _cambiar(self, **estado):
        for k, v in estado.items():
            setattr(self, k, v)
        self.dibujar()

    def _soltar(self, e):
        dentro = 0 <= e.x < self.winfo_width() and 0 <= e.y < self.winfo_height()
        self._cambiar(presionado=False)
        if dentro:
            if self.variable is not None:
                self.variable.set(self.valor)
            if self.comando:
                self.comando()

    def dibujar(self):
        self.delete("all")
        w, h = self.winfo_width(), self.winfo_height()
        if w < 4:
            return
        fondo, hover, texto, borde, fondo_sel, texto_sel = self.colores
        sel = self.variable is not None and self.variable.get() == self.valor
        color = fondo_sel if sel else (hover if self.hover else fondo)
        fg = texto_sel if sel else texto
        redondeado(self, 1, 1, w - 1, h - 1, 8, fill=color, outline=borde or color)
        if sel and self.estilo == "herramienta":
            redondeado(self, 1, 9, 5, h - 9, 2, fill=ACENTO, outline=ACENTO)
        ancho = self.fuente.measure(self.texto) + (24 if self.icono else 0)
        x = 16 if self.alinear == "w" else (w - ancho) / 2
        y = h / 2 + (1 if self.presionado else 0)
        if self.icono and not self.texto:
            self.create_text(w / 2, y, text=self.icono, fill=fg, font=(ICONOS, 13))
        elif self.icono:
            self.create_text(x + 8, y, text=self.icono, fill=fg, font=(ICONOS, 12))
            x += 24
        self.create_text(x, y, text=self.texto, fill=fg, font=self.fuente, anchor="w")
        if self.atajo:
            redondeado(self, w - 32, y - 10, w - 10, y + 10, 5, fill="#dbeafe" if sel else "#f1f5f9", outline="")
            self.create_text(w - 21, y, text=self.atajo, fill=ACENTO_OSC if sel else TENUE, font=(FUENTE, 8, "bold"))


def tarjeta(padre, titulo=None, **pack):
    marco = ttk.Frame(padre, style="Card.TFrame", padding=14)
    marco.pack(**pack)
    if titulo:
        ttk.Label(marco, text=titulo.upper(), style="Seccion.TLabel").pack(anchor="w", pady=(0, 8))
    return marco


# ── conexión con el teléfono ──
#
# El teléfono abre una página servida por este programa (misma red Wi-Fi).
# Con WebXR (Chrome en Android con ARCore) la cámara sigue la posición del
# teléfono mientras recorres la casa; cada posición y cada esquina marcada
# llegan aquí en tiempo real y el plano se dibuja en vivo.

PAGINA_TELEFONO = """<!doctype html><html lang="es"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,user-scalable=no"><title>WiMap Pro</title>
<style>
*{box-sizing:border-box}body{margin:0;font-family:system-ui,sans-serif;background:#f1f5f9;color:#0f172a}
header{background:#0f172a;color:#fff;padding:18px 20px;font-weight:700;font-size:18px}
main{padding:18px;max-width:480px;margin:auto}
.card{background:#fff;border-radius:14px;padding:18px;margin-bottom:14px;box-shadow:0 1px 3px #0001}
h2{font-size:16px;margin:0 0 6px}p,li{color:#64748b;font-size:14px;line-height:1.45}p{margin:0 0 12px}ol{padding-left:18px;margin:0 0 12px}
button,label{display:block;width:100%;text-align:center;padding:14px;border-radius:12px;font:600 15px system-ui;
border:0;margin-top:8px;cursor:pointer}
.pri{background:#2563eb;color:#fff}.sec{background:#fff;border:1px solid #e2e8f0;color:#0f172a}
input{display:none}.msg{text-align:center;font-weight:600;min-height:22px;margin-top:10px}
#ar{display:none;position:fixed;inset:0;flex-direction:column;justify-content:space-between;padding:16px}
#info{background:#0f172acc;color:#fff;border-radius:12px;padding:12px 14px;font-size:14px}
#info b{font-size:18px}.grid{display:grid;grid-template-columns:1fr 1fr;gap:8px}
.grid button{margin:0;background:#ffffffee;color:#0f172a}.grid .pri{background:#2563eb;color:#fff;grid-column:span 2;padding:20px}
.grid .fin{background:#dc2626;color:#fff}
</style></head><body>
<div id="ar"><div id="info"><b id="cont">0 esquinas</b><br><span id="ayuda">Camina hasta una esquina y apoya el teléfono en ella.</span></div>
<div class="grid">
<button class="pri" onclick="marcar('esquina')">＋ Marcar esquina</button>
<button onclick="marcar('cerrar')">Cerrar pieza</button><button onclick="marcar('nueva')">Nueva pieza</button>
<button onclick="marcar('router')">Router aquí</button><button onclick="medir()">Medir velocidad</button><button class="fin" onclick="terminar()" style="grid-column:span 2">Terminar</button>
</div></div>
<header>WiMap Pro &middot; Mapear con el teléfono</header><main>
<div class="card"><h2>Recorrer la casa con la cámara</h2>
<ol><li>Pulsa «Comenzar» y apunta la cámara al suelo unos segundos.</li>
<li>Camina por el borde de cada pieza y pulsa <b>Marcar esquina</b> en cada esquina.</li>
<li>Al volver a la primera esquina pulsa <b>Cerrar pieza</b>; para otra pieza, <b>Nueva pieza</b>.</li>
<li>Pulsa <b>Medir velocidad</b> en los lugares donde más usas internet.</li>
<li>Marca dónde está el router y pulsa <b>Terminar</b>.</li></ol>
<p>El plano se dibuja en vivo en el computador. Requiere Chrome en Android con ARCore.</p>
<button class="pri" onclick="iniciar()">Comenzar recorrido</button><div class="msg" id="msg"></div></div>
<div class="card"><h2>O sube una foto del plano</h2>
<p>Foto desde arriba de un plano impreso o dibujado, o la imagen exportada de una app de escaneo.</p>
<label class="sec" for="cam">Tomar foto</label><input id="cam" type="file" accept="image/*" capture="environment">
<label class="sec" for="gal">Elegir de la galería</label><input id="gal" type="file" accept="image/*">
<div class="msg" id="msg2"></div></div></main>
<script>
const base=location.pathname, $=id=>document.getElementById(id);
let sesion=null,pos=null,esquinas=0,ultimo=0;
function msg(id,t,c){$(id).style.color=c||'#64748b';$(id).textContent=t}
function enviar(tipo,extra){return fetch(base+'/evento',{method:'POST',body:JSON.stringify(Object.assign({tipo},pos||{},extra||{}))}).catch(()=>{})}
function marcar(tipo){if(!pos)return;enviar(tipo);if(navigator.vibrate)navigator.vibrate(40);
 if(tipo=='esquina')esquinas++;$('cont').textContent=esquinas+(esquinas==1?' esquina':' esquinas');
 $('ayuda').textContent={esquina:'Esquina marcada. Sigue a la próxima.',cerrar:'Pieza cerrada. Pulsa «Nueva pieza» para seguir.',
 nueva:'Nueva pieza: marca su primera esquina.',router:'Router marcado.'}[tipo]}
async function medir(){if(!pos)return;const aqui=Object.assign({},pos);$('ayuda').textContent='Midiendo velocidad…';
 try{const t0=performance.now();const r=await fetch(base+'/prueba?'+Date.now(),{cache:'no-store'});const b=await r.arrayBuffer();
 const mbps=b.byteLength*8/1e6/((performance.now()-t0)/1000);fetch(base+'/evento',{method:'POST',body:JSON.stringify(Object.assign({tipo:'medicion',mbps},aqui))});
 $('ayuda').textContent='Velocidad aquí: '+mbps.toFixed(0)+' Mbps'}catch(e){$('ayuda').textContent='No se pudo medir.'}}
function terminar(){enviar('fin');if(sesion)sesion.end()}
async function iniciar(){
 if(!window.isSecureContext)return msg('msg','Abre la página con https:// (acepta la advertencia de seguridad).','#dc2626');
 if(!navigator.xr||!await navigator.xr.isSessionSupported('immersive-ar'))
  return msg('msg','Este navegador no soporta realidad aumentada. Usa Chrome en Android con ARCore, o sube una foto abajo.','#dc2626');
 try{sesion=await navigator.xr.requestSession('immersive-ar',{requiredFeatures:['local'],optionalFeatures:['dom-overlay'],domOverlay:{root:$('ar')}})}
 catch(e){return msg('msg','No se pudo abrir la cámara: '+e.message,'#dc2626')}
 $('ar').style.display='flex';
 const gl=document.createElement('canvas').getContext('webgl',{xrCompatible:true});
 sesion.updateRenderState({baseLayer:new XRWebGLLayer(sesion,gl)});
 const ref=await sesion.requestReferenceSpace('local');
 enviar('inicio');
 sesion.addEventListener('end',()=>{$('ar').style.display='none';msg('msg','Recorrido terminado. Revisa el computador.','#16a34a')});
 sesion.requestAnimationFrame(function cuadro(t,frame){
  const p=frame.getViewerPose(ref);
  if(p){const q=p.transform.position;pos={x:q.x,z:q.z};if(t-ultimo>150){ultimo=t;enviar('pos')}}
  gl.bindFramebuffer(gl.FRAMEBUFFER,sesion.renderState.baseLayer.framebuffer);gl.clearColor(0,0,0,0);gl.clear(gl.COLOR_BUFFER_BIT);
  sesion.requestAnimationFrame(cuadro)})}
async function subir(f){if(!f)return;msg('msg2','Enviando…');
 try{const r=await fetch(base+'/subir',{method:'POST',body:f});if(!r.ok)throw 0;msg('msg2','✓ Enviado. Revisa el computador.','#16a34a')}
 catch(e){msg('msg2','No se pudo enviar. ¿Están en la misma red Wi-Fi?','#dc2626')}}
for(const id of['cam','gal'])$(id).onchange=e=>subir(e.target.files[0]);
</script></body></html>"""


def ip_local() -> str:
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
        try:
            s.connect(("10.255.255.255", 1))   # no envía nada, sólo elige la interfaz
            return s.getsockname()[0]
        except OSError:
            return "127.0.0.1"


def certificado() -> tuple[str, str] | None:
    """Certificado autofirmado (la cámara AR del navegador exige https)."""
    carpeta = os.path.join(os.path.expanduser("~"), ".cache", "wimap_pro")
    cert, clave = os.path.join(carpeta, "cert.pem"), os.path.join(carpeta, "clave.pem")
    if not os.path.exists(cert):
        os.makedirs(carpeta, exist_ok=True)
        try:
            subprocess.run(["openssl", "req", "-x509", "-newkey", "rsa:2048", "-nodes", "-days", "3650",
                            "-subj", "/CN=WiMap Pro", "-keyout", clave, "-out", cert],
                           check=True, capture_output=True, timeout=30)
        except (OSError, subprocess.SubprocessError):
            return None
    return cert, clave


DATOS_PRUEBA = os.urandom(4_000_000)   # descarga de prueba para medir la velocidad desde el teléfono


class ServidorTelefono:
    """Servidor web local y temporal. Entrega eventos del teléfono en una cola:
    ("imagen", bytes) o ("evento", {"tipo": ..., "x": ..., "z": ...})."""

    def __init__(self):
        self.cola: queue.Queue = queue.Queue()
        token, cola = secrets.token_urlsafe(8), self.cola

        class Manejador(BaseHTTPRequestHandler):
            def log_message(self, *args):
                pass

            def responder(self, cuerpo=b"ok", tipo="text/plain"):
                self.send_response(200)
                self.send_header("Content-Type", tipo)
                self.send_header("Content-Length", str(len(cuerpo)))
                self.end_headers()
                self.wfile.write(cuerpo)

            def do_GET(self):
                if self.path.startswith(f"/{token}/prueba"):
                    return self.responder(DATOS_PRUEBA, "application/octet-stream")
                if self.path != "/" + token:
                    return self.send_error(404)
                self.responder(PAGINA_TELEFONO.encode(), "text/html; charset=utf-8")

            def do_POST(self):
                largo = int(self.headers.get("Content-Length", 0))
                if not 0 < largo <= 30_000_000:
                    return self.send_error(400)
                datos = self.rfile.read(largo)
                if self.path == f"/{token}/subir":
                    cola.put(("imagen", datos))
                elif self.path == f"/{token}/evento" and largo < 2000:
                    try:
                        cola.put(("evento", json.loads(datos)))
                    except ValueError:
                        return self.send_error(400)
                else:
                    return self.send_error(404)
                self.responder()

        self.servidor = ThreadingHTTPServer(("0.0.0.0", 0), Manejador)
        cert = certificado()
        if cert:
            ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
            ctx.load_cert_chain(*cert)
            self.servidor.socket = ctx.wrap_socket(self.servidor.socket, server_side=True)
        esquema = "https" if cert else "http"
        self.url = f"{esquema}://{ip_local()}:{self.servidor.server_port}/{token}"
        threading.Thread(target=self.servidor.serve_forever, daemon=True).start()

    def cerrar(self):
        self.servidor.shutdown()
        self.servidor.server_close()


class Recorrido:
    """Piezas marcadas con el teléfono, en metros (x, z del espacio AR)."""

    def __init__(self):
        self.camino: list[tuple[float, float]] = []
        self.piezas: list[list[tuple[float, float]]] = [[]]
        self.cerradas: list[bool] = [False]
        self.router: tuple[float, float] | None = None
        self.mediciones: list[tuple[float, float, float]] = []

    def evento(self, ev: dict) -> str | None:
        tipo, punto = ev.get("tipo"), (ev.get("x"), ev.get("z"))
        if punto[0] is None and tipo not in ("fin", "inicio"):
            return None
        if tipo == "pos":
            if not self.camino or math.dist(self.camino[-1], punto) > 0.05:
                self.camino.append(punto)
        elif tipo == "esquina":
            self.piezas[-1].append(punto)
        elif tipo == "cerrar" and len(self.piezas[-1]) >= 3:
            self.cerradas[-1] = True
            self.piezas.append([])
            self.cerradas.append(False)
        elif tipo == "nueva" and self.piezas[-1]:
            self.piezas.append([])
            self.cerradas.append(False)
        elif tipo == "router":
            self.router = punto
        elif tipo == "medicion" and isinstance(ev.get("mbps"), (int, float)):
            self.mediciones.append((*punto, float(ev["mbps"])))
        return tipo

    def segmentos(self):
        for pieza, cerrada in zip(self.piezas, self.cerradas):
            puntos = pieza + pieza[:1] if cerrada else pieza
            yield from zip(puntos, puntos[1:])

    @property
    def esquinas(self) -> int:
        return sum(len(p) for p in self.piezas)

    def a_celdas(self, margen: int = 2):
        """Convierte a una matriz de muros: devuelve (muros, router_celda, mediciones en celdas)."""
        puntos = [q for p in self.piezas for q in p] + ([self.router] if self.router else [])
        xs, zs = [q[0] for q in puntos], [q[1] for q in puntos]
        x0, z0 = min(xs), min(zs)
        celda = lambda q: (round((q[1] - z0) / TAM_CELDA) + margen, round((q[0] - x0) / TAM_CELDA) + margen)
        F = max(celda((0, max(zs)))[0] + margen + 1, 8)
        C = max(celda((max(xs), 0))[1] + margen + 1, 8)
        muros = np.zeros((F, C), dtype=bool)
        for a, b in self.segmentos():
            (fa, ca), (fb, cb) = celda(a), celda(b)
            muros[fa, ca] = True
            for f, c in linea(fa, ca, fb, cb):
                muros[f, c] = True
        med = [(*celda(m[:2]), m[2]) for m in self.mediciones]
        med = [m for m in med if 0 <= m[0] < F and 0 <= m[1] < C]
        return muros, (celda(self.router) if self.router else None), med


def imagen_qr(texto: str, tam: int = 220):
    try:
        import qrcode
    except ImportError:
        return None
    img = qrcode.make(texto, border=2).get_image().convert("RGB")
    return ImageTk.PhotoImage(img.resize((tam, tam), Image.Resampling.NEAREST))


# ── aplicación ──

# clave, nombre, tecla, icono, ayuda
HERRAMIENTAS = [
    ("pieza", "Pieza", "P", "", "Arrastra de esquina a esquina para crear una habitación."),
    ("puerta", "Puerta", "D", "", "Haz clic sobre un muro para abrir una puerta de 1 m."),
    ("zona", "Zona de uso", "Z", "", "Elige el uso y arrastra sobre el área (escritorio, cama, TV…)."),
    ("router", "Router", "R", "", "Haz clic donde está (o estará) el router principal."),
    ("extensor", "Extensor", "X", "", "Elige el tipo de equipo y haz clic para agregarlo."),
    ("objeto", "Objeto", "O", "", "Elige un objeto que interfiere y haz clic para ubicarlo."),
    ("exterior", "Exterior", "A", "", "Elige un elemento y ubícalo fuera de la casa."),
    ("medicion", "Medición", "M", "", "Haz clic donde hiciste un test de velocidad e ingresa el resultado."),
    ("explicar", "Explicar punto", "E", "", "Haz clic en un punto para ver el cálculo paso a paso (o clic derecho)."),
    ("borrar", "Borrar", "B", "", "Arrastra para limpiar un área (muros, zonas, equipos y mediciones)."),
]
AYUDA = {h[0]: h[4] for h in HERRAMIENTAS}
EXTERIOR = {"Árbol": "arbol", "Cerca": "cerca", "Mascota": "animal", "Piscina": "piscina",
            "Quitar elemento": "quitar"}


class WiMapPro:
    def __init__(self, raiz: tk.Tk):
        self.raiz = raiz
        raiz.title("WiMap Pro")
        raiz.geometry("1440x880")
        raiz.minsize(1150, 700)
        aplicar_estilo(raiz)
        self.plano: Plano | None = None
        self.prm = Parametros()
        self.vista = Vista()
        self.res: Resultado | None = None
        self.stats: dict | None = None
        self.deshacer_pila, self.rehacer_pila = [], []
        self.escenarios: list[dict] = []
        self.archivo: str | None = None
        self.arrastre = self.cerca = self.id_aviso = None
        self.herramienta = tk.StringVar(value="pieza")
        self.modo = tk.StringVar(value="editar")
        self.v_estilo, self.v_metrica = tk.StringVar(value="niveles"), tk.StringVar(value="dbm")
        self.v_perfil = tk.StringVar(value="Videollamadas / teletrabajo")
        self.v_rol = tk.StringVar(value="Nodo mesh")
        self.v_objeto = tk.StringVar(value="Microondas")
        self.v_exterior = tk.StringVar(value="Árbol")
        self.contenedor = None
        raiz.bind("<Control-z>", lambda e: self.deshacer())
        raiz.bind("<Control-y>", lambda e: self.rehacer())
        raiz.bind("<Control-Z>", lambda e: self.rehacer())
        raiz.bind("<Control-s>", lambda e: self.guardar())
        raiz.bind("<Control-o>", lambda e: self.abrir())
        raiz.bind("<Key>", self.atajo)
        self.pantalla_inicio()

    def limpiar(self):
        if self.contenedor:
            self.contenedor.destroy()
        self.contenedor = ttk.Frame(self.raiz)
        self.contenedor.pack(fill="both", expand=True)
        return self.contenedor

    # ══════════ pantalla inicial ══════════
    def pantalla_inicio(self):
        self.plano = None
        self.raiz.title("WiMap Pro")
        raiz = self.limpiar()
        caja = ttk.Frame(raiz, style="Card.TFrame", padding=40)
        caja.place(relx=0.5, rely=0.5, anchor="center")
        caja.columnconfigure(1, weight=1)
        logo = ttk.Frame(caja, style="Card.TFrame")
        logo.grid(row=0, column=0, columnspan=2, sticky="w")
        if ICONOS:
            ttk.Label(logo, text="", font=(ICONOS, 24), foreground=ACENTO, style="Card.TLabel").pack(
                side="left", padx=(0, 12))
        ttk.Label(logo, text="WiMap Pro", style="Titulo.TLabel").pack(side="left")
        ttk.Label(caja, text="Planificador de cobertura Wi-Fi para tu hogar", style="Tenue.TLabel").grid(
            row=1, column=0, columnspan=2, sticky="w", pady=(4, 24))
        self.v_nombre = tk.StringVar(value="Mi casa")
        self.v_pisos, self.v_ancho, self.v_largo = tk.IntVar(value=1), tk.DoubleVar(value=10), tk.DoubleVar(value=8)
        self.v_muro, self.v_losa = tk.StringVar(value=self.prm.muro), tk.StringVar(value=self.prm.losa)
        self.v_modelo, self.v_banda = tk.StringVar(value=self.prm.modelo), tk.StringVar(value=self.prm.banda)
        self.v_plan = tk.StringVar(value=f"{self.prm.plan:.0f}")
        campos = [("Nombre del proyecto", ttk.Entry(caja, textvariable=self.v_nombre, width=30)),
                  ("Pisos", ttk.Spinbox(caja, from_=1, to=4, textvariable=self.v_pisos, width=28)),
                  ("Ancho (m)", ttk.Spinbox(caja, from_=2, to=60, increment=0.5, textvariable=self.v_ancho, width=28)),
                  ("Largo (m)", ttk.Spinbox(caja, from_=2, to=60, increment=0.5, textvariable=self.v_largo, width=28)),
                  ("Material de muros", ttk.Combobox(caja, textvariable=self.v_muro, values=list(MATERIALES_MURO),
                                                     state="readonly")),
                  ("Material de losas", ttk.Combobox(caja, textvariable=self.v_losa, values=list(MATERIALES_LOSA),
                                                     state="readonly")),
                  ("Router", ttk.Combobox(caja, textvariable=self.v_modelo, values=list(MODELOS), state="readonly")),
                  ("Plan de internet (Mbps)", ttk.Spinbox(caja, from_=10, to=10000, increment=50,
                                                          textvariable=self.v_plan, width=28))]
        for i, (texto, widget) in enumerate(campos, start=2):
            ttk.Label(caja, text=texto, style="Card.TLabel").grid(row=i, column=0, sticky="w", pady=6, padx=(0, 28))
            widget.grid(row=i, column=1, sticky="ew")
        fila = len(campos) + 2
        Boton(caja, "Crear plano en blanco", self.crear_proyecto, icono="", estilo="primario", alto=44).grid(
            row=fila, column=0, columnspan=2, sticky="ew", pady=(24, 8))
        ttk.Label(caja, text="o partir de un plano existente", style="Tenue.TLabel").grid(
            row=fila + 1, column=0, columnspan=2, pady=4)
        otros = ttk.Frame(caja, style="Card.TFrame")
        otros.grid(row=fila + 2, column=0, columnspan=2, sticky="ew", pady=(4, 0))
        otros.columnconfigure((0, 1, 2), weight=1)
        Boton(otros, "Importar imagen", lambda: self.crear_proyecto() and self.importar_archivo(),
              icono="", alto=40).grid(row=0, column=0, sticky="ew", padx=(0, 4))
        Boton(otros, "Recorrer con teléfono", lambda: self.crear_proyecto() and self.desde_telefono(),
              icono="", alto=40).grid(row=0, column=1, sticky="ew", padx=4)
        Boton(otros, "Abrir proyecto", self.abrir, icono="", alto=40).grid(
            row=0, column=2, sticky="ew", padx=(4, 0))

    def leer_parametros(self) -> bool:
        try:
            plan = float(self.v_plan.get())
            assert 1 <= plan <= 100000
        except (ValueError, AssertionError):
            messagebox.showerror("WiMap Pro", "El plan de internet debe ser un número de Mbps.")
            return False
        self.prm.plan, self.prm.muro, self.prm.losa = plan, self.v_muro.get(), self.v_losa.get()
        self.prm.modelo = self.v_modelo.get()
        bandas = list(MODELOS[self.prm.modelo]["bandas"])
        if self.v_banda.get() not in bandas:
            self.v_banda.set(bandas[0])
        self.prm.banda = self.v_banda.get()
        return True

    def crear_proyecto(self) -> bool:
        try:
            pisos, ancho, largo = self.v_pisos.get(), self.v_ancho.get(), self.v_largo.get()
            assert 1 <= pisos <= 4 and 1 <= ancho <= 60 and 1 <= largo <= 60
        except (tk.TclError, AssertionError):
            messagebox.showerror("WiMap Pro", "Revisa los valores: 1–4 pisos y medidas entre 1 y 60 m.")
            return False
        if not self.leer_parametros():
            return False
        self.iniciar(Plano(pisos, round(largo / TAM_CELDA), round(ancho / TAM_CELDA)))
        return True

    def iniciar(self, plano: Plano):
        self.plano = plano
        self.deshacer_pila.clear()
        self.rehacer_pila.clear()
        self.res = None
        self.modo.set("editar")
        self.construir_espacio()

    # ══════════ espacio de trabajo ══════════
    def construir_espacio(self):
        raiz = self.limpiar()
        self.raiz.title(f"WiMap Pro — {self.v_nombre.get()}")

        # cabecera
        cab = ttk.Frame(raiz, style="Cab.TFrame", padding=(18, 10))
        cab.pack(fill="x")
        if ICONOS:
            ttk.Label(cab, text="", font=(ICONOS, 16), foreground="#60a5fa", style="Cab.TLabel").pack(
                side="left", padx=(0, 10))
        ttk.Label(cab, text="WiMap Pro", style="Cab.TLabel").pack(side="left")
        ttk.Label(cab, text="  /  " + self.v_nombre.get(), style="CabTenue.TLabel").pack(side="left")
        seg = tk.Frame(cab, bg=CABECERA_2, padx=3, pady=3)
        seg.pack(side="left", padx=30)
        for valor, texto, icono in (("editar", "Editar plano", ""), ("cobertura", "Ver cobertura", "")):
            Boton(seg, texto, self.cambiar_modo, icono=icono, estilo="segmento", sobre=CABECERA_2, alto=32,
                  variable=self.modo, valor=valor).pack(side="left")
        self.btn_exportar = Boton(cab, "Exportar", self.menu_exportar, icono="", estilo="oscuro",
                                  sobre=CABECERA, alto=34)
        for b in (Boton(cab, "Nuevo", self.nuevo, icono="", estilo="oscuro", sobre=CABECERA, alto=34),
                  self.btn_exportar,
                  Boton(cab, "Guardar", self.guardar, icono="", estilo="oscuro", sobre=CABECERA, alto=34),
                  Boton(cab, "" if ICONOS else "Abrir", self.abrir, icono="", estilo="oscuro",
                        sobre=CABECERA, alto=34, ancho=40 if ICONOS else None),
                  Boton(cab, "" if ICONOS else "Rehacer", self.rehacer, icono="", estilo="oscuro",
                        sobre=CABECERA, alto=34, ancho=40 if ICONOS else None),
                  Boton(cab, "" if ICONOS else "Deshacer", self.deshacer, icono="", estilo="oscuro",
                        sobre=CABECERA, alto=34, ancho=40 if ICONOS else None)):
            b.pack(side="right", padx=3)

        cuerpo = ttk.Frame(raiz, padding=14)
        cuerpo.pack(fill="both", expand=True)

        # columna izquierda: herramientas
        izq = ttk.Frame(cuerpo, width=236)
        izq.pack(side="left", fill="y", padx=(0, 14))
        izq.pack_propagate(False)
        t = tarjeta(izq, "Herramientas", fill="x")
        for valor, texto, tecla, icono, _ in HERRAMIENTAS:
            Boton(t, texto, self.herramienta_cambio, icono=icono, estilo="herramienta", alto=32, alinear="w",
                  variable=self.herramienta, valor=valor, atajo=tecla).pack(fill="x", pady=1)
        self.opciones = tarjeta(izq, "Opciones", fill="x", pady=12)
        self.cuerpo_opciones = ttk.Frame(self.opciones, style="Card.TFrame")
        self.cuerpo_opciones.pack(fill="x")
        t = tarjeta(izq, "Plano", fill="x")
        Boton(t, "Importar imagen", self.importar_archivo, icono="", alto=32).pack(fill="x", pady=2)
        Boton(t, "Recorrer con teléfono", self.desde_telefono, icono="", alto=32).pack(fill="x", pady=2)
        Boton(t, "Quitar imagen", self.quitar_fondo, icono="", alto=32).pack(fill="x", pady=2)

        # columna derecha: pestañas de resultados, red y escenarios
        der = ttk.Frame(cuerpo, width=300)
        der.pack(side="right", fill="y", padx=(14, 0))
        der.pack_propagate(False)
        lado = ttk.Notebook(der)
        lado.pack(fill="both", expand=True)
        self.tab_res = ttk.Frame(lado, padding=(0, 8, 0, 0))
        self.tab_red = ttk.Frame(lado, padding=(0, 8, 0, 0))
        self.tab_esc = ttk.Frame(lado, padding=(0, 8, 0, 0))
        lado.add(self.tab_res, text="Resultados")
        lado.add(self.tab_red, text="Red y casa")
        lado.add(self.tab_esc, text="Escenarios")
        self.construir_resultados()
        self.construir_red()
        self.construir_escenarios()

        # centro: un lienzo por piso + vista 3D
        centro = ttk.Frame(cuerpo)
        centro.pack(side="left", fill="both", expand=True)
        self.pestanas = ttk.Notebook(centro)
        self.pestanas.pack(fill="both", expand=True)
        self.vistas = []
        for p in range(self.plano.pisos):
            marco = ttk.Frame(self.pestanas, style="Card.TFrame")
            self.pestanas.add(marco, text=f"Piso {p + 1}")
            self.vistas.append(VistaPiso(marco, p, self))
        marco = ttk.Frame(self.pestanas, style="Card.TFrame")
        self.pestanas.add(marco, text="Vista 3D")
        self.vista3d = Vista3D(marco)
        self.pestanas.bind("<<NotebookTabChanged>>", lambda e: self.render_3d())

        # barra de estado
        estado = ttk.Frame(raiz, style="Estado.TFrame")
        estado.pack(fill="x", side="bottom")
        self.lbl_ayuda = ttk.Label(estado, style="Estado.TLabel")
        self.lbl_ayuda.pack(side="left")
        self.lbl_cursor = ttk.Label(estado, style="Estado.TLabel")
        self.lbl_cursor.pack(side="right")

        self.herramienta_cambio()
        self.datos_cambiaron()

    def construir_resultados(self):
        t = tarjeta(self.tab_res, "Cobertura", fill="x")
        self.lbl_pct = ttk.Label(t, text="—", style="Grande.TLabel")
        self.lbl_pct.pack(anchor="w")
        self.lbl_pct_det = ttk.Label(t, style="Tenue.TLabel", wraplength=250)
        self.lbl_pct_det.pack(anchor="w")
        self.barra = ttk.Progressbar(t, maximum=100)
        self.barra.pack(fill="x", pady=(10, 10))
        self.lbl_datos = ttk.Label(t, style="Card.TLabel", justify="left", wraplength=250)
        self.lbl_datos.pack(anchor="w")
        self.caja_detalle = tarjeta(self.tab_res, "Zonas de uso", fill="x", pady=10)
        self.cuerpo_detalle = ttk.Frame(self.caja_detalle, style="Card.TFrame")
        self.cuerpo_detalle.pack(fill="x")
        t = tarjeta(self.tab_res, "Asistente", fill="x")
        Boton(t, "Ubicar router óptimo", self.ubicar_router, icono="", estilo="primario", alto=36).pack(
            fill="x", pady=2)
        Boton(t, "¿Qué me conviene comprar?", self.que_comprar, icono="", alto=34).pack(fill="x", pady=2)
        Boton(t, "Calibrar con mediciones", self.calibrar, icono="", alto=34).pack(fill="x", pady=2)

    def construir_red(self):
        t = tarjeta(self.tab_red, "Red", fill="x")
        ttk.Label(t, text="Router", style="Tenue.TLabel").pack(anchor="w")
        cb = ttk.Combobox(t, textvariable=self.v_modelo, values=list(MODELOS), state="readonly")
        cb.pack(fill="x", pady=(2, 8))
        cb.bind("<<ComboboxSelected>>", lambda e: self.red_cambio())
        ttk.Label(t, text="Banda", style="Tenue.TLabel").pack(anchor="w")
        self.cb_banda = ttk.Combobox(t, textvariable=self.v_banda, state="readonly")
        self.cb_banda.pack(fill="x", pady=(2, 8))
        self.cb_banda.bind("<<ComboboxSelected>>", lambda e: self.red_cambio())
        ttk.Label(t, text="Plan de internet (Mbps)", style="Tenue.TLabel").pack(anchor="w")
        sp = ttk.Spinbox(t, from_=10, to=10000, increment=50, textvariable=self.v_plan)
        sp.pack(fill="x", pady=(2, 4))
        for ev in ("<<Increment>>", "<<Decrement>>", "<Return>", "<FocusOut>"):
            sp.bind(ev, lambda e: self.raiz.after(10, self.red_cambio))
        self.lbl_calib = ttk.Label(t, style="Tenue.TLabel", wraplength=250)
        self.lbl_calib.pack(anchor="w", pady=(6, 0))

        t = tarjeta(self.tab_red, "Construcción", fill="x", pady=10)
        for texto, var, opciones in (("Muros", self.v_muro, MATERIALES_MURO), ("Losas", self.v_losa, MATERIALES_LOSA)):
            ttk.Label(t, text=texto, style="Tenue.TLabel").pack(anchor="w")
            cb = ttk.Combobox(t, textvariable=var, values=list(opciones), state="readonly")
            cb.pack(fill="x", pady=(2, 8))
            cb.bind("<<ComboboxSelected>>", lambda e: self.red_cambio())
        fila = ttk.Frame(t, style="Card.TFrame")
        fila.pack(fill="x", pady=(4, 0))
        fila.columnconfigure((0, 1), weight=1)
        Boton(fila, "+1 m largo", lambda: self.agrandar(CELDAS_METRO, 0), alto=32).grid(
            row=0, column=0, sticky="ew", padx=(0, 3))
        Boton(fila, "+1 m ancho", lambda: self.agrandar(0, CELDAS_METRO), alto=32).grid(
            row=0, column=1, sticky="ew", padx=(3, 0))

        t = tarjeta(self.tab_red, "Visualización", fill="x")
        for var, opciones in ((self.v_metrica, (("dbm", "Señal dBm"), ("mbps", "Velocidad"))),
                              (self.v_estilo, (("niveles", "Niveles"), ("degradado", "Degradado")))):
            seg = tk.Frame(t, bg="#f1f5f9", padx=3, pady=3)
            seg.pack(fill="x", pady=3)
            seg.columnconfigure((0, 1), weight=1)
            for i, (valor, texto) in enumerate(opciones):
                Boton(seg, texto, self.vista_cambio, estilo="claro", sobre="#f1f5f9", alto=30,
                      variable=var, valor=valor).grid(row=0, column=i, sticky="ew")
        self.actualizar_bandas()

    def construir_escenarios(self):
        t = tarjeta(self.tab_esc, "Escenarios", fill="x")
        ttk.Label(t, text="Guarda variantes (otra ubicación del router, otro equipo, otra banda) y compáralas.",
                  style="Tenue.TLabel", wraplength=250).pack(anchor="w", pady=(0, 8))
        Boton(t, "Guardar escenario actual", self.guardar_escenario, icono="", estilo="primario",
              alto=36).pack(fill="x", pady=2)
        Boton(t, "Comparar escenarios", self.comparar, icono="", alto=34).pack(fill="x", pady=2)
        self.lista_esc = ttk.Frame(self.tab_esc, style="Card.TFrame", padding=14)
        self.lista_esc.pack(fill="x", pady=10)
        self.actualizar_escenarios()

    # ══════════ opciones de herramienta ══════════
    def herramienta_cambio(self):
        if not self.plano:
            return
        for w in self.cuerpo_opciones.winfo_children():
            w.destroy()
        herr = self.herramienta.get()
        opciones = {"zona": ("Uso de la zona", self.v_perfil, [f"{k}" for k in PERFILES]),
                    "extensor": ("Tipo de equipo", self.v_rol, EXTENSORES),
                    "objeto": ("Objeto", self.v_objeto, list(OBJETOS)),
                    "exterior": ("Elemento", self.v_exterior, list(EXTERIOR))}
        if herr in opciones:
            texto, var, valores = opciones[herr]
            ttk.Label(self.cuerpo_opciones, text=texto, style="Tenue.TLabel").pack(anchor="w")
            cb = ttk.Combobox(self.cuerpo_opciones, textvariable=var, values=valores, state="readonly")
            cb.pack(fill="x", pady=(2, 4))
            cb.bind("<<ComboboxSelected>>", lambda e: self.herramienta_cambio())
            extra = {"zona": lambda: f"Necesita al menos {PERFILES[self.v_perfil.get()]} Mbps.",
                     "extensor": lambda: f"Precio aprox.: {ROLES[self.v_rol.get()]['precio']}",
                     "objeto": lambda: f"Atenúa unos {OBJETOS[self.v_objeto.get()][1]} dB."}.get(herr)
            if extra:
                ttk.Label(self.cuerpo_opciones, text=extra(), style="Tenue.TLabel", wraplength=200).pack(anchor="w")
        else:
            ttk.Label(self.cuerpo_opciones, text=AYUDA[herr], style="Tenue.TLabel", wraplength=200).pack(anchor="w")
        self.actualizar_ayuda()

    def actualizar_bandas(self):
        bandas = list(MODELOS[self.v_modelo.get()]["bandas"])
        self.cb_banda.configure(values=bandas)
        if self.v_banda.get() not in bandas:
            self.v_banda.set(bandas[0])

    def red_cambio(self):
        self.actualizar_bandas()
        if self.leer_parametros():
            self.datos_cambiaron(f"{self.prm.modelo} · {self.prm.banda} · plan {self.prm.plan:.0f} Mbps")

    def vista_cambio(self):
        self.vista = Vista(self.v_estilo.get(), self.v_metrica.get())
        self.redibujar()

    # ══════════ mensajes ══════════
    def actualizar_ayuda(self):
        if self.plano:
            self.lbl_ayuda.config(style="Estado.TLabel",
                                  text=AYUDA[self.herramienta.get()] + "   ·   Ctrl+Z deshacer · Ctrl+S guardar")

    def aviso(self, texto, error=False):
        """Mensaje temporal en la barra de estado: ninguna acción queda sin respuesta."""
        if not self.plano:
            return
        self.lbl_ayuda.config(text=("✕  " if error else "✓  ") + texto, style="Error.TLabel" if error else "Exito.TLabel")
        if self.id_aviso:
            self.raiz.after_cancel(self.id_aviso)
        self.id_aviso = self.raiz.after(4000, self.actualizar_ayuda)

    def ocupado(self, si: bool):
        self.raiz.config(cursor="watch" if si else "")
        self.raiz.update_idletasks()

    # ══════════ cálculo y render ══════════
    def datos_cambiaron(self, mensaje=None):
        """Se llama tras cualquier cambio: recalcula (si corresponde) y redibuja."""
        self.res = self.stats = None
        if self.modo.get() == "cobertura":
            if self.plano.principal is None:
                self.modo.set("editar")
                mensaje = None
                self.aviso("No hay router principal: volviendo al modo edición.", error=True)
            else:
                self.ocupado(True)
                self.res = calcular(self.plano, self.prm)
                self.stats = estadisticas(self.plano, self.res, self.prm)
                self.ocupado(False)
        self.redibujar()
        self.actualizar_panel()
        if mensaje:
            self.aviso(mensaje)

    def redibujar(self):
        for p, vista in enumerate(self.vistas):
            vista.render(self.plano, p, self.res, self.prm, self.vista)
        self.render_3d()

    def render_3d(self):
        if self.plano and self.pestanas.index("current") == len(self.vistas):
            self.vista3d.render(self.plano, self.res, self.prm, self.vista)

    def piso_actual(self) -> int:
        return min(self.pestanas.index("current"), self.plano.pisos - 1)

    def actualizar_panel(self):
        for w in self.cuerpo_detalle.winfo_children():
            w.destroy()
        cal = self.prm.ajuste
        self.lbl_calib.config(text=f"Calibración: {cal:+.1f} dB según {len(self.plano.mediciones)} mediciones"
                              if cal else "Sin calibrar (usa la herramienta Medición y luego «Calibrar»).")
        if self.res is None:
            self.lbl_pct.config(text="—")
            self.lbl_pct_det.config(text="Coloca el router y pulsa «Ver cobertura».")
            self.barra["value"] = 0
            self.lbl_datos.config(text="")
            ttk.Label(self.cuerpo_detalle, text="Marca zonas con la herramienta «Zona de uso» para saber si "
                                               "cada lugar tiene la velocidad que necesita.",
                      style="Tenue.TLabel", wraplength=250).pack(anchor="w")
            return
        s = self.stats
        self.lbl_pct.config(text=f"{s['cobertura']:.0f}%",
                            foreground=EXITO if s["cobertura"] >= 90 else ACENTO if s["cobertura"] >= 70 else ERROR)
        self.lbl_pct_det.config(text="de las zonas de uso con la velocidad que necesitan" if s["usa_zonas"]
                                else "de la casa con buena señal (sin zonas de uso marcadas)")
        self.barra["value"] = s["cobertura"]
        self.lbl_datos.config(text=f"Velocidad promedio:  {s['mbps']:.0f} Mbps\n"
                                   f"Señal promedio:  {s['promedio']:.1f} dBm ({calidad(s['promedio'])[0]})\n"
                                   f"Punto más débil:  {s['peor']:.1f} dBm\n"
                                   f"Equipos:  {len(self.plano.aps)}   ·   {self.prm.banda}")
        filas = [(n, f"{pct:.0f}%", EXITO if pct >= 99 else ERROR, f"{req} Mbps · {m2:.1f} m²")
                 for n, req, pct, m2 in s["perfiles"]]
        p = self.piso_actual()
        for a in self.plano.adornos[p]:
            if a[0] in ("arbol", "piscina", "animal"):
                dbm, mbps = senal_en_punto(self.plano, self.prm, p, a[1], a[2])
                nombre = {"arbol": "Árbol", "piscina": "Piscina", "animal": "Mascota"}[a[0]]
                filas.append((f"Exterior: {nombre}", f"{mbps:.0f} Mbps", calidad(dbm)[1], f"{dbm:.0f} dBm"))
        if not filas:
            ttk.Label(self.cuerpo_detalle, text="Sin zonas de uso marcadas.", style="Tenue.TLabel").pack(anchor="w")
        for nombre, valor, color, sub in filas:
            fila = ttk.Frame(self.cuerpo_detalle, style="Card.TFrame")
            fila.pack(fill="x", pady=3)
            ttk.Label(fila, text=nombre, style="Card.TLabel").grid(row=0, column=0, sticky="w")
            ttk.Label(fila, text=valor, style="Card.TLabel", foreground=color,
                      font=(FUENTE, 10, "bold")).grid(row=0, column=1, sticky="e")
            ttk.Label(fila, text=sub, style="Tenue.TLabel").grid(row=1, column=0, sticky="w")
            fila.columnconfigure(0, weight=1)

    def cambiar_modo(self):
        if self.modo.get() == "cobertura" and self.plano.principal is None:
            self.modo.set("editar")
            self.herramienta.set("router")
            self.herramienta_cambio()
            return self.aviso("Primero coloca el router (herramienta seleccionada).", error=True)
        self.datos_cambiaron("Mostrando cobertura." if self.modo.get() == "cobertura" else "Modo edición.")

    def asegurar_resultado(self) -> bool:
        if self.plano.principal is None:
            self.herramienta.set("router")
            self.herramienta_cambio()
            self.aviso("Primero coloca el router (herramienta seleccionada).", error=True)
            return False
        if self.modo.get() != "cobertura":
            self.modo.set("cobertura")
            self.datos_cambiaron()
        return True

    # ══════════ historial ══════════
    def registrar(self):
        self.deshacer_pila.append(self.plano.copia())
        del self.deshacer_pila[:-100]
        self.rehacer_pila.clear()

    def deshacer(self):
        if not self.plano:
            return
        if not self.deshacer_pila:
            return self.aviso("No hay nada que deshacer.", error=True)
        self.rehacer_pila.append(self.plano.copia())
        self.plano.restaurar(self.deshacer_pila.pop())
        self.datos_cambiaron("Cambio deshecho.")

    def rehacer(self):
        if not self.plano:
            return
        if not self.rehacer_pila:
            return self.aviso("No hay nada que rehacer.", error=True)
        self.deshacer_pila.append(self.plano.copia())
        self.plano.restaurar(self.rehacer_pila.pop())
        self.datos_cambiaron("Cambio rehecho.")

    # ══════════ archivo ══════════
    def nuevo(self):
        if messagebox.askyesno("WiMap Pro", "¿Descartar el plano actual y empezar uno nuevo?"):
            self.archivo = None
            self.escenarios = []
            self.prm.ajuste = 0
            self.pantalla_inicio()

    def guardar(self):
        if not self.plano:
            return
        archivo = self.archivo or filedialog.asksaveasfilename(
            defaultextension=".wimap", filetypes=[("Proyecto WiMap", "*.wimap")],
            initialfile=f"{self.v_nombre.get()}.wimap")
        if not archivo:
            return self.aviso("Guardado cancelado.", error=True)
        datos = {"version": 2, "nombre": self.v_nombre.get(), "parametros": asdict(self.prm),
                 "plano": self.plano.a_dict(), "escenarios": self.escenarios}
        with open(archivo, "w", encoding="utf-8") as f:
            json.dump(datos, f)
        self.archivo = archivo
        self.aviso(f"Proyecto guardado en {archivo}")

    def abrir(self):
        archivo = filedialog.askopenfilename(filetypes=[("Proyecto WiMap", "*.wimap"), ("Todos", "*")])
        if not archivo:
            return
        try:
            with open(archivo, encoding="utf-8") as f:
                datos = json.load(f)
            plano = Plano.desde_dict(datos["plano"])
        except (OSError, ValueError, KeyError) as e:
            return messagebox.showerror("WiMap Pro", f"No se pudo abrir el proyecto:\n{e}")
        if not hasattr(self, "v_nombre"):
            self.pantalla_inicio()
        self.prm = Parametros(**datos.get("parametros", {}))
        self.v_nombre.set(datos.get("nombre", "Proyecto"))
        self.sincronizar_controles()
        self.escenarios = datos.get("escenarios", [])
        self.archivo = archivo
        self.iniciar(plano)
        self.aviso(f"Proyecto abierto: {os.path.basename(archivo)}")

    def menu_exportar(self):
        menu = tk.Menu(self.raiz, tearoff=0, font=(FUENTE, 10))
        menu.add_command(label="  Imagen del piso actual (PNG)", command=self.exportar_png)
        menu.add_command(label="  Informe completo (PDF)", command=self.exportar_pdf)
        b = self.btn_exportar
        menu.tk_popup(b.winfo_rootx(), b.winfo_rooty() + b.winfo_height() + 4)

    def exportar_png(self):
        if self.pestanas.index("current") == len(self.vistas):
            fig, nombre = self.vista3d.fig, "3D"
        else:
            p = self.piso_actual()
            fig, nombre = self.vistas[p].fig, f"piso {p + 1}"
        archivo = filedialog.asksaveasfilename(defaultextension=".png", filetypes=[("Imagen PNG", "*.png")],
                                               initialfile=f"{self.v_nombre.get()} - {nombre}.png")
        if archivo:
            fig.savefig(archivo, dpi=200, facecolor=fig.get_facecolor())
            self.aviso(f"Imagen guardada en {archivo}")

    def exportar_pdf(self):
        if not self.asegurar_resultado():
            return
        archivo = filedialog.asksaveasfilename(defaultextension=".pdf", filetypes=[("PDF", "*.pdf")],
                                               initialfile=f"Informe WiMap - {self.v_nombre.get()}.pdf")
        if not archivo:
            return
        self.ocupado(True)
        s, prm = self.stats, self.prm
        with PdfPages(archivo) as pdf:
            fig = Figure(figsize=(8.27, 11.69))
            fig.text(0.08, 0.94, "Informe de cobertura Wi-Fi", fontsize=22, fontweight="bold", color=TEXTO)
            fig.text(0.08, 0.915, f"{self.v_nombre.get()}  ·  {datetime.date.today():%d-%m-%Y}  ·  WiMap Pro",
                     fontsize=10, color=TENUE)
            fig.text(0.08, 0.84, f"{s['cobertura']:.0f}%", fontsize=48, fontweight="bold", color=ACENTO)
            fig.text(0.36, 0.855, "de las zonas de uso con la velocidad necesaria" if s["usa_zonas"]
                     else "de la casa con buena señal", fontsize=11, color=TEXTO)
            lineas = [("Configuración", ""), ("Router", prm.modelo), ("Banda", prm.banda),
                      ("Plan de internet", f"{prm.plan:.0f} Mbps"), ("Muros / losas", f"{prm.muro} / {prm.losa}"),
                      ("Calibración", f"{prm.ajuste:+.1f} dB ({len(self.plano.mediciones)} mediciones)"),
                      ("", ""), ("Resultados", ""), ("Velocidad promedio", f"{s['mbps']:.0f} Mbps"),
                      ("Señal promedio", f"{s['promedio']:.1f} dBm"), ("Punto más débil", f"{s['peor']:.1f} dBm"),
                      ("Equipos", ", ".join(f"{i + 1}. {ap[3]} (piso {ap[0] + 1})" for i, ap in enumerate(self.plano.aps)))]
            if s["perfiles"]:
                lineas += [("", ""), ("Zonas de uso", "")]
                lineas += [(n, f"{pct:.0f}% cumple ({req} Mbps)") for n, req, pct, _ in s["perfiles"]]
            y = 0.76
            for a, b in lineas:
                titulo = b == "" and a
                fig.text(0.08, y, a, fontsize=12 if titulo else 10, fontweight="bold" if titulo else "normal",
                         color=TEXTO if titulo else TENUE)
                fig.text(0.38, y, b, fontsize=10, color=TEXTO, wrap=True)
                y -= 0.03
            fig.text(0.08, 0.06, "Modelo: S = Ptx − FSPL(1 m) − 20·log10(d) − f·(K·muros + objetos + L·losas) + ajuste.\n"
                     "Valores estimados; la cobertura real depende del equipo, interferencias y vecinos.",
                     fontsize=8, color=TENUE)
            pdf.savefig(fig)
            for p in range(self.plano.pisos):
                fig = Figure(figsize=(11.69, 8.27), facecolor=C_PASTO)
                ax = fig.add_axes([0.03, 0.03, 0.94, 0.86])
                dibujar_piso(ax, self.plano, p, self.res, prm, self.vista)
                limites_equilibrados(ax, self.plano)
                barra_color(ax, self.vista, prm)
                fig.text(0.03, 0.93, f"Piso {p + 1}", fontsize=18, fontweight="bold", color=TEXTO)
                pdf.savefig(fig, facecolor=C_PASTO)
        self.ocupado(False)
        self.aviso(f"Informe guardado en {archivo}")

    # ══════════ asistente ══════════
    def ventana_progreso(self, titulo):
        v = tk.Toplevel(self.raiz, bg=CARD, padx=28, pady=22)
        v.title(titulo)
        v.transient(self.raiz)
        v.resizable(False, False)
        ttk.Label(v, text=titulo, style="Card.TLabel", font=(FUENTE, 13, "bold")).pack(anchor="w")
        lbl = ttk.Label(v, text="Calculando…", style="Tenue.TLabel")
        lbl.pack(anchor="w", pady=(4, 10))
        barra = ttk.Progressbar(v, maximum=1, length=360)
        barra.pack()

        def progreso(x, texto=None):
            barra["value"] = x
            if texto:
                lbl.config(text=texto)
            v.update()
        return v, progreso

    def ubicar_router(self):
        if not self.asegurar_resultado():
            return
        antes = self.stats["cobertura"]
        v, progreso = self.ventana_progreso("Buscando la mejor ubicación")
        extensores = [ap for ap in self.plano.aps if ap[3] != "Principal"]
        mejor = optimizar(self.plano, self.prm, extensores, "Principal", progreso)
        v.destroy()
        if not mejor:
            return self.aviso("No hay espacio libre para ubicar el router.", error=True)
        res = calcular(self.plano, self.prm, [[*mejor, "Principal"]] + extensores)
        despues = estadisticas(self.plano, res, self.prm)["cobertura"]
        p, f, c = mejor
        if despues <= antes + 0.5:
            return messagebox.showinfo("WiMap Pro", f"Tu router ya está en una muy buena ubicación ({antes:.0f}%).")
        if messagebox.askyesno("Ubicación óptima",
                               f"Mejor ubicación: piso {p + 1}, x = {c * TAM_CELDA:.2f} m, y = {f * TAM_CELDA:.2f} m\n\n"
                               f"Cobertura actual:  {antes:.0f}%\nCobertura en la nueva ubicación:  {despues:.0f}%\n\n"
                               "¿Mover el router ahí?"):
            self.registrar()
            self.plano.colocar_principal(p, f, c)
            self.datos_cambiaron(f"Router movido: cobertura {antes:.0f}% → {despues:.0f}%.")

    def que_comprar(self):
        if not self.asegurar_resultado():
            return
        base = self.stats["cobertura"]
        v, progreso = self.ventana_progreso("Analizando opciones")
        opciones = []
        extensores = [ap for ap in self.plano.aps if ap[3] != "Principal"]
        progreso(0, "Probando otras ubicaciones del router…")
        mejor = optimizar(self.plano, self.prm, extensores, "Principal",
                          lambda x: progreso(x / 4, "Probando otras ubicaciones del router…"))
        if mejor:
            aps = [[*mejor, "Principal"]] + extensores
            opciones.append(("Mover el router", "Gratis", aps,
                             estadisticas(self.plano, calcular(self.plano, self.prm, aps), self.prm)["cobertura"]))
        for i, rol in enumerate(EXTENSORES):
            texto = f"Probando: {rol.lower()}…"
            pos = optimizar(self.plano, self.prm, copy.deepcopy(self.plano.aps), rol,
                            lambda x, i=i: progreso((i + 1 + x) / 4, texto))
            if pos:
                aps = copy.deepcopy(self.plano.aps) + [[*pos, rol]]
                opciones.append((f"Agregar {rol.lower()}", ROLES[rol]["precio"], aps,
                                 estadisticas(self.plano, calcular(self.plano, self.prm, aps), self.prm)["cobertura"]))
        v.destroy()
        self.mostrar_opciones(base, opciones)

    def mostrar_opciones(self, base, opciones):
        v = tk.Toplevel(self.raiz, bg=BG, padx=24, pady=20)
        v.title("¿Qué me conviene comprar?")
        v.transient(self.raiz)
        ttk.Label(v, text="¿Qué me conviene comprar?", font=(FUENTE, 16, "bold")).pack(anchor="w")
        ttk.Label(v, text=f"Cobertura actual: {base:.0f}%. Cada opción se probó en su mejor ubicación posible.",
                  foreground=TENUE).pack(anchor="w", pady=(4, 14))
        utiles = [o for o in opciones if o[3] > base + 0.5]
        mejor = max(utiles, key=lambda o: (o[3] >= 95, -("Gratis" != o[1]), o[3]), default=None)
        if base >= 95:
            ttk.Label(v, text="✓  Tu red ya cubre la casa. No necesitas comprar nada.", foreground=EXITO,
                      font=(FUENTE, 11, "bold")).pack(anchor="w", pady=(0, 12))
        for nombre, precio, aps, cob in sorted(opciones, key=lambda o: -o[3]):
            t = ttk.Frame(v, style="Card.TFrame", padding=14)
            t.pack(fill="x", pady=4)
            t.columnconfigure(1, weight=1)
            ttk.Label(t, text=f"{cob:.0f}%", style="Card.TLabel", font=(FUENTE, 20, "bold"),
                      foreground=EXITO if cob >= 90 else ACENTO if cob > base else TENUE).grid(
                row=0, column=0, rowspan=2, padx=(0, 16))
            ttk.Label(t, text=nombre + ("   ★ Recomendado" if mejor and nombre == mejor[0] else ""),
                      style="Card.TLabel", font=(FUENTE, 11, "bold")).grid(row=0, column=1, sticky="w")
            mejora = cob - base
            ttk.Label(t, text=f"{precio}   ·   {'+' if mejora >= 0 else ''}{mejora:.0f} puntos",
                      style="Tenue.TLabel").grid(row=1, column=1, sticky="w")

            def aplicar(aps=aps, nombre=nombre):
                v.destroy()
                self.registrar()
                self.plano.aps = copy.deepcopy(aps)
                self.datos_cambiaron(f"Aplicado: {nombre.lower()}.")
            Boton(t, "Aplicar", aplicar, estilo="primario" if mejor and nombre == mejor[0] else "secundario",
                  alto=34).grid(row=0, column=2, rowspan=2)
        ttk.Label(v, text="Precios aproximados en Chile. Las velocidades son estimaciones.",
                  foreground=TENUE).pack(anchor="w", pady=(12, 0))

    def calibrar(self):
        if not self.plano.mediciones:
            self.herramienta.set("medicion")
            self.herramienta_cambio()
            return self.aviso("Primero agrega mediciones con la herramienta «Medición» (M).", error=True)
        if not self.asegurar_resultado():
            return
        self.ocupado(True)
        idx = tuple(np.array([m[:3] for m in self.plano.mediciones]).T)
        medido = np.log1p([m[3] for m in self.plano.mediciones])
        original, mejor = self.prm.ajuste, (1e9, 0.0)
        for ajuste in np.arange(-12, 12.5, 1.0):   # acotado: pocas mediciones no deben deformar el modelo
            self.prm.ajuste = float(ajuste)
            error = float(np.mean((np.log1p(calcular(self.plano, self.prm).mbps[idx]) - medido) ** 2))
            mejor = min(mejor, (error, float(ajuste)))
        self.prm.ajuste = mejor[1]
        self.ocupado(False)
        self.datos_cambiaron(f"Modelo calibrado: ajuste {original:+.0f} → {mejor[1]:+.0f} dB "
                             f"con {len(self.plano.mediciones)} mediciones.")

    def explicar(self, p, cel):
        if self.plano.principal is None:
            return self.aviso("Primero coloca el router.", error=True)
        f, c = cel
        v = tk.Toplevel(self.raiz, bg=CARD, padx=26, pady=20)
        v.title("Cálculo de la señal")
        v.transient(self.raiz)
        v.resizable(False, False)
        ttk.Label(v, text="¿Cómo se calcula este punto?", style="Card.TLabel", font=(FUENTE, 15, "bold")).pack(anchor="w")
        ttk.Label(v, text=f"Piso {p + 1}, x = {c * TAM_CELDA:.2f} m, y = {f * TAM_CELDA:.2f} m   ·   "
                          f"{self.prm.modelo}, {self.prm.banda}", style="Tenue.TLabel").pack(anchor="w", pady=(2, 12))
        mejor = (-1, None)
        for i, ap in enumerate(self.plano.aps):
            k = {n: (float(x[0]) if isinstance(x, np.ndarray) else x)
                 for n, x in componentes(self.plano, ap, self.prm, p, np.array([f], float), np.array([c], float)).items()}
            mbps = float(velocidad(k["total"], self.prm, ap[3]))
            mejor = max(mejor, (mbps, i))
            t = ttk.Frame(v, style="Card.TFrame")
            t.pack(fill="x", pady=(0, 14))
            ttk.Label(t, text=f"{i + 1}. {ap[3]} (piso {ap[0] + 1})", style="Card.TLabel",
                      font=(FUENTE, 11, "bold"), foreground=ACENTO).grid(row=0, column=0, columnspan=3, sticky="w")
            filas = [("Señal a 1 m del equipo", f"Ptx {MODELOS[self.prm.modelo]['tx']} − pérdidas", f"{k['p0']:+.1f}"),
                     ("Distancia", f"{k['d']:.2f} m  →  20·log₁₀(d)", f"{-k['dist_db']:+.1f}"),
                     ("Muros", f"{int(k['muros'])} × {self.prm.k_muro} dB × {self.prm.factor}", f"{-k['muros_db']:+.1f}"),
                     ("Objetos", "microondas, refrigerador…", f"{-k['obj_db']:+.1f}"),
                     ("Losas", f"{int(k['losas'])} × {self.prm.l_losa} dB × {self.prm.factor}", f"{-k['losas_db']:+.1f}"),
                     ("Calibración", "según mediciones", f"{k['ajuste']:+.1f}")]
            for j, (a, b, val) in enumerate(filas, start=1):
                ttk.Label(t, text=a, style="Card.TLabel").grid(row=j, column=0, sticky="w", padx=(0, 18))
                ttk.Label(t, text=b, style="Tenue.TLabel").grid(row=j, column=1, sticky="w", padx=(0, 18))
                ttk.Label(t, text=val, style="Card.TLabel", font=(FUENTE, 10, "bold")).grid(row=j, column=2, sticky="e")
            ttk.Separator(t).grid(row=len(filas) + 1, column=0, columnspan=3, sticky="ew", pady=4)
            nombre, color = calidad(k["total"])
            ttk.Label(t, text="Señal recibida", style="Card.TLabel", font=(FUENTE, 10, "bold")).grid(
                row=len(filas) + 2, column=0, sticky="w")
            ttk.Label(t, text=f"{nombre}  ·  ≈ {mbps:.0f} Mbps", style="Card.TLabel", foreground=color).grid(
                row=len(filas) + 2, column=1, sticky="w")
            ttk.Label(t, text=f"{k['total']:.1f} dBm", style="Card.TLabel", font=(FUENTE, 11, "bold"),
                      foreground=color).grid(row=len(filas) + 2, column=2, sticky="e")
        if len(self.plano.aps) > 1:
            ttk.Label(v, text=f"El dispositivo se conecta al equipo {mejor[1] + 1}, que entrega más velocidad.",
                      style="Tenue.TLabel").pack(anchor="w")
        Boton(v, "Cerrar", v.destroy, alto=34).pack(fill="x", pady=(10, 0))

    # ══════════ escenarios ══════════
    def guardar_escenario(self):
        if not self.asegurar_resultado():
            return
        nombre = simpledialog.askstring("Guardar escenario", "Nombre del escenario:", parent=self.raiz,
                                        initialvalue=f"Escenario {len(self.escenarios) + 1}")
        if not nombre:
            return self.aviso("Escenario no guardado.", error=True)
        self.escenarios.append({"nombre": nombre, "parametros": asdict(self.prm), "plano": self.plano.a_dict(),
                                "cobertura": self.stats["cobertura"], "mbps": self.stats["mbps"]})
        self.actualizar_escenarios()
        self.aviso(f"Escenario «{nombre}» guardado ({self.stats['cobertura']:.0f}%).")

    def actualizar_escenarios(self):
        for w in self.lista_esc.winfo_children():
            w.destroy()
        if not self.escenarios:
            ttk.Label(self.lista_esc, text="Aún no hay escenarios guardados.", style="Tenue.TLabel").pack(anchor="w")
        for i, e in enumerate(self.escenarios):
            fila = ttk.Frame(self.lista_esc, style="Card.TFrame")
            fila.pack(fill="x", pady=4)
            fila.columnconfigure(0, weight=1)
            ttk.Label(fila, text=e["nombre"], style="Card.TLabel", font=(FUENTE, 10, "bold")).grid(
                row=0, column=0, sticky="w")
            ttk.Label(fila, text=f"{e['cobertura']:.0f}% · {e['mbps']:.0f} Mbps · {e['parametros']['banda']}",
                      style="Tenue.TLabel").grid(row=1, column=0, sticky="w")
            Boton(fila, "Cargar", lambda e=e: self.cargar_escenario(e), alto=28).grid(row=0, column=1, rowspan=2, padx=2)
            Boton(fila, "✕", lambda i=i: self.borrar_escenario(i), alto=28, ancho=32).grid(row=0, column=2, rowspan=2)

    def cargar_escenario(self, e):
        plano = Plano.desde_dict(e["plano"])
        if plano.pisos != self.plano.pisos:
            return self.aviso("Ese escenario tiene otra cantidad de pisos.", error=True)
        self.registrar()
        self.plano.restaurar(plano.copia())
        self.prm = Parametros(**e["parametros"])
        self.sincronizar_controles()
        self.actualizar_bandas()
        self.datos_cambiaron(f"Escenario «{e['nombre']}» cargado.")

    def sincronizar_controles(self):
        """Copia los parámetros actuales a los controles de la interfaz."""
        for var, valor in ((self.v_muro, self.prm.muro), (self.v_losa, self.prm.losa), (self.v_modelo, self.prm.modelo),
                           (self.v_banda, self.prm.banda), (self.v_plan, f"{self.prm.plan:.0f}")):
            var.set(valor)

    def borrar_escenario(self, i):
        nombre = self.escenarios.pop(i)["nombre"]
        self.actualizar_escenarios()
        self.aviso(f"Escenario «{nombre}» eliminado.")

    def comparar(self):
        if len(self.escenarios) < 2:
            return self.aviso("Guarda al menos dos escenarios para compararlos.", error=True)
        self.ocupado(True)
        v = tk.Toplevel(self.raiz, bg=CARD)
        v.title("Comparar escenarios")
        v.geometry("1300x620")
        n = len(self.escenarios)
        fig = Figure(figsize=(4 * n, 5), facecolor="white")
        for i, e in enumerate(self.escenarios):
            plano, prm = Plano.desde_dict(e["plano"]), Parametros(**e["parametros"])
            res = calcular(plano, prm)
            p = plano.principal[0]
            ax = fig.add_subplot(1, n, i + 1)
            dibujar_piso(ax, plano, p, res, prm, self.vista)
            limites_equilibrados(ax, plano)
            ax.set_title(f"{e['nombre']}\n{e['cobertura']:.0f}%  ·  {e['mbps']:.0f} Mbps  ·  piso {p + 1}",
                         fontsize=11, fontweight="bold", color=TEXTO)
        fig.tight_layout()
        lienzo = FigureCanvasTkAgg(fig, master=v)
        lienzo.get_tk_widget().pack(fill="both", expand=True)
        lienzo.draw()
        mejor = max(self.escenarios, key=lambda e: e["cobertura"])
        ttk.Label(v, text=f"★  Mejor escenario: {mejor['nombre']} ({mejor['cobertura']:.0f}%)", style="Card.TLabel",
                  font=(FUENTE, 12, "bold"), foreground=EXITO, padding=12).pack()
        self.ocupado(False)

    # ══════════ acciones ══════════
    def agrandar(self, filas, columnas):
        self.registrar()
        self.plano.agrandar(filas, columnas)
        F, C = self.plano.forma
        self.datos_cambiaron(f"Casa ahora de {C * TAM_CELDA:.2f} × {F * TAM_CELDA:.2f} m.")

    def atajo(self, e):
        if not self.plano or isinstance(e.widget, (tk.Entry, ttk.Entry)) or e.state & 0x4:
            return
        for valor, _, tecla, _, _ in HERRAMIENTAS:
            if e.keysym.upper() == tecla:
                self.herramienta.set(valor)
                self.herramienta_cambio()

    def desde_telefono(self):
        try:
            servidor = ServidorTelefono()
        except OSError as e:
            return self.aviso(f"No se pudo iniciar la conexión: {e}", error=True)
        recorrido = Recorrido()
        ventana = tk.Toplevel(self.raiz, bg=CARD, padx=24, pady=20)
        ventana.title("Mapear con el teléfono")
        ventana.transient(self.raiz)
        ventana.geometry("860x620")

        lado = tk.Frame(ventana, bg=CARD, width=320)
        lado.pack(side="left", fill="y", padx=(0, 20))
        lado.pack_propagate(False)
        ttk.Label(lado, text="Mapear con el teléfono", style="Card.TLabel", font=(FUENTE, 15, "bold")).pack(anchor="w")
        ttk.Label(lado, text="Conecta el teléfono a la misma red Wi-Fi que este computador y abre en Chrome:",
                  style="Tenue.TLabel", wraplength=300).pack(anchor="w", pady=(6, 10))
        qr = imagen_qr(servidor.url, 180)
        if qr:
            tk.Label(lado, image=qr, bg=CARD).pack(pady=(0, 8))
            ventana.qr = qr
        url = ttk.Entry(lado, font=(FUENTE, 10))
        url.insert(0, servidor.url)
        url.configure(state="readonly")
        url.pack(fill="x")
        if servidor.url.startswith("https"):
            ttk.Label(lado, text="El navegador mostrará una advertencia de seguridad porque el certificado es "
                                 "local: toca «Configuración avanzada» → «Continuar».",
                      style="Tenue.TLabel", wraplength=300).pack(anchor="w", pady=(10, 0))
        estado = ttk.Label(lado, text="Esperando al teléfono…", style="Card.TLabel", foreground=ACENTO,
                           wraplength=300, font=(FUENTE, 10, "bold"))
        estado.pack(anchor="w", pady=14)
        botones = tk.Frame(lado, bg=CARD)
        botones.pack(side="bottom", fill="x")

        marco = tk.Frame(ventana, bg=C_PASTO)
        marco.pack(side="left", fill="both", expand=True)
        fig = Figure(figsize=(5, 5), facecolor=C_PASTO)
        fig.subplots_adjust(0.02, 0.02, 0.98, 0.98)
        ax = fig.add_subplot(111)
        lienzo = FigureCanvasTkAgg(fig, master=marco)
        lienzo.get_tk_widget().pack(fill="both", expand=True)

        def dibujar():
            ax.clear()
            ax.set_aspect("equal", adjustable="datalim")
            ax.axis("off")
            ax.set_facecolor(C_PASTO)
            if recorrido.camino:
                xs, zs = zip(*recorrido.camino)
                ax.plot(xs, zs, color="#94a3b8", lw=1.2, ls="--")
                ax.add_patch(Circle(recorrido.camino[-1], 0.18, color=ACENTO, zorder=6))
                ax.add_patch(Circle(recorrido.camino[-1], 0.4, color=ACENTO, alpha=0.2, zorder=5))
            segs = list(recorrido.segmentos())
            if segs:
                ax.add_collection(LineCollection(segs, colors=C_MURO, linewidths=4, capstyle="round", zorder=4))
            esquinas = [q for p in recorrido.piezas for q in p]
            if esquinas:
                ax.scatter(*zip(*esquinas), s=30, c="white", edgecolors=C_MURO, zorder=7)
            if recorrido.mediciones:
                mx, mz, _ = zip(*recorrido.mediciones)
                ax.scatter(mx, mz, s=60, marker="v", c="#7c3aed", edgecolors="white", zorder=8)
                for x, z, v in recorrido.mediciones:
                    ax.annotate(f"{v:.0f} Mbps", (x, z), xytext=(0, 9), textcoords="offset points",
                                ha="center", fontsize=8, color="#5b21b6")
            if recorrido.router:
                ax.scatter(*recorrido.router, s=160, marker="*", c="#f59e0b", edgecolors="#111827", zorder=8)
            if recorrido.camino or esquinas:
                ax.autoscale_view()
                x0, x1 = ax.get_xlim()
                y0, y1 = ax.get_ylim()
                ax.set_xlim(min(x0, x1) - 1, max(x0, x1) + 1)
                ax.set_ylim(max(y0, y1) + 1, min(y0, y1) - 1)
            else:
                ax.text(0.5, 0.5, "El recorrido aparecerá aquí en vivo", ha="center", va="center",
                        color=TENUE, transform=ax.transAxes)
            lienzo.draw_idle()

        def cerrar():
            servidor.cerrar()
            ventana.destroy()

        def crear_plano():
            if recorrido.esquinas < 2:
                return estado.config(text="Marca al menos dos esquinas con el teléfono.", foreground=ERROR)
            muros, router, mediciones = recorrido.a_celdas()
            cerrar()
            p = self.piso_actual()
            self.registrar()
            self.plano.redimensionar(*muros.shape)
            piso = self.plano.grid[p]
            piso[:] = Celda.LIBRE
            self.plano.req[p] = 0
            piso[muros] = Celda.MURO
            if router:
                self.plano.colocar_principal(p, *router)
            self.plano.mediciones = [m for m in self.plano.mediciones if m[0] != p] + [[p, *m] for m in mediciones]
            F, C = muros.shape
            self.datos_cambiaron(f"Plano creado desde el recorrido: {C * TAM_CELDA:.1f} × {F * TAM_CELDA:.1f} m.")

        textos = {"inicio": "Recorrido iniciado. Camina y marca las esquinas.",
                  "esquina": "Esquina marcada.", "cerrar": "Pieza cerrada.", "nueva": "Nueva pieza.",
                  "router": "Router marcado.", "medicion": "Velocidad medida.", "fin": "Recorrido terminado. Pulsa «Crear plano»."}

        def revisar():
            if not ventana.winfo_exists():
                return
            cambio = False
            while True:
                try:
                    tipo, datos = servidor.cola.get_nowait()
                except queue.Empty:
                    break
                if tipo == "imagen":
                    cerrar()
                    return self.importar(datos)
                t = recorrido.evento(datos)
                cambio = cambio or t is not None
                if t in textos:
                    estado.config(text=f"{textos[t]}  ({recorrido.esquinas} esquinas)", foreground=EXITO)
            if cambio:
                dibujar()
            ventana.after(150, revisar)

        Boton(botones, "Crear plano", crear_plano, icono="", estilo="primario", alto=40).pack(fill="x", pady=3)
        Boton(botones, "Cancelar", cerrar, alto=36).pack(fill="x", pady=3)
        ventana.protocol("WM_DELETE_WINDOW", cerrar)
        dibujar()
        ventana.after(150, revisar)

    # ══════════ importar plano ══════════
    def importar_archivo(self):
        archivo = filedialog.askopenfilename(title="Importar plano",
                                             filetypes=[("Imágenes", "*.png *.jpg *.jpeg *.webp *.bmp"), ("Todos", "*")])
        if archivo:
            self.importar(archivo)

    def importar(self, origen):
        try:
            img = Image.open(origen if isinstance(origen, str) else io.BytesIO(origen))
            img = ImageOps.exif_transpose(img).convert("L")
        except Exception:
            return self.aviso("No se pudo leer la imagen.", error=True)
        p = self.piso_actual()
        ancho = simpledialog.askfloat("Importar plano", "¿Cuántos metros de ancho mide lo que muestra el plano?",
                                      parent=self.raiz, initialvalue=self.plano.forma[1] * TAM_CELDA,
                                      minvalue=2, maxvalue=60)
        if not ancho:
            return self.aviso("Importación cancelada.", error=True)
        C = round(ancho / TAM_CELDA)
        F = min(max(round(C * img.height / img.width), 8), round(60 / TAM_CELDA))
        self.registrar()
        self.plano.redimensionar(F, C)
        self.plano.fondos[p] = np.asarray(img.resize((C * 4, F * 4), Image.Resampling.LANCZOS))
        detectados = 0
        if messagebox.askyesno("Importar plano", "¿Detectar los muros automáticamente?\n"
                                                 "(Después puedes corregirlos con las herramientas)"):
            oscuro = Image.fromarray(((np.asarray(img) < 110) * 255).astype(np.uint8))
            muros = np.asarray(oscuro.resize((C, F), Image.Resampling.BOX)) > 40
            self.plano.grid[p][muros] = Celda.MURO
            detectados = int(muros.sum())
        self.datos_cambiaron(f"Plano importado en el piso {p + 1}"
                             + (f" · {detectados} celdas de muro detectadas." if detectados else "."))

    def quitar_fondo(self):
        p = self.piso_actual()
        if self.plano.fondos[p] is None:
            return self.aviso("Este piso no tiene una imagen importada.", error=True)
        self.registrar()
        self.plano.fondos[p] = None
        self.datos_cambiaron("Imagen del plano quitada (los muros se mantienen).")

    # ══════════ mouse ══════════
    def celda(self, e, recortar=True):
        if e.xdata is None:
            return None
        F, C = self.plano.forma
        f, c = round(e.ydata), round(e.xdata)
        if not recortar and not self.plano.dentro(f, c):
            return None
        return min(max(f, 0), F - 1), min(max(c, 0), C - 1)

    def al_presionar(self, e, p):
        if e.xdata is None:
            return
        herr, cel = self.herramienta.get(), self.celda(e, recortar=False)
        if e.button == 3 or herr == "explicar":
            return self.explicar(p, cel) if cel else self.aviso("Haz clic dentro de la casa.", error=True)
        if e.button != 1:
            return
        if herr == "exterior":
            return self.clic_exterior(e, p, EXTERIOR[self.v_exterior.get()], cel is not None)
        if cel is None:
            return self.aviso("Haz clic dentro de la casa.", error=True)
        if herr == "router":
            self.registrar()
            self.plano.colocar_principal(p, *cel)
            self.datos_cambiaron(f"Router ubicado en el piso {p + 1}.")
        elif herr == "extensor":
            if self.plano.principal is None:
                self.herramienta.set("router")
                self.herramienta_cambio()
                return self.aviso("Primero coloca el router principal.", error=True)
            self.registrar()
            self.plano.aps.append([p, *cel, self.v_rol.get()])
            self.datos_cambiaron(f"{self.v_rol.get()} agregado.")
        elif herr == "objeto":
            self.registrar()
            self.plano.objeto(p, *cel, OBJETOS[self.v_objeto.get()][0])
            self.datos_cambiaron(f"{self.v_objeto.get()} agregado.")
        elif herr == "medicion":
            mbps = simpledialog.askfloat("Medición", "Velocidad medida en este punto (Mbps)\n"
                                                     "Usa un test de velocidad en el celular parado ahí.",
                                         parent=self.raiz, minvalue=0, maxvalue=100000)
            if mbps is None:
                return self.aviso("Medición cancelada.", error=True)
            self.registrar()
            self.plano.mediciones.append([p, *cel, mbps])
            self.datos_cambiaron(f"Medición de {mbps:.0f} Mbps agregada. Usa «Calibrar» para ajustar el modelo.")
        elif herr == "puerta":
            estado = self.plano.copia()
            if not self.plano.puerta(p, *cel):
                return self.aviso("Haz clic justo sobre un muro para abrir la puerta.", error=True)
            self.deshacer_pila.append(estado)
            self.rehacer_pila.clear()
            self.datos_cambiaron("Puerta agregada.")
        else:
            self.arrastre = cel
            self.al_mover(e, p)

    def clic_exterior(self, e, p, tipo, dentro):
        if tipo == "quitar":
            for a in self.plano.adornos[p]:
                if math.hypot(a[1] - e.xdata, a[2] - e.ydata) < 1.5 * CELDAS_METRO:
                    self.registrar()
                    self.plano.adornos[p].remove(a)
                    return self.datos_cambiaron("Elemento quitado.")
            self.aviso("No hay ningún elemento exterior ahí.", error=True)
        elif dentro:
            self.aviso("Los elementos exteriores se ubican fuera de la casa.", error=True)
        elif tipo == "cerca":
            self.cerca = (e.xdata, e.ydata)
        else:
            self.registrar()
            self.plano.adornos[p].append([tipo, e.xdata, e.ydata, None, None])
            self.datos_cambiaron("Elemento agregado" + (" · su señal aparece en Resultados." if self.res else "."))

    def al_mover(self, e, p):
        vista = self.vistas[p]
        cel = self.celda(e, recortar=False)
        if cel:
            texto = f"x {cel[1] * TAM_CELDA:.2f} m   y {cel[0] * TAM_CELDA:.2f} m   piso {p + 1}"
            if self.res is not None:
                dbm, mbps = self.res.dbm[p][cel], self.res.mbps[p][cel]
                texto += f"   ·   {dbm:.1f} dBm  ·  {mbps:.0f} Mbps  ({calidad(dbm)[0]})"
                if self.plano.req[p][cel]:
                    req = self.plano.req[p][cel]
                    texto += f"   ·   {PERFIL_DE.get(int(req), 'Zona')}: {'✓' if mbps >= req else '✕'}"
            self.lbl_cursor.config(text=texto)
        else:
            self.lbl_cursor.config(text="")
        if self.cerca and e.xdata is not None:
            vista.guia.set_data([self.cerca[0], e.xdata], [self.cerca[1], e.ydata])
            vista.canvas.draw_idle()
        cel = self.celda(e)
        if self.arrastre and cel:
            (fa, ca), (fb, cb) = self.arrastre, cel
            vista.seleccion.set_bounds(min(ca, cb) - 0.5, min(fa, fb) - 0.5, abs(cb - ca) + 1, abs(fb - fa) + 1)
            vista.seleccion.set_visible(True)
            vista.canvas.draw_idle()

    def al_soltar(self, e, p):
        if self.cerca:
            x, y = self.cerca
            self.cerca = None
            if e.xdata is not None and math.hypot(e.xdata - x, e.ydata - y) > 0.5:
                self.registrar()
                self.plano.adornos[p].append(["cerca", x, y, e.xdata, e.ydata])
                return self.datos_cambiaron("Cerca agregada.")
            return self.datos_cambiaron()
        if self.arrastre is None:
            return
        fin = self.celda(e) or self.arrastre
        herr = self.herramienta.get()
        self.registrar()
        self.plano.rectangulo(p, self.arrastre, fin, herr, PERFILES[self.v_perfil.get()])
        self.arrastre = None
        self.datos_cambiaron({"pieza": "Pieza creada.", "zona": f"Zona «{self.v_perfil.get()}» marcada.",
                              "borrar": "Área borrada."}[herr])


if __name__ == "__main__":
    raiz = tk.Tk()
    WiMapPro(raiz)
    raiz.mainloop()
