# WiMap - ABPro Funciones y Matrices
# se dibuja la casa, se pone el router y muestra hasta donde llega la señal
# la casa es una lista de pisos y cada piso es una matriz
# 0 = libre, 1 = muro, 2 = zona de uso, 3 = router

import math, copy
import numpy as np
import tkinter as tk
from tkinter import ttk, messagebox
from matplotlib.figure import Figure
from matplotlib.colors import ListedColormap, BoundaryNorm
from matplotlib.patches import Rectangle, FancyBboxPatch, Circle, Ellipse
from matplotlib.collections import LineCollection
from matplotlib.backends.backend_tkagg import FigureCanvasTkAgg

LIBRE, MURO, ZONA, ROUTER = 0, 1, 2, 3

# valores de la formula
P0 = -40        # señal a 1 metro del router (dBm)
K_MURO = 10     # perdida por cada muro
L_PISO = 18     # perdida por cada losa
UMBRAL = -67    # desde aca la señal es buena
MUROS = {"Ladrillo": 10, "Hormigon": 14, "Tabique / volcanita": 4}
LOSAS = {"Hormigon": 18, "Madera": 8}
TAM_CELDA = 0.25    # cada cuadro mide 25 cm
UN_METRO = 4        # 4 cuadros = 1 metro
ALTO_PISO = 3.0     # altura de cada piso

def nueva_casa(pisos, filas, columnas):
    return [[[LIBRE] * columnas for f in range(filas)] for p in range(pisos)]

def buscar_router(casa):
    for p in range(len(casa)):
        for f in range(len(casa[p])):
            if ROUTER in casa[p][f]:
                return (p, f, casa[p][f].index(ROUTER))

# cuadros por donde pasa la linea recta entre dos puntos (bresenham)
def celdas_linea(f0, c0, f1, c1):
    celdas = [(f0, c0)]
    df, dc = abs(f1 - f0), abs(c1 - c0)
    sf = 1 if f1 > f0 else -1
    sc = 1 if c1 > c0 else -1
    err = dc - df
    while (f0, c0) != (f1, c1):
        e2 = 2 * err
        if e2 > -df:
            err -= df
            c0 += sc
        if e2 < dc:
            err += dc
            f0 += sf
        celdas.append((f0, c0))
    return celdas

# cuenta los muros entre dos puntos, si el muro es grueso cuenta 1 igual
def contar_muros(piso, a, b):
    muros, dentro = 0, False
    for f, c in celdas_linea(a[0], a[1], b[0], b[1])[1:]:
        if piso[f][c] == MURO and not dentro:
            muros += 1
        dentro = piso[f][c] == MURO
    return muros

# pitagoras en 3D (en metros), minimo 1 m
def distancia(a, b):
    dz = (b[0] - a[0]) * ALTO_PISO
    dy = (b[1] - a[1]) * TAM_CELDA
    dx = (b[2] - a[2]) * TAM_CELDA
    return max(math.sqrt(dx**2 + dy**2 + dz**2), 1.0)

# S = P0 - 20*log10(d) - K*muros - L*pisos
def senal(casa, router, celda):
    muros = contar_muros(casa[celda[0]], router[1:], celda[1:])
    # en otro piso tambien cuenta los muros del piso del router
    if celda[0] != router[0]:
        muros += contar_muros(casa[router[0]], router[1:], celda[1:])
    pisos = abs(celda[0] - router[0])
    d = distancia(router, celda)
    return P0 - 20 * math.log10(d) - K_MURO * muros - L_PISO * pisos

def mapa_senal(casa, router):
    return np.array([[[senal(casa, router, (p, f, c)) for c in range(len(casa[p][f]))]
                      for f in range(len(casa[p]))] for p in range(len(casa))])

# porcentaje de zonas de uso con buena señal
def porcentaje(casa, mapa):
    a = np.array(casa)
    zonas = a == ZONA
    if not zonas.any():   # si no marco zonas se usa toda la casa
        zonas = a != MURO
    return round(100 * (mapa[zonas] >= UMBRAL).sum() / zonas.sum(), 1)

COLORES_PLANO = ListedColormap(["white", "white", "#8ec5ff", "white"])
NORMA_PLANO = BoundaryNorm([-0.5, 0.5, 1.5, 2.5, 3.5], 4)
COLORES_SENAL = ListedColormap(["#e53935", "#fdd835", "#43a047"])   # rojo, amarillo, verde
NORMA_SENAL = BoundaryNorm([-200, UMBRAL - 8, UMBRAL, 0], 3)

# router con 2 antenas y 3 luces
def dibujar_router(ax, f, c):
    t = 0.8 * UN_METRO
    partes = [ax.plot([c + s*0.3*t, c + s*0.42*t], [f, f - 0.55*t], color="#222", lw=3)[0] for s in (-1, 1)]
    partes.append(ax.add_patch(FancyBboxPatch((c - 0.5*t, f - 0.05*t), t, 0.35*t, fc="#2b2f36", ec="#111",
                                              boxstyle="round,pad=0.02,rounding_size=0.12")))
    for k, color in enumerate(["#4caf50", "#4caf50", "#2196f3"]):
        partes.append(ax.add_patch(Circle((c + (k - 1)*0.25*t, f + 0.12*t), 0.05*t, color=color)))
    for parte in partes:
        parte.set_zorder(10)
    return partes

def es_muro(piso, f, c):
    return 0 <= f < len(piso) and 0 <= c < len(piso[0]) and piso[f][c] == MURO

# une los cuadros de muro con lineas y dibuja el borde de la casa
def dibujar_muros(ax, piso):
    F, C = len(piso), len(piso[0])
    lineas = []
    for f in range(F):
        for c in range(C):
            if not es_muro(piso, f, c):
                continue
            if es_muro(piso, f, c + 1):
                lineas.append([(c, f), (c + 1, f)])
            if es_muro(piso, f + 1, c):
                lineas.append([(c, f), (c, f + 1)])
            if not (es_muro(piso, f-1, c) or es_muro(piso, f+1, c) or es_muro(piso, f, c-1) or es_muro(piso, f, c+1)):
                lineas.append([(c - 0.3, f), (c + 0.3, f)])   # muro de un solo cuadro
    return [ax.add_collection(LineCollection(lineas, colors="#2b2b2b", linewidths=4, capstyle="projecting", zorder=5)),
            ax.add_patch(Rectangle((0, 0), C - 1, F - 1, fill=False, ec="#2b2b2b", lw=4, zorder=5))]

# terreno de 3 m alrededor de la casa y la cuadricula
def dibujar_entorno(ax, F, C):
    M = 3 * UN_METRO
    izq, der, arr, abj = -0.5 - M, C - 0.5 + M, -0.5 - M, F - 0.5 + M

    # para que el dibujo llene la ventana sin deformar los cuadros
    def ajustar(evento=None):
        caja = ax.get_window_extent()
        if caja.height == 0:
            return
        ancho, alto = der - izq, abj - arr
        ancho2 = max(ancho, alto * caja.width / caja.height)
        alto2 = max(alto, ancho * caja.height / caja.width)
        cx, cy = (izq + der) / 2, (arr + abj) / 2
        ax.set_xlim(cx - ancho2/2, cx + ancho2/2)
        ax.set_ylim(cy + alto2/2, cy - alto2/2)

    ax.set_aspect("auto")
    ax.axis("off")
    ajustar()
    ax.figure.canvas.mpl_connect("resize_event", ajustar)
    ax.add_patch(Rectangle((izq - 1000, arr - 1000), 3000, 3000, color="#e9ede6", zorder=-3))   # pasto
    ax.add_patch(Rectangle((0.2*UN_METRO, 0.3*UN_METRO), C - 1, F - 1, color="black", alpha=0.12, zorder=-2))  # sombra
    # linea suave en cada cuadro y mas marcada cada 1 metro
    for paso, color in [(1, "#f0f0f0"), (UN_METRO, "#d5d5d5")]:
        lineas = [[(c - 0.5, -0.5), (c - 0.5, F - 0.5)] for c in range(0, C + 1, paso)]
        lineas += [[(-0.5, f - 0.5), (C - 0.5, f - 0.5)] for f in range(0, F + 1, paso)]
        ax.add_collection(LineCollection(lineas, colors=color, linewidths=0.5, zorder=1))

# adornos de afuera (no cambian la señal, son solo para que se vea mejor)
def dibujar_adorno(ax, tipo, x, y, x2=None, y2=None):
    m = UN_METRO
    if tipo == "arbol":
        r = 1.2 * m
        ramas = [[(x, y), (x + 0.75*r*np.cos(a), y + 0.75*r*np.sin(a))] for a in np.arange(0, 6.28, 0.785)]
        return [ax.add_patch(Circle((x + 0.2*m, y + 0.2*m), r, color="black", alpha=0.1, zorder=2)),
                ax.add_patch(Circle((x, y), r, fc="#b9c9ad", ec="#7d9470", zorder=2)),
                ax.add_collection(LineCollection(ramas, colors="#7d9470", lw=0.6, zorder=2))]
    if tipo == "piscina":
        return [ax.add_patch(FancyBboxPatch((x - 2*m, y - m), 4*m, 2*m, fc="#8fd0ea", ec="#4a90b0", lw=2, zorder=2,
                                            boxstyle=f"round,pad=0,rounding_size={0.3*m}")),
                ax.add_patch(Rectangle((x - 1.7*m, y - 0.7*m), 3.4*m, 1.4*m, fill=False, ec="#c8ecf7", zorder=2))]
    if tipo == "animal":   # perro visto desde arriba
        return [ax.add_patch(Ellipse((x, y), 0.8*m, 0.4*m, color="#a1887f", zorder=2)),
                ax.add_patch(Circle((x + 0.45*m, y), 0.17*m, color="#8d6e63", zorder=2)),
                ax.add_patch(Ellipse((x + 0.42*m, y - 0.17*m), 0.15*m, 0.08*m, color="#5d4037", zorder=2)),
                ax.add_patch(Ellipse((x + 0.42*m, y + 0.17*m), 0.15*m, 0.08*m, color="#5d4037", zorder=2)),
                ax.plot([x - 0.4*m, x - 0.6*m], [y, y - 0.1*m], color="#8d6e63", lw=2, zorder=2)[0]]
    # cerca, con un poste cada 50 cm
    n = max(int(math.hypot(x2 - x, y2 - y) / (0.5*m)), 1)
    return [ax.plot([x, x2], [y, y2], color="#8d6e63", lw=2, zorder=2)[0],
            ax.scatter(np.linspace(x, x2, n + 1), np.linspace(y, y2, n + 1), marker="s", s=10, c="#5d4037", zorder=2)]

def nuevo_grafico(padre):
    fig = Figure(figsize=(8, 6))
    fig.subplots_adjust(0, 0, 1, 1)
    lienzo = FigureCanvasTkAgg(fig, master=padre)
    lienzo.get_tk_widget().pack(fill="both", expand=True)
    return fig.add_subplot(111), lienzo

AYUDA = {"pieza": "Pieza: clic en una esquina y arrastra hasta la otra.",
         "puerta": "Puerta: clic sobre un muro para abrir 1 m.",
         "zona": "Zona de uso: arrastra donde mas usas internet (cama, escritorio, TV).",
         "router": "Router: clic donde esta el router.",
         "arbol": "Arbol: clic fuera de la casa.", "piscina": "Piscina: clic fuera de la casa.",
         "animal": "Animal: clic fuera de la casa.", "cerca": "Cerca: arrastra fuera de la casa.",
         "quitar": "Quitar adorno: clic sobre el adorno."}
ADORNOS = ["arbol", "piscina", "animal", "cerca", "quitar"]

class WiMapApp:
    def __init__(self, raiz):
        self.raiz = raiz
        raiz.title("WiMap")
        raiz.geometry("1100x760")
        raiz.bind("<Control-z>", lambda e: self.deshacer())
        self.casa, self.marco = None, None
        self.historial, self.adornos = [], []     # adornos: una lista por piso con [tipo, x, y, x2, y2]
        self.inicio_arrastre, self.inicio_cerca = None, None
        self.herramienta = tk.StringVar(value="pieza")
        self.pantalla_inicio()

    def limpiar(self):
        if self.marco:
            self.marco.destroy()
        self.marco = ttk.Frame(self.raiz, padding=14)
        self.marco.pack(fill="both", expand=True)
        return self.marco

    def botones(self, padre, lista, lado="left"):
        for texto, accion in lista:
            ttk.Button(padre, text=texto, command=accion).pack(side=lado, padx=4)

    def radios(self, padre, lista, **pack):
        for texto, valor in lista:
            ttk.Radiobutton(padre, text=texto, value=valor, variable=self.herramienta,
                            command=self.cambiar_ayuda).pack(**pack)

    # una pestaña por piso
    def pestanas(self, padre):
        nb = ttk.Notebook(padre)
        nb.pack(side="left", fill="both", expand=True)
        graficos = []
        for p in range(len(self.casa)):
            marco = ttk.Frame(nb)
            nb.add(marco, text="Piso " + str(p + 1))
            graficos.append(nuevo_grafico(marco))
        return graficos

    def cambiar_ayuda(self):
        self.ayuda.config(text=AYUDA[self.herramienta.get()])

    # ---- pantalla de inicio ----
    def pantalla_inicio(self):
        m = self.limpiar()
        ttk.Label(m, text="WiMap", font=("", 26, "bold")).pack(pady=(40, 4))
        ttk.Label(m, text="Dibuja tu casa, pon el router y mira hasta donde llega la señal").pack()
        form = ttk.Frame(m, padding=20)
        form.pack()
        self.v_pisos, self.v_ancho, self.v_largo = tk.IntVar(value=1), tk.DoubleVar(value=10), tk.DoubleVar(value=8)
        datos = [("¿Cuantos pisos tiene tu casa?", self.v_pisos, 4), ("Ancho (metros)", self.v_ancho, 30),
                 ("Largo (metros)", self.v_largo, 30)]
        for i, (texto, var, hasta) in enumerate(datos):
            ttk.Label(form, text=texto).grid(row=i, column=0, sticky="w", pady=6, padx=6)
            ttk.Spinbox(form, from_=1, to=hasta, textvariable=var, width=8).grid(row=i, column=1)
        self.materiales = []
        for i, (texto, opciones, inicial) in enumerate([("Material de los muros", MUROS, "Ladrillo"),
                                                          ("Material de la losa (entre pisos)", LOSAS, "Hormigon")]):
            ttk.Label(form, text=texto).grid(row=i + 3, column=0, sticky="w", pady=6, padx=6)
            caja = ttk.Combobox(form, values=list(opciones), state="readonly", width=18)
            caja.set(inicial)
            caja.grid(row=i + 3, column=1)
            self.materiales.append(caja)
        ttk.Button(m, text="Empezar a dibujar", command=self.empezar).pack(pady=10)

    def empezar(self):
        global K_MURO, L_PISO
        K_MURO = MUROS[self.materiales[0].get()]
        L_PISO = LOSAS[self.materiales[1].get()]
        try:
            filas = round(self.v_largo.get() / TAM_CELDA)
            columnas = round(self.v_ancho.get() / TAM_CELDA)
            self.crear_editor(nueva_casa(self.v_pisos.get(), filas, columnas))
        except tk.TclError:
            messagebox.showerror("WiMap", "Revisa los numeros ingresados.")

    # ---- editor ----
    def crear_editor(self, casa):
        if casa is not self.casa:   # casa nueva, se borra el historial
            self.historial = []
            self.adornos = [[] for p in casa]
        self.casa = casa
        m = self.limpiar()
        barra = ttk.Frame(m)
        barra.pack(fill="x")
        self.radios(barra, [("Pieza", "pieza"), ("Puerta", "puerta"), ("Zona de uso", "zona"), ("Router", "router")],
                    side="left", padx=4)
        self.botones(barra, [("Ver señal", self.calcular), ("Inicio", self.pantalla_inicio), ("Deshacer", self.deshacer),
                             ("+1 m largo", lambda: self.agrandar(UN_METRO, 0)),
                             ("+1 m ancho", lambda: self.agrandar(0, UN_METRO))], "right")
        self.ayuda = ttk.Label(m, text=AYUDA[self.herramienta.get()], foreground="#555")
        self.ayuda.pack(anchor="w", pady=(6, 0))
        ttk.Label(m, text="Cada cuadro mide 0.25 m. Ctrl+Z deshace.", foreground="#555").pack(anchor="w")
        cuerpo = ttk.Frame(m)
        cuerpo.pack(fill="both", expand=True)
        panel = ttk.LabelFrame(cuerpo, text="Adornos (fuera de la casa)", padding=8)
        panel.pack(side="left", fill="y", padx=(0, 8))
        self.radios(panel, [("Arbol", "arbol"), ("Cerca", "cerca"), ("Animal", "animal"), ("Piscina", "piscina"),
                            ("Quitar adorno", "quitar")], anchor="w", pady=3)
        self.dibujos = []
        for p, (ax, lienzo) in enumerate(self.pestanas(cuerpo)):
            img = ax.imshow(np.array(casa[p]), cmap=COLORES_PLANO, norm=NORMA_PLANO)
            dibujar_entorno(ax, len(casa[p]), len(casa[p][0]))
            vista = ax.add_patch(Rectangle((0, 0), 0, 0, alpha=0.35, color="#ff9800", visible=False))  # naranjo al arrastrar
            linea = ax.plot([], [], color="#8d6e63", lw=2, ls="--", zorder=6)[0]   # linea al dibujar la cerca
            lienzo.mpl_connect("button_press_event", lambda e, p=p: self.al_hacer_clic(e, p))
            lienzo.mpl_connect("motion_notify_event", lambda e, p=p: self.al_mover(e, p))
            lienzo.mpl_connect("button_release_event", lambda e, p=p: self.al_soltar(e, p))
            self.dibujos.append({"ax": ax, "img": img, "lienzo": lienzo, "vista": vista, "linea": linea,
                                 "muros": [], "router": [], "adornos": []})
        self.refrescar()

    # borra y vuelve a dibujar muros, adornos y router
    def refrescar(self):
        r = buscar_router(self.casa)
        for p, d in enumerate(self.dibujos):
            d["img"].set_data(np.array(self.casa[p]))
            for parte in d["muros"] + d["router"] + d["adornos"]:
                parte.remove()
            d["muros"] = dibujar_muros(d["ax"], self.casa[p])
            d["adornos"] = []
            for a in self.adornos[p]:
                d["adornos"] += dibujar_adorno(d["ax"], *a)
            d["router"] = dibujar_router(d["ax"], r[1], r[2]) if r and r[0] == p else []
            d["lienzo"].draw_idle()

    # agrega 1 metro abajo (largo) o a la derecha (ancho)
    def agrandar(self, filas, columnas):
        self.guardar_historial()
        for piso in self.casa:
            for fila in piso:
                fila += [LIBRE] * columnas
            piso += [[LIBRE] * len(piso[0]) for i in range(filas)]
        self.crear_editor(self.casa)

    # ---- mouse ----
    # cuadro donde esta el mouse. fuera de la casa devuelve None, o el borde mas cercano si ajustar es True
    def celda(self, e, ajustar=True):
        if e.xdata is None:
            return None
        F, C = len(self.casa[0]), len(self.casa[0][0])
        f, c = round(e.ydata), round(e.xdata)
        if not ajustar and not (0 <= f < F and 0 <= c < C):
            return None
        return min(max(f, 0), F - 1), min(max(c, 0), C - 1)

    def guardar_historial(self):
        self.historial.append(copy.deepcopy([self.casa, self.adornos]))
        if len(self.historial) > 50:
            self.historial.pop(0)

    def deshacer(self):
        if not self.historial:
            return
        tamano = (len(self.casa[0]), len(self.casa[0][0]))
        casa, self.adornos = self.historial.pop()
        self.casa[:] = casa
        if (len(self.casa[0]), len(self.casa[0][0])) != tamano:
            self.crear_editor(self.casa)   # cambio el tamaño, hay que rehacer todo
        else:
            self.refrescar()

    def al_hacer_clic(self, e, p):
        cel, herr = self.celda(e, ajustar=False), self.herramienta.get()
        if herr in ADORNOS:
            return self.clic_adorno(e, p, herr, cel is not None)
        if cel is None:
            return
        if herr == "router":
            self.guardar_historial()
            viejo = buscar_router(self.casa)
            if viejo:   # solo puede haber un router
                self.casa[viejo[0]][viejo[1]][viejo[2]] = LIBRE
            self.casa[p][cel[0]][cel[1]] = ROUTER
            self.refrescar()
        elif herr == "puerta":
            self.poner_puerta(self.casa[p], cel[0], cel[1])
        else:
            self.inicio_arrastre = cel
            self.al_mover(e, p)

    def clic_adorno(self, e, p, herr, dentro):
        if e.xdata is None:
            return
        if herr == "quitar":
            for a in self.adornos[p]:
                if math.hypot(a[1] - e.xdata, a[2] - e.ydata) < 1.5 * UN_METRO:
                    self.guardar_historial()
                    self.adornos[p].remove(a)
                    return self.refrescar()
        elif dentro:
            return   # los adornos van afuera
        elif herr == "cerca":
            self.inicio_cerca = (e.xdata, e.ydata)
        else:
            self.guardar_historial()
            self.adornos[p].append([herr, e.xdata, e.ydata, None, None])
            self.refrescar()

    def al_mover(self, e, p):
        d = self.dibujos[p]
        if self.inicio_cerca and e.xdata is not None:
            d["linea"].set_data([self.inicio_cerca[0], e.xdata], [self.inicio_cerca[1], e.ydata])
            d["lienzo"].draw_idle()
        cel = self.celda(e)
        if self.inicio_arrastre and cel:
            (fa, ca), (fb, cb) = self.inicio_arrastre, cel
            d["vista"].set_bounds(min(ca, cb) - 0.5, min(fa, fb) - 0.5, abs(cb - ca) + 1, abs(fb - fa) + 1)
            d["vista"].set_visible(True)
            d["lienzo"].draw_idle()

    def al_soltar(self, e, p):
        if self.inicio_cerca:   # termina la cerca
            x, y = self.inicio_cerca
            self.inicio_cerca = None
            self.dibujos[p]["linea"].set_data([], [])
            if e.xdata is not None:
                self.guardar_historial()
                self.adornos[p].append(["cerca", x, y, e.xdata, e.ydata])
            return self.refrescar()
        if self.inicio_arrastre is None:
            return
        (fa, ca), (fb, cb) = self.inicio_arrastre, self.celda(e) or self.inicio_arrastre
        self.inicio_arrastre = None
        self.dibujos[p]["vista"].set_visible(False)
        self.guardar_historial()
        piso, zona = self.casa[p], self.herramienta.get() == "zona"
        # pieza = muros en el borde del rectangulo, zona = se pinta todo
        for f in range(min(fa, fb), max(fa, fb) + 1):
            for c in range(min(ca, cb), max(ca, cb) + 1):
                if zona and piso[f][c] == LIBRE:
                    piso[f][c] = ZONA
                elif not zona and (f in (fa, fb) or c in (ca, cb)) and piso[f][c] != ROUTER:
                    piso[f][c] = MURO
        self.refrescar()

    # borra 1 metro de muro siguiendo la direccion del muro
    def poner_puerta(self, piso, f, c):
        if piso[f][c] != MURO:
            return
        self.guardar_historial()
        horizontal = es_muro(piso, f, c - 1) or es_muro(piso, f, c + 1)
        for k in range(UN_METRO):
            ff, cc = (f, c + k) if horizontal else (f + k, c)
            if es_muro(piso, ff, cc):
                piso[ff][cc] = LIBRE
        self.refrescar()

    # ---- resultado ----
    def calcular(self):
        router = buscar_router(self.casa)
        if router is None:
            return messagebox.showwarning("WiMap", "Primero pon el router.")
        mapa = mapa_senal(self.casa, router)
        m = self.limpiar()
        ttk.Button(m, text="Volver a dibujar", command=lambda: self.crear_editor(self.casa)).pack(anchor="w")
        ttk.Label(m, text=str(porcentaje(self.casa, mapa)) + "% de las zonas de uso tiene buena señal",
                  font=("", 14, "bold")).pack(anchor="w", pady=8)
        ttk.Label(m, text="Verde = buena señal (sobre " + str(UMBRAL) + " dBm), amarillo = regular, rojo = mala.",
                  foreground="#555").pack(anchor="w")
        for p, (ax, lienzo) in enumerate(self.pestanas(m)):
            plano = np.array(self.casa[p])
            ax.imshow(mapa[p], cmap=COLORES_SENAL, norm=NORMA_SENAL)
            dibujar_entorno(ax, plano.shape[0], plano.shape[1])
            dibujar_muros(ax, self.casa[p])
            for a in self.adornos[p]:
                dibujar_adorno(ax, *a)
            zf, zc = np.where(plano == ZONA)   # zonas de uso con borde azul
            ax.scatter(zc, zf, marker="s", s=18, facecolors="none", edgecolors="#1565c0")
            if router[0] == p:
                dibujar_router(ax, router[1], router[2])
            lienzo.draw()

raiz = tk.Tk()
WiMapApp(raiz)
raiz.mainloop()
