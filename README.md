# WiMap

Simulador de cobertura Wi-Fi para ver hasta dónde llega la señal en una casa, antes de comprar un repetidor o un mesh.

Proyecto ABPro de **Funciones y Matrices (MVFM01)**, Inacap Renca.
Jhon Madrid, Jhon Morales, Richard Urbina y Claudio Fernández. Profesor: Jorge Zambrano.

![Mapa de señal del piso 1](capturas/mapa_piso1.png)

## Descargar (Windows)

1. Entra a **[Releases](../../releases/latest)** y descarga **`WiMap.exe`**.
2. Haz doble clic para abrirlo. No hay que instalar nada.

> Si Windows muestra "Windows protegió su PC", haz clic en **Más información → Ejecutar de todas formas**. Aparece porque el programa no está firmado; es normal en programas de estudiantes.

## Cómo se usa

1. Se ingresan los pisos, las medidas de la casa y los materiales de muros y losa.
2. Se dibujan las piezas (arrastrando el mouse), las puertas y las zonas de uso.
3. Se pone el router.
4. Con **Ver señal** aparece el mapa de colores y el porcentaje de cobertura.

Verde: buena (−67 dBm o más) · Amarillo: regular · Rojo: mala. `Ctrl + Z` deshace.

| Plano | Piso 1 (router) | Piso 2 |
|---|---|---|
| ![](capturas/plano_piso1.png) | ![](capturas/mapa_piso1.png) | ![](capturas/mapa_piso2.png) |

## Matemática que usa

- Cada piso es una **matriz**: 0 libre, 1 muro, 2 zona de uso, 3 router (celdas de 25 cm).
- **Pitágoras** para la distancia al router (3 m por piso).
- **Función logarítmica** de la señal: `S = P0 − 20·log10(d) − k·muros − Lpiso·pisos`, con P0 = −40 dBm.
- **Porcentaje** de zonas de uso con S ≥ −67 dBm.

## Con Python (Windows, Mac o Linux)

```
pip install -r requirements.txt
python wimap.py
```

## WiMap Pro (proyección)

En la carpeta `pro/` está **WiMap Pro**, un prototipo hecho con apoyo de IA que recomienda repetidor o mesh con su precio, estima la velocidad y mapea la casa con el teléfono. No es nuestro producto principal: es a lo que apuntamos cuando tengamos más conocimiento y control del código. También se descarga como `WiMap-Pro.exe` en Releases.
