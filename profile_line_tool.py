# __author__  = "Dipendra Magaju"
# __licence__ = "GNU General Public License v2 or later (GPLv2+)"

"""
profile_line_tool.py — Custom QGIS map tool for polyline digitizing.

Left-click  : add vertex  (emits vertex_added with the current partial geometry)
Right-click : finalise and emit line_completed
Double-click: finalise and emit line_completed
Ctrl+Z      : remove the most-recently-added vertex (undo one click)
"""

import math

from qgis.PyQt.QtCore import pyqtSignal, Qt
from qgis.PyQt.QtGui import QColor, QCursor
from qgis.gui import QgsMapTool, QgsRubberBand
from qgis.core import (
    Qgis, QgsWkbTypes, QgsGeometry, QgsPointXY, QgsRectangle, QgsFeatureRequest,
)

# ---------------------------------------------------------------------------
# Geometry-type constants — Qgis.GeometryType (3.36+) with QgsWkbTypes fallback
# ---------------------------------------------------------------------------
try:
    _LINE_GEOM    = Qgis.GeometryType.Line
    _POINT_GEOM   = Qgis.GeometryType.Point
except AttributeError:
    _LINE_GEOM    = QgsWkbTypes.LineGeometry    # type: ignore[attr-defined]
    _POINT_GEOM   = QgsWkbTypes.PointGeometry   # type: ignore[attr-defined]

try:
    _ICON_CIRCLE = QgsRubberBand.IconType.ICON_CIRCLE
except AttributeError:
    _ICON_CIRCLE = QgsRubberBand.ICON_CIRCLE  # type: ignore[attr-defined]

try:
    _LEFT  = Qt.MouseButton.LeftButton
    _RIGHT = Qt.MouseButton.RightButton
    _DASH  = Qt.PenStyle.DashLine
except AttributeError:
    _LEFT  = Qt.LeftButton   # type: ignore[attr-defined]
    _RIGHT = Qt.RightButton  # type: ignore[attr-defined]
    _DASH  = Qt.DashLine     # type: ignore[attr-defined]

try:
    _CTRL_MOD = Qt.KeyboardModifier.ControlModifier
except AttributeError:
    _CTRL_MOD = Qt.ControlModifier  # type: ignore[attr-defined]

try:
    _KEY_Z = Qt.Key.Key_Z
except AttributeError:
    _KEY_Z = Qt.Key_Z  # type: ignore[attr-defined]

try:
    _POINTING_HAND_CURSOR = Qt.CursorShape.PointingHandCursor
except AttributeError:
    _POINTING_HAND_CURSOR = Qt.PointingHandCursor  # type: ignore[attr-defined]


class ProfileLineTool(QgsMapTool):
    """Rubber-band polyline digitizer.

    Signals
    -------
    vertex_added(QgsGeometry)
        Fired after every left-click once >= 2 vertices exist.
        Carries the current partial polyline — used for live chart preview.
    line_completed(QgsGeometry)
        Fired on right-click or double-click with the finalised polyline.

    Ctrl+Z while still digitizing (map canvas has focus, nothing finalised
    yet) removes the most-recently-added vertex — same shortcut as an
    undo anywhere else, rather than having to scrap the whole line and
    start over for one misplaced click. Shared by both the Layer Profile
    tab's own 'Draw Line' and Modify Terrain's Horizontal Alignment, since
    both use this same tool class.
    """

    line_completed = pyqtSignal(object)  # QgsGeometry
    vertex_added   = pyqtSignal(object)  # QgsGeometry  (partial, >= 2 pts)

    def __init__(self, canvas):
        super().__init__(canvas)
        self._canvas = canvas
        self._points = []

        self._draw_band = QgsRubberBand(canvas, _LINE_GEOM)
        self._draw_band.setColor(QColor(33, 150, 243, 200))
        self._draw_band.setWidth(2)

        self._temp_band = QgsRubberBand(canvas, _LINE_GEOM)
        self._temp_band.setColor(QColor(33, 150, 243, 100))
        self._temp_band.setWidth(1)
        self._temp_band.setLineStyle(_DASH)

        self._vertex_band = QgsRubberBand(canvas, _POINT_GEOM)
        self._vertex_band.setColor(QColor(255, 87, 34))
        self._vertex_band.setIcon(_ICON_CIRCLE)
        self._vertex_band.setIconSize(8)

    def reset(self):
        self._points = []
        self._draw_band.reset(_LINE_GEOM)
        self._temp_band.reset(_LINE_GEOM)
        self._vertex_band.reset(_POINT_GEOM)

    def canvasPressEvent(self, event):
        if event.button() == _LEFT:
            pt = QgsPointXY(self.toMapCoordinates(event.pos()))
            self._points.append(pt)
            self._draw_band.addPoint(pt)
            self._vertex_band.addPoint(pt)
            # Live preview: emit partial geometry once we have a valid line
            if len(self._points) >= 2:
                self.vertex_added.emit(QgsGeometry.fromPolylineXY(self._points))
        elif event.button() == _RIGHT:
            self._finalise()

    def canvasDoubleClickEvent(self, event):
        if event.button() == _LEFT:
            self._finalise()

    def canvasMoveEvent(self, event):
        if not self._points:
            return
        pt = QgsPointXY(self.toMapCoordinates(event.pos()))
        self._temp_band.reset(_LINE_GEOM)
        self._temp_band.addPoint(self._points[-1])
        self._temp_band.addPoint(pt)

    def keyPressEvent(self, event):
        is_ctrl = bool(event.modifiers() & _CTRL_MOD)
        if is_ctrl and event.key() == _KEY_Z:
            self._undo_last_point()
            event.accept()
            return
        super().keyPressEvent(event)

    def _undo_last_point(self):
        """Removes the most-recently-added vertex and rebuilds both
        rubber bands from what's left — used by Ctrl+Z (see
        keyPressEvent) rather than forcing a full reset/restart for one
        misplaced click."""
        if not self._points:
            return
        self._points.pop()
        self._draw_band.reset(_LINE_GEOM)
        self._vertex_band.reset(_POINT_GEOM)
        for p in self._points:
            self._draw_band.addPoint(p)
            self._vertex_band.addPoint(p)
        if len(self._points) >= 2:
            self.vertex_added.emit(QgsGeometry.fromPolylineXY(self._points))
        self._canvas.refresh()

    def _finalise(self):
        self._temp_band.reset(_LINE_GEOM)
        if len(self._points) >= 2:
            geom = QgsGeometry.fromPolylineXY(self._points)
            self.line_completed.emit(geom)
        self.reset()

    def deactivate(self):
        self._temp_band.reset(_LINE_GEOM)
        super().deactivate()

    def isEditTool(self):
        return False

    def isTransient(self):
        return False


class PipeChainTool(QgsMapTool):
    """Click-to-select map tool for building a Network Profile (pipe
    network long-section).

    Unlike ProfileLineTool (a freehand digitizer), this tool never draws its
    own geometry — it just reports which existing pipe FEATURE was clicked,
    nearest-feature-within-tolerance, from whatever layer set_layer() points
    it at. All the actual network logic (does this pipe connect to the last
    one, which end is upstream, chainage bookkeeping) lives in the dock,
    which is the only thing that knows about US/DS node fields. This keeps
    the tool itself dumb/reusable, same division of responsibility as
    ProfileLineTool.

    Signals
    -------
    pipe_clicked(object, object, bool)
        (QgsFeature or None, QgsPointXY, ctrl_held) — the nearest pipe
        feature to a left-click, within tolerance, the raw click point
        (used by the dock to orient the pipe if node lookup fails), and
        whether Ctrl was held for THIS click (read straight off the mouse
        event, not any focus-dependent key tracker, since that's the only
        reliable way to know modifier state for a map-canvas click). The
        dock uses ctrl_held to auto-trace every pipe downstream from the
        clicked one instead of adding just that one pipe. feat is None if
        nothing was within tolerance.
    chain_finished()
        Right-click or double-click — the dock treats this as 'done adding
        pipes', not as a request to discard anything already added.
    """

    pipe_clicked   = pyqtSignal(object, object, bool)
    chain_finished = pyqtSignal()

    def __init__(self, canvas):
        super().__init__(canvas)
        self._canvas = canvas
        self._layer  = None
        self._click_tol_px = 10
        # A plain pointing-hand cursor reads as 'click to pick a feature'
        # far better than the bare crosshair QgsMapTool shows by default.
        self.setCursor(QCursor(_POINTING_HAND_CURSOR))

    def set_layer(self, layer):
        self._layer = layer

    def _nearest_feature(self, pt):
        if self._layer is None:
            return None
        mupp = self._canvas.mapUnitsPerPixel()
        tol  = self._click_tol_px * mupp
        rect = QgsRectangle(pt.x() - tol, pt.y() - tol, pt.x() + tol, pt.y() + tol)
        req  = QgsFeatureRequest().setFilterRect(rect)
        click_geom = QgsGeometry.fromPointXY(pt)
        best_feat, best_d = None, tol + 1.0
        for feat in self._layer.getFeatures(req):
            geom = feat.geometry()
            if geom is None or geom.isEmpty():
                continue
            d = geom.distance(click_geom)
            if d <= tol and d < best_d:
                best_d, best_feat = d, feat
        return best_feat

    def canvasPressEvent(self, event):
        if event.button() == _LEFT:
            pt = QgsPointXY(self.toMapCoordinates(event.pos()))
            feat = self._nearest_feature(pt)
            ctrl_held = bool(event.modifiers() & _CTRL_MOD)
            self.pipe_clicked.emit(feat, pt, ctrl_held)
        elif event.button() == _RIGHT:
            self.chain_finished.emit()

    def canvasDoubleClickEvent(self, event):
        if event.button() == _LEFT:
            self.chain_finished.emit()

    def reset(self):
        pass

    def isEditTool(self):
        return False

    def isTransient(self):
        return False
