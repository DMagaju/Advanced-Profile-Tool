# __author__  = "Dipendra Magaju"
# __licence__ = "GNU General Public License v2 or later (GPLv2+)"

"""
plugin.py — Advanced Profile Tool dock plugin.

Raster layers auto-populated from QGIS project via QListWidget (checkable).
Cross-Section Analysis: cut/fill shading + hydraulic area engine (Riemann sum).
c-c water-level spinbox; d-d auto-set to Zmin in window.
Stage-Area side subplot with proper Elevation (m AD) axis; no duplicate legend.
Live chart preview; hover sync to map canvas; scroll zoom; middle-mouse pan.
"""

__version__  = '1.0'
TOOL_ID      = 'advanced_profile_tool'
DISPLAY_NAME = 'Advanced Profile Tool'
GROUP_NAME   = 'Advanced Profile Tool'

import bisect
import csv
import json
import math
import os
import tempfile
from collections import defaultdict
from datetime import datetime

from qgis.PyQt.QtCore import Qt, pyqtSignal, QTimer, QSizeF, QPointF, QObject, QEvent, QRect, QPoint, QSize, QVariant
from qgis.PyQt.QtWidgets import (
    QAction, QDockWidget, QWidget, QVBoxLayout, QHBoxLayout, QGridLayout,
    QLabel, QDoubleSpinBox, QPushButton, QLineEdit,
    QFileDialog, QGroupBox, QFrame, QSizePolicy, QMessageBox,
    QApplication, QCheckBox, QComboBox, QColorDialog, QScrollArea,
    QListWidget, QListWidgetItem, QTabWidget, QInputDialog, QProgressBar,
    QSpinBox, QDialog, QMenu, QLayout, QStackedWidget,
    QToolButton, QTextBrowser,
)
from qgis.PyQt.QtGui import QColor, QIcon, QPixmap, QPainter, QPen, QStandardItem, QStandardItemModel, QTextDocument, QCursor

from qgis.gui import QgsMapLayerComboBox, QgsFieldComboBox, QgsRubberBand, QgsVertexMarker
from qgis.core import (
    Qgis, QgsProject, QgsWkbTypes, QgsGeometry, QgsPointXY, QgsPoint, QgsLineString,
    QgsSpatialIndex, QgsFieldProxyModel, QgsMapLayerProxyModel,
    QgsRasterLayer, QgsMapLayer, QgsRectangle, QgsFeatureRequest,
    QgsVectorFileWriter, QgsFields, QgsField, QgsFeature, QgsVectorLayer,
    QgsCoordinateReferenceSystem, QgsProcessingUtils, QgsFeedback,
    QgsCoordinateTransform, QgsProviderRegistry,
    QgsMessageLog, QgsMarkerSymbol, QgsProperty,
)
from qgis.analysis import QgsInterpolator, QgsTinInterpolator, QgsGridFileWriter

# ---------------------------------------------------------------------------
# Qt6 / PyQt6 enum compatibility
# ---------------------------------------------------------------------------
try:
    _HLINE    = QFrame.Shape.HLine
    _SUNKEN   = QFrame.Shadow.Sunken
    _NO_FRAME = QFrame.Shape.NoFrame
except AttributeError:
    _HLINE    = QFrame.HLine      # type: ignore[attr-defined]
    _SUNKEN   = QFrame.Sunken     # type: ignore[attr-defined]
    _NO_FRAME = QFrame.NoFrame    # type: ignore[attr-defined]

try:
    _EXPAND = QSizePolicy.Policy.Expanding
except AttributeError:
    _EXPAND = QSizePolicy.Expanding  # type: ignore[attr-defined]

try:
    _RIGHT_DOCK  = Qt.DockWidgetArea.RightDockWidgetArea
    _BOTTOM_DOCK = Qt.DockWidgetArea.BottomDockWidgetArea
except AttributeError:
    _RIGHT_DOCK  = Qt.RightDockWidgetArea   # type: ignore[attr-defined]
    _BOTTOM_DOCK = Qt.BottomDockWidgetArea  # type: ignore[attr-defined]

try:
    _LINE_GEOM    = Qgis.GeometryType.Line
    _POINT_GEOM   = Qgis.GeometryType.Point
    _POLYGON_GEOM = Qgis.GeometryType.Polygon
except AttributeError:
    _LINE_GEOM    = QgsWkbTypes.LineGeometry    # type: ignore[attr-defined]
    _POINT_GEOM   = QgsWkbTypes.PointGeometry   # type: ignore[attr-defined]
    _POLYGON_GEOM = QgsWkbTypes.PolygonGeometry # type: ignore[attr-defined]

try:
    _ICON_CIRCLE = QgsRubberBand.IconType.ICON_CIRCLE
    _ICON_X      = QgsRubberBand.IconType.ICON_X
    _ICON_BOX    = QgsRubberBand.IconType.ICON_BOX
except AttributeError:
    _ICON_CIRCLE = QgsRubberBand.ICON_CIRCLE  # type: ignore[attr-defined]
    _ICON_X      = QgsRubberBand.ICON_X       # type: ignore[attr-defined]
    _ICON_BOX    = QgsRubberBand.ICON_BOX     # type: ignore[attr-defined]

try:
    _VECTOR_FILTER = QgsMapLayerProxyModel.Filter.VectorLayer
except AttributeError:
    _VECTOR_FILTER = QgsMapLayerProxyModel.VectorLayer  # type: ignore[attr-defined]

try:
    from qgis.PyQt.QtGui import QShortcut, QKeySequence
except ImportError:
    from qgis.PyQt.QtWidgets import QShortcut, QKeySequence  # type: ignore[attr-defined]

try:
    _KEY_ESCAPE = Qt.Key.Key_Escape
    _KEY_RETURN = Qt.Key.Key_Return
    _KEY_ENTER  = Qt.Key.Key_Enter
except AttributeError:
    _KEY_ESCAPE = Qt.Key_Escape  # type: ignore[attr-defined]
    _KEY_RETURN = Qt.Key_Return  # type: ignore[attr-defined]
    _KEY_ENTER  = Qt.Key_Enter   # type: ignore[attr-defined]

try:
    _MB_YES = QMessageBox.StandardButton.Yes
    _MB_NO  = QMessageBox.StandardButton.No
except AttributeError:
    _MB_YES = QMessageBox.Yes  # type: ignore[attr-defined]
    _MB_NO  = QMessageBox.No   # type: ignore[attr-defined]

# Top-level tab indices (self._active_tab) — named rather than a bare
# number so the actual on-screen tab ORDER (set once, in _build_ui's own
# tabs.addTab(...) calls) can be changed without having to hunt down every
# place that checks 'which tab is this' throughout the file. Layer
# Profile is always first (0).
_TAB_LAYER   = 0   # Layer Profile
_TAB_NETWORK = 1   # Network Profile (pipe-network long-section)

try:
    _RASTER_FILTER = QgsMapLayerProxyModel.Filter.RasterLayer
except AttributeError:
    _RASTER_FILTER = QgsMapLayerProxyModel.RasterLayer  # type: ignore[attr-defined]

try:
    _WAIT_CURSOR = Qt.CursorShape.WaitCursor
except AttributeError:
    _WAIT_CURSOR = Qt.WaitCursor  # type: ignore[attr-defined]

try:
    _LINE_FILTER = QgsMapLayerProxyModel.Filter.LineLayer
except AttributeError:
    _LINE_FILTER = QgsMapLayerProxyModel.LineLayer  # type: ignore[attr-defined]

try:
    _POINT_FILTER = QgsMapLayerProxyModel.Filter.PointLayer
except AttributeError:
    _POINT_FILTER = QgsMapLayerProxyModel.PointLayer  # type: ignore[attr-defined]

try:
    _NUMERIC_FILTER = QgsFieldProxyModel.Filter.Numeric
except AttributeError:
    _NUMERIC_FILTER = QgsFieldProxyModel.Numeric  # type: ignore[attr-defined]

try:
    _CHECKED        = Qt.CheckState.Checked
    _UNCHECKED      = Qt.CheckState.Unchecked
    _ITEM_FLAGS     = (Qt.ItemFlag.ItemIsEnabled |
                       Qt.ItemFlag.ItemIsUserCheckable |
                       Qt.ItemFlag.ItemIsSelectable)
    _USER_ROLE      = Qt.ItemDataRole.UserRole
except AttributeError:
    _CHECKED        = Qt.Checked         # type: ignore[attr-defined]
    _UNCHECKED      = Qt.Unchecked       # type: ignore[attr-defined]
    _ITEM_FLAGS     = (Qt.ItemIsEnabled |  # type: ignore[attr-defined]
                       Qt.ItemIsUserCheckable |
                       Qt.ItemIsSelectable)
    _USER_ROLE      = Qt.UserRole        # type: ignore[attr-defined]

try:
    _STRONG_FOCUS     = Qt.FocusPolicy.StrongFocus           # Qt6
    _KEY_PRESS_TYPE   = QEvent.Type.KeyPress                 # Qt6
    _KEY_RELEASE_TYPE = QEvent.Type.KeyRelease               # Qt6
    _KEY_CTRL         = Qt.Key.Key_Control                   # Qt6
    _CTRL_MOD         = Qt.KeyboardModifier.ControlModifier  # Qt6
except AttributeError:
    _STRONG_FOCUS     = Qt.StrongFocus        # type: ignore[attr-defined]  # Qt5
    _KEY_PRESS_TYPE   = QEvent.KeyPress       # type: ignore[attr-defined]  # Qt5
    _KEY_RELEASE_TYPE = QEvent.KeyRelease     # type: ignore[attr-defined]  # Qt5
    _KEY_CTRL         = Qt.Key_Control        # type: ignore[attr-defined]  # Qt5
    _CTRL_MOD         = Qt.ControlModifier    # type: ignore[attr-defined]  # Qt5

# ---------------------------------------------------------------------------
# Matplotlib
# ---------------------------------------------------------------------------
try:
    from matplotlib.backends.backend_qtagg import FigureCanvasQTAgg as FigureCanvas
    from matplotlib.figure import Figure
    from matplotlib.patches import Rectangle as _MplRect, Ellipse as _MplEllipse
    from matplotlib.transforms import blended_transform_factory as _blended_tf
    import matplotlib.path as _mpath
    import numpy as np
    MATPLOTLIB_AVAILABLE = True
except Exception:
    MATPLOTLIB_AVAILABLE = False
    _mpath = None

_NavToolbar = None
if MATPLOTLIB_AVAILABLE:
    try:
        from matplotlib.backends.backend_qt import NavigationToolbar2QT as _NavToolbar
    except ImportError:
        try:
            from matplotlib.backends.backend_qtagg import NavigationToolbar2QT as _NavToolbar
        except ImportError:
            _NavToolbar = None

from .profile_line_tool import ProfileLineTool, PipeChainTool
from . import aptool_style as _style

_CHART_COLORS = [
    '#2196F3', '#F44336', '#4CAF50', '#FF9800',
    '#9C27B0', '#00BCD4', '#795548', '#607D8B',
    '#E91E63', '#009688', '#FF5722', '#3F51B5',
]

_LINESTYLES = [
    ('-',  'Solid ─'),
    ('--', 'Dashed - -'),
    (':',  'Dotted · · ·'),
    ('-.', 'Dash-dot -·-'),
]

_BLUE = '#1565C0'


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def _sep():
    line = QFrame()
    line.setFrameShape(_HLINE)
    line.setFrameShadow(_SUNKEN)
    return line


def _thin_sep():
    line = QFrame()
    line.setFrameShape(_HLINE)
    line.setStyleSheet('color:#E0E0E0;')
    return line


def _data_to_axfrac(ax, xdata, ydata):
    """Convert data-space coords to axes-fraction (0–1) coords."""
    disp = ax.transData.transform((xdata, ydata))
    return tuple(ax.transAxes.inverted().transform(disp))


def _to_hex_color(c) -> str:
    """Convert any matplotlib color spec (including RGBA tuple) to '#rrggbb'."""
    try:
        import matplotlib.colors as _mc
        return _mc.to_hex(c)
    except Exception:
        return '#000000'


_LEVEL_CURSOR   = None   # module-level cache; built once on first use
_TRI_TIP_PATH   = None   # custom marker: down-triangle with tip at (0,0)


def _get_tri_tip_path():
    """Inverted triangle marker path whose tip vertex is at the origin (0, 0).

    When used as a matplotlib marker this means the pointed tip lands exactly
    on the data coordinate, rather than the bounding-box centre.
    """
    global _TRI_TIP_PATH
    if _TRI_TIP_PATH is None:
        try:
            import numpy as _np2
            from matplotlib.path import Path as _P2
            # tip at (0,0); base corners at (±1, 2) → 2 units above in marker space
            _TRI_TIP_PATH = _P2(
                _np2.array([[0., 0.], [-1., 2.], [1., 2.], [0., 0.]]),
                [_P2.MOVETO, _P2.LINETO, _P2.LINETO, _P2.CLOSEPOLY])
        except Exception:
            _TRI_TIP_PATH = 'v'   # safe fallback
    return _TRI_TIP_PATH


def _get_level_cursor():
    """Return a QCursor shaped as a downward-pointing triangle (▼)."""
    global _LEVEL_CURSOR
    if _LEVEL_CURSOR is not None:
        return _LEVEL_CURSOR
    try:
        from qgis.PyQt.QtCore import QPoint
        from qgis.PyQt.QtGui import QPolygon
        s = 22
        pix = QPixmap(s, s)
        pix.fill(QColor(0, 0, 0, 0))   # transparent background
        p = QPainter(pix)
        try:
            p.setRenderHint(QPainter.RenderHint.Antialiasing)
        except AttributeError:
            p.setRenderHint(QPainter.Antialiasing)  # type: ignore
        pen = QPen(QColor('#111111'))
        pen.setWidthF(1.5)
        p.setPen(pen)
        p.setBrush(QColor('#111111'))
        poly = QPolygon([QPoint(s // 2, s - 2), QPoint(2, 2), QPoint(s - 2, 2)])
        p.drawPolygon(poly)
        p.end()
        _LEVEL_CURSOR = QCursor(pix, s // 2, s - 2)   # hotspot at bottom tip
    except Exception:
        try:
            _LEVEL_CURSOR = QCursor(Qt.CursorShape.CrossCursor)
        except AttributeError:
            _LEVEL_CURSOR = QCursor(Qt.CrossCursor)   # type: ignore
    return _LEVEL_CURSOR


def _snap_level(ax, xd, yd, vertex_frac=0.03, segment_frac=0.05):
    """Snap to the nearest vertex or segment of any visible Line2D.

    Vertex pass first (normalised 2-D distance < vertex_frac).
    If no vertex found, falls back to segment interpolation (Y distance
    < segment_frac of Y range).

    Returns (snapped_x, snapped_y, color_hex, snap_type) where snap_type
    is 'vertex', 'segment', or None (no snap).
    """
    try:
        import numpy as _np
        xl, xr = ax.get_xlim()
        yb, yt = ax.get_ylim()
        x_range = max(abs(xr - xl), 1e-9)
        y_range = max(abs(yt - yb), 1e-9)

        # --- Vertex pass ---
        v_thresh_sq = vertex_frac ** 2
        best_vd_sq = v_thresh_sq
        best_vx, best_vy, best_vcol = None, None, None
        for line in ax.get_lines():
            if not line.get_visible():
                continue
            xdata = _np.asarray(line.get_xdata(), dtype=float)
            ydata = _np.asarray(line.get_ydata(), dtype=float)
            if len(xdata) < 1:
                continue
            dx = (xdata - xd) / x_range
            dy = (ydata - yd) / y_range
            dist_sq = dx * dx + dy * dy
            idx = int(_np.argmin(dist_sq))
            if dist_sq[idx] < best_vd_sq:
                best_vd_sq = dist_sq[idx]
                best_vx = float(xdata[idx])
                best_vy = float(ydata[idx])
                best_vcol = _to_hex_color(line.get_color())
        if best_vx is not None:
            return (best_vx, best_vy, best_vcol, 'vertex')

        # --- Segment pass (interpolation along line) ---
        seg_thresh = segment_frac * y_range
        best_sd = seg_thresh
        best_sx, best_sy, best_scol = None, None, None
        for line in ax.get_lines():
            if not line.get_visible():
                continue
            xdata = _np.asarray(line.get_xdata(), dtype=float)
            ydata = _np.asarray(line.get_ydata(), dtype=float)
            if len(xdata) < 2:
                continue
            xmin, xmax = float(xdata.min()), float(xdata.max())
            if xd < xmin or xd > xmax:
                continue
            yi = float(_np.interp(xd, xdata, ydata))
            dist = abs(yi - yd)
            if dist < best_sd:
                best_sd = dist
                best_sx = xd
                best_sy = yi
                best_scol = _to_hex_color(line.get_color())
        if best_sx is not None:
            return (best_sx, best_sy, best_scol, 'segment')

        return (xd, yd, None, None)
    except Exception:
        return (xd, yd, None, None)


class _InlineValueEdit(QLineEdit):
    """A QLineEdit that floats directly over a matplotlib chart label so a
    value can be typed in place instead of through a popup dialog. Commits
    on Enter or on losing focus (editingFinished, connected by the
    caller); Escape cancels via this signal rather than committing."""
    escapePressed = pyqtSignal()

    def keyPressEvent(self, event):
        if event.key() == _KEY_ESCAPE:
            self.escapePressed.emit()
            return
        super().keyPressEvent(event)


def _color_btn(hex_color: str, tooltip: str = 'Change colour') -> QPushButton:
    btn = QPushButton()
    btn.setFixedSize(22, 22)
    btn.setToolTip(tooltip)
    btn.setStyleSheet(
        f'background-color:{hex_color};border:1px solid #888;border-radius:2px;'
    )
    return btn


def _rm_btn(tip: str = 'Remove') -> QPushButton:
    b = QPushButton('×')
    b.setFixedSize(22, 22)
    b.setToolTip(tip)
    b.setStyleSheet('color:#E53935;font-weight:bold;font-size:13px;')
    return b


def _section_label(text: str, pixmap: QPixmap = None) -> QWidget:
    """Small bold sub-heading with an optional type badge — used to tell
    the Raster/Vector sections apart now that they share one scrollable
    list instead of separate tabs."""
    w = QWidget()
    h = QHBoxLayout(w)
    h.setContentsMargins(0, 0, 0, 0); h.setSpacing(4)
    if pixmap is not None:
        badge = QLabel(); badge.setPixmap(pixmap); badge.setFixedSize(14, 14)
        h.addWidget(badge)
    lbl = QLabel(text)
    lbl.setStyleSheet(_style.section_label_style())
    h.addWidget(lbl)
    h.addStretch()
    return w


def _color_pix(color: QColor, size: int = 14) -> QIcon:
    pix = QPixmap(size, size)
    pix.fill(color)
    return QIcon(pix)


def _raster_type_pix(size: int = 14) -> QPixmap:
    """Grid-cross pixmap used as raster-layer type badge."""
    pix = QPixmap(size, size)
    pix.fill(QColor('#546E7A'))
    p = QPainter(pix)
    p.setPen(QPen(QColor(255, 255, 255, 170), 1))
    mid = size // 2
    p.drawLine(mid, 1, mid, size - 1)
    p.drawLine(1, mid, size - 1, mid)
    p.end()
    return pix


def _prune_mid(name: str, max_len: int = 28) -> str:
    """Shorten a long label by removing the middle, keeping start and end."""
    if len(name) <= max_len:
        return name
    keep = (max_len - 1) // 2
    return name[:keep] + '…' + name[-(max_len - keep - 1):]


def _vector_type_pix(size: int = 14) -> QPixmap:
    """Diagonal-line pixmap used as vector-layer type badge."""
    pix = QPixmap(size, size)
    pix.fill(QColor('#2E7D32'))
    p = QPainter(pix)
    p.setPen(QPen(QColor(255, 255, 255, 200), 2))
    p.drawLine(2, size - 2, size - 2, 2)
    p.end()
    return pix


def _xsec_type_pix(size: int = 14) -> QPixmap:
    """Cross-hair pixmap used as cross-section tab badge."""
    pix = QPixmap(size, size)
    pix.fill(QColor('#00838F'))
    p = QPainter(pix)
    p.setPen(QPen(QColor(255, 255, 255, 200), 2))
    mid = size // 2
    p.drawLine(1, mid, size - 1, mid)
    p.drawLine(mid, 1, mid, size - 1)
    p.end()
    return pix


# ---------------------------------------------------------------------------
# Global Ctrl-key tracker (application-level event filter)
# ---------------------------------------------------------------------------

class _CtrlKeyTracker(QObject):
    """Tracks whether Ctrl is currently held via canvas-level key events."""
    def __init__(self, parent=None):
        super().__init__(parent)
        self.ctrl_held = False

    def eventFilter(self, obj, event):
        t = event.type()
        if t == _KEY_PRESS_TYPE and event.key() == _KEY_CTRL:
            self.ctrl_held = True
        elif t == _KEY_RELEASE_TYPE and event.key() == _KEY_CTRL:
            self.ctrl_held = False
        return False  # never consume events


# ---------------------------------------------------------------------------
# Multi-select checkable combo (used in Profile Windows "Data" selector)
# ---------------------------------------------------------------------------

class _CheckCombo(QComboBox):
    """Drop-down combo with per-item checkboxes for multi-column window assignment.

    Empty checked list → behaves as "All" (no filtering).
    """

    selectionChanged = pyqtSignal()

    def __init__(self, parent=None):
        super().__init__(parent)
        self._mdl = QStandardItemModel(self)
        self.setModel(self._mdl)
        self.setEditable(True)
        le = self.lineEdit()
        le.setReadOnly(True)
        le.setPlaceholderText('— All —')
        self._skip_hide = False
        self.view().pressed.connect(self._on_item_pressed)

    # ------------------------------------------------------------------
    def _on_item_pressed(self, index):
        item = self._mdl.itemFromIndex(index)
        if item is None:
            return
        item.setCheckState(
            _UNCHECKED if item.checkState() == _CHECKED else _CHECKED
        )
        self._refresh_text()
        self._skip_hide = True          # prevent popup closing on item click
        self.selectionChanged.emit()

    def hidePopup(self):
        if self._skip_hide:
            self._skip_hide = False
            return
        super().hidePopup()

    # ------------------------------------------------------------------
    def _refresh_text(self):
        checked = [
            self._mdl.item(i).text()
            for i in range(self._mdl.rowCount())
            if self._mdl.item(i) and self._mdl.item(i).checkState() == _CHECKED
        ]
        le = self.lineEdit()
        if not checked:
            le.setText('')
        elif len(checked) == 1:
            le.setText(checked[0])
        elif len(checked) == 2:
            le.setText(f'{checked[0]}, {checked[1]}')
        else:
            le.setText(f'{checked[0]}, +{len(checked) - 1} more')

    # ------------------------------------------------------------------
    def populate(self, col_names, keep_checked=None):
        """Rebuild items, preserving previously-checked columns."""
        keep = set(keep_checked or [])
        self._mdl.clear()
        for name in col_names:
            item = QStandardItem(name)
            item.setFlags(_ITEM_FLAGS)
            item.setCheckState(_CHECKED if name in keep else _UNCHECKED)
            item.setData(name, _USER_ROLE)
            self._mdl.appendRow(item)
        self._refresh_text()

    def checked_cols(self):
        """Return checked column names; empty list means show all."""
        return [
            self._mdl.item(i).data(_USER_ROLE)
            for i in range(self._mdl.rowCount())
            if self._mdl.item(i) and self._mdl.item(i).checkState() == _CHECKED
        ]

    def uncheck(self, col_name):
        """Programmatically uncheck an item by name. Returns True if it was checked."""
        for i in range(self._mdl.rowCount()):
            item = self._mdl.item(i)
            if item and item.data(_USER_ROLE) == col_name and item.checkState() == _CHECKED:
                item.setCheckState(_UNCHECKED)
                self._refresh_text()
                return True
        return False

    def check_all_except(self, exclude_set):
        """Switch from All-mode to explicit selection, excluding named columns."""
        changed = False
        for i in range(self._mdl.rowCount()):
            item = self._mdl.item(i)
            if item is None:
                continue
            want = _UNCHECKED if item.data(_USER_ROLE) in exclude_set else _CHECKED
            if item.checkState() != want:
                item.setCheckState(want)
                changed = True
        if changed:
            self._refresh_text()

    def wheelEvent(self, e):
        e.ignore()   # prevent accidental scroll changes


def _is_deleted(widget):
    """True if the underlying C++ object behind this PyQt-wrapped
    widget has already been destroyed. Calling almost any method on
    such a widget (isVisible(), sizeHint(), ...) is undefined behaviour
    — it has caused a hard Windows access violation here, not a
    catchable Python exception, so this must be checked BEFORE calling
    anything else on it, not wrapped in a try/except afterwards."""
    if widget is None:
        return False
    try:
        import sip
        return sip.isdeleted(widget)
    except Exception:
        return False


class FlowLayout(QLayout):
    """Left-to-right layout that wraps onto a new line when it runs out of
    horizontal space, instead of clipping content or forcing a horizontal
    scrollbar. Standard/well-known Qt layout pattern (Qt's own C++
    examples ship an equivalent 'flow layout'); this is a PyQt port of it.

    Used for rows in the Modify Terrain tab that hold several fixed-width
    controls (buttons, labelled spin boxes) side by side — a plain
    QHBoxLayout has nowhere to put that content when the dock narrows
    below the row's full width except clip it or scroll to it, neither of
    which lets the user actually SEE and use every control while keeping
    the dock narrow (to leave more room for the map canvas). Each child
    widget keeps its own real minimum size — this only changes how many
    fit on one line, never shrinks a control below what it actually
    needs.

    A dock teardown/reload can destroy a child widget out from under
    this layout while a pending resize/relayout event is still queued,
    and calling sizeHint()/minimumSize() on a QWidgetItem whose widget's
    C++ side is already gone is a hard access-violation crash, not a
    catchable exception. addItem() below hooks each widget's destroyed()
    signal so a torn-down item is dropped from self._items immediately
    (a plain Python list operation — no Qt call on the dying widget),
    and _is_visible() double-checks with _is_deleted() as a second line
    of defence before anything in this class calls another method on an
    item's widget."""

    def __init__(self, parent=None, margin=0, h_spacing=6, v_spacing=6):
        super().__init__(parent)
        self._h_spacing = h_spacing
        self._v_spacing = v_spacing
        self._items = []
        self.setContentsMargins(margin, margin, margin, margin)

    def addItem(self, item):
        self._items.append(item)
        w = item.widget()
        if w is not None:
            w.destroyed.connect(lambda _obj=None, _item=item: self._on_child_destroyed(_item))

    def _on_child_destroyed(self, item):
        try:
            self._items.remove(item)
        except ValueError:
            pass

    def horizontalSpacing(self):
        return self._h_spacing

    def verticalSpacing(self):
        return self._v_spacing

    def count(self):
        return len(self._items)

    def itemAt(self, index):
        return self._items[index] if 0 <= index < len(self._items) else None

    def takeAt(self, index):
        return self._items.pop(index) if 0 <= index < len(self._items) else None

    def expandingDirections(self):
        try:
            return Qt.Orientations(0)
        except Exception:
            return Qt.Orientation(0)  # type: ignore[attr-defined]

    def hasHeightForWidth(self):
        return True

    def heightForWidth(self, width):
        return self._do_layout(QRect(0, 0, width, 0), test_only=True)

    def setGeometry(self, rect):
        super().setGeometry(rect)
        self._do_layout(rect, test_only=False)

    def sizeHint(self):
        return self.minimumSize()

    @staticmethod
    def _is_visible(item):
        # Qt's own layouts automatically skip hidden child widgets when
        # computing geometry (a hidden widget takes no space) — a custom
        # QLayout has to do this explicitly. This matters here: several
        # rows converted to FlowLayout are SHARED across tabs and hide
        # different buttons per tab (see _on_tab_changed) — without this
        # check, a hidden button would still occupy a wrap slot and leave
        # a phantom gap, or throw off wrapping for the buttons that ARE
        # visible.
        #
        # isHidden(), NOT isVisible(): isVisible() is also False for a
        # widget that's merely not on-screen because it sits on a
        # QTabWidget page that isn't current yet — nothing here ever
        # explicitly hid it. That falsely zeroed out this row's size the
        # very first time it was laid out (while its tab was still
        # inactive), and since nothing forces a relayout just because
        # the tab later became current (only a real resize would),
        # it stayed collapsed permanently — e.g. Embankment Surface's
        # Right Half action row (and the space it was sharing with the
        # section rows above it) reading as entirely blank. isHidden()
        # only reflects an explicit hide()/setVisible(False) on THIS
        # widget, which is what the shared-row use case above actually
        # needs.
        w = item.widget()
        if w is not None and _is_deleted(w):
            return False
        return w is None or not w.isHidden()

    def minimumSize(self):
        size = QSize()
        for item in self._items:
            if not self._is_visible(item):
                continue
            size = size.expandedTo(item.minimumSize())
        m = self.contentsMargins()
        size += QSize(m.left() + m.right(), m.top() + m.bottom())
        return size

    def _do_layout(self, rect, test_only):
        m = self.contentsMargins()
        effective = rect.adjusted(m.left(), m.top(), -m.right(), -m.bottom())
        x, y = effective.x(), effective.y()
        line_height = 0
        for item in self._items:
            if not self._is_visible(item):
                continue
            hint = item.sizeHint()
            next_x = x + hint.width() + self._h_spacing
            if next_x - self._h_spacing > effective.right() and line_height > 0:
                x = effective.x()
                y = y + line_height + self._v_spacing
                next_x = x + hint.width() + self._h_spacing
                line_height = 0
            if not test_only:
                item.setGeometry(QRect(QPoint(x, y), hint))
            x = next_x
            line_height = max(line_height, hint.height())
        return y + line_height - rect.y() + m.bottom()


def _utm_crs_for_point(lon, lat):
    """EPSG code for the UTM zone containing (lon, lat) — WGS84-based
    (326xx north / 327xx south); used only to suggest a sensible target
    CRS to the user, who still does the actual reprojection themselves."""
    zone = int((lon + 180.0) / 6.0) % 60 + 1
    epsg = (32600 if lat >= 0 else 32700) + zone
    return QgsCoordinateReferenceSystem(f'EPSG:{epsg}')


def _check_raster_layers_geographic(parent, raster_entries):
    """Returns True (after showing a blocking error) if any raster layer
    in `raster_entries` is itself in a Geographic CRS (e.g. an SRTM DEM
    left in WGS84) — this tool needs every raster/vector layer in a
    Projected Metric CRS to measure distances and sample correctly, so
    rather than silently reprojecting on the fly, it tells the user
    which layer(s) need fixing and suggests the UTM zone that fits."""
    geographic_layers = [rl for rl, _col in raster_entries if rl.crs().isGeographic()]
    if not geographic_layers:
        return False

    lines = []
    for rl in geographic_layers:
        crs = rl.crs()
        centroid = rl.extent().center()
        utm_crs = _utm_crs_for_point(centroid.x(), centroid.y())
        suggestion = (f'{utm_crs.authid()} ({utm_crs.description()})'
                      if utm_crs.isValid() else 'a Projected Metric CRS for your area')
        lines.append(f"• '{rl.name()}' — {crs.authid() or crs.description()} "
                      f'(degrees). Suggested target CRS: {suggestion}.')

    QMessageBox.critical(parent, 'Advanced Profile Tool — Geographic Raster Layer',
        'The following raster layer(s) are in a Geographic CRS (degrees), '
        'not a Projected Metric CRS — chainage, length and sampling need a '
        'metric CRS to be correct:\n\n' + '\n\n'.join(lines) +
        '\n\nReproject the DEM first, then reload it into this tool:\n'
        'QGIS menu: Raster → Projections → Warp (Reproject)…\n'
        '(or Processing Toolbox → "Warp (reproject)"), setting '
        'Target CRS to the suggested EPSG code above.')
    return True


# ---------------------------------------------------------------------------
# Dock widget
# ---------------------------------------------------------------------------

class NormalProfileDock(QDockWidget):

    def __init__(self, iface, parent=None):
        super().__init__('Advanced Profile Tool', parent)
        self.iface  = iface
        self.canvas = iface.mapCanvas()

        # Profile state
        self.profile_geom        = None
        self._perm_band          = None
        self._map_line_color     = QColor(57, 255, 20)   # profile map rubber band colour
        self._map_line_width     = 3      # profile map rubber band width (px)
        self._map_line_opacity   = 255    # 0-255
        self._prev_tool          = None
        self._extracting         = False
        self._cursor_lines       = []     # one axvline per active profile window
        self._cc_hlines          = []     # one axhline per active profile window
        self._xsec_hline         = None
        self._xsec_fill_data     = []     # [{z_w, col_str, hatch, valid}] per layer
        self._xsec_fill_cols     = []     # live PolyCollection objects (removed on next hover)
        self._xsec_xs_w          = None   # chainage array in window (for fill redraw)
        self._xsec_z_top         = None   # rectangle ceiling (clamp cap for dynamic fill)
        self._xsec_curves_store  = {}     # {col: (elevs, areas, color)} for area interpolation
        self._xsec_area_text     = None   # floating Text artist in stage-area panel
        self._check_levels       = []     # user-defined static check level elevations
        self._profile_chainages  = []
        self._profile_data_store = {}
        self._plot_cols_per_ax   = {}   # {axis_index: [col_name, ...]} in plot order
        self._last_col_meta      = {}   # col_meta from the most recent _plot() call
        self._legend_inline_editor    = None  # _InlineValueEdit floating over a legend label, or None
        self._legend_inline_commit_fn = None
        self._pan_press_px       = None
        self._pan_xlim0          = None
        self._pan_ylim0          = None
        self._pan_transform      = None

        # Sketch tool state
        self._sketch_mode       = None    # 'pen' | 'line' | 'arrow' | 'text' | 'rect' | None
        self._sketch_color      = '#E53935'
        self._sketch_objects    = []      # all sketch artists, for bulk clear
        self._sketch_press_data = None    # (xdata, ydata) at mouse-press
        self._sketch_current    = None    # in-progress artist tuple (varies by mode)
        self._sketch_pen_pts    = ([], [])
        self._sketch_pressed    = False
        self._pen_poly_mode     = False   # True while Ctrl+pen polyline is active
        self._pen_poly_pts      = ([], []) # committed anchor points
        self._pen_poly_art      = None    # the polyline artist
        self._ctrl_tracker      = _CtrlKeyTracker(self)  # installed on canvas after canvas is built
        self._level_snap_art    = None    # temporary snap-indicator for level tool
        self._sketch_btns        = {}      # {mode: QPushButton}
        self._sketch_color_btn   = None    # active-color swatch
        self._sketch_drag_info   = None    # {obj, type, ...} set by 'move' press handler
        self._sketch_lw             = 2.0     # line width (pt)
        self._sketch_ls             = '-'     # line style: '-' '--' ':' '-.'
        self._sketch_lw_spin        = None    # widget ref
        self._sketch_ls_combo       = None    # widget ref
        self._sketch_pending_specs  = None    # saved across _rebuild_figure + _refresh_plot
        self._ch_cursors          = []   # [{'chainage': float, 'ax_idx': int, 'name': str}, ...]
        self._ch_cursor_artists   = []   # [list_of_artists_per_cursor, ...] parallel list
        self._ch_cursor_map_bands = []   # QgsRubberBand markers on the map canvas
        self._ch_cursor_annotations = [] # QgsTextAnnotation name labels on map canvas
        self._profile_markers      = []   # [{'chainage': float, 'point': QgsPointXY, 'name': str}, ...]
        self._profile_marker_artists = []  # matplotlib artists on the profile plot, one per marker
        self._profile_marker_bands = []   # QgsVertexMarker on the map canvas, one per marker
        self._xs_dialogs          = []   # open XSectionDialog instances for cut/fill sync
        self._color_idx          = 0
        self._has_xsec_plot      = False
        self._xsec_dd            = None

        self._active_tab = 0   # 0 = Profile (raster+vector merged); see _on_tab_changed for the rest

        # Raster rows (manual, like vector rows)
        self._raster_rows = []

        # Vector rows
        self._vector_rows = []


        # Extra profile axes for split-window mode (populated by _rebuild_figure)
        self._extra_axes = []
        # Profile-window configs (populated by _build_ui)
        self._win_cfgs = []

        self.ax_xsec = None

        # ---- Network Profile (pipe chain) state --------------------------
        self._nwk_chain          = []     # ordered list of pipe dicts, US -> DS
        self._nwk_insert_ends    = []     # parallel stack: 'end'/'start' per click, for Undo
        self._nwk_perm_band      = None   # QgsRubberBand showing the built chain
        self._nwk_map_tool       = PipeChainTool(self.canvas)
        self._nwk_raster_rows    = []      # ground-overlay raster rows (own list —
        self._nwk_vector_rows    = []      # kept separate from the Layer Profile tab's own
        self._nwk_manhole_artists = []     # matplotlib artists drawn on top of _plot()
        self._nwk_pipe_artists    = []     # ditto, for the pipe barrel/labels
        self._nwk_manhole_info    = []
        self._nwk_flow_arrow_layer    = None  # auto-built flow-direction arrow layer
        self._nwk_flow_watched_layers = []    # pipe/node layers currently wired for live-edit refresh
        # One flag per label category (not one blanket on/off) — toggled from
        # a small row under the chart, only shown on the Network Profile tab;
        # see _build_nwk_label_toggle_row(). Kept as separate flags, not a
        # dict, since each is checked directly in a hot per-artist draw loop.
        self._nwk_show_slope    = True   # pipe slope %
        self._nwk_show_diameter = True   # pipe diameter (mm) + ⌀
        self._nwk_show_dti      = True   # manhole Depth To Invert
        self._nwk_show_id       = True   # manhole/node ID

        # Ghost profile: other pipes joining a manhole ALONG the chain from
        # a different direction (not part of the chain itself). Manholes
        # that have one are highlighted (hatched) on the chart; clicking
        # one shows/hides its own ghost — only ever one at a time, per the
        # explicit request that many-at-once looked cluttered.
        self._nwk_ghost_depth      = 2      # pipes upstream to trace, once selected
        self._nwk_ghost_candidates = []      # [(node_id, chainage), ...] this build
        self._nwk_selected_ghost_manhole = None   # (node_id, chainage) or None
        self._nwk_ghost_map_band = None   # QgsRubberBand: square marker on the selected manhole
        self._nwk_ghost_pipe_band = None  # QgsRubberBand: the currently-shown ghost pipe(s), cyan
        # A junction can have more than one other pipe joining it (a real
        # fork) — only ONE is ever drawn at a time (same "avoid clutter"
        # reasoning as showing only one manhole's ghost at all), and this
        # picks WHICH of them, stepped one at a time via the 'branch'
        # spinner rather than shown all together.
        self._nwk_ghost_branch_index = 0
        self._nwk_map_tool.pipe_clicked.connect(self._on_pipe_clicked)
        self._nwk_map_tool.chain_finished.connect(self._on_nwk_chain_finished)

        self._hover_band = QgsRubberBand(self.canvas, _POINT_GEOM)
        self._hover_band.setColor(QColor(211, 47, 47, 230))
        self._hover_band.setIcon(_ICON_CIRCLE)
        self._hover_band.setIconSize(14)

        self._map_tool = ProfileLineTool(self.canvas)
        self._map_tool.line_completed.connect(self._on_line_captured)
        self._map_tool.vertex_added.connect(self._on_live_update)

        self._build_ui()
        self.visibilityChanged.connect(self._on_visibility_changed)

        # Pipe/Node layer combos can already show a layer right after the UI
        # is built (QgsMapLayerComboBox auto-selects the first matching
        # layer in the project), which may or may not fire layerChanged
        # depending on timing — build once explicitly so flow arrows show
        # up immediately rather than only after the user touches a dropdown.
        self._rewire_flow_arrow_watch()

    # ------------------------------------------------------------------ colour

    def _next_color(self) -> str:
        c = _CHART_COLORS[self._color_idx % len(_CHART_COLORS)]
        self._color_idx += 1
        return c

    # ------------------------------------------------------------------ raster rows

    def _add_raster_row(self, rows_list=None, layout=None,
                         on_data_change=None, on_style_change=None):
        """Builds one raster-layer row. Defaults reproduce the original
        Profile-tab behaviour exactly; rows_list/layout/callbacks can be
        overridden so this widget-building code can be reused by another
        tab's own independent row list without duplicating it."""
        rows_list       = self._raster_rows if rows_list is None else rows_list
        layout          = self._raster_layout if layout is None else layout
        on_data_change  = self._trigger_update if on_data_change is None else on_data_change
        on_style_change = self._refresh_plot if on_style_change is None else on_style_change

        row = {'_col': None, 'legend_label': None}
        frame = QFrame()
        frame.setStyleSheet(
            'QFrame{border:1px solid #BDBDBD;border-radius:3px;margin-top:2px;}'
        )
        fl = QHBoxLayout(frame)
        fl.setContentsMargins(4, 3, 4, 3); fl.setSpacing(3)

        tog = QCheckBox(); tog.setChecked(True)
        tog.stateChanged.connect(on_style_change)

        badge = QLabel()
        badge.setPixmap(_raster_type_pix(14))
        badge.setFixedSize(16, 16)
        badge.setToolTip('Raster layer')

        lc = QgsMapLayerComboBox()
        lc.setFilters(_RASTER_FILTER)
        lc.setAllowEmptyLayer(True)
        lc.setCurrentIndex(0)
        lc.layerChanged.connect(lambda lyr: (self._warn_if_layer_geographic(lyr), on_data_change()))
        lc.wheelEvent = lambda e: e.ignore()

        ls_combo = QComboBox()
        ls_combo.setFixedWidth(88)
        for code, label in _LINESTYLES:
            ls_combo.addItem(label, code)
        ls_combo.currentIndexChanged.connect(on_style_change)
        ls_combo.wheelEvent = lambda e: e.ignore()

        hex_c = self._next_color()
        row['color'] = QColor(hex_c)
        c_btn = _color_btn(hex_c)
        c_btn.clicked.connect(lambda: self._pick_raster_color(row, on_style_change))

        lw_spin = QDoubleSpinBox()
        lw_spin.setRange(0.5, 5.0); lw_spin.setValue(1.5); lw_spin.setSingleStep(0.5)
        lw_spin.setDecimals(1); lw_spin.setFixedWidth(48)
        lw_spin.setToolTip('Line width')
        lw_spin.valueChanged.connect(on_style_change)

        al_spin = QSpinBox()
        al_spin.setRange(10, 100); al_spin.setValue(100); al_spin.setSuffix('%')
        al_spin.setFixedWidth(52)
        al_spin.setToolTip('Opacity')
        al_spin.valueChanged.connect(on_style_change)

        rm = _rm_btn('Remove raster layer')
        rm.clicked.connect(lambda: self._remove_raster_row(row, rows_list, on_data_change))

        fl.addWidget(tog); fl.addWidget(badge); fl.addWidget(lc, 1)
        fl.addWidget(ls_combo); fl.addWidget(lw_spin); fl.addWidget(al_spin)
        fl.addWidget(c_btn); fl.addWidget(rm)

        row.update({'widget': frame, 'toggle': tog,
                    'layer_combo': lc, 'ls_combo': ls_combo, 'color_btn': c_btn,
                    'lw_spin': lw_spin, 'al_spin': al_spin})
        layout.insertWidget(layout.count() - 1, frame)
        rows_list.append(row)

    def _remove_raster_row(self, row, rows_list=None, on_change=None):
        rows_list = self._raster_rows if rows_list is None else rows_list
        on_change = self._trigger_update if on_change is None else on_change
        rows_list.remove(row)
        row['widget'].setParent(None); row['widget'].deleteLater()
        on_change()

    def _pick_raster_color(self, row, on_change=None):
        on_change = self._refresh_plot if on_change is None else on_change
        c = QColorDialog.getColor(row['color'], self)
        if c.isValid():
            row['color'] = c
            row['color_btn'].setStyleSheet(
                f'background-color:{c.name()};border:1px solid #888;border-radius:2px;'
            )
            on_change()

    # ------------------------------------------------------------------ profile windows

    def _n_active_wins(self):
        count = 1
        for cfg in (self._win_cfgs[1:] if len(self._win_cfgs) > 1 else []):
            if cfg['enabled_cb'].isChecked():
                count += 1
        return min(count, 3)

    def _on_win_enable_changed(self):
        for i, cfg in enumerate(self._win_cfgs):
            if i == 0:
                continue
            win_on = cfg['enabled_cb'].isChecked()
            auto   = cfg['auto_cb'].isChecked()
            cfg['auto_cb'].setEnabled(win_on)
            cfg['ymin'].setEnabled(win_on and not auto)
            cfg['ymax'].setEnabled(win_on and not auto)
        if MATPLOTLIB_AVAILABLE:
            self._rebuild_figure(self._has_xsec_plot)
            self._refresh_plot()

    def _on_win_auto_changed(self, i):
        cfg    = self._win_cfgs[i]
        win_on = (i == 0) or cfg['enabled_cb'].isChecked()
        auto   = cfg['auto_cb'].isChecked()
        cfg['ymin'].setEnabled(win_on and not auto)
        cfg['ymax'].setEnabled(win_on and not auto)
        self._refresh_plot()

    def _on_win_col_changed(self, src_i):
        """When columns are checked in window src_i, remove them from all other windows.
        If another window is in All-mode (nothing checked), switch it to explicit mode
        keeping everything except the claimed columns."""
        if getattr(self, '_win_col_updating', False):
            return
        self._win_col_updating = True
        try:
            claimed = set(self._win_cfgs[src_i]['col_combo'].checked_cols())
            if not claimed:
                # Source unchecked everything — went back to All-mode, nothing to claim
                return
            for j, cfg in enumerate(self._win_cfgs):
                if j == src_i:
                    continue
                combo = cfg['col_combo']
                if not combo.checked_cols():
                    # Window is in All-mode: switch to explicit, exclude claimed cols
                    combo.check_all_except(claimed)
                else:
                    for col in claimed:
                        combo.uncheck(col)
        finally:
            self._win_col_updating = False
        self._refresh_plot()

    def _on_tab_changed(self, idx):
        self._active_tab = idx
        is_network = (idx == _TAB_NETWORK)
        # Clear all profile state — the tab starts fresh.
        self.profile_geom = None
        if self._perm_band:
            try:
                self.canvas.scene().removeItem(self._perm_band)
            except Exception:
                pass
            self._perm_band = None
        if self.canvas.mapTool() is self._map_tool:
            self.canvas.unsetMapTool(self._map_tool)
        self._map_tool.reset()
        self.btn_draw.setChecked(False)
        # Leaving (or re-entering) Network Profile: stop its own map tool
        # and drop whatever chain was built, same "fresh start per tab"
        # convention as Layer Profile's own line/state above. Unset the
        # map tool directly (rather than via _toggle_nwk_pipe_tool(False),
        # which would also restore self._prev_tool onto the canvas even
        # when the pipe tool was never the active one) — same reasoning
        # the Layer Profile line above already follows for self._map_tool.
        if self.canvas.mapTool() is self._nwk_map_tool:
            self.canvas.unsetMapTool(self._nwk_map_tool)
        self.btn_nwk_click.setChecked(False)
        self._clear_nwk_chain(refresh=False)
        # Any open Cross-Section popup (XSectionDialog) owns its own map
        # rubber band/hover dot, cleaned up only in its own closeEvent — so
        # close them all on a tab switch rather than leaving one orphaned
        # on top of everything.
        self._close_all_xs_dialogs()
        self._profile_chainages  = []
        self._profile_data_store = {}
        self._ch_cursors         = []
        self._ch_cursor_artists  = []
        self._clear_cursor_map_points()
        self._profile_markers        = []
        self._profile_marker_artists = []
        self._clear_marker_map_points()
        self.lbl_line.setText('Profile line: not drawn')
        self.lbl_line.setStyleSheet('color:gray;font-style:italic;font-size:11px;')
        self.lbl_status.setText('')
        self.progress.setRange(0, 100)
        self.progress.setValue(0)
        self._hide_hover()
        if MATPLOTLIB_AVAILABLE:
            self._cursor_lines = []
            self._cc_hlines    = []
            self._xsec_hline   = None
            self._nwk_manhole_artists = []
            self._nwk_pipe_artists    = []
            self._reset_axes()
            self.canvas_plot.draw()
        if self.btn_save_png is not None:
            self.btn_save_png.setEnabled(False)
        for combo in (self.cutfill_y1, self.cutfill_y2):
            combo.blockSignals(True)
            combo.clear()
            combo.blockSignals(False)

        # ---- tab-specific widget visibility -------------------------------
        # 'Draw Line'/'From layer'/map-line-style controls only make sense
        # for the Layer Profile tab; Network Profile has its own pipe/node
        # layer pickers and 'Click Pipes' tool instead. 'Clear'/'Refresh'/
        # 'Chart' and the Sampling Interval field stay shared by both.
        self._line_controls_widget.setVisible(not is_network)
        self._nwk_controls_widget.setVisible(is_network)
        self.btn_draw.setVisible(not is_network)
        self.btn_nwk_click.setVisible(is_network)
        self.btn_nwk_undo.setVisible(is_network)
        self.btn_nwk_clear.setVisible(is_network)
        self.btn_clear.setVisible(not is_network)
        for w in self._map_line_style_widgets:
            w.setVisible(not is_network)
        if hasattr(self, '_nwk_label_row'):
            self._nwk_label_row.setVisible(is_network)
        if hasattr(self, '_nwk_ghost_row'):
            self._nwk_ghost_row.setVisible(is_network)

    # ------------------------------------------------------------------ UI build

    def _build_ui(self):
        root = QWidget()
        root.setMinimumWidth(320)
        root.setStyleSheet(_style.WIDGET_STYLE)
        self.setWidget(root)

        dock_v = QVBoxLayout(root)
        dock_v.setContentsMargins(0, 0, 0, 0)
        dock_v.setSpacing(0)

        icon_path = os.path.join(os.path.dirname(__file__), 'icon.svg')
        dock_v.addWidget(_style.build_header_bar('Advanced Profile Tool', icon_path))

        body = QWidget()
        dock_v.addWidget(body, 1)

        outer = QVBoxLayout(body)
        outer.setContentsMargins(6, 6, 6, 6)
        outer.setSpacing(4)

        # ---- Scrollable top section (layers + cross-section) -------------
        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setFrameShape(_NO_FRAME)
        sc_root = QWidget()
        sc = QVBoxLayout(sc_root)
        sc.setContentsMargins(2, 2, 2, 2)
        sc.setSpacing(4)
        scroll.setWidget(sc_root)
        outer.addWidget(scroll, stretch=1)   # takes all available vertical space

        # ---- Top-level tabs (Profile / 1D Profile) -----------------------
        tabs = QTabWidget()
        tabs.setStyleSheet(_style.TAB_STYLE)

        # Profile tab — raster AND vector layers together, one scrollable
        # list (previously two separate Raster/Vector tabs — merged so a
        # profile can freely mix LiDAR/DEM rasters with vector layers).
        profile_tab = QWidget()
        pt_outer_l  = QVBoxLayout(profile_tab)
        pt_outer_l.setContentsMargins(0, 0, 0, 0)
        pt_sc = QScrollArea(); pt_sc.setWidgetResizable(True)
        pt_sc.setFrameShape(_NO_FRAME)
        pt_inner = QWidget()
        pt_l = QVBoxLayout(pt_inner)
        pt_l.setContentsMargins(4, 6, 4, 4); pt_l.setSpacing(3)

        pt_l.addWidget(_section_label('Raster Layers', _raster_type_pix(12)))
        self._raster_layout = QVBoxLayout()
        self._raster_layout.setSpacing(3)
        add_r = QPushButton('+ Add Raster Layer')
        add_r.setStyleSheet('color:#2196F3;font-size:11px;border:none;padding:2px;')
        add_r.clicked.connect(lambda: self._add_raster_row())
        self._raster_layout.addWidget(add_r)
        pt_l.addLayout(self._raster_layout)

        pt_l.addSpacing(6)
        pt_l.addWidget(_section_label('Vector Layers', _vector_type_pix(12)))
        self._vector_layout = QVBoxLayout()
        self._vector_layout.setSpacing(4)
        add_v = QPushButton('+ Add Vector Layer')
        add_v.setStyleSheet('color:#43A047;font-size:11px;border:none;padding:2px;')
        add_v.clicked.connect(lambda: self._add_vector_row())
        self._vector_layout.addWidget(add_v)
        pt_l.addLayout(self._vector_layout)

        pt_l.addStretch()
        pt_sc.setWidget(pt_inner)
        pt_outer_l.addWidget(pt_sc)
        tabs.addTab(profile_tab, QIcon(QPixmap(_raster_type_pix(12))), 'Layer Profile')

        tabs.addTab(self._build_1d_profile_tab(), 'Network Profile')

        # ---- X-Section tab removed — hidden stubs keep internal references valid
        self.xsec_cb       = QCheckBox()   # always unchecked; xsec never activates
        self.conveyance_cb = QCheckBox()
        self.cutfill_y1    = QComboBox();  self.cutfill_y1.wheelEvent  = lambda e: e.ignore()
        self.cutfill_y2    = QComboBox();  self.cutfill_y2.wheelEvent  = lambda e: e.ignore()
        self.xsec_widget   = QWidget()
        self.xsec_cc       = QDoubleSpinBox(); self.xsec_cc.setValue(15.0)
        self.xsec_from     = QDoubleSpinBox(); self.xsec_from.setValue(0.0)
        self.xsec_to       = QDoubleSpinBox(); self.xsec_to.setValue(100.0)
        self.lbl_dd        = QLabel()
        self.check_level_spin = QDoubleSpinBox()
        self.check_level_list = QListWidget()

        tabs.setMinimumHeight(160)
        self._tabs = tabs
        tabs.currentChanged.connect(self._on_tab_changed)
        sc.addWidget(tabs, 1)   # stretch=1 — the layer list gets all extra
                                # vertical space; Profile Windows below stays
                                # at its own compact (tabbed) natural height.

        # ---- Profile Windows — one small tab per window instead of all
        # three stacked at once (rarely all used together, and stacking
        # them was the single biggest space cost in this dock). -----------
        win_tabs = QTabWidget()
        self._win_tabs_widget = win_tabs
        win_tabs.setStyleSheet(_style.SUBTAB_STYLE)
        self.pw = win_tabs

        _default_win_names = ['Elevation [masl]', 'Depth [m]', 'Velocity [m/s]']

        self._win_cfgs = []
        for i in range(3):
            page = QWidget()
            pw_l = QVBoxLayout(page)
            pw_l.setContentsMargins(6, 6, 6, 6)
            pw_l.setSpacing(3)

            row = QHBoxLayout()
            en_cb = QCheckBox('Enabled')
            en_cb.setChecked(i == 0)
            if i == 0:
                en_cb.setEnabled(False)
            else:
                en_cb.stateChanged.connect(self._on_win_enable_changed)

            auto_cb = QCheckBox('Auto')
            auto_cb.setChecked(True)
            auto_cb.setEnabled(i == 0)
            auto_cb.stateChanged.connect(lambda _state, idx=i: self._on_win_auto_changed(idx))

            legend_cb = QCheckBox('Legend')
            legend_cb.setChecked(True)
            legend_cb.setToolTip('Show/hide the legend for this window')
            legend_cb.stateChanged.connect(self._refresh_plot)

            freeze_cb = QCheckBox('Freeze')
            freeze_cb.setChecked(False)
            freeze_cb.setToolTip(
                'Stop the legend showing live hover values for this window,\n'
                'so its entries hold still and can be double-clicked to rename.'
            )

            ymin_sp = QDoubleSpinBox()
            ymin_sp.setRange(-9999999, 9999999)
            ymin_sp.setValue(0.0); ymin_sp.setDecimals(2)
            ymin_sp.setFixedWidth(72); ymin_sp.setEnabled(False)
            ymin_sp.valueChanged.connect(self._refresh_plot)

            ymax_sp = QDoubleSpinBox()
            ymax_sp.setRange(-9999999, 9999999)
            ymax_sp.setValue(100.0); ymax_sp.setDecimals(2)
            ymax_sp.setFixedWidth(72); ymax_sp.setEnabled(False)
            ymax_sp.valueChanged.connect(self._refresh_plot)

            row.addWidget(en_cb)
            row.addWidget(auto_cb)
            row.addWidget(legend_cb)
            row.addWidget(freeze_cb)
            row.addWidget(QLabel('Y:')); row.addWidget(ymin_sp)
            row.addWidget(QLabel('–')); row.addWidget(ymax_sp)
            row.addStretch()
            pw_l.addLayout(row)

            # Name (used as Y-axis label) + Data assignment, same row
            row_nd = QHBoxLayout()
            row_nd.addWidget(QLabel('Name:'))
            name_edit = QLineEdit(_default_win_names[i])
            name_edit.setPlaceholderText('Y-axis label')
            name_edit.setFixedHeight(22)
            name_edit.textChanged.connect(self._refresh_plot)
            row_nd.addWidget(name_edit, 1)
            pw_l.addLayout(row_nd)

            row2 = QHBoxLayout()
            row2.addWidget(QLabel('Data:'))
            col_combo = _CheckCombo()
            col_combo.setToolTip('Check columns to show in this window; nothing checked = All')
            col_combo.selectionChanged.connect(lambda _idx=i: self._on_win_col_changed(_idx))
            row2.addWidget(col_combo, 1)
            pw_l.addLayout(row2)

            # Per-window difference shading — renamed from 'Cut/fill' since
            # that term didn't mean much outside earthworks; this is just
            # Y2 minus Y1, shaded red where positive / blue where negative.
            row_cf = QHBoxLayout()
            cf_cb = QCheckBox('Show Difference (Y2-Y1)')
            cf_cb.stateChanged.connect(self._refresh_plot)
            row_cf.addWidget(cf_cb)
            pw_l.addLayout(row_cf)
            row_cf2 = QHBoxLayout()
            row_cf2.addWidget(QLabel('Y1:'))
            cf_y1 = QComboBox(); cf_y1.wheelEvent = lambda e: e.ignore()
            cf_y1.currentIndexChanged.connect(self._refresh_plot)
            row_cf2.addWidget(cf_y1, 1)
            row_cf2.addWidget(QLabel('Y2:'))
            cf_y2 = QComboBox(); cf_y2.wheelEvent = lambda e: e.ignore()
            cf_y2.currentIndexChanged.connect(self._refresh_plot)
            row_cf2.addWidget(cf_y2, 1)
            pw_l.addLayout(row_cf2)
            pw_l.addStretch()

            win_tabs.addTab(page, f'Win {i + 1}')

            self._win_cfgs.append({
                'enabled_cb': en_cb, 'auto_cb': auto_cb,
                'legend_cb':  legend_cb,
                'freeze_cb':  freeze_cb,
                'ymin': ymin_sp,    'ymax': ymax_sp,
                'name_edit': name_edit,
                'col_combo': col_combo,
                'cutfill_cb': cf_cb,
                'cf_y1':      cf_y1,
                'cf_y2':      cf_y2,
            })

        sc.addWidget(win_tabs)

        # ---- Shared action row — Draw/Click-Pipes + Refresh + Chart + Clear,
        # all in one row. Tab-specific buttons are toggled by visibility in
        # _on_tab_changed rather than living in separate per-tab rows, per
        # the user's explicit request to stop this taking so much vertical
        # space. Order matches what was asked for on the Profile tab: Draw,
        # Refresh, Chart, Clear. Labelled 'Refresh' rather than 'Run' so it
        # isn't mistaken for running a hydraulic/hydrologic model. ---------
        self.btn_draw = QPushButton('Draw Line')
        self.btn_draw.setCheckable(True)
        self.btn_draw.setToolTip(
            'Draw Profile Line.\nLeft-click to add vertices.\n'
            'Right-click or double-click to finish.\n'
            'Ctrl+Z to undo the last vertex.'
        )
        self.btn_draw.setStyleSheet(_style.SECONDARY_BUTTON_STYLE)
        self.btn_draw.clicked.connect(self._toggle_digitizing)
        self.btn_clear = QPushButton('Clear')
        self.btn_clear.setFixedWidth(50)
        self.btn_clear.setStyleSheet(_style.SECONDARY_BUTTON_STYLE)
        self.btn_clear.clicked.connect(self._clear_line)

        nwk_btns = self._build_nwk_action_buttons()

        self.btn_run = QPushButton('Refresh')
        self.btn_run.setToolTip(
            'Refresh Profile — re-extracts the profile from the current layers.\n'
            'This does not run any hydraulic/hydrologic model.'
        )
        self.btn_run.setStyleSheet(_style.PRIMARY_BUTTON_STYLE)
        self.btn_run.clicked.connect(self._run)

        self.btn_open_chart = QPushButton('Chart')
        self.btn_open_chart.setToolTip('Show / Hide Chart')
        self.btn_open_chart.setStyleSheet(_style.SECONDARY_BUTTON_STYLE)
        self.btn_open_chart.clicked.connect(self._on_open_chart)

        # FlowLayout — wraps onto a second line if the dock is narrowed,
        # keeping every button reachable without shrinking or clipping.
        action_row = FlowLayout(h_spacing=4, v_spacing=4)
        for btn in (self.btn_draw, nwk_btns[0], nwk_btns[1],
                    self.btn_run, self.btn_open_chart,
                    self.btn_clear, nwk_btns[2]):
            action_row.addWidget(btn)
        outer.addLayout(action_row)
        self.btn_save_png = None  # created in _setup_chart_dock

        # ---- Layer-based profile line selection (Profile tab only) ------
        ll = QHBoxLayout()
        ll.setSpacing(4)
        ll.addWidget(QLabel('From layer:'))
        self._line_layer_combo = QgsMapLayerComboBox()
        self._line_layer_combo.setFilters(_LINE_FILTER)
        self._line_layer_combo.setAllowEmptyLayer(True)
        self._line_layer_combo.setCurrentIndex(0)
        self._line_layer_combo.setToolTip(
            'Select a line layer containing the profile alignment.\n'
            'The layer should have a single line feature (or only the first\n'
            'feature will be used).'
        )
        self._line_layer_combo.wheelEvent = lambda e: e.ignore()
        ll.addWidget(self._line_layer_combo, 1)
        btn_use_layer = QPushButton('Use')
        btn_use_layer.setFixedWidth(42)
        btn_use_layer.setToolTip('Load the line from the selected layer as the profile line')
        btn_use_layer.setStyleSheet(_style.SECONDARY_BUTTON_STYLE)
        btn_use_layer.clicked.connect(self._use_line_layer)
        ll.addWidget(btn_use_layer)

        self.lbl_line = QLabel('Profile line: not drawn')
        self.lbl_line.setStyleSheet('color:gray;font-style:italic;font-size:11px;')

        self._line_controls_widget = QWidget()
        _lcw = QVBoxLayout(self._line_controls_widget)
        _lcw.setContentsMargins(0, 0, 0, 0); _lcw.setSpacing(4)
        _lcw.addLayout(ll)
        _lcw.addWidget(self.lbl_line)
        outer.addWidget(self._line_controls_widget)

        # ---- Network Profile status (outside scroll) — hidden until that
        # tab is active (see _on_tab_changed) ------------------------------
        self._nwk_controls_widget = self._build_nwk_status_widget()
        outer.addWidget(self._nwk_controls_widget)
        self._nwk_controls_widget.setVisible(False)

        # ---- Map line style + Sampling Interval, one row. Map line style
        # only affects the Profile tab's drawn/selected line; Sampling
        # Interval (raster/vector point-sampling) stays visible regardless
        # of which map-line widgets show. ---------------------------------
        style_row = QHBoxLayout()
        style_row.setSpacing(4)
        self._map_line_style_widgets = []

        def _ml(label_text, widget):
            lbl = QLabel(label_text)
            style_row.addWidget(lbl)
            style_row.addWidget(widget)
            self._map_line_style_widgets.extend([lbl, widget])

        self._map_lw_spin = QDoubleSpinBox()
        self._map_lw_spin.setRange(0.5, 10.0)
        self._map_lw_spin.setValue(3.0)
        self._map_lw_spin.setSingleStep(0.5)
        self._map_lw_spin.setDecimals(1)
        self._map_lw_spin.setFixedWidth(48)
        self._map_lw_spin.setToolTip('Profile line width on map canvas (px)')
        self._map_lw_spin.valueChanged.connect(self._apply_map_line_style)
        _ml('Line:', self._map_lw_spin)

        self._map_op_spin = QSpinBox()
        self._map_op_spin.setRange(5, 100)
        self._map_op_spin.setValue(100)
        self._map_op_spin.setSuffix('%')
        self._map_op_spin.setFixedWidth(52)
        self._map_op_spin.setToolTip('Profile line opacity on map canvas')
        self._map_op_spin.valueChanged.connect(self._apply_map_line_style)
        _ml('Op:', self._map_op_spin)

        self._map_line_color_btn = _color_btn('#39FF14', 'Map line colour')
        self._map_line_color_btn.clicked.connect(self._pick_map_line_color)
        style_row.addWidget(self._map_line_color_btn)
        self._map_line_style_widgets.append(self._map_line_color_btn)

        style_row.addSpacing(6)
        self._interval_spin_lbl = QLabel('Interval:')
        style_row.addWidget(self._interval_spin_lbl)
        self.interval_spin = QDoubleSpinBox()
        self.interval_spin.setRange(0.001, 100000.0)
        self.interval_spin.setValue(1.0)
        self.interval_spin.setDecimals(3)
        self.interval_spin.setSuffix(' m')
        self.interval_spin.setFixedWidth(90)
        style_row.addWidget(self.interval_spin)
        style_row.addStretch()
        outer.addLayout(style_row)

        # ---- Fixed bottom section ----------------------------------------
        outer.addWidget(_sep())

        cr = QHBoxLayout()
        cr.addWidget(QLabel('Result Folder:'))
        self.csv_edit = QLineEdit()
        self.csv_edit.setPlaceholderText('Leave blank to auto-save to Downloads/ProfilePlot_<Date>')
        btn_csv = QPushButton('...')
        btn_csv.setFixedWidth(28)
        btn_csv.setStyleSheet(_style.BROWSE_BUTTON_STYLE)
        btn_csv.clicked.connect(self._browse_result_folder)
        cr.addWidget(self.csv_edit); cr.addWidget(btn_csv)
        outer.addLayout(cr)

        self.lbl_status = QLabel('')
        self.lbl_status.setWordWrap(True)
        self.lbl_status.setStyleSheet('font-size:11px;')
        outer.addWidget(self.lbl_status)

        # ---- Footer (progress + version strip) ---------------------------
        footer = QWidget()
        footer.setStyleSheet(
            'QWidget { background: #ECEFF1; border-top: 1px solid #CFD8DC; }'
        )
        fl = QVBoxLayout(footer)
        fl.setContentsMargins(14, 8, 14, 10)
        fl.setSpacing(5)

        self.progress = QProgressBar()
        self.progress.setFixedHeight(6)
        self.progress.setTextVisible(False)
        self.progress.setRange(0, 100)
        self.progress.setValue(0)
        self.progress.setStyleSheet(
            'QProgressBar { background: #CFD8DC; border-radius: 3px; border: none; }'
            f'QProgressBar::chunk {{ background: {_BLUE}; border-radius: 3px; }}'
        )
        fl.addWidget(self.progress)

        try:
            _qgis_ver = Qgis.QGIS_VERSION.split('-')[0]
        except Exception:
            _qgis_ver = '—'
        ver_lbl = QLabel(
            f'Developer: D Magaju   ·   Version: {__version__}   ·   QGIS: {_qgis_ver}'
        )
        ver_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter
                             if hasattr(Qt, 'AlignmentFlag') else Qt.AlignCenter)
        ver_lbl.setStyleSheet('font-size: 9px; color: #90A4AE; background: transparent;'
                              ' border: none;')
        fl.addWidget(ver_lbl)

        outer.addWidget(footer)

        # ---- Chart widgets — layout deferred to _setup_chart_dock() -------
        # Created here so _plot, _hide_hover etc can reference them any time.
        # _setup_chart_dock() is called from initGui() after both docks are
        # registered with iface, which is the correct moment to call
        # iface.addDockWidget for the second (chart) window.
        self._nav_toolbar = None

        if MATPLOTLIB_AVAILABLE:
            self.figure = Figure(figsize=(7, 4), dpi=100)
            self.ax = self.figure.add_subplot(111)
            self._reset_axes()
            self.canvas_plot = FigureCanvas(self.figure)
            self.canvas_plot.setMinimumHeight(240)
            self.canvas_plot.setSizePolicy(_EXPAND, _EXPAND)
            self.canvas_plot.setFocusPolicy(_STRONG_FOCUS)
            self.canvas_plot.installEventFilter(self._ctrl_tracker)
            self.canvas_plot.mpl_connect('scroll_event',         self._on_scroll_zoom)
            self.canvas_plot.mpl_connect('resize_event',         self._on_chart_resize)
            self.canvas_plot.mpl_connect('button_press_event',   self._on_mouse_press)
            self.canvas_plot.mpl_connect('button_release_event', self._on_mouse_release)
            self.canvas_plot.mpl_connect('motion_notify_event',  self._on_chart_hover)
            self.canvas_plot.mpl_connect('axes_leave_event',     self._on_chart_leave)

        # Qt's currentChanged only fires on an actual tab SWITCH — since tab
        # 0 is selected by default with no switch ever happening, the
        # tab-specific button visibility set up in _on_tab_changed (e.g.
        # hiding 'Click Pipes'/'Undo'/1D Profile's Clear on the Profile tab)
        # would otherwise never run at all, leaving every button from BOTH
        # tabs visible at once. Call it once explicitly to establish the
        # correct initial state for whichever tab is actually current.
        self._on_tab_changed(self._tabs.currentIndex())

    # ------------------------------------------------------------------ chart dock

    def _setup_chart_dock(self, chart_dock):
        """Populate the chart QDockWidget and wire Save PNG.
        Called from initGui() after both docks are registered with iface."""
        plot_root  = QWidget()
        plot_outer = QVBoxLayout(plot_root)
        plot_outer.setContentsMargins(2, 2, 2, 2)
        plot_outer.setSpacing(2)

        if MATPLOTLIB_AVAILABLE:
            top_bar = QHBoxLayout()
            if _NavToolbar is not None:
                self._nav_toolbar = _NavToolbar(self.canvas_plot, plot_root)
                for act in self._nav_toolbar.actions():
                    if act.text() in ('Subplots', 'Customize', 'Save'):
                        self._nav_toolbar.removeAction(act)
                top_bar.addWidget(self._nav_toolbar)
            self.btn_save_png = QPushButton('Save Plot')
            self.btn_save_png.setFixedWidth(80)
            self.btn_save_png.setEnabled(False)
            self.btn_save_png.setStyleSheet(_style.PRIMARY_BUTTON_STYLE)
            self.btn_save_png.clicked.connect(self._save_plot)
            top_bar.addWidget(self.btn_save_png)
            plot_outer.addLayout(top_bar)

            # ── Sketch toolbar — Row 1: tools ─────────────────────────────────
            _sk_bar = QHBoxLayout()
            _sk_bar.setSpacing(3)
            _sk_bar.setContentsMargins(4, 1, 4, 1)

            _sk_lbl = QLabel('Sketch:')
            _sk_lbl.setStyleSheet('font-size:10px; color:#546E7A;')
            _sk_bar.addWidget(_sk_lbl)

            _SKETCH_TOOLS = [
                ('pen',    'Pen',    'Freehand pen — click and drag.\n'
                                      'Or Ctrl+click a chain of points; double-click\n'
                                      '(or click without Ctrl) to finish.'),
                ('line',   'Line',   'Straight line — click and drag.\n'
                                      'Or Ctrl+click a chain of points; double-click\n'
                                      '(or click without Ctrl) to finish.'),
                ('arrow',  '→',      'Arrow — drag from tail to head'),
                ('text',   'Text',   'Text annotation — click to place'),
                ('level',  '▽',      'Level marker — click (or near a profile line to snap) to place a water-level line'),
                ('rect',   'Rect',   'Rectangle — click and drag'),
                ('circle', '○',      'Circle / Ellipse — drag from centre; hold Shift for perfect circle'),
                ('eraser', '✕',      'Eraser — click or drag over annotations to remove'),
                ('move',   '⇔',      'Move — click and drag any annotation to reposition'),
                ('edit',   '✎',      'Edit — click an annotation to change its colour, thickness or text style'),
                ('cursor', '⌇',      'Chainage cursor — click to drop a permanent reference line with C/F value'),
            ]
            _tool_style = (
                'QPushButton{font-size:10px;border:1px solid #B0BEC5;'
                'border-radius:3px;background:#FAFAFA;}'
                'QPushButton:checked{background:#1565C0;color:white;border-color:#1565C0;}'
                'QPushButton:hover:!checked{background:#E3F2FD;}'
            )
            for _mode, _label, _tip in _SKETCH_TOOLS:
                _sb = QPushButton(_label)
                _sb.setCheckable(True)
                _sb.setFixedSize(38, 22)
                _sb.setToolTip(_tip)
                _sb.setStyleSheet(_tool_style)
                _sb.clicked.connect(
                    lambda chk, m=_mode: self._sketch_activate(m) if chk else self._sketch_deactivate()
                )
                _sk_bar.addWidget(_sb)
                self._sketch_btns[_mode] = _sb

            _sk_bar.addStretch()

            _btn_clr = QPushButton('Clear')
            _btn_clr.setFixedSize(45, 22)
            _btn_clr.setToolTip('Remove all sketch annotations')
            _btn_clr.setStyleSheet(
                'font-size:10px;border:1px solid #EF9A9A;border-radius:3px;'
                'background:#FFF3F3;color:#C62828;'
            )
            _btn_clr.clicked.connect(self._sketch_clear)
            _sk_bar.addWidget(_btn_clr)

            _btn_xs = QPushButton('⊥ XS')
            _btn_xs.setFixedSize(48, 22)
            _btn_xs.setToolTip('Show cross-section at a placed chainage cursor')
            _btn_xs.setStyleSheet(
                'font-size:10px;border:1px solid #90CAF9;border-radius:3px;'
                'background:#E3F2FD;color:#1565C0;'
            )
            _btn_xs.clicked.connect(self._open_xs_menu)
            self._xs_btn = _btn_xs
            _sk_bar.addWidget(_btn_xs)

            # Marker tool — sits right next to the Cross-Section ('⊥ XS')
            # button per explicit request. Behaves like any other sketch
            # tool (checkable, managed by _sketch_activate/_sketch_
            # deactivate via self._sketch_btns) but its own click handling
            # lives in _sketch_on_press's 'marker' branch: drops a point on
            # BOTH the profile chart and the map canvas (interpolated along
            # self.profile_geom at the clicked chainage), saved later as
            # its own 'marker' shapefile alongside the plot (see
            # _write_markers_shp / _save_plot).
            _btn_marker = QPushButton('📍')
            _btn_marker.setCheckable(True)
            _btn_marker.setFixedSize(38, 22)
            _btn_marker.setToolTip(
                'Marker — click on the profile to drop a point marker on\n'
                'the map canvas at that chainage. Saved as its own \'marker\'\n'
                'shapefile alongside the plot when you click Save Plot.'
            )
            _btn_marker.setStyleSheet(_tool_style)
            _btn_marker.clicked.connect(
                lambda chk: self._sketch_activate('marker') if chk else self._sketch_deactivate()
            )
            _sk_bar.addWidget(_btn_marker)
            self._sketch_btns['marker'] = _btn_marker

            plot_outer.addLayout(_sk_bar)

            # ── Sketch toolbar — Row 2: style options + colours ────────────────
            _sk_bar2 = QHBoxLayout()
            _sk_bar2.setSpacing(3)
            _sk_bar2.setContentsMargins(4, 0, 4, 2)

            _lbl_style = QLabel('Line:')
            _lbl_style.setStyleSheet('font-size:10px; color:#546E7A;')
            _sk_bar2.addWidget(_lbl_style)

            # Line width spinbox
            self._sketch_lw_spin = QDoubleSpinBox()
            self._sketch_lw_spin.setRange(0.5, 10.0)
            self._sketch_lw_spin.setSingleStep(0.5)
            self._sketch_lw_spin.setValue(self._sketch_lw)
            self._sketch_lw_spin.setDecimals(1)
            self._sketch_lw_spin.setFixedWidth(56)
            self._sketch_lw_spin.setFixedHeight(22)
            self._sketch_lw_spin.setToolTip('Line thickness (pt)')
            self._sketch_lw_spin.setStyleSheet('font-size:10px;')
            self._sketch_lw_spin.valueChanged.connect(
                lambda v: setattr(self, '_sketch_lw', v)
            )
            _sk_bar2.addWidget(self._sketch_lw_spin)

            _sk_bar2.addSpacing(4)

            # Line style combo
            self._sketch_ls_combo = QComboBox()
            self._sketch_ls_combo.setFixedWidth(112)
            self._sketch_ls_combo.setFixedHeight(22)
            self._sketch_ls_combo.setToolTip('Line style')
            self._sketch_ls_combo.setStyleSheet('font-size:10px;')
            for _lsv, _lslbl in [
                ('-',  '─────  Solid'),
                ('--', '- - -  Dashed'),
                (':',  '·····  Dotted'),
                ('-.', '-·-·-  Dash-dot'),
            ]:
                self._sketch_ls_combo.addItem(_lslbl, _lsv)
            self._sketch_ls_combo.currentIndexChanged.connect(
                lambda i: setattr(self, '_sketch_ls',
                                  self._sketch_ls_combo.itemData(i))
            )
            _sk_bar2.addWidget(self._sketch_ls_combo)

            _sk_bar2.addSpacing(8)

            # Expanded colour palette (12 presets)
            _PALETTE = [
                ('#E53935', 'Red'),       ('#C62828', 'Dark Red'),
                ('#1565C0', 'Blue'),      ('#0D47A1', 'Dark Blue'),
                ('#2E7D32', 'Green'),     ('#FF8C00', 'Orange'),
                ('#6A1B9A', 'Purple'),    ('#00838F', 'Teal'),
                ('#F57F17', 'Amber'),     ('#37474F', 'Slate'),
                ('#000000', 'Black'),     ('#FFFFFF', 'White'),
            ]
            for _hc, _ct in _PALETTE:
                _cb = QPushButton()
                _cb.setFixedSize(16, 16)
                _cb.setToolTip(_ct)
                _cb.setStyleSheet(
                    f'background:{_hc};border:1px solid #888;border-radius:2px;'
                )
                _cb.clicked.connect(lambda _, c=_hc: self._sketch_set_color(c))
                _sk_bar2.addWidget(_cb)

            # Custom colour picker
            self._sketch_color_btn = QPushButton()
            self._sketch_color_btn.setFixedSize(22, 16)
            self._sketch_color_btn.setToolTip('Custom colour…')
            self._sketch_color_btn.setStyleSheet(
                f'background:{self._sketch_color};border:2px solid #555;border-radius:2px;'
            )
            self._sketch_color_btn.clicked.connect(self._sketch_pick_color)
            _sk_bar2.addWidget(self._sketch_color_btn)

            _sk_bar2.addStretch()
            plot_outer.addLayout(_sk_bar2)

            plot_outer.addWidget(self._build_nwk_label_toggle_row())
            plot_outer.addWidget(self._build_nwk_ghost_row())

            plot_outer.addWidget(self.canvas_plot, stretch=1)
        else:
            plot_outer.addWidget(QLabel(
                'matplotlib not installed — chart unavailable.\n'
                'Install via OSGeo4W shell: pip install matplotlib'
            ))

        chart_dock.setWidget(plot_root)
        self._chart_dock_widget = chart_dock

    def _on_open_chart(self):
        cw = getattr(self, '_chart_dock_widget', None)
        if not cw:
            return
        if cw.isVisible():
            cw.hide()
        else:
            cw.show()
            cw.raise_()

    # ------------------------------------------------------------------ axes / figure

    def _reset_axes(self):
        self._sketch_objects = []
        self._sketch_current = None
        self._sketch_pressed = False
        self._plot_cols_per_ax = {}
        self._cf_ann_texts = {}
        all_p = [self.ax] + self._extra_axes
        for i, ax_i in enumerate(all_p):
            ax_i.clear()
            cfg_i    = self._win_cfgs[i] if i < len(self._win_cfgs) else None
            win_name = cfg_i['name_edit'].text().strip() if cfg_i else ''
            ax_i.set_ylabel(win_name or 'Z value', fontsize=9)
            ax_i.grid(True, alpha=0.3)
            ax_i.tick_params(labelsize=8)
            if i < len(all_p) - 1:
                ax_i.tick_params(labelbottom=False)   # hide x labels on non-bottom axes
            else:
                ax_i.set_xlabel('Chainage [m]', fontsize=9)
        self.ax.set_title('Longitudinal Profile', fontsize=10, fontweight='bold')

        if self.ax_xsec is not None:
            self.ax_xsec.clear()
            self.ax_xsec.set_xlabel('Area (m²)', fontsize=8)
            self.ax_xsec.set_title('Stage–Area', fontsize=9, fontweight='bold')
            self.ax_xsec.yaxis.tick_right()
            self.ax_xsec.yaxis.set_label_position('right')
            self.ax_xsec.set_ylabel('Elevation (m AD)', fontsize=8,
                                     fontweight='bold', rotation=270, labelpad=14)
            self.ax_xsec.tick_params(labelleft=False, labelsize=7)
            self.ax_xsec.grid(True, alpha=0.3)
        self._xsec_hline = None

    def _rebuild_figure(self, want_xsec: bool):
        n_wins   = self._n_active_wins()
        cur_wins = 1 + len(self._extra_axes)
        if want_xsec == self._has_xsec_plot and n_wins == cur_wins:
            return
        self._sketch_pending_specs = self._sketch_serialise()  # save before figure wipe
        self.figure.clear()
        self._ch_cursor_artists = []   # artists gone after figure.clear()
        self._cursor_lines   = []
        self._cc_hlines      = []
        self._xsec_hline     = None
        self._xsec_area_text = None
        self._xsec_fill_cols = []
        self._xsec_fill_data = []
        self._extra_axes     = []

        hspace = 0.15 if n_wins > 1 else 0.08
        if want_xsec:
            gs = self.figure.add_gridspec(
                n_wins, 2, width_ratios=[3, 1], wspace=0.08, hspace=hspace
            )
            self.ax      = self.figure.add_subplot(gs[0, 0])
            self._extra_axes = [
                self.figure.add_subplot(gs[i, 0], sharex=self.ax)
                for i in range(1, n_wins)
            ]
            self.ax_xsec = self.figure.add_subplot(gs[:, 1])
        else:
            if n_wins == 1:
                self.ax = self.figure.add_subplot(111)
            else:
                gs = self.figure.add_gridspec(n_wins, 1, hspace=hspace)
                self.ax = self.figure.add_subplot(gs[0])
                self._extra_axes = [
                    self.figure.add_subplot(gs[i], sharex=self.ax)
                    for i in range(1, n_wins)
                ]
            self.ax_xsec = None

        self._has_xsec_plot = want_xsec
        self._reset_axes()

    def _on_xsec_toggled(self, state):
        self.xsec_widget.setVisible(bool(state))
        if MATPLOTLIB_AVAILABLE:
            self._rebuild_figure(bool(state))
            self._refresh_plot()

    # ------------------------------------------------------------------ entries

    def _collect_entries(self, raster_rows=None, vector_rows=None):
        """Raster AND vector rows are now always collected together — the
        Raster/Vector split is purely a UI grouping (one scrollable Profile
        tab, two labelled sections) since the tab merge, not two mutually
        exclusive data sources. Accepts explicit row lists so the same logic
        can be reused for another tab's own independent row list (e.g.
        Channel Surface's self._terrain_raster_rows) without duplicating
        this method."""
        raster_rows = self._raster_rows if raster_rows is None else raster_rows
        vector_rows = self._vector_rows if vector_rows is None else vector_rows
        raster_entries, vector_entries, col_meta = [], [], {}
        used = set()

        def uniq(name):
            if name not in used:
                used.add(name); return name
            i = 1
            while f'{name} ({i})' in used:
                i += 1
            n = f'{name} ({i})'; used.add(n); return n

        for row in raster_rows:
            lyr = row['layer_combo'].currentLayer()
            if not isinstance(lyr, QgsRasterLayer):
                continue
            col = uniq(lyr.name())
            row['_col'] = col
            raster_entries.append((lyr, col))
            col_meta[col] = {
                'color':     row['color'],
                'visible':   row['toggle'].isChecked(),
                'linestyle': row['ls_combo'].currentData(),
                'linewidth': row['lw_spin'].value() if 'lw_spin' in row else 1.5,
                'alpha':     row['al_spin'].value() / 100.0 if 'al_spin' in row else 1.0,
                'label':     row.get('legend_label') or None,
            }

        for vec in vector_rows:
            lyr = vec['layer_combo'].currentLayer()
            if lyr is None:
                continue
            for zf in vec['z_fields']:
                field = zf['combo'].currentField()
                if not field:
                    continue
                col = uniq(f'{lyr.name()} [{field}]')
                zf['_col'] = col
                vector_entries.append((lyr, field, col))
                col_meta[col] = {
                    'color':     zf['color'],
                    'visible':   zf['toggle'].isChecked(),
                    'linestyle': zf['ls_combo'].currentData() if 'ls_combo' in zf else '-',
                    'linewidth': zf['lw_spin'].value() if 'lw_spin' in zf else 1.5,
                    'alpha':     zf['al_spin'].value() / 100.0 if 'al_spin' in zf else 1.0,
                    'label':     zf.get('legend_label') or None,
                }

        return raster_entries, vector_entries, col_meta

    def _collect_plot_meta(self, raster_rows=None, vector_rows=None):
        raster_rows = self._raster_rows if raster_rows is None else raster_rows
        vector_rows = self._vector_rows if vector_rows is None else vector_rows
        meta = {}
        for row in raster_rows:
            if row.get('_col'):
                meta[row['_col']] = {
                    'color':     row['color'],
                    'visible':   row['toggle'].isChecked(),
                    'linestyle': row['ls_combo'].currentData(),
                    'linewidth': row['lw_spin'].value() if 'lw_spin' in row else 1.5,
                    'alpha':     row['al_spin'].value() / 100.0 if 'al_spin' in row else 1.0,
                    'label':     row.get('legend_label') or None,
                }
        for vec in vector_rows:
            for zf in vec['z_fields']:
                if zf.get('_col'):
                    meta[zf['_col']] = {
                        'color':     zf['color'],
                        'visible':   zf['toggle'].isChecked(),
                        'linestyle': zf['ls_combo'].currentData() if 'ls_combo' in zf else '-',
                        'linewidth': zf['lw_spin'].value() if 'lw_spin' in zf else 1.5,
                        'alpha':     zf['al_spin'].value() / 100.0 if 'al_spin' in zf else 1.0,
                        'label':     zf.get('legend_label') or None,
                    }
        return meta

    # ------------------------------------------------------------------ cut/fill combos

    def _update_win_col_combos(self, col_names):
        for cfg in self._win_cfgs:
            cb = cfg['col_combo']
            cb.populate(col_names, keep_checked=cb.checked_cols())
            win_cols = cb.checked_cols() or list(col_names)
            for combo in (cfg['cf_y1'], cfg['cf_y2']):
                cur = combo.currentText()
                combo.blockSignals(True)
                combo.clear()
                for n in win_cols:
                    combo.addItem(n)
                idx = combo.findText(cur)
                combo.setCurrentIndex(max(0, idx) if idx >= 0 else 0)
                combo.blockSignals(False)
            if cfg['cf_y2'].count() >= 2 and cfg['cf_y2'].currentIndex() == 0:
                cfg['cf_y2'].blockSignals(True)
                cfg['cf_y2'].setCurrentIndex(1)
                cfg['cf_y2'].blockSignals(False)

    def _refresh_cutfill_combos(self, col_names):
        first_fill = self.cutfill_y1.count() == 0
        for combo in (self.cutfill_y1, self.cutfill_y2):
            cur = combo.currentText()
            combo.blockSignals(True)
            combo.clear()
            for n in col_names:
                combo.addItem(n)
            idx = combo.findText(cur)
            combo.setCurrentIndex(max(0, idx) if idx >= 0 else 0)
            combo.blockSignals(False)
        if first_fill and self.cutfill_y2.count() >= 2:
            self.cutfill_y2.blockSignals(True)
            self.cutfill_y2.setCurrentIndex(1)
            self.cutfill_y2.blockSignals(False)

    # ------------------------------------------------------------------ triggers

    def _trigger_update(self):
        if self._active_tab == 0 and self.profile_geom is not None:
            self._on_live_update(self.profile_geom)

    def _warn_if_layer_geographic(self, lyr):
        """Shows the geographic-raster warning the instant a raster is
        picked in any raster combo, rather than waiting for a profile
        line to be drawn/run — lets the user fix the layer right away."""
        if isinstance(lyr, QgsRasterLayer):
            _check_raster_layers_geographic(self, [(lyr, '')])

    def _add_check_level(self):
        v = self.check_level_spin.value()
        self._check_levels.append(v)
        self.check_level_list.addItem(QListWidgetItem(f'{v:.3f} m'))
        self._refresh_plot()

    def _remove_check_level(self):
        row = self.check_level_list.currentRow()
        if row >= 0:
            self.check_level_list.takeItem(row)
            self._check_levels.pop(row)
            self._refresh_plot()

    # ------------------------------------------------------------------ Network Profile — UI build

    def _build_1d_profile_tab(self):
        tab = QWidget()
        outer_l = QVBoxLayout(tab)
        outer_l.setContentsMargins(0, 0, 0, 0)
        sc = QScrollArea(); sc.setWidgetResizable(True)
        sc.setFrameShape(_NO_FRAME)
        inner = QWidget()
        l = QVBoxLayout(inner)
        l.setContentsMargins(4, 6, 4, 4); l.setSpacing(4)

        def _row(label, combo_attr_holder, filt=None, default_name=None):
            """default_name: a field name to auto-select when it exists on
            whatever layer is chosen (case-insensitive) — e.g. a common
            network-data convention like 'us_invert' or 'chambroof' — so a
            flood modeller using standard field names doesn't have to map
            every field by hand each time. Re-applied every time the layer
            combo changes, not just once."""
            row = QHBoxLayout(); row.setSpacing(4)
            row.addWidget(QLabel(label))
            fc = QgsFieldComboBox()
            if filt is not None:
                try: fc.setFilters(filt)
                except Exception: pass

            def _apply_layer(lyr):
                fc.setLayer(lyr)
                if default_name and lyr is not None:
                    for f in lyr.fields():
                        if f.name().lower() == default_name.lower():
                            fc.setField(f.name())
                            break

            _apply_layer(combo_attr_holder.currentLayer())
            combo_attr_holder.layerChanged.connect(_apply_layer)
            fc.fieldChanged.connect(lambda _: self._trigger_1d_update())
            fc.wheelEvent = lambda e: e.ignore()
            row.addWidget(fc, 1)
            l.addLayout(row)
            return fc

        # ---- Pipe layer ---------------------------------------------------
        l.addWidget(_section_label('Pipe Layer', _vector_type_pix(12)))
        pr = QHBoxLayout(); pr.setSpacing(4)
        pr.addWidget(QLabel('Layer:'))
        self._nwk_pipe_combo = QgsMapLayerComboBox()
        self._nwk_pipe_combo.setFilters(_LINE_FILTER)
        self._nwk_pipe_combo.setAllowEmptyLayer(True)
        self._nwk_pipe_combo.setCurrentIndex(0)
        self._nwk_pipe_combo.wheelEvent = lambda e: e.ignore()
        self._nwk_pipe_combo.layerChanged.connect(
            lambda lyr: self._nwk_map_tool.set_layer(lyr)
        )
        self._nwk_pipe_combo.layerChanged.connect(self._rewire_flow_arrow_watch)
        pr.addWidget(self._nwk_pipe_combo, 1)
        l.addLayout(pr)

        self._nwk_pipe_id_field   = _row('Pipe ID field (optional):', self._nwk_pipe_combo,
                                          default_name='asset_id')
        self._nwk_us_node_field   = _row('Upstream Node ID field:', self._nwk_pipe_combo,
                                          default_name='us_node_id')
        self._nwk_ds_node_field   = _row('Downstream Node ID field:', self._nwk_pipe_combo,
                                          default_name='ds_node_id')
        self._nwk_us_invert_field = _row('Upstream Invert field:', self._nwk_pipe_combo,
                                          _NUMERIC_FILTER, default_name='us_invert')
        self._nwk_ds_invert_field = _row('Downstream Invert field:', self._nwk_pipe_combo,
                                          _NUMERIC_FILTER, default_name='ds_invert')
        self._nwk_diameter_field  = _row('Pipe Diameter field (mm, optional):', self._nwk_pipe_combo,
                                          _NUMERIC_FILTER, default_name='condwidth')

        l.addSpacing(6)
        # ---- Manhole / node layer ------------------------------------------
        l.addWidget(_section_label('Manhole / Node Layer', _vector_type_pix(12)))
        nr = QHBoxLayout(); nr.setSpacing(4)
        nr.addWidget(QLabel('Layer:'))
        self._nwk_node_combo = QgsMapLayerComboBox()
        self._nwk_node_combo.setFilters(_POINT_FILTER)
        self._nwk_node_combo.setAllowEmptyLayer(True)
        self._nwk_node_combo.setCurrentIndex(0)
        self._nwk_node_combo.wheelEvent = lambda e: e.ignore()
        self._nwk_node_combo.layerChanged.connect(self._rewire_flow_arrow_watch)
        nr.addWidget(self._nwk_node_combo, 1)
        l.addLayout(nr)

        self._nwk_manhole_id_field  = _row('Manhole ID field:', self._nwk_node_combo,
                                            default_name='node_id')
        self._nwk_cover_field       = _row('Cover Level field:', self._nwk_node_combo,
                                            _NUMERIC_FILTER, default_name='chambroof')
        self._nwk_node_invert_field = _row('Invert Level field (optional):', self._nwk_node_combo,
                                            _NUMERIC_FILTER, default_name='chambfloor')

        l.addSpacing(8)
        # ---- Flow direction arrows ------------------------------------------
        self._nwk_flow_direction_cb = QCheckBox('Flow Direction')
        self._nwk_flow_direction_cb.setToolTip(
            'Shows a rotated arrow at each pipe\'s midpoint, pointing from its\n'
            'Upstream to Downstream node — only while this is ticked. A pipe is\n'
            'skipped if its US/DS node ID is blank, not found, or doesn\'t sit at\n'
            'one of the pipe\'s own two ends.'
        )
        self._nwk_flow_direction_cb.stateChanged.connect(self._rebuild_flow_arrows)
        l.addWidget(self._nwk_flow_direction_cb)

        l.addSpacing(8)
        # ---- Ground overlay (own row lists — see class docstring above) ---
        l.addWidget(_section_label('Ground Profile Overlay (optional)'))
        l.addWidget(_section_label('Raster Layers', _raster_type_pix(12)))
        self._nwk_raster_layout = QVBoxLayout(); self._nwk_raster_layout.setSpacing(3)
        add_nr = QPushButton('+ Add Raster Layer')
        add_nr.setStyleSheet('color:#2196F3;font-size:11px;border:none;padding:2px;')
        add_nr.clicked.connect(self._add_nwk_raster_row)
        self._nwk_raster_layout.addWidget(add_nr)
        l.addLayout(self._nwk_raster_layout)

        l.addSpacing(4)
        l.addWidget(_section_label('Vector Layers', _vector_type_pix(12)))
        self._nwk_vector_layout = QVBoxLayout(); self._nwk_vector_layout.setSpacing(4)
        add_nv = QPushButton('+ Add Vector Layer')
        add_nv.setStyleSheet('color:#43A047;font-size:11px;border:none;padding:2px;')
        add_nv.clicked.connect(self._add_nwk_vector_row)
        self._nwk_vector_layout.addWidget(add_nv)
        l.addLayout(self._nwk_vector_layout)

        l.addStretch()
        sc.setWidget(inner)
        outer_l.addWidget(sc)
        return tab

    def _build_nwk_action_buttons(self):
        """'Click Pipes' / 'Undo' / 'Clear' buttons — returned as a bare
        list so the caller can drop them straight into the shared action
        row alongside 'Refresh' / 'Chart' (see _build_ui), instead of owning
        their own separate row."""
        self.btn_nwk_click = QPushButton('Click Pipes')
        self.btn_nwk_click.setCheckable(True)
        self.btn_nwk_click.setStyleSheet(_style.SECONDARY_BUTTON_STYLE)
        self.btn_nwk_click.setToolTip(
            'Click a pipe on the map to start, then click more pipes to extend\n'
            'the chain — either upstream or downstream, as long as each one\n'
            'connects (matching node IDs) to whichever end you\'re building from.\n'
            'Ctrl+click any pipe to auto-trace everything downstream of it in one go.\n'
            'Right-click or double-click to finish.'
        )
        self.btn_nwk_click.clicked.connect(self._toggle_nwk_pipe_tool)
        self.btn_nwk_undo = QPushButton('Undo')
        self.btn_nwk_undo.setStyleSheet(_style.SECONDARY_BUTTON_STYLE)
        self.btn_nwk_undo.setToolTip('Undo the last clicked pipe')
        self.btn_nwk_undo.clicked.connect(self._undo_last_pipe)
        self.btn_nwk_clear = QPushButton('Clear')
        self.btn_nwk_clear.setFixedWidth(50)
        self.btn_nwk_clear.setStyleSheet(_style.SECONDARY_BUTTON_STYLE)
        self.btn_nwk_clear.clicked.connect(lambda: self._clear_nwk_chain(refresh=True))
        return [self.btn_nwk_click, self.btn_nwk_undo, self.btn_nwk_clear]

    def _build_nwk_status_widget(self):
        """Just the status label — kept in its own tab-specific toggled
        widget (unlike the buttons, which now live in the shared action
        row). Per-label-category show/hide toggles (Slope, Diameter, DTI,
        ID) live in the chart window instead, under the plot — see
        _build_nwk_label_toggle_row()."""
        w = QWidget()
        v = QVBoxLayout(w)
        v.setContentsMargins(0, 0, 0, 0); v.setSpacing(0)
        self.lbl_nwk_status = QLabel('Pipe chain: none selected')
        self.lbl_nwk_status.setWordWrap(True)
        self.lbl_nwk_status.setStyleSheet('color:gray;font-style:italic;font-size:11px;')
        v.addWidget(self.lbl_nwk_status)
        return w

    def _build_nwk_label_toggle_row(self):
        """Row of per-label-category checkboxes (Slope, Diameter — pipe;
        DTI, ID — manhole/node) shown under the chart, only while the
        Network Profile tab is active (see _on_tab_changed). Kept as one
        row of checkboxes rather than a single blanket on/off so a flood
        modeller can drop just the labels that clutter a particular chain
        (e.g. turn off Diameter but keep Slope) — room to add more
        categories here later without redesigning anything."""
        row = QHBoxLayout()
        row.setSpacing(6)
        lbl = QLabel('Labels:')
        lbl.setStyleSheet('font-size:10px; color:#546E7A;')
        row.addWidget(lbl)

        specs = [
            ('slope',    'Slope',    '_nwk_show_slope'),
            ('diameter', 'Diameter', '_nwk_show_diameter'),
            ('dti',      'DTI',      '_nwk_show_dti'),
            ('id',       'ID',       '_nwk_show_id'),
        ]
        self._nwk_label_checks = {}
        for key, text, attr in specs:
            cb = QCheckBox(text)
            cb.setChecked(getattr(self, attr))
            cb.setStyleSheet('font-size:10px;')
            cb.toggled.connect(lambda checked, a=attr: self._toggle_nwk_label_flag(a, checked))
            row.addWidget(cb)
            self._nwk_label_checks[key] = cb
        row.addStretch()

        self._nwk_label_row = QWidget()
        self._nwk_label_row.setLayout(row)
        self._nwk_label_row.setVisible(False)   # shown only on the Network Profile tab
        return self._nwk_label_row

    def _toggle_nwk_label_flag(self, attr, checked):
        setattr(self, attr, bool(checked))
        self._refresh_1d_plot()

    def _build_nwk_ghost_row(self):
        """Explanatory text + a depth stepper — shown under the chart, only
        while the Network Profile tab is active. There's no on/off toggle
        here any more: any manhole ALONG the chain that has another pipe
        joining it from a different direction is hatched red on the chart
        itself (see _draw_manhole_symbols); clicking that hatch shows that
        one manhole's ghost (purple-hatched once selected), clicking it
        again hides it, and clicking a different hatched manhole swaps to
        that one — never more than one ghost shown at once, per the
        explicit request that showing all of them together looked
        cluttered. The depth is a plain QSpinBox (its own built-in +/-
        arrows) rather than anything map-click-driven, per the explicit
        request that increasing it should be a button, not another click
        on the map."""
        row = QHBoxLayout()
        row.setSpacing(6)
        lbl = QLabel('Ghost Profile: click a red-hatched manhole above to show/hide it —')
        lbl.setStyleSheet('font-size:10px; color:#546E7A;')
        row.addWidget(lbl)

        row.addWidget(QLabel('pipes upstream:'))
        self.spin_nwk_ghost_depth = QSpinBox()
        self.spin_nwk_ghost_depth.setRange(1, 20)
        self.spin_nwk_ghost_depth.setValue(self._nwk_ghost_depth)
        self.spin_nwk_ghost_depth.setFixedWidth(50)
        self.spin_nwk_ghost_depth.setToolTip(
            'How many pipes upstream to trace the selected branch — also capped '
            "so it never exceeds this profile's own total length."
        )
        self.spin_nwk_ghost_depth.valueChanged.connect(self._on_nwk_ghost_depth_changed)
        row.addWidget(self.spin_nwk_ghost_depth)

        row.addWidget(QLabel('branch:'))
        self.spin_nwk_ghost_branch = QSpinBox()
        self.spin_nwk_ghost_branch.setRange(1, 1)
        self.spin_nwk_ghost_branch.setValue(1)
        self.spin_nwk_ghost_branch.setFixedWidth(45)
        self.spin_nwk_ghost_branch.setEnabled(False)
        self.spin_nwk_ghost_branch.setToolTip(
            "A junction can have more than one other pipe joining it — only one "
            "is ever shown; step through them here one at a time."
        )
        self.spin_nwk_ghost_branch.valueChanged.connect(self._on_nwk_ghost_branch_changed)
        row.addWidget(self.spin_nwk_ghost_branch)
        self.lbl_nwk_ghost_branch_count = QLabel('')
        self.lbl_nwk_ghost_branch_count.setStyleSheet('font-size:10px; color:#546E7A;')
        row.addWidget(self.lbl_nwk_ghost_branch_count)
        row.addStretch()

        self._nwk_ghost_row = QWidget()
        self._nwk_ghost_row.setLayout(row)
        self._nwk_ghost_row.setVisible(False)   # shown only on the Network Profile tab
        return self._nwk_ghost_row

    def _on_nwk_ghost_depth_changed(self, value):
        self._nwk_ghost_depth = value
        if self._nwk_selected_ghost_manhole is not None:
            self._refresh_1d_plot()

    def _on_nwk_ghost_branch_changed(self, value):
        self._nwk_ghost_branch_index = value - 1
        if self._nwk_selected_ghost_manhole is not None:
            self._refresh_1d_plot()

    def _sync_ghost_branch_spinner(self, branch_count):
        """Keep the 'branch' stepper's range/enabled-state matching how
        many candidate branches the currently-selected manhole actually
        has — called from _draw_1d_decorations every redraw, since that
        count can only be known after tracing candidates for the selected
        node. Disabled (greyed, range locked to 1) when there's only one,
        or none selected at all, so it doesn't invite clicking a stepper
        that has nothing to step through."""
        if not hasattr(self, 'spin_nwk_ghost_branch'):
            return
        self.spin_nwk_ghost_branch.blockSignals(True)
        if branch_count <= 1:
            self.spin_nwk_ghost_branch.setRange(1, 1)
            self.spin_nwk_ghost_branch.setValue(1)
            self.spin_nwk_ghost_branch.setEnabled(False)
            self.lbl_nwk_ghost_branch_count.setText('')
        else:
            self.spin_nwk_ghost_branch.setRange(1, branch_count)
            self.spin_nwk_ghost_branch.setValue(self._nwk_ghost_branch_index + 1)
            self.spin_nwk_ghost_branch.setEnabled(True)
            self.lbl_nwk_ghost_branch_count.setText(f'of {branch_count}')
        self.spin_nwk_ghost_branch.blockSignals(False)

    def _try_select_ghost_manhole(self, xdata):
        """A left-click on the Network Profile tab's chart, close enough to
        one of the hatched 'has an intersecting pipe' manhole chainages,
        selects that manhole's ghost profile — deselecting any other one
        that was showing. Clicking the SAME one again clears it. Returns
        True if the click was close enough to a candidate to count as a
        selection at all, so the caller doesn't fall through to treating
        it as anything else (there's nothing else a plain click on this
        tab currently does, but this keeps the intent explicit)."""
        if not self._nwk_ghost_candidates or not self._nwk_chain or xdata is None:
            return False
        total_len = self._nwk_chain[-1]['ch_end']
        tol = max(1.0, total_len * 0.015)
        best, best_d = None, tol
        for node_id, ch in self._nwk_ghost_candidates:
            d = abs(ch - xdata)
            if d <= best_d:
                best_d, best = d, (node_id, ch)
        if best is None:
            return False
        if (self._nwk_selected_ghost_manhole is not None
                and self._nwk_selected_ghost_manhole[1] == best[1]):
            self._set_selected_ghost_manhole(None)
        else:
            self._set_selected_ghost_manhole(best)
        self._refresh_1d_plot()
        return True

    def _set_selected_ghost_manhole(self, value):
        """Single setter for self._nwk_selected_ghost_manhole — used
        everywhere it changes (a click, an add/undo/clear invalidating it,
        the chain changing under it) so the map-canvas highlight always
        stays in sync with the chart selection without needing a separate
        call at each of those sites. Also resets which branch is shown at
        a fork, since 'branch 2' at the previous manhole means nothing at
        a newly-selected one."""
        self._nwk_selected_ghost_manhole = value
        self._nwk_ghost_branch_index = 0
        self._update_ghost_manhole_map_band()
        if value is None:
            self._clear_ghost_pipe_map_band()

    def _update_ghost_manhole_map_band(self):
        """Highlight the currently-selected ghost manhole on the QGIS map
        canvas with a square marker in the same purple used for its
        hatched highlight on the chart — removed entirely once nothing is
        selected."""
        if self._nwk_ghost_map_band is not None:
            try:
                self.canvas.scene().removeItem(self._nwk_ghost_map_band)
            except Exception:
                pass
            self._nwk_ghost_map_band = None
        if self._nwk_selected_ghost_manhole is None:
            return
        node_id, _ch = self._nwk_selected_ghost_manhole
        pt = self._nwk_lookup_node_point(node_id)
        if pt is None:
            return
        band = QgsRubberBand(self.canvas, _POINT_GEOM)
        band.setIcon(_ICON_BOX)
        band.setIconSize(22)
        band.setWidth(3)
        band.setColor(QColor(126, 87, 194, 230))  # #7E57C2 — matches the chart's selected-manhole hatch
        band.addPoint(pt)
        self._nwk_ghost_map_band = band

    def _clear_ghost_pipe_map_band(self):
        if self._nwk_ghost_pipe_band is not None:
            try:
                self.canvas.scene().removeItem(self._nwk_ghost_pipe_band)
            except Exception:
                pass
            self._nwk_ghost_pipe_band = None

    def _update_ghost_pipe_map_band(self, ghost_branches):
        """Highlight the pipe(s) making up the currently-DISPLAYED ghost
        branch on the map canvas, in cyan — distinct from the main chain's
        yellow — so it's obvious at a glance which pipe the chart's ghost
        actually corresponds to. Called every redraw with whichever ONE
        branch _draw_1d_decorations picked (via the 'branch' stepper), so
        when a junction has several candidates, cycling the stepper moves
        this highlight to match — never highlights a pipe other than the
        one actually shown on the chart right now."""
        self._clear_ghost_pipe_map_band()
        if not ghost_branches:
            return
        band = QgsRubberBand(self.canvas, _LINE_GEOM)
        band.setColor(QColor(0, 229, 255, 230))   # cyan — distinct from the main chain's yellow
        band.setWidth(4)
        added_any = False
        for br in ghost_branches:
            for e in br['entries']:
                pts = e.get('points')
                if pts and len(pts) >= 2:
                    band.addGeometry(QgsGeometry.fromPolylineXY(pts), None)
                    added_any = True
        if added_any:
            self._nwk_ghost_pipe_band = band
        else:
            try:
                self.canvas.scene().removeItem(band)
            except Exception:
                pass

    def _toggle_nwk_pipe_tool(self, checked):
        if checked:
            pipe_lyr = self._nwk_pipe_combo.currentLayer()
            if pipe_lyr is None:
                QMessageBox.warning(self, 'Advanced Profile Tool', 'Select a pipe layer first.')
                self.btn_nwk_click.setChecked(False)
                return
            self._nwk_map_tool.set_layer(pipe_lyr)
            self._prev_tool = self.canvas.mapTool()
            self.canvas.setMapTool(self._nwk_map_tool)
            self.lbl_nwk_status.setText(
                'Click a pipe to start (Ctrl+click to auto-trace downstream)…'
                if not self._nwk_chain
                else 'Click the next upstream or downstream pipe, or right-click to finish.'
            )
            self.lbl_nwk_status.setStyleSheet('color:#FB8C00;font-style:italic;font-size:11px;')
        else:
            if self.canvas.mapTool() is self._nwk_map_tool:
                self.canvas.unsetMapTool(self._nwk_map_tool)
            if self._prev_tool:
                self.canvas.setMapTool(self._prev_tool)

    def _on_nwk_chain_finished(self):
        self.btn_nwk_click.setChecked(False)
        self._toggle_nwk_pipe_tool(False)
        if self._nwk_chain:
            n, total = len(self._nwk_chain), self._nwk_chain[-1]['ch_end']
            self.lbl_nwk_status.setText(f'Chain finished — {n} pipe(s), {total:.1f} m.')
            self.lbl_nwk_status.setStyleSheet('color:#1565C0;font-style:italic;font-size:11px;')

    # ---- node lookups (attribute-driven — see class docstring) ----------

    def _nwk_lookup_node_point(self, node_id):
        node_lyr = self._nwk_node_combo.currentLayer()
        id_field = self._nwk_manhole_id_field.currentField()
        if node_lyr is None or not id_field or node_id is None:
            return None
        node_id_s = str(node_id).strip()
        for feat in node_lyr.getFeatures():
            v = feat[id_field]
            if v is not None and str(v).strip() == node_id_s:
                geom = feat.geometry()
                if geom and not geom.isEmpty():
                    return QgsPointXY(geom.asPoint())
        return None

    def _nwk_node_info(self, node_id):
        node_lyr = self._nwk_node_combo.currentLayer()
        id_field = self._nwk_manhole_id_field.currentField()
        if node_lyr is None or not id_field or node_id is None:
            return {}
        node_id_s     = str(node_id).strip()
        cover_field   = self._nwk_cover_field.currentField()
        invert_field  = self._nwk_node_invert_field.currentField()
        for feat in node_lyr.getFeatures():
            v = feat[id_field]
            if v is None or str(v).strip() != node_id_s:
                continue
            info = {}
            if cover_field:
                try: info['cover'] = float(feat[cover_field])
                except (TypeError, ValueError): pass
            if invert_field:
                try: info['invert'] = float(feat[invert_field])
                except (TypeError, ValueError): pass
            return info
        return {}

    def _orient_pipe_points(self, pts, us_node, ds_node, prepend=False):
        """Reorder a pipe's raw digitized vertices so they run US -> DS,
        using the manhole layer's own point positions as the source of
        truth (never geometry/elevation). Falls back to proximity to
        whichever end of the current chain this pipe is actually
        connecting to (the upstream start if prepending, the downstream
        end if appending), then to the digitized order as-is, if node
        lookup fails entirely (e.g. IDs don't match, or no node layer is
        set yet)."""
        def d(p, q):
            return QgsGeometry.fromPointXY(QgsPointXY(p)).distance(
                QgsGeometry.fromPointXY(QgsPointXY(q)))
        us_pt = self._nwk_lookup_node_point(us_node)
        if us_pt is not None:
            return list(reversed(pts)) if d(pts[-1], us_pt) < d(pts[0], us_pt) else list(pts)
        ds_pt = self._nwk_lookup_node_point(ds_node)
        if ds_pt is not None:
            return list(reversed(pts)) if d(pts[0], ds_pt) < d(pts[-1], ds_pt) else list(pts)
        if self._nwk_chain:
            anchor = self._nwk_chain[0]['points'][0] if prepend else self._nwk_chain[-1]['points'][-1]
            return list(reversed(pts)) if d(pts[-1], anchor) < d(pts[0], anchor) else list(pts)
        return list(pts)

    def _redraw_nwk_band(self):
        if self._nwk_perm_band:
            try:
                self.canvas.scene().removeItem(self._nwk_perm_band)
            except Exception:
                pass
            self._nwk_perm_band = None
        if not self._nwk_chain:
            return
        band = QgsRubberBand(self.canvas, _LINE_GEOM)
        band.setColor(QColor(255, 235, 59, 230))  # yellow — the selected pipe chain
        band.setWidth(4)
        all_pts = []
        for entry in self._nwk_chain:
            all_pts.extend(entry['points'])
        band.setToGeometry(QgsGeometry.fromPolylineXY(all_pts), None)
        self._nwk_perm_band = band

    def _try_add_pipe_feature(self, feat):
        """Validate one pipe feature against the current field mappings
        and the current chain, then add it — extending whichever end it
        actually connects to. Its own US node matching the chain's current
        DS end extends downstream (appended at the end, normal case); its
        own DS node matching the chain's current US start extends
        upstream (inserted at the start, and every existing entry's
        chainage shifted along to make room, so chainage 0 always stays
        at the new upstream-most point). Returns (True, label) on success,
        (False, message) on failure — message is None for a silent no-op
        (re-clicking the same feature), otherwise text for a status label.
        Shared by the interactive single click and the Ctrl+click
        downstream auto-trace, so both go through the exact same
        validation/orientation/chainage logic."""
        id_field  = self._nwk_pipe_id_field.currentField()
        us_field  = self._nwk_us_node_field.currentField()
        ds_field  = self._nwk_ds_node_field.currentField()
        usi_field = self._nwk_us_invert_field.currentField()
        dsi_field = self._nwk_ds_invert_field.currentField()
        if not (us_field and ds_field and usi_field and dsi_field):
            return False, 'Map the Upstream/Downstream Node ID and Invert fields first.'

        if self._nwk_chain and self._nwk_chain[-1]['fid'] == feat.id():
            return False, None  # same feature clicked twice in a row — ignore

        def _num(v):
            try: return float(v)
            except (TypeError, ValueError): return None

        us_node, ds_node = feat[us_field], feat[ds_field]
        us_inv, ds_inv    = _num(feat[usi_field]), _num(feat[dsi_field])
        label = (str(feat[id_field]) if id_field and feat[id_field] not in (None, '')
                 else f'Pipe {feat.id()}')

        dia_field  = self._nwk_diameter_field.currentField()
        dia_mm     = _num(feat[dia_field]) if dia_field else None
        diameter_m = (dia_mm / 1000.0) if dia_mm is not None else None

        if us_inv is None or ds_inv is None:
            return False, f"'{label}' is missing an invert value — skipped."

        geom = feat.geometry()
        if geom is None or geom.isEmpty():
            return False, f"'{label}' has no geometry — skipped."
        if geom.isMultipart():
            geom = geom.mergeLines()
        pts = geom.asPolyline()
        if len(pts) < 2:
            return False, f"'{label}' has invalid geometry — skipped."

        prepend = False
        if self._nwk_chain:
            first, last = self._nwk_chain[0], self._nwk_chain[-1]
            connects_ds = str(us_node).strip() == str(last['ds_node']).strip()
            connects_us = str(ds_node).strip() == str(first['us_node']).strip()
            if not connects_ds and not connects_us:
                return False, (
                    f"'{label}' doesn't connect to either end of the current chain "
                    f"(upstream node '{first['us_node']}' or downstream node "
                    f"'{last['ds_node']}') — click a connected pipe, or Clear to start over."
                )
            prepend = connects_us and not connects_ds

        oriented = self._orient_pipe_points(pts, us_node, ds_node, prepend)
        seg_geom = QgsGeometry.fromPolylineXY(oriented)
        length   = seg_geom.length()

        entry = {
            'fid': feat.id(), 'label': label,
            'us_node': us_node, 'ds_node': ds_node,
            'us_invert': us_inv, 'ds_invert': ds_inv,
            'diameter_m': diameter_m,
            'points': oriented, 'length': length,
        }

        if prepend:
            for e in self._nwk_chain:
                e['ch_start'] += length
                e['ch_end']   += length
            entry['ch_start'], entry['ch_end'] = 0.0, length
            self._nwk_chain.insert(0, entry)
            self._nwk_insert_ends.append('start')
        else:
            ch_start = self._nwk_chain[-1]['ch_end'] if self._nwk_chain else 0.0
            entry['ch_start'], entry['ch_end'] = ch_start, ch_start + length
            self._nwk_chain.append(entry)
            self._nwk_insert_ends.append('end')

        # A prepend shifts every existing chainage, and any add can change
        # which manholes have ghost candidates — a previously-selected
        # ghost's chainage/validity can no longer be assumed, so drop the
        # selection rather than risk showing a stale or wrong one. It's
        # cheap to re-select from the chart after the profile updates.
        self._set_selected_ghost_manhole(None)

        return True, label

    def _on_pipe_clicked(self, feat, click_pt, ctrl_held=False):
        if self._active_tab != _TAB_NETWORK:
            return
        if feat is None:
            self.lbl_nwk_status.setText('No pipe found near that click — try clicking closer to a pipe.')
            self.lbl_nwk_status.setStyleSheet('color:#E53935;font-style:italic;font-size:11px;')
            return

        if ctrl_held:
            self._trace_downstream_from(feat)
            return

        ok, msg = self._try_add_pipe_feature(feat)
        if not ok:
            if msg == 'Map the Upstream/Downstream Node ID and Invert fields first.':
                QMessageBox.warning(self, 'Advanced Profile Tool', msg)
                self.btn_nwk_click.setChecked(False)
                self._toggle_nwk_pipe_tool(False)
            elif msg:
                self.lbl_nwk_status.setText(msg)
                self.lbl_nwk_status.setStyleSheet('color:#E53935;font-style:italic;font-size:11px;')
            return

        self._redraw_nwk_band()
        n, total = len(self._nwk_chain), self._nwk_chain[-1]['ch_end']
        self.lbl_nwk_status.setText(
            f'{n} pipe(s), {total:.1f} m — click the next upstream or downstream pipe '
            f'(Ctrl+click a pipe to auto-trace downstream), or right-click to finish.'
        )
        self.lbl_nwk_status.setStyleSheet('color:#43A047;font-style:italic;font-size:11px;')
        self._build_1d_profile()

    def _trace_downstream_from(self, start_feat):
        """Ctrl+click on a pipe: auto-trace every pipe downstream of it and
        build the whole chain in one go — mirrors InfoWorks ICM's 'trace
        downstream' — instead of clicking each pipe individually. Replaces
        whatever chain currently exists (a fresh trace, not a continuation
        of manual clicks). Stops at a dead end/outfall (no pipe's US node
        matches), a fork (more than one candidate pipe shares that US
        node — the first one found wins, deterministic but arbitrary,
        since one long-section can't show a branching network), or if a
        pipe already in the trace would repeat (a loop in the data)."""
        us_field  = self._nwk_us_node_field.currentField()
        ds_field  = self._nwk_ds_node_field.currentField()
        usi_field = self._nwk_us_invert_field.currentField()
        dsi_field = self._nwk_ds_invert_field.currentField()
        if not (us_field and ds_field and usi_field and dsi_field):
            QMessageBox.warning(self, 'Advanced Profile Tool',
                'Map the Upstream/Downstream Node ID and Invert fields first.')
            return
        pipe_lyr = self._nwk_pipe_combo.currentLayer()
        if pipe_lyr is None:
            return

        # US-node -> feature index, built once so each trace step is O(1)
        # instead of scanning the whole layer again. First feature found
        # for a given US node wins if there's a genuine fork in the data.
        by_us_node = {}
        for f in pipe_lyr.getFeatures():
            v = f[us_field]
            if v not in (None, ''):
                by_us_node.setdefault(str(v).strip(), f)

        self._clear_nwk_chain(refresh=False)

        feat = start_feat
        visited = set()
        stop_reason = None
        while feat is not None and feat.id() not in visited:
            visited.add(feat.id())
            ok, msg = self._try_add_pipe_feature(feat)
            if not ok:
                stop_reason = msg
                break
            ds_node = feat[ds_field]
            feat = by_us_node.get(str(ds_node).strip()) if ds_node not in (None, '') else None

        self._redraw_nwk_band()
        if self._nwk_chain:
            n, total = len(self._nwk_chain), self._nwk_chain[-1]['ch_end']
            tail = f' Stopped: {stop_reason}' if stop_reason else ''
            self.lbl_nwk_status.setText(f'Traced {n} pipe(s) downstream, {total:.1f} m.{tail}')
            self.lbl_nwk_status.setStyleSheet('color:#1565C0;font-style:italic;font-size:11px;')
            self._build_1d_profile()
        else:
            self.lbl_nwk_status.setText(stop_reason or 'Could not trace from that pipe.')
            self.lbl_nwk_status.setStyleSheet('color:#E53935;font-style:italic;font-size:11px;')

    def _undo_last_pipe(self):
        """Remove whichever pipe was added most recently, regardless of
        whether it was appended downstream or prepended upstream — the
        _nwk_insert_ends stack (pushed by _try_add_pipe_feature) records
        which end each click actually landed on, so Undo pops the right
        one instead of always assuming the end of the list."""
        if not self._nwk_chain:
            return
        where = self._nwk_insert_ends.pop() if self._nwk_insert_ends else 'end'
        if where == 'start':
            removed = self._nwk_chain.pop(0)
            shift = removed['length']
            for e in self._nwk_chain:
                e['ch_start'] -= shift
                e['ch_end']   -= shift
        else:
            self._nwk_chain.pop()
        self._set_selected_ghost_manhole(None)  # chainages/candidates may have shifted
        self._redraw_nwk_band()
        if self._nwk_chain:
            n, total = len(self._nwk_chain), self._nwk_chain[-1]['ch_end']
            self.lbl_nwk_status.setText(
                f'{n} pipe(s), {total:.1f} m — click the next upstream or downstream pipe, '
                f'or right-click to finish.'
            )
            self.lbl_nwk_status.setStyleSheet('color:#43A047;font-style:italic;font-size:11px;')
            self._build_1d_profile()
        else:
            self._clear_nwk_chain(refresh=True)

    def _clear_nwk_chain(self, refresh=True):
        self._nwk_chain       = []
        self._nwk_insert_ends = []
        self._nwk_ghost_candidates       = []
        self._set_selected_ghost_manhole(None)
        self._close_all_xs_dialogs()
        self._ch_cursors        = []
        self._ch_cursor_artists = []
        self._clear_cursor_map_points()
        if self._nwk_perm_band:
            try:
                self.canvas.scene().removeItem(self._nwk_perm_band)
            except Exception:
                pass
            self._nwk_perm_band = None
        if hasattr(self, 'lbl_nwk_status'):
            self.lbl_nwk_status.setText('Pipe chain: none selected')
            self.lbl_nwk_status.setStyleSheet('color:gray;font-style:italic;font-size:11px;')
        if refresh and self._active_tab == _TAB_NETWORK:
            self.profile_geom        = None
            self._profile_chainages  = []
            self._profile_data_store = {}
            self._nwk_manhole_artists = []
            if MATPLOTLIB_AVAILABLE:
                self._reset_axes()
                self.canvas_plot.draw()
            if self.btn_save_png is not None:
                self.btn_save_png.setEnabled(False)

    # ---- ground-overlay row glue (reuses the shared _add_raster_row /
    # _add_vector_row builders — see their own docstrings) ----------------

    def _add_nwk_raster_row(self):
        self._add_raster_row(self._nwk_raster_rows, self._nwk_raster_layout,
                              on_data_change=self._trigger_1d_update,
                              on_style_change=self._refresh_1d_plot)

    def _add_nwk_vector_row(self):
        self._add_vector_row(self._nwk_vector_rows, self._nwk_vector_layout,
                              on_data_change=self._trigger_1d_update,
                              on_style_change=self._refresh_1d_plot,
                              on_field_changed=self._on_nwk_zfield_changed,
                              refresh_previews=self._refresh_1d_col_previews)

    def _on_nwk_zfield_changed(self):
        self._refresh_1d_col_previews()
        self._trigger_1d_update()

    def _refresh_1d_col_previews(self):
        raster_entries, vector_entries, _ = self._collect_entries(
            self._nwk_raster_rows, self._nwk_vector_rows
        )
        col_names = ['Pipe Invert (m)']
        if any(e.get('diameter_m') for e in self._nwk_chain):
            col_names.append('Pipe Sill (Top) (m)')
        col_names += [col for _, col in raster_entries] + [col for _, _, col in vector_entries]
        self._update_win_col_combos(col_names)

    def _trigger_1d_update(self):
        self._rebuild_flow_arrows()
        if self._active_tab == _TAB_NETWORK and self._nwk_chain:
            self._build_1d_profile()

    _NWK_INVERT_META = {
        'color': QColor('#5D4037'), 'visible': True,
        'linestyle': '-', 'linewidth': 2.2, 'alpha': 1.0,
    }
    _NWK_SOFFIT_META = {
        'color': QColor('#A1887F'), 'visible': True,
        'linestyle': '--', 'linewidth': 1.6, 'alpha': 1.0,
    }

    def _refresh_1d_plot(self):
        """Restyle only (colour/linestyle/width/opacity/visibility) without
        re-running ground extraction or re-tracing the network — mirrors
        _refresh_plot()'s role for the Layer Profile tab."""
        if not self._profile_chainages or not MATPLOTLIB_AVAILABLE:
            return
        col_meta = {'Pipe Invert (m)': dict(self._NWK_INVERT_META)}
        if 'Pipe Sill (Top) (m)' in self._profile_data_store:
            col_meta['Pipe Sill (Top) (m)'] = dict(self._NWK_SOFFIT_META)
        col_meta.update(self._collect_plot_meta(self._nwk_raster_rows, self._nwk_vector_rows))
        self._plot(self._profile_chainages, self._profile_data_store, col_meta)
        self._draw_1d_decorations(getattr(self, '_nwk_manhole_info', []))

    def _build_1d_profile(self, show_warnings=False):
        if not MATPLOTLIB_AVAILABLE:
            return
        if not self._nwk_chain:
            if show_warnings:
                QMessageBox.warning(self, 'Advanced Profile Tool',
                                     'Click pipes on the map to build a chain first.')
            return

        # Pipe invert (and, where a diameter is mapped, sill/top = invert +
        # diameter) series, with a duplicated boundary point (tiny epsilon
        # apart) at each interior junction so a genuine invert drop at a
        # manhole renders as a sharp step rather than being smoothed away.
        eps = 1e-4
        pipe_ch, pipe_inv, pipe_soffit = [], [], []
        for i, entry in enumerate(self._nwk_chain):
            dia = entry.get('diameter_m')
            pipe_ch.append(entry['ch_start'] + (eps if i > 0 else 0.0))
            pipe_inv.append(entry['us_invert'])
            pipe_soffit.append(entry['us_invert'] + dia if dia else None)
            pipe_ch.append(entry['ch_end'])
            pipe_inv.append(entry['ds_invert'])
            pipe_soffit.append(entry['ds_invert'] + dia if dia else None)

        # One manhole marker per unique node along the chain.
        manholes = []
        for i, entry in enumerate(self._nwk_chain):
            if i == 0:
                info = self._nwk_node_info(entry['us_node'])
                manholes.append({
                    'id': entry['us_node'], 'chainage': entry['ch_start'],
                    'cover': info.get('cover'),
                    'invert': info.get('invert', entry['us_invert']),
                })
            info = self._nwk_node_info(entry['ds_node'])
            manholes.append({
                'id': entry['ds_node'], 'chainage': entry['ch_end'],
                'cover': info.get('cover'),
                'invert': info.get('invert', entry['ds_invert']),
            })

        # Concatenate the whole chain into one geometry — from here on this
        # behaves exactly like a drawn/selected Layer Profile line (hover
        # cursor, CSV/SHP export, PNG save, and the '⌇'/'⊥ XS' chart tools
        # all keep working unmodified, since all of those only ever read
        # self.profile_geom/_profile_chainages/_profile_data_store).
        all_pts = []
        for entry in self._nwk_chain:
            all_pts.extend(entry['points'])
        self.profile_geom = QgsGeometry.fromPolylineXY(all_pts)

        raster_entries, vector_entries, ground_meta = self._collect_entries(
            self._nwk_raster_rows, self._nwk_vector_rows
        )
        ground_data, ground_ch = {}, []
        if raster_entries or vector_entries:
            ground_data, ground_ch = self._extract(
                self.profile_geom, raster_entries, vector_entries,
                self.interval_spin.value()
            )

        xs = sorted(set(round(c, 6) for c in pipe_ch) | set(round(c, 6) for c in ground_ch))
        xs_arr = np.array(xs, dtype=float)

        profile_data = {'Pipe Invert (m)': np.interp(xs_arr, pipe_ch, pipe_inv).tolist()}
        col_meta = {'Pipe Invert (m)': dict(self._NWK_INVERT_META)}

        if any(v is not None for v in pipe_soffit):
            soffit_arr = np.array([v if v is not None else np.nan for v in pipe_soffit], dtype=float)
            interped_soffit = np.interp(xs_arr, pipe_ch, soffit_arr)
            profile_data['Pipe Sill (Top) (m)'] = [
                None if np.isnan(v) else float(v) for v in interped_soffit
            ]
            col_meta['Pipe Sill (Top) (m)'] = dict(self._NWK_SOFFIT_META)

        if ground_ch:
            g_ch_arr = np.array(ground_ch, dtype=float)
            for col, vals in ground_data.items():
                v_arr = np.array([v if v is not None else np.nan for v in vals], dtype=float)
                interped = np.interp(xs_arr, g_ch_arr, v_arr, left=np.nan, right=np.nan)
                profile_data[col] = [None if np.isnan(v) else float(v) for v in interped]
            col_meta.update(ground_meta)

        self._nwk_manhole_info  = manholes
        self._profile_chainages  = xs
        self._profile_data_store = profile_data
        self._plot(xs, profile_data, col_meta)
        self._draw_1d_decorations(manholes)
        if self.btn_save_png is not None:
            self.btn_save_png.setEnabled(True)
        self.lbl_status.setText(
            f'Network Profile — {len(self._nwk_chain)} pipe(s), '
            f'{self._nwk_chain[-1]["ch_end"]:.1f} m. Click "Save Plot" to export results.'
        )

    def _draw_1d_decorations(self, manholes):
        """Everything drawn on top of the base _plot() output for the
        Network Profile tab — manhole symbols (including the
        ghost-candidate hatching), the pipe barrel, and the
        currently-selected ghost profile (if any) — plus the one Y-range
        fix-up they all need. Called after every _plot() call in Network
        Profile mode (full rebuild or style-only refresh alike), since
        _plot()'s own ax.clear() wipes all of this every time."""
        by_ds_node = self._build_ghost_ds_index()
        self._nwk_ghost_candidates = self._compute_ghost_candidates(by_ds_node)

        ghost_branches_all = []
        if self._nwk_selected_ghost_manhole is not None:
            sel_id, sel_ch = self._nwk_selected_ghost_manhole
            if any(ch == sel_ch for _nid, ch in self._nwk_ghost_candidates):
                ghost_branches_all = self._compute_ghost_branches_for_node(sel_id, sel_ch, by_ds_node)
            else:
                self._set_selected_ghost_manhole(None)  # chain changed — no longer valid

        self._sync_ghost_branch_spinner(len(ghost_branches_all))
        # A junction can have more than one other pipe joining it (a real
        # fork) — only the ONE picked by the 'branch' stepper is ever
        # drawn, per the explicit request that a manhole with 3+ pipes
        # should be stepped through rather than all shown at once.
        ghost_branches = []
        if ghost_branches_all:
            idx = min(self._nwk_ghost_branch_index, len(ghost_branches_all) - 1)
            ghost_branches = [ghost_branches_all[idx]]

        ghost_manholes = [mh for br in ghost_branches for mh in br['manholes']]

        # Y-range first — manholes with no cover/invert bar fall back to
        # the axis's own vertical midpoint for their ID label, so that
        # needs to already reflect the pipe soffit/cover/ghost extension.
        self._extend_ylim_for_1d(manholes, ghost_branches)
        # X-range too — _plot() sets xlim from only the main/ground
        # chainage grid, which never includes a ghost's negative chainage
        # (it's computed and drawn entirely afterwards, here). Without
        # this, a ghost pipe further upstream than the current view got
        # clipped at the axes edge while its text label — which
        # matplotlib does NOT clip to the axes by default — kept
        # rendering anyway, floating outside the plot box with no visible
        # pipe under it.
        self._extend_xlim_for_ghost(ghost_branches)
        self._draw_manhole_symbols(manholes, ghost_manholes)
        self._draw_pipe_barrel(ghost_branches)
        self._update_ghost_pipe_map_band(ghost_branches)
        self.canvas_plot.draw_idle()

    def _extend_xlim_for_ghost(self, ghost_branches):
        """Stretch the X range left to fit the currently-shown ghost branch
        if it extends further upstream (more negative chainage) than the
        main profile's own view — never shrinks it."""
        if not ghost_branches:
            return
        chs = [e['ch_start'] for br in ghost_branches for e in br['entries']]
        if not chs:
            return
        xmin, xmax = self.ax.get_xlim()
        new_min = min(xmin, min(chs))
        if new_min < xmin:
            pad = max(1.0, (xmax - xmin) * 0.02)
            self.ax.set_xlim(new_min - pad, xmax)

    def _draw_pipe_barrel(self, ghost_branches=()):
        """Shade the whole pipe body (invert to soffit) for every pipe that
        has a mapped Diameter, so the long-section shows the actual pipe,
        not just its invert — plus, for every pipe regardless of whether a
        diameter was mapped, its slope as a percentage above the pipe, and
        (only where a diameter is known) the diameter in mm inside the
        pipe. Drawn per pipe segment directly from self._nwk_chain (not
        through the shared xs/_plot() series pipeline) so each pipe's own
        constant diameter/slope renders cleanly between its own two
        endpoints, with a hard edge at every manhole.

        Also draws every pipe entry of the currently-selected ghost
        branch(es), if any, through the exact same per-segment logic —
        see _draw_one_pipe_segment — so Slope/Diameter labels behave
        identically for the main chain and a ghost (same checkboxes, same
        gating), just styled to read as a ghost (red, transparent, no
        hatch, dotted sill) rather than the main chain's blue/hatched/
        dashed-sill styling."""
        self._nwk_pipe_artists = []
        if not MATPLOTLIB_AVAILABLE:
            return
        ax = self.ax
        for entry in self._nwk_chain:
            self._draw_one_pipe_segment(ax, entry, is_ghost=False)
        for br in ghost_branches:
            for entry in br['entries']:
                self._draw_one_pipe_segment(ax, entry, is_ghost=True)

    def _draw_one_pipe_segment(self, ax, entry, is_ghost):
        """One pipe's worth of decoration: barrel shading (+ sill line and
        invert line for a ghost — the main chain's own invert/sill are
        real _plot() series already, so it only needs the fill/labels),
        Diameter label, and Slope % label. Shared by the main chain and
        any ghost branch so both get identical label behaviour, per the
        explicit request that labels 'work for both real profile and
        ghost profile'."""
        ch0, ch1   = entry['ch_start'], entry['ch_end']
        inv0, inv1 = entry['us_invert'], entry['ds_invert']
        length     = entry.get('length') or (ch1 - ch0)
        dia        = entry.get('diameter_m')
        mid_ch     = (ch0 + ch1) / 2.0
        label_color = '#B71C1C' if is_ghost else '#37474F'
        label_alpha = 0.85 if is_ghost else 1.0

        if is_ghost:
            ln, = ax.plot([ch0, ch1], [inv0, inv1], color='#EF5350',
                          linewidth=1.6, linestyle='--', alpha=0.8, zorder=1)
            self._nwk_pipe_artists.append(ln)

        if dia:
            sof0, sof1 = inv0 + dia, inv1 + dia
            if is_ghost:
                fill = ax.fill_between([ch0, ch1], [inv0, inv1], [sof0, sof1],
                                        facecolor='#F44336', edgecolor='none',
                                        alpha=0.10, zorder=1)
                sill_ln, = ax.plot([ch0, ch1], [sof0, sof1], color='#E57373',
                                    linewidth=1.2, linestyle=':', alpha=0.85, zorder=1)
                self._nwk_pipe_artists.append(sill_ln)
            else:
                # The real 'Pipe Sill (Top) (m)' series (see _build_1d_profile)
                # already draws this line for the main chain.
                fill = ax.fill_between([ch0, ch1], [inv0, inv1], [sof0, sof1],
                                        facecolor='#BBDEFB', edgecolor='#42A5F5',
                                        hatch='///', linewidth=0.4, alpha=0.55, zorder=2)
            self._nwk_pipe_artists.append(fill)
            mid_top = (sof0 + sof1) / 2.0

            if self._nwk_show_diameter:
                dia_txt = ax.text(
                    mid_ch, (inv0 + inv1) / 2.0 + dia / 2.0, f'{dia * 1000:.0f}⌀',
                    ha='center', va='center', fontsize=6.5, fontweight='bold',
                    color=label_color if is_ghost else '#3E2723', alpha=label_alpha, zorder=5,
                )
                self._nwk_pipe_artists.append(dia_txt)
        else:
            mid_top = (inv0 + inv1) / 2.0

        # Slope (%), above the pipe at its midpoint — shown for every
        # pipe, diameter mapped or not, since it only needs invert/length.
        if self._nwk_show_slope and length > 1e-6:
            slope_pct = (inv0 - inv1) / length * 100.0
            slope_txt = ax.annotate(
                f'{slope_pct:.2f}%', xy=(mid_ch, mid_top), xytext=(0, 4),
                textcoords='offset points', ha='center', va='bottom',
                fontsize=6.5, color=label_color, alpha=label_alpha, zorder=5,
            )
            self._nwk_pipe_artists.append(slope_txt)

    def _extend_ylim_for_1d(self, manholes, ghost_branches=()):
        """Auto Y-scaling in _plot() only sees the data SERIES it's handed
        (Pipe Invert, ground level) — manhole cover levels, the pipe
        soffit (invert + diameter), and any ghost branches are all drawn
        afterwards as decoration, so stretch Win 1's Y range to include
        them if they'd otherwise be clipped off the top/bottom. Only
        touches the range when Win 1 is in Auto mode — an explicit manual
        Y range someone set is left alone."""
        if not self._win_cfgs or not self._win_cfgs[0]['auto_cb'].isChecked():
            return
        vals = []
        for entry in self._nwk_chain:
            dia = entry.get('diameter_m')
            if dia:
                vals.append(entry['us_invert'] + dia)
                vals.append(entry['ds_invert'] + dia)
        for mh in manholes:
            if mh.get('cover') is not None:
                vals.append(mh['cover'])
        for br in ghost_branches:
            for e in br['entries']:
                vals.append(e['us_invert'])
                vals.append(e['ds_invert'])
                if e.get('diameter_m'):
                    vals.append(e['us_invert'] + e['diameter_m'])
                    vals.append(e['ds_invert'] + e['diameter_m'])
            for mh in br['manholes']:
                if mh.get('cover') is not None:
                    vals.append(mh['cover'])
        if not vals:
            return
        ymin, ymax = self.ax.get_ylim()
        top = max(ymax, max(vals))
        bot = min(ymin, min(vals))
        if (bot, top) != (ymin, ymax):
            pad = max(0.3, (top - bot) * 0.05)
            self.ax.set_ylim(bot - pad, top + pad)

    def _build_ghost_ds_index(self):
        """{ds_node_value(str) -> [feature, ...]} across the WHOLE pipe
        layer — every pipe flowing into a given node, chain or not. Built
        fresh on every decoration pass (chain sizes here are small enough
        that this is cheap) so it never goes stale as the chain changes."""
        us_field  = self._nwk_us_node_field.currentField()
        ds_field  = self._nwk_ds_node_field.currentField()
        usi_field = self._nwk_us_invert_field.currentField()
        dsi_field = self._nwk_ds_invert_field.currentField()
        if not (us_field and ds_field and usi_field and dsi_field):
            return {}
        pipe_lyr = self._nwk_pipe_combo.currentLayer()
        if pipe_lyr is None:
            return {}
        by_ds_node = {}
        for f in pipe_lyr.getFeatures():
            v = f[ds_field]
            if v not in (None, ''):
                by_ds_node.setdefault(str(v).strip(), []).append(f)
        return by_ds_node

    def _compute_ghost_candidates(self, by_ds_node):
        """Every manhole ALONG the current chain (its upstream-most start,
        every intermediate junction, and its downstream-most end) that has
        at least one OTHER pipe flowing into it — one not already part of
        the chain, i.e. coming from a different direction. These are the
        manholes _draw_manhole_symbols hatches red and that
        _try_select_ghost_manhole will accept a click on.

        Returns [(node_id, chainage), ...]."""
        if not self._nwk_chain or not by_ds_node:
            return []
        chain_fids = {e['fid'] for e in self._nwk_chain}
        junctions = [(self._nwk_chain[0]['us_node'], self._nwk_chain[0]['ch_start'])]
        junctions += [(e['ds_node'], e['ch_end']) for e in self._nwk_chain]
        return [
            (node_id, ch) for node_id, ch in junctions
            if any(f.id() not in chain_fids for f in by_ds_node.get(str(node_id).strip(), []))
        ]

    def _compute_ghost_branches_for_node(self, node_id, node_ch, by_ds_node):
        """Trace every OTHER pipe joining node_id (i.e. not part of the
        main chain) upstream, up to self._nwk_ghost_depth pipes each
        (fewer if it hits a dead end or would repeat a pipe). A branch's
        own traced length is also capped at the main chain's total length,
        whichever is smaller, per the explicit design intent: a ghost is a
        reference for what's joining at a junction, not a second full
        profile.

        Each traced pipe is returned as a full pipe-entry dict — same
        shape as self._nwk_chain's own entries (ch_start/ch_end/us_invert/
        ds_invert/diameter_m/length) — so it can be drawn through the
        exact same _draw_one_pipe_segment() as the main chain, giving
        identical Slope/Diameter label behaviour for a ghost, per the
        explicit request that labels 'work for both real profile and
        ghost profile'. Chainages run BACKWARDS from the junction's own
        chainage (mirroring the branch going upstream, away from the
        junction) — e.g. a branch joining at chainage 150 with a 40 m
        first pipe has that pipe's far end at chainage 110. This
        deliberately reuses the same X axis as the main chain rather than
        a separate one, exactly as a flood modeller sketching this by hand
        would lay it out for a quick 'does this line up' comparison at the
        junction — it is expected to overlap the main chain's own
        chainage range, that's the point of a ghost.

        Also returns one manhole dict (same shape as the main chain's own,
        via _nwk_node_info) per traced pipe's upstream node, so
        _draw_manhole_symbols can mark them too (dotted, per the explicit
        request) — the junction node itself is NOT included here since the
        main chain already draws (and hatches) it.

        Returns [{'entries': [...], 'manholes': [...], 'label': str}, ...]."""
        usi_field = self._nwk_us_invert_field.currentField()
        dsi_field = self._nwk_ds_invert_field.currentField()
        us_field  = self._nwk_us_node_field.currentField()
        id_field  = self._nwk_pipe_id_field.currentField()
        dia_field = self._nwk_diameter_field.currentField()
        if not (usi_field and dsi_field and us_field):
            return []
        chain_fids    = {e['fid'] for e in self._nwk_chain}
        max_total_len = self._nwk_chain[-1]['ch_end'] if self._nwk_chain else 0.0

        def _num(v):
            try: return float(v)
            except (TypeError, ValueError): return None

        def _label_of(feat):
            v = feat[id_field] if id_field else None
            return str(v) if v not in (None, '') else f'Pipe {feat.id()}'

        branches = []
        for feat in by_ds_node.get(str(node_id).strip(), []):
            if feat.id() in chain_fids:
                continue  # this is the chain's own pipe into this node
            entries, manholes = [], []
            cur, visited, total_len, depth = feat, set(), 0.0, 0
            while cur is not None and cur.id() not in visited and depth < self._nwk_ghost_depth:
                us_inv, ds_inv = _num(cur[usi_field]), _num(cur[dsi_field])
                geom = cur.geometry()
                length = geom.length() if geom is not None and not geom.isEmpty() else None
                if us_inv is None or ds_inv is None or not length:
                    break
                if total_len + length > max_total_len:
                    break
                dia_mm     = _num(cur[dia_field]) if dia_field else None
                diameter_m = (dia_mm / 1000.0) if dia_mm is not None else None
                ch_end_this   = node_ch - total_len
                total_len    += length
                ch_start_this = node_ch - total_len
                pts = None
                if geom is not None and not geom.isEmpty():
                    pts_geom = geom.mergeLines() if geom.isMultipart() else geom
                    pts = pts_geom.asPolyline()
                entries.append({
                    'ch_start': ch_start_this, 'ch_end': ch_end_this,
                    'us_invert': us_inv, 'ds_invert': ds_inv,
                    'diameter_m': diameter_m, 'length': length,
                    'points': pts,
                })
                visited.add(cur.id())
                us_of_cur = cur[us_field]
                info = self._nwk_node_info(us_of_cur)
                manholes.append({
                    'id': us_of_cur, 'chainage': ch_start_this,
                    'cover': info.get('cover'), 'invert': info.get('invert', us_inv),
                    'diameter_m': diameter_m,
                })
                depth += 1
                nxt = by_ds_node.get(str(us_of_cur).strip(), []) if us_of_cur not in (None, '') else []
                cur = nxt[0] if nxt else None
            if entries:
                branches.append({'entries': entries, 'manholes': manholes, 'label': _label_of(feat)})
        return branches

    def _draw_manhole_symbols(self, manholes, ghost_manholes=()):
        """Vertical marker at each manhole chainage, drawn on top of the
        base _plot() output — an additive decoration step (same idea as
        the existing cut/fill shading) so _plot() itself stays completely
        generic and unaware of pipe networks.

        Label layout: the Node/Manhole ID sits at the vertical MIDDLE of
        the cover-to-invert bar, on one side of it; DTI (Depth To Invert
        = Cover Level - Invert Level) sits at the same height on the other
        side.

        Any manhole with an OTHER pipe joining it (a ghost candidate — see
        _compute_ghost_candidates, computed just before this in
        _draw_1d_decorations) gets a full-height hatched vertical band
        behind everything else at that chainage: red if it's just a
        candidate, purple (matching the ghost line's own colour) if it's
        the one currently selected — a visual cue AND the click target for
        _try_select_ghost_manhole.

        ghost_manholes (the currently-selected ghost branch's own internal
        nodes, from _compute_ghost_branches_for_node) get the same ID/DTI
        labels — same checkboxes, same gating, per the explicit request
        that labels 'work for both real profile and ghost profile' — but
        drawn dotted/muted rather than the main chain's solid grey bar, to
        read clearly as a ghost."""
        self._nwk_manhole_artists = []
        if not manholes or not MATPLOTLIB_AVAILABLE:
            return
        ax = self.ax
        ghost_chainages = {ch for _nid, ch in self._nwk_ghost_candidates}
        selected_ch = (self._nwk_selected_ghost_manhole[1]
                       if self._nwk_selected_ghost_manhole else None)
        total_len = self._nwk_chain[-1]['ch_end'] if self._nwk_chain else 1.0
        halfwidth = max(0.5, total_len * 0.006)

        for mh in manholes:
            ch      = mh['chainage']
            cover   = mh.get('cover')
            invert  = mh.get('invert')
            has_bar = cover is not None and invert is not None and cover > invert

            if ch in ghost_chainages:
                is_selected = selected_ch is not None and ch == selected_ch
                if has_bar:
                    pad = max(0.3, (cover - invert) * 0.25)
                    y0, y1 = invert - pad, cover + pad
                else:
                    ylo, yhi = ax.get_ylim()
                    y0, y1 = ylo + (yhi - ylo) * 0.30, yhi - (yhi - ylo) * 0.30
                span = ax.fill_between(
                    [ch - halfwidth, ch + halfwidth], [y0, y0], [y1, y1],
                    facecolor='#7E57C2' if is_selected else '#F44336',
                    alpha=0.32 if is_selected else 0.16,
                    hatch='//', edgecolor='none', zorder=0.3,
                )
                self._nwk_manhole_artists.append(span)

            if has_bar:
                ln, = ax.plot([ch, ch], [invert, cover], color='#616161',
                              linewidth=5.0, alpha=0.55, solid_capstyle='butt', zorder=3)
                self._nwk_manhole_artists.append(ln)
                mid_y = (cover + invert) / 2.0
            else:
                vl = ax.axvline(x=ch, color='#9E9E9E', linestyle=':',
                                 linewidth=0.8, alpha=0.6, zorder=1)
                self._nwk_manhole_artists.append(vl)
                mid_y = sum(ax.get_ylim()) / 2.0

            if self._nwk_show_id:
                id_txt = ax.annotate(
                    str(mh.get('id', '')), xy=(ch, mid_y), xytext=(-4, 0),
                    textcoords='offset points', rotation=90, fontsize=6.5,
                    ha='right', va='center', color='#212121', zorder=4,
                )
                self._nwk_manhole_artists.append(id_txt)

            if has_bar and self._nwk_show_dti:
                dti = cover - invert
                dti_txt = ax.annotate(
                    f'DTI {dti:.2f}', xy=(ch, mid_y), xytext=(4, 0),
                    textcoords='offset points', rotation=90, fontsize=6.5,
                    ha='left', va='center', color='#212121', zorder=4,
                )
                self._nwk_manhole_artists.append(dti_txt)

        for mh in ghost_manholes:
            ch      = mh['chainage']
            cover   = mh.get('cover')
            invert  = mh.get('invert')
            dia     = mh.get('diameter_m')
            has_cover = cover is not None and invert is not None and cover > invert
            # No mapped Cover Level for this node? Still draw at LEAST as
            # tall as its own pipe (invert to sill) rather than a bare
            # full-height line with nothing to visually anchor it to.
            top = cover if has_cover else (invert + dia if invert is not None and dia else None)

            if invert is not None and top is not None:
                ln, = ax.plot([ch, ch], [invert, top], color='#C62828',
                              linewidth=4.5, linestyle=(0, (1, 1.2)),
                              alpha=0.9, solid_capstyle='butt', zorder=3.5)
                self._nwk_manhole_artists.append(ln)
                mid_y = (invert + top) / 2.0
            else:
                vl = ax.axvline(x=ch, color='#C62828', linestyle=(0, (1, 1.2)),
                                 linewidth=1.8, alpha=0.75, zorder=1)
                self._nwk_manhole_artists.append(vl)
                mid_y = sum(ax.get_ylim()) / 2.0

            if self._nwk_show_id:
                id_txt = ax.annotate(
                    str(mh.get('id', '')), xy=(ch, mid_y), xytext=(-4, 0),
                    textcoords='offset points', rotation=90, fontsize=6,
                    style='italic', fontweight='bold', ha='right', va='center',
                    color='#B71C1C', zorder=4,
                    bbox=dict(boxstyle='round,pad=0.1', facecolor='white',
                              alpha=0.7, edgecolor='none'),
                )
                self._nwk_manhole_artists.append(id_txt)

            if has_cover and self._nwk_show_dti:
                dti = cover - invert
                dti_txt = ax.annotate(
                    f'DTI {dti:.2f}', xy=(ch, mid_y), xytext=(4, 0),
                    textcoords='offset points', rotation=90, fontsize=6,
                    style='italic', fontweight='bold', ha='left', va='center',
                    color='#B71C1C', zorder=4,
                    bbox=dict(boxstyle='round,pad=0.1', facecolor='white',
                              alpha=0.7, edgecolor='none'),
                )
                self._nwk_manhole_artists.append(dti_txt)

    # ------------------------------------------------------------------ Flow Direction Arrows

    _FLOW_WATCH_SIGNALS = (
        'featureAdded', 'featuresDeleted', 'geometryChanged',
        'attributeValueChanged', 'committedFeaturesAdded', 'editingStopped',
    )

    def _rewire_flow_arrow_watch(self, *_args):
        """Re-points the live-edit listeners at whichever pipe/node layers
        are currently selected, so adding/editing a feature on an
        already-selected layer refreshes the arrows immediately — not just
        when the layer dropdown itself is changed. Called whenever either
        combo's layerChanged fires."""
        for lyr in self._nwk_flow_watched_layers:
            for sig_name in self._FLOW_WATCH_SIGNALS:
                try:
                    getattr(lyr, sig_name).disconnect(self._rebuild_flow_arrows)
                except Exception:
                    pass
        self._nwk_flow_watched_layers = []

        for lyr in (self._nwk_pipe_combo.currentLayer(), self._nwk_node_combo.currentLayer()):
            if lyr is None:
                continue
            for sig_name in self._FLOW_WATCH_SIGNALS:
                try:
                    getattr(lyr, sig_name).connect(self._rebuild_flow_arrows)
                except Exception:
                    pass
            self._nwk_flow_watched_layers.append(lyr)

        # Pipe/node layer just switched — drop whatever arrows existed for
        # the PREVIOUS layer before (re)building for the new one, rather
        # than truncating/reusing the same layer object across a switch.
        self._clear_flow_arrows()
        self._rebuild_flow_arrows()

    def _rebuild_flow_arrows(self, *_args):
        """Auto-refreshes the Flow Direction Arrows layer — one rotated
        arrow at each pipe's midpoint, pointing from its Upstream to
        Downstream node — whenever the pipe/node layers, their US/DS/
        node ID fields, or the layers' own data change. No user action
        needed; ported from the standalone Network Processing plugin's
        own Network Profile tab.

        A pipe is skipped (no arrow drawn) if:
          - its US or DS node ID is blank
          - that ID doesn't match any feature on the node layer
          - the matched node doesn't actually sit at one of the pipe's own
            two end vertices (within NODE_SNAP_TOL) — i.e. the ID looks
            valid but doesn't describe this pipe's own geometry, so the
            "direction" it implies wouldn't mean anything.

        NODE_SNAP_TOL is deliberately not survey-tight — real manhole/pipe
        data is rarely snapped to sub-metre precision, so this only needs
        to be small relative to typical pipe lengths to still catch a
        genuinely wrong ID (one pointing at an unrelated node elsewhere in
        the network, not just a few metres off this pipe's own end).
        """
        if not self._nwk_flow_direction_cb.isChecked():
            self._clear_flow_arrows()
            return

        NODE_SNAP_TOL = 3.0  # metres

        pipe_layer = self._nwk_pipe_combo.currentLayer()
        node_layer = self._nwk_node_combo.currentLayer()
        us_field   = self._nwk_us_node_field.currentField()
        ds_field   = self._nwk_ds_node_field.currentField()
        id_field   = self._nwk_manhole_id_field.currentField()

        if not (pipe_layer and node_layer and us_field and ds_field and id_field):
            self._clear_flow_arrows()
            return

        node_geoms = {}
        for f in node_layer.getFeatures():
            val = f[id_field]
            if val is None:
                continue
            node_geoms[str(val).strip()] = f.geometry()

        rows = []  # (mid_point_geom, pipe_fid, us_id, ds_id, rotation_deg)
        n_total = n_missing_id = n_id_not_found = n_offset = 0
        for pf in pipe_layer.getFeatures():
            n_total += 1
            geom = pf.geometry()
            if geom is None or geom.isEmpty():
                continue

            us_val = pf[us_field]
            ds_val = pf[ds_field]
            if us_val is None or ds_val is None:
                n_missing_id += 1
                continue
            us_id = str(us_val).strip()
            ds_id = str(ds_val).strip()
            if not us_id or not ds_id:
                n_missing_id += 1
                continue

            us_geom = node_geoms.get(us_id)
            ds_geom = node_geoms.get(ds_id)
            if us_geom is None or ds_geom is None:
                n_id_not_found += 1
                continue

            if geom.isMultipart():
                parts = geom.asMultiPolyline()
                parts = [p for p in parts if p]
                if not parts:
                    continue
                start_pt, end_pt = parts[0][0], parts[-1][-1]
            else:
                pts = geom.asPolyline()
                if not pts:
                    continue
                start_pt, end_pt = pts[0], pts[-1]

            us_pt = us_geom.asPoint()
            ds_pt = ds_geom.asPoint()

            # The US/DS node IDs must actually describe THIS pipe's own two
            # ends (in either order) — otherwise the data doesn't make sense
            # for this pipe and the direction would be meaningless.
            us_at_start = us_pt.distance(start_pt) <= NODE_SNAP_TOL
            us_at_end    = us_pt.distance(end_pt)   <= NODE_SNAP_TOL
            ds_at_start  = ds_pt.distance(start_pt) <= NODE_SNAP_TOL
            ds_at_end    = ds_pt.distance(end_pt)   <= NODE_SNAP_TOL
            if not ((us_at_start and ds_at_end) or (us_at_end and ds_at_start)):
                n_offset += 1
                continue

            dx = ds_pt.x() - us_pt.x()
            dy = ds_pt.y() - us_pt.y()
            if dx == 0 and dy == 0:
                continue  # coincident nodes — no direction to show
            # Geographic bearing (0 = North, clockwise) from standard math angle
            rotation = (450 - math.degrees(math.atan2(dy, dx))) % 360

            mid_geom = geom.interpolate(geom.length() / 2.0)
            rows.append((mid_geom, pf.id(), us_id, ds_id, rotation))

        try:
            _level = Qgis.MessageLevel.Info if hasattr(Qgis, 'MessageLevel') else Qgis.Info
            QgsMessageLog.logMessage(
                f'Flow arrows: {len(rows)} shown of {n_total} pipes '
                f'(skipped: {n_missing_id} missing ID, {n_id_not_found} ID not found on node layer, '
                f'{n_offset} node not at pipe end beyond {NODE_SNAP_TOL:g}m).',
                'Advanced Profile Tool', level=_level,
            )
        except Exception:
            pass

        if not rows:
            self._clear_flow_arrows()
            return

        lyr = self._nwk_flow_arrow_layer
        if lyr is None or QgsProject.instance().mapLayer(lyr.id()) is None:
            lyr = QgsVectorLayer(
                f'Point?crs={pipe_layer.crs().authid()}', 'Flow Direction Arrows', 'memory'
            )
            dp = lyr.dataProvider()
            dp.addAttributes([
                QgsField('pipe_fid', QVariant.Int),
                QgsField('US_Node', QVariant.String, len=254),
                QgsField('DS_Node', QVariant.String, len=254),
                QgsField('rotation', QVariant.Double),
            ])
            lyr.updateFields()
            sym = QgsMarkerSymbol.createSimple({
                'name': 'arrow', 'color': '#37474F', 'outline_color': '#37474F', 'size': '4.2',
            })
            sym.setDataDefinedAngle(QgsProperty.fromField('rotation'))
            lyr.renderer().setSymbol(sym)
            QgsProject.instance().addMapLayer(lyr)
            self._nwk_flow_arrow_layer = lyr

        dp = lyr.dataProvider()
        dp.truncate()
        feats = []
        for mid_geom, pipe_fid, us_id, ds_id, rotation in rows:
            feat = QgsFeature(lyr.fields())
            feat.setGeometry(mid_geom)
            feat.setAttributes([pipe_fid, us_id, ds_id, rotation])
            feats.append(feat)
        dp.addFeatures(feats)
        lyr.updateExtents()
        lyr.triggerRepaint()

    def _clear_flow_arrows(self):
        lyr = self._nwk_flow_arrow_layer
        if lyr is None:
            return
        try:
            if QgsProject.instance().mapLayer(lyr.id()) is not None:
                QgsProject.instance().removeMapLayer(lyr.id())
        except Exception:
            pass
        self._nwk_flow_arrow_layer = None
        # Removing the layer doesn't always force an immediate repaint, so
        # the old arrows can stay visible on screen until something else
        # happens to trigger a redraw — force one explicitly.
        try:
            self.canvas.refresh()
        except Exception:
            pass

    def _refresh_plot(self):
        """Restyle-only redraw. Every Profile Windows control (Auto,
        Y-range, Name, Data checklist, Show Difference, its Y1/Y2 combos)
        is wired straight to this one method."""
        if self._active_tab == _TAB_NETWORK:
            self._refresh_1d_plot()
            return
        if not self._profile_chainages or not MATPLOTLIB_AVAILABLE:
            return
        self._plot(self._profile_chainages, self._profile_data_store,
                   self._collect_plot_meta())

    # ------------------------------------------------------------------ map tool

    def _toggle_digitizing(self, checked):
        if checked:
            self._prev_tool = self.canvas.mapTool()
            self._map_tool.reset()
            self.canvas.setMapTool(self._map_tool)
            self.lbl_line.setText('Click to add vertices — right-click to finish…')
            self.lbl_line.setStyleSheet('color:#FB8C00;font-style:italic;font-size:11px;')
        else:
            if self.canvas.mapTool() is self._map_tool:
                self.canvas.unsetMapTool(self._map_tool)
            if self._prev_tool:
                self.canvas.setMapTool(self._prev_tool)

    def _on_line_captured(self, geom):
        self.profile_geom = geom
        if self._perm_band:
            self.canvas.scene().removeItem(self._perm_band)
        self._perm_band = QgsRubberBand(self.canvas, _LINE_GEOM)
        _c = QColor(self._map_line_color); _c.setAlpha(self._map_line_opacity)
        self._perm_band.setColor(_c)
        self._perm_band.setWidth(int(round(self._map_line_width)))
        try:
            self._perm_band.setLineStyle(Qt.PenStyle.SolidLine)
        except AttributeError:
            self._perm_band.setLineStyle(Qt.SolidLine)  # type: ignore[attr-defined]
        self._perm_band.setToGeometry(geom, None)
        self.lbl_line.setText(f'Profile line: {geom.length():.2f} m — ready.')
        self.lbl_line.setStyleSheet('color:#43A047;font-style:italic;font-size:11px;')
        self.btn_draw.setChecked(False)
        self._toggle_digitizing(False)
        self._on_live_update(geom)  # live for both Raster and Vector tabs

    def _use_line_layer(self):
        """Load the first line feature from the selected layer as the profile line."""
        lyr = self._line_layer_combo.currentLayer()
        if lyr is None:
            self.lbl_line.setText('No line layer selected.')
            self.lbl_line.setStyleSheet('color:#E53935;font-style:italic;font-size:11px;')
            return

        feats = list(lyr.getFeatures())
        if not feats:
            self.lbl_line.setText('Selected layer has no features.')
            self.lbl_line.setStyleSheet('color:#E53935;font-style:italic;font-size:11px;')
            return

        if len(feats) > 1:
            self.iface.messageBar().pushMessage(
                'Advanced Profile Tool',
                f'Layer has {len(feats)} features — using the first feature only.',
                level=1, duration=5)

        geom = feats[0].geometry()
        if geom is None or geom.isEmpty():
            self.lbl_line.setText('First feature has no geometry.')
            self.lbl_line.setStyleSheet('color:#E53935;font-style:italic;font-size:11px;')
            return

        # Merge multi-part geometry into a single polyline
        if geom.isMultipart():
            geom = geom.mergeLines()

        self._on_line_captured(geom)

    def _pick_map_line_color(self):
        c = QColorDialog.getColor(self._map_line_color, self)
        if c.isValid():
            self._map_line_color = c
            self._map_line_color_btn.setStyleSheet(
                f'background-color:{c.name()};border:1px solid #888;border-radius:2px;')
            self._apply_map_line_style()

    def _apply_map_line_style(self):
        """Apply width/opacity/colour spinbox values to the profile rubber band."""
        self._map_line_width   = self._map_lw_spin.value()
        self._map_line_opacity = int(self._map_op_spin.value() * 255 / 100)
        if self._perm_band:
            c = QColor(self._map_line_color)
            c.setAlpha(self._map_line_opacity)
            self._perm_band.setColor(c)
            self._perm_band.setWidth(int(round(self._map_line_width)))
            self.canvas.refresh()

    def _clear_line(self):
        self.profile_geom        = None
        self._profile_chainages  = []
        self._profile_data_store = {}
        self._ch_cursors         = []
        self._ch_cursor_artists  = []
        self._clear_cursor_map_points()
        self._profile_markers        = []
        self._profile_marker_artists = []
        self._clear_marker_map_points()
        self._close_all_xs_dialogs()
        if self._perm_band:
            self.canvas.scene().removeItem(self._perm_band)
            self._perm_band = None
        self._map_tool.reset()
        self.btn_draw.setChecked(False)
        self.lbl_line.setText('Profile line: not drawn')
        self.lbl_line.setStyleSheet('color:gray;font-style:italic;font-size:11px;')
        self._hide_hover()
        if MATPLOTLIB_AVAILABLE:
            self._cursor_lines = []
            self._cc_hlines    = []
            self._xsec_hline   = None
            self._reset_axes()
            self.canvas_plot.draw()
        if self.btn_save_png is not None:
            self.btn_save_png.setEnabled(False)
        self.lbl_status.setText('')

    def _on_visibility_changed(self, visible):
        if not visible:
            if self.btn_draw.isChecked():
                self.btn_draw.setChecked(False)
                self._toggle_digitizing(False)
            self._hide_hover()

    # ------------------------------------------------------------------ live preview

    def _on_live_update(self, partial_geom):
        if self._active_tab != 0:
            return
        if self._extracting or not MATPLOTLIB_AVAILABLE:
            return
        raster_entries, vector_entries, col_meta = self._collect_entries()
        if not raster_entries and not vector_entries:
            return
        geographic_layers = [rl for rl, _col in raster_entries if rl.crs().isGeographic()]
        if geographic_layers:
            names = ', '.join(rl.name() for rl in geographic_layers)
            self.lbl_status.setText(
                f'Live preview paused — "{names}" is in a Geographic CRS '
                '(degrees). Click Run for details and a suggested fix.')
            return
        self._extracting = True
        try:
            data, chainages = self._extract(
                partial_geom, raster_entries, vector_entries,
                self.interval_spin.value()
            )
            self._plot(chainages, data, col_meta)
            if self.btn_save_png is not None:
                self.btn_save_png.setEnabled(True)
        except Exception:
            pass
        finally:
            self._extracting = False

    # ------------------------------------------------------------------ mouse / hover

    def _on_mouse_press(self, event):
        if event.button == 1:
            _lgd_hit = self._hit_test_legend(event)
            if _lgd_hit is not None:
                if event.dblclick:
                    self._edit_legend_label(*_lgd_hit)
                return   # swallow single clicks on legend text too — never
                         # falls through to break/cursor/sketch placement
        if (event.button == 1 and self._active_tab == _TAB_NETWORK
                and event.inaxes is self.ax):
            if self._try_select_ghost_manhole(event.xdata):
                return
        if event.button == 2 and event.inaxes is self.ax:
            self._pan_press_px  = (event.x, event.y)
            self._pan_xlim0     = self.ax.get_xlim()
            self._pan_ylim0     = self.ax.get_ylim()
            self._pan_transform = self.ax.transData.inverted().frozen()
            return
        if (event.button == 1 and self._sketch_mode is not None
                and event.inaxes is not None
                and event.xdata is not None and event.ydata is not None):
            self._sketch_on_press(event)

    # ------------------------------------------------------------ legend labels

    def _hit_test_legend(self, event):
        """Return (ax_index, text_index, col) if the press event lands on a
        legend text in any active profile-window axis, else None. Checked
        before any other button-1 handling so a click on the legend never
        also places a chainage cursor / adds a break / starts a sketch."""
        all_p = [self.ax] + self._extra_axes
        for j, ax_j in enumerate(all_p):
            if event.inaxes is not ax_j:
                continue
            lgd = ax_j.get_legend()
            if lgd is None:
                return None
            cols = self._plot_cols_per_ax.get(j, [])
            for k, txt in enumerate(lgd.get_texts()):
                if k >= len(cols):
                    break
                contains, _ = txt.contains(event)
                if contains:
                    return (j, k, cols[k])
            return None
        return None

    def _legend_row_for_col(self, col):
        """Find the row/z-field dict that owns this column key, in
        whichever row lists the chart was built from — the same lists
        _refresh_plot() passes to _collect_plot_meta."""
        raster_rows, vector_rows = self._raster_rows, self._vector_rows
        for row in raster_rows:
            if row.get('_col') == col:
                return row
        for vec in vector_rows:
            for zf in vec['z_fields']:
                if zf.get('_col') == col:
                    return zf
        return None

    def _edit_legend_label(self, ax_idx, text_idx, col):
        all_p = [self.ax] + self._extra_axes
        if ax_idx >= len(all_p):
            return
        lgd = all_p[ax_idx].get_legend()
        if lgd is None:
            return
        texts = lgd.get_texts()
        if text_idx >= len(texts):
            return
        current = self._last_col_meta.get(col, {}).get('label') or _prune_mid(col)
        self._open_legend_inline_editor(
            texts[text_idx], current,
            lambda text, c=col: self._commit_legend_label(c, text))

    def _commit_legend_label(self, col, text):
        row = self._legend_row_for_col(col)
        if row is None:
            return
        row['legend_label'] = text.strip() or None
        self._refresh_plot()

    def _open_legend_inline_editor(self, artist, initial_text, commit_fn):
        """Float a small QLineEdit directly over the clicked legend label's
        own rendered position — same technique as
        _open_terrain_inline_editor, generalised for any legend text."""
        self._close_legend_inline_editor(commit=False)
        try:
            renderer = self.canvas_plot.get_renderer()
            bbox = artist.get_window_extent(renderer)
        except Exception:
            return
        canvas_h = self.canvas_plot.height()
        x = max(0, int(bbox.x0) - 4)
        y = max(0, int(canvas_h - bbox.y1) - 3)
        w = max(70, int(bbox.width) + 20)
        h = max(20, int(bbox.height) + 8)

        editor = _InlineValueEdit(self.canvas_plot)
        editor.setText(initial_text)
        editor.setGeometry(x, y, w, h)
        editor.setAlignment(Qt.AlignmentFlag.AlignLeft if hasattr(Qt, 'AlignmentFlag') else Qt.AlignLeft)
        editor.setStyleSheet(
            'background:#FFFDE7;border:2px solid #F57F17;'
            'font-size:8pt;font-weight:bold;padding:0px;'
        )
        editor.editingFinished.connect(lambda: self._close_legend_inline_editor(commit=True))
        editor.escapePressed.connect(lambda: self._close_legend_inline_editor(commit=False))
        self._legend_inline_editor    = editor
        self._legend_inline_commit_fn = commit_fn
        editor.show()
        editor.setFocus()
        editor.selectAll()

    def _close_legend_inline_editor(self, commit):
        editor = self._legend_inline_editor
        if editor is None:
            return
        self._legend_inline_editor = None
        fn = self._legend_inline_commit_fn
        self._legend_inline_commit_fn = None
        try:
            editor.blockSignals(True)
            text = editor.text()
        except Exception:
            text = None
        try:
            editor.setParent(None)
            editor.deleteLater()
        except Exception:
            pass
        if commit and fn is not None and text is not None:
            fn(text)

    def _on_mouse_release(self, event):
        if event.button == 2:
            self._pan_press_px = self._pan_xlim0 = \
                self._pan_ylim0 = self._pan_transform = None
        if event.button == 1 and self._sketch_pressed:
            self._sketch_pressed    = False
            self._sketch_current    = None
            self._sketch_press_data = None
            self._sketch_pen_pts    = ([], [])
            self._sketch_drag_info  = None
            self.canvas_plot.draw_idle()

    def _on_scroll_zoom(self, event):
        all_p = [self.ax] + self._extra_axes
        if event.inaxes not in all_p or event.xdata is None:
            return
        f = 0.8 if event.button == 'up' else 1.25
        x, y    = event.xdata, event.ydata
        ax_hit  = event.inaxes
        xl, xr  = ax_hit.get_xlim()
        yb, yt  = ax_hit.get_ylim()
        ax_hit.set_xlim([x - (x - xl) * f, x + (xr - x) * f])
        ax_hit.set_ylim([y - (y - yb) * f, y + (yt - y) * f])
        if self.ax_xsec is not None and ax_hit is self.ax:
            self.ax_xsec.set_ylim(self.ax.get_ylim())
        self.canvas_plot.draw_idle()

    def _on_chart_hover(self, event):
        if not MATPLOTLIB_AVAILABLE:
            return

        # Ctrl+pen polyline: live rubber band without holding mouse button
        if (self._pen_poly_mode and self._pen_poly_art is not None
                and event.inaxes is not None
                and event.xdata is not None and event.ydata is not None):
            xs = list(self._pen_poly_pts[0]) + [event.xdata]
            ys = list(self._pen_poly_pts[1]) + [event.ydata]
            self._pen_poly_art.set_data(xs, ys)
            self.canvas_plot.draw_idle()
            return

        # Sketch tool motion (suppress hover cursor while drawing)
        if (self._sketch_pressed and self._sketch_mode is not None
                and event.x is not None and event.y is not None):
            self._sketch_on_motion(event)
            return

        # Middle-mouse pan
        if self._pan_press_px is not None and self._pan_transform is not None:
            if event.x is not None and event.y is not None:
                x0d, y0d = self._pan_transform.transform(self._pan_press_px)
                x1d, y1d = self._pan_transform.transform((event.x, event.y))
                dx, dy = x0d - x1d, y0d - y1d
                xl0, xr0 = self._pan_xlim0
                yb0, yt0 = self._pan_ylim0
                self.ax.set_xlim([xl0 + dx, xr0 + dx])
                self.ax.set_ylim([yb0 + dy, yt0 + dy])
                if self.ax_xsec is not None:
                    self.ax_xsec.set_ylim(self.ax.get_ylim())
                self.canvas_plot.draw_idle()
            return

        if self.profile_geom is None:
            return
        if self._nav_toolbar is not None and self._nav_toolbar.mode:
            self._hide_hover(); return
        all_p = [self.ax] + self._extra_axes
        if event.inaxes not in all_p or event.xdata is None:
            self._hide_hover(); return

        # Level tool: update persistent snap indicator (+) in place
        if self._sketch_mode == 'level':
            if self._level_snap_art is not None:
                ax = event.inaxes
                snapped_x, snapped_y, snap_col, snap_type = _snap_level(ax, event.xdata, event.ydata)
                col = snap_col or '#888888'
                self._level_snap_art.set_data([snapped_x], [snapped_y])
                if snap_type == 'vertex':
                    self._level_snap_art.set_marker('s')
                    self._level_snap_art.set_markersize(8)
                    self._level_snap_art.set_markerfacecolor('none')
                else:
                    self._level_snap_art.set_marker('+')
                    self._level_snap_art.set_markersize(13)
                self._level_snap_art.set_markeredgecolor(col)
                self._level_snap_art.set_alpha(1.0 if snap_col else 0.5)
                self._level_snap_art.set_visible(True)
                self.canvas_plot.draw_idle()
            return

        total = self.profile_geom.length()
        ch = max(0.0, min(float(event.xdata), total))

        for cl in self._cursor_lines:
            if cl is not None:
                cl.set_xdata([ch, ch])
                cl.set_visible(True)

        elev = float(event.ydata) if event.ydata is not None else None

        # Horizontal elevation lines in all profile panels
        if elev is not None:
            for hl in self._cc_hlines:
                if hl is not None:
                    try:
                        hl.set_ydata([elev, elev])
                        hl.set_visible(True)
                    except Exception:
                        pass

        # Horizontal elevation line in stage-area panel (existing)
        if self.ax_xsec is not None and self._xsec_hline is not None and elev is not None:
            try:
                self._xsec_hline.set_ydata([elev, elev])
                self._xsec_hline.set_visible(True)
            except Exception:
                pass

        # Dynamic airspace fill — redraws up to current hover elevation
        if (elev is not None and self._xsec_fill_data
                and self._xsec_xs_w is not None and self._xsec_z_top is not None):
            e_cap    = min(elev, self._xsec_z_top)
            cutfill  = True  # always shade in cross-section view
            for fc in self._xsec_fill_cols:
                try:
                    fc.remove()
                except Exception:
                    pass
            self._xsec_fill_cols = []
            for fd in self._xsec_fill_data:
                fc = self._draw_layer_fill(
                    self._xsec_xs_w, fd['z_w'], e_cap,
                    fd['col_str'], fd['hatch'], fd['valid'], cutfill,
                )
                self._xsec_fill_cols.append(fc)

            # Area readout — floating text inside Stage-Area panel
            if self._xsec_curves_store and self._xsec_area_text is not None:
                lines = []
                for col_key, (elevs, areas, _c) in self._xsec_curves_store.items():
                    a = float(np.interp(elev, elevs, areas,
                                        left=0.0, right=float(areas[-1])))
                    short = col_key if len(col_key) <= 14 else col_key[:13] + '…'
                    lines.append(f'[{short}]\n{a:.2f} m²')
                try:
                    self._xsec_area_text.set_position((0.04, elev))
                    self._xsec_area_text.set_text('\n'.join(lines))
                    self._xsec_area_text.set_visible(True)
                except Exception:
                    pass

        # Chainage lookup — used for both legend live values and bottom bar
        _hi = None
        if self._profile_chainages and self._profile_data_store:
            _arr = np.array(self._profile_chainages)
            _hi  = int(np.searchsorted(_arr, ch))
            _hi  = min(max(_hi, 0), len(_arr) - 1)
            if _hi > 0 and abs(_arr[_hi - 1] - ch) < abs(_arr[_hi] - ch):
                _hi -= 1

            def _fv(v):
                if v is None: return None
                try:
                    f = float(v); return f if np.isfinite(f) else None
                except (TypeError, ValueError): return None

            # Update live values in legend texts for every profile window —
            # unless that window's 'Freeze' checkbox is on. The live
            # '[value]' suffix changes the text's rendered width on every
            # mouse-move, which makes the legend's own auto-fitted frame
            # resize right under the cursor — in practice the box keeps
            # "running away" before a double-click can land on it, so
            # 'Freeze' gives an explicit, reliable way to hold it still
            # first (rather than relying on detecting that the mouse is
            # already over a box whose position is itself what's moving).
            _all_p = [self.ax] + self._extra_axes
            for _j, _ax in enumerate(_all_p):
                _lgd = _ax.get_legend()
                if _lgd is None:
                    continue
                _cfg_j = self._win_cfgs[_j] if _j < len(self._win_cfgs) else None
                if _cfg_j is not None and _cfg_j.get('freeze_cb') is not None \
                        and _cfg_j['freeze_cb'].isChecked():
                    continue
                _cols  = self._plot_cols_per_ax.get(_j, [])
                _texts = _lgd.get_texts()
                for _k, _col in enumerate(_cols):
                    if _k >= len(_texts):
                        break
                    _vals = self._profile_data_store.get(_col, [])
                    _v    = _fv(_vals[_hi]) if _hi < len(_vals) else None
                    _vs   = f'{_v:.3f}' if _v is not None else '—'
                    _base = self._last_col_meta.get(_col, {}).get('label') or _prune_mid(_col)
                    _texts[_k].set_text(f'{_base} [{_vs}]')

        self.canvas_plot.draw_idle()

        pt_xy = self.profile_geom.interpolate(ch).asPoint()
        self._hover_band.reset(_POINT_GEOM)
        self._hover_band.addPoint(QgsPointXY(pt_xy))

        if _hi is not None:
            # Per-window ΔY annotation (shown inside the plot axes, not in a bottom bar)
            _all_p2 = [self.ax] + self._extra_axes
            for _j2, _ax2 in enumerate(_all_p2):
                _ann = self._cf_ann_texts.get(_j2)
                _cfg2 = self._win_cfgs[_j2] if _j2 < len(self._win_cfgs) else None
                if _ann is None or _cfg2 is None:
                    continue
                if (_cfg2['cutfill_cb'].isChecked()
                        and _cfg2['cf_y1'].count() > 0 and _cfg2['cf_y2'].count() > 0):
                    _y1k = _cfg2['cf_y1'].currentText()
                    _y2k = _cfg2['cf_y2'].currentText()
                    _y1l = self._profile_data_store.get(_y1k, [])
                    _y2l = self._profile_data_store.get(_y2k, [])
                    _y1v = _fv(_y1l[_hi]) if _hi < len(_y1l) else None
                    _y2v = _fv(_y2l[_hi]) if _hi < len(_y2l) else None
                    if _y1v is not None and _y2v is not None:
                        _diff = _y2v - _y1v
                        _ann.set_text(f'ΔY: {_diff:+.3f} m')
                        _ann.set_visible(True)
                    else:
                        _ann.set_visible(False)
                else:
                    _ann.set_visible(False)

    def _do_tight_layout(self):
        """Reflow the figure margins so titles/labels are never clipped."""
        try:
            self.figure.tight_layout(pad=1.0)
        except Exception:
            pass

    def _on_chart_resize(self, event):
        """Re-run tight_layout whenever the canvas is resized."""
        self._do_tight_layout()
        self.canvas_plot.draw_idle()

    def _on_chart_leave(self, event):
        self._hide_hover()

    def _hide_hover(self):
        self._hover_band.reset(_POINT_GEOM)
        for cl in self._cursor_lines:
            if cl is not None:
                cl.set_visible(False)
        for hl in self._cc_hlines:
            if hl is not None:
                try:
                    hl.set_visible(False)
                except Exception:
                    pass
        if self._xsec_hline is not None:
            try:
                self._xsec_hline.set_visible(False)
            except Exception:
                self._xsec_hline = None

        # Reset dynamic fills back to full z_top (total airspace view)
        if (self._xsec_fill_data and self._xsec_xs_w is not None
                and self._xsec_z_top is not None):
            for fc in self._xsec_fill_cols:
                try:
                    fc.remove()
                except Exception:
                    pass
            self._xsec_fill_cols = []
            cutfill = True  # always shade in cross-section view
            for fd in self._xsec_fill_data:
                fc = self._draw_layer_fill(
                    self._xsec_xs_w, fd['z_w'], self._xsec_z_top,
                    fd['col_str'], fd['hatch'], fd['valid'], cutfill,
                )
                self._xsec_fill_cols.append(fc)

        if self._xsec_area_text is not None:
            try:
                self._xsec_area_text.set_visible(False)
            except Exception:
                pass

        if MATPLOTLIB_AVAILABLE:
            # Reset legend texts to plain names (strip live values)
            try:
                _all_p = [self.ax] + self._extra_axes
                for _j, _ax in enumerate(_all_p):
                    _lgd = _ax.get_legend()
                    if _lgd is None:
                        continue
                    _cols  = self._plot_cols_per_ax.get(_j, [])
                    _texts = _lgd.get_texts()
                    for _k, _col in enumerate(_cols):
                        if _k >= len(_texts):
                            break
                        _texts[_k].set_text(
                            self._last_col_meta.get(_col, {}).get('label') or _prune_mid(_col))
            except Exception:
                pass
            self.canvas_plot.draw_idle()
        for _ann in getattr(self, '_cf_ann_texts', {}).values():
            try: _ann.set_visible(False)
            except Exception: pass

    # ------------------------------------------------------------------ sketch tool

    def _sketch_activate(self, mode):
        for m, btn in self._sketch_btns.items():
            btn.setChecked(m == mode)
        self._sketch_mode = mode
        if mode == 'level':
            # Pre-create a persistent snap indicator so we never create/destroy
            # it inside the hot motion path (that causes missed draws).
            if self._level_snap_art is not None:
                try: self._level_snap_art.remove()
                except Exception: pass
                self._level_snap_art = None
            if MATPLOTLIB_AVAILABLE and hasattr(self, 'ax'):
                try:
                    self._level_snap_art, = self.ax.plot(
                        [], [], marker='+', markersize=13, markeredgewidth=1.5,
                        markerfacecolor='none', markeredgecolor='#888888',
                        linestyle='none', zorder=30, clip_on=False, visible=False)
                except Exception:
                    pass
        try:
            _cs = Qt.CursorShape
            _cur = {
                'move':   _cs.SizeAllCursor,
                'eraser': _cs.ForbiddenCursor,
                'edit':   _cs.PointingHandCursor,
            }.get(mode, _cs.CrossCursor)
        except AttributeError:
            _cur = {
                'move':   Qt.SizeAllCursor,    # type: ignore
                'eraser': Qt.ForbiddenCursor,  # type: ignore
                'edit':   Qt.PointingHandCursor,  # type: ignore
            }.get(mode, Qt.CrossCursor)  # type: ignore
        self.canvas_plot.setCursor(_cur)

    def _sketch_deactivate(self):
        for btn in self._sketch_btns.values():
            btn.setChecked(False)
        self._sketch_mode    = None
        self._sketch_pressed = False
        self._sketch_current = None
        # Clear Ctrl+pen polyline state if active
        if self._pen_poly_mode:
            self._pen_poly_mode = False
            self._pen_poly_pts  = ([], [])
            self._pen_poly_art  = None
        if self._level_snap_art is not None:
            try:
                self._level_snap_art.remove()
            except Exception:
                pass
            self._level_snap_art = None
            self.canvas_plot.draw_idle()
        self.canvas_plot.unsetCursor()

    def _sketch_set_color(self, hex_color):
        self._sketch_color = hex_color
        if self._sketch_color_btn:
            self._sketch_color_btn.setStyleSheet(
                f'background:{hex_color};border:2px solid #555;border-radius:2px;'
            )

    def _sketch_pick_color(self):
        col = QColorDialog.getColor(QColor(self._sketch_color))
        if col.isValid():
            self._sketch_set_color(col.name())

    def _sketch_clear(self):
        for obj in self._sketch_objects:
            try:
                obj.remove()
            except Exception:
                pass
        self._sketch_objects.clear()
        self._sketch_current  = None
        self._sketch_pressed  = False
        self._profile_markers = []
        self._clear_marker_map_points()
        self._refresh_profile_markers()
        if MATPLOTLIB_AVAILABLE:
            self.canvas_plot.draw_idle()

    def _sketch_serialise(self):
        """Return a list of plain-dict specs that can recreate all current sketch objects."""
        if not MATPLOTLIB_AVAILABLE or not self._sketch_objects:
            return []
        specs = []
        for obj in self._sketch_objects:
            try:
                if isinstance(obj, _MplRect):
                    specs.append({
                        't': 'rect', 'coord': 'axfrac',
                        'xy': tuple(obj.get_xy()),
                        'w': obj.get_width(),
                        'h': obj.get_height(),
                        'ec': obj.get_edgecolor(),
                        'lw': obj.get_linewidth(),
                        'ls': obj.get_linestyle(),
                    })
                elif isinstance(obj, _MplEllipse):
                    specs.append({
                        't': 'ellipse', 'coord': 'axfrac',
                        'center': tuple(obj.center),
                        'w': obj.width,
                        'h': obj.height,
                        'ec': obj.get_edgecolor(),
                        'lw': obj.get_linewidth(),
                        'ls': obj.get_linestyle(),
                    })
                elif hasattr(obj, 'arrow_patch') and obj.arrow_patch is not None:
                    ap = obj.arrow_patch
                    specs.append({
                        't': 'arrow', 'coord': 'axfrac',
                        'head': (float(obj.xy[0]), float(obj.xy[1])),
                        'tail': (float(obj.get_position()[0]), float(obj.get_position()[1])),
                        'ec': ap.get_edgecolor(),
                        'lw': ap.get_linewidth(),
                        'ls': ap.get_linestyle(),
                    })
                elif hasattr(obj, 'get_text'):
                    specs.append({
                        't': 'text', 'coord': 'axfrac',
                        'x': float(obj.get_position()[0]),
                        'y': float(obj.get_position()[1]),
                        'text': obj.get_text(),
                        'color': _to_hex_color(obj.get_color()),
                        'fontsize': float(obj.get_fontsize()),
                        'fontweight': obj.get_fontweight(),
                        'fontstyle': obj.get_fontstyle(),
                        'fontfamily': (obj.get_fontfamily() or ['sans-serif'])[0],
                    })
                elif hasattr(obj, 'get_xdata'):
                    specs.append({
                        't': 'line2d', 'coord': 'axfrac',
                        'x': list(obj.get_xdata()),
                        'y': list(obj.get_ydata()),
                        'color': obj.get_color(),
                        'lw': obj.get_linewidth(),
                        'ls': obj.get_linestyle(),
                        'cap': obj.get_solid_capstyle(),
                        'join': obj.get_solid_joinstyle(),
                    })
            except Exception:
                pass
        return specs

    def _sketch_restore(self, specs):
        """Re-create sketch artists from serialised specs onto the current axes."""
        if not specs or not MATPLOTLIB_AVAILABLE:
            return
        ax = self.ax
        for s in specs:
            try:
                t = s['t']
                use_axfrac = s.get('coord') == 'axfrac'
                tf = ax.transAxes if use_axfrac else None
                if t == 'rect':
                    kw = dict(linewidth=s['lw'], linestyle=s['ls'],
                              edgecolor=s['ec'], facecolor='none', zorder=10)
                    if tf is not None:
                        kw['transform'] = tf
                    p = _MplRect(s['xy'], s['w'], s['h'], **kw)
                    ax.add_patch(p)
                    self._sketch_objects.append(p)
                elif t == 'ellipse':
                    kw = dict(linewidth=s['lw'], linestyle=s['ls'],
                              edgecolor=s['ec'], facecolor='none', zorder=10)
                    if tf is not None:
                        kw['transform'] = tf
                    p = _MplEllipse(s['center'], s['w'], s['h'], **kw)
                    ax.add_patch(p)
                    self._sketch_objects.append(p)
                elif t == 'arrow':
                    kw = dict(arrowprops=dict(arrowstyle='->', color=s['ec'],
                                              lw=s['lw'], linestyle=s['ls']),
                              zorder=10)
                    if use_axfrac:
                        kw['xycoords'] = 'axes fraction'
                        kw['textcoords'] = 'axes fraction'
                    ann = ax.annotate('', xy=s['head'], xytext=s['tail'], **kw)
                    self._sketch_objects.append(ann)
                elif t == 'text':
                    kw = dict(color=s['color'],
                              fontsize=s.get('fontsize', 9),
                              fontweight=s.get('fontweight', 'bold'),
                              fontstyle=s.get('fontstyle', 'normal'),
                              fontfamily=s.get('fontfamily', 'sans-serif'),
                              zorder=10,
                              bbox=dict(boxstyle='round,pad=0.25', facecolor='white',
                                        edgecolor=s['color'], alpha=0.85))
                    if tf is not None:
                        kw['transform'] = tf
                    ann = ax.text(s['x'], s['y'], s['text'], **kw)
                    self._sketch_objects.append(ann)
                elif t == 'line2d':
                    kw = dict(color=s['color'], linewidth=s['lw'], linestyle=s['ls'],
                              solid_capstyle=s.get('cap', 'round'),
                              solid_joinstyle=s.get('join', 'round'),
                              zorder=10)
                    if tf is not None:
                        kw['transform'] = tf
                    line, = ax.plot(s['x'], s['y'], **kw)
                    self._sketch_objects.append(line)
            except Exception:
                pass

    def _sketch_erase_at(self, event):
        """Remove the topmost sketch object or chainage cursor under the cursor."""
        # Check chainage cursors first (proximity in x)
        ax = event.inaxes
        if ax is not None and event.xdata is not None:
            all_p = [self.ax] + self._extra_axes
            ax_idx = all_p.index(ax) if ax in all_p else -1
            xlim = ax.get_xlim()
            tol = abs(xlim[1] - xlim[0]) * 0.015
            for i, cursor in enumerate(self._ch_cursors):
                if cursor['ax_idx'] == ax_idx and abs(cursor['chainage'] - event.xdata) < tol:
                    if i < len(self._ch_cursor_artists):
                        for _a in self._ch_cursor_artists[i]:
                            try: _a.remove()
                            except Exception: pass
                        self._ch_cursor_artists.pop(i)
                    erased_cursor = self._ch_cursors.pop(i)
                    self._remove_cursor_map_point(i)
                    # Close any open XS dialog that belongs to this cursor
                    for _dlg in list(self._xs_dialogs):
                        if _dlg.cursor is erased_cursor:
                            try: _dlg.close()
                            except Exception: pass
                            break
                    self.canvas_plot.draw_idle()
                    return

        # Sketch objects
        for obj in reversed(self._sketch_objects):
            try:
                hit, _ = obj.contains(event)
            except Exception:
                hit = False
            if hit:
                try:
                    obj.remove()
                except Exception:
                    pass
                self._sketch_objects.remove(obj)
                self.canvas_plot.draw_idle()
                break

    def _sketch_edit_object(self, obj):
        """Open a property-editor dialog for a sketch object and apply changes."""
        try:
            self._sketch_edit_object_impl(obj)
        except Exception as exc:
            QMessageBox.critical(self, 'Sketch Edit Error', str(exc))

    def _sketch_edit_object_impl(self, obj):
        is_text  = (hasattr(obj, 'get_text') and bool(obj.get_text())
                    and not (hasattr(obj, 'arrow_patch') and obj.arrow_patch is not None))
        is_arrow = hasattr(obj, 'arrow_patch') and obj.arrow_patch is not None
        is_line  = hasattr(obj, 'get_xdata')
        is_patch = isinstance(obj, (_MplRect, _MplEllipse))

        # --- read current colour ------------------------------------------
        if is_text:
            cur_color = _to_hex_color(obj.get_color())
        elif is_arrow:
            cur_color = _to_hex_color(obj.arrow_patch.get_edgecolor())
        elif is_line:
            cur_color = _to_hex_color(obj.get_color())
        elif is_patch:
            cur_color = _to_hex_color(obj.get_edgecolor())
        else:
            cur_color = '#000000'

        # --- read current lw / ls -----------------------------------------
        def _cur_lw():
            if is_arrow: return obj.arrow_patch.get_linewidth()
            if is_line:  return obj.get_linewidth()
            if is_patch: return obj.get_linewidth()
            return 2.0

        def _cur_ls():
            _norm = {'solid': '-', 'dashed': '--', 'dotted': ':', 'dashdot': '-.'}
            if is_arrow: raw = obj.arrow_patch.get_linestyle()
            elif is_line:  raw = obj.get_linestyle()
            elif is_patch: raw = obj.get_linestyle()
            else: return '-'
            return _norm.get(raw, raw)

        # === build dialog ==================================================
        dlg = QDialog(self)
        dlg.setWindowTitle('Edit Annotation')
        dlg.setMinimumWidth(260)
        try:
            dlg.setWindowFlag(Qt.WindowType.WindowStaysOnTopHint)
        except AttributeError:
            dlg.setWindowFlag(Qt.WindowStaysOnTopHint)  # type: ignore
        root = QVBoxLayout(dlg)
        root.setSpacing(8)
        root.setContentsMargins(12, 12, 12, 12)

        _lbl_style = 'font-size:10px; color:#546E7A;'

        # ── Colour ────────────────────────────────────────────────────────
        color_val = [cur_color]
        cr = QHBoxLayout()
        _clbl = QLabel('Colour:'); _clbl.setStyleSheet(_lbl_style)
        cr.addWidget(_clbl)
        color_swatch = QPushButton()
        color_swatch.setFixedSize(50, 22)
        color_swatch.setStyleSheet(
            f'background:{cur_color};border:1px solid #888;border-radius:3px;'
        )
        def _pick():
            c = QColorDialog.getColor(QColor(color_val[0]), dlg)
            if c.isValid():
                color_val[0] = c.name()
                color_swatch.setStyleSheet(
                    f'background:{c.name()};border:1px solid #888;border-radius:3px;'
                )
        color_swatch.clicked.connect(_pick)
        cr.addWidget(color_swatch); cr.addStretch()
        root.addLayout(cr)

        # ── Line width + style (non-text objects) ──────────────────────────
        lw_spin  = None
        ls_combo = None
        if not is_text:
            lwr = QHBoxLayout()
            _wlbl = QLabel('Width:'); _wlbl.setStyleSheet(_lbl_style)
            lwr.addWidget(_wlbl)
            lw_spin = QDoubleSpinBox()
            lw_spin.setRange(0.5, 10.0); lw_spin.setSingleStep(0.5)
            lw_spin.setDecimals(1); lw_spin.setFixedWidth(65)
            lw_spin.setValue(_cur_lw())
            lwr.addWidget(lw_spin); lwr.addStretch()
            root.addLayout(lwr)

            lsr = QHBoxLayout()
            _slbl = QLabel('Style:'); _slbl.setStyleSheet(_lbl_style)
            lsr.addWidget(_slbl)
            ls_combo = QComboBox(); ls_combo.setFixedWidth(130)
            for _v, _n in [('-',  '─── Solid'), ('--', '-- Dashed'),
                           (':',  '··· Dotted'), ('-.', '-·- Dash-dot')]:
                ls_combo.addItem(_n, _v)
            _cur = _cur_ls()
            for _i in range(ls_combo.count()):
                if ls_combo.itemData(_i) == _cur:
                    ls_combo.setCurrentIndex(_i); break
            lsr.addWidget(ls_combo); lsr.addStretch()
            root.addLayout(lsr)

        # ── Text style (text objects only) ─────────────────────────────────
        font_combo = size_spin = bold_cb = italic_cb = None
        if is_text:
            # Font family
            fr = QHBoxLayout()
            _flbl = QLabel('Font:'); _flbl.setStyleSheet(_lbl_style)
            fr.addWidget(_flbl)
            font_combo = QComboBox(); font_combo.setFixedWidth(140)
            for _fn in ['sans-serif', 'serif', 'monospace',
                        'DejaVu Sans', 'Arial', 'Courier New']:
                font_combo.addItem(_fn)
            try:
                _ff = (obj.get_fontfamily() or ['sans-serif'])[0]
                _fi = font_combo.findText(_ff)
                if _fi >= 0: font_combo.setCurrentIndex(_fi)
            except Exception:
                pass
            fr.addWidget(font_combo); fr.addStretch()
            root.addLayout(fr)

            # Size
            sr = QHBoxLayout()
            _szlbl = QLabel('Size:'); _szlbl.setStyleSheet(_lbl_style)
            sr.addWidget(_szlbl)
            size_spin = QSpinBox()
            size_spin.setRange(6, 72); size_spin.setFixedWidth(60)
            size_spin.setValue(int(obj.get_fontsize()))
            sr.addWidget(size_spin); sr.addStretch()
            root.addLayout(sr)

            # Bold + Italic
            bir = QHBoxLayout()
            bold_cb   = QCheckBox('Bold')
            italic_cb = QCheckBox('Italic')
            bold_cb.setChecked(str(obj.get_fontweight()) in ('bold', '700', '800', '900'))
            italic_cb.setChecked(obj.get_fontstyle() == 'italic')
            bir.addWidget(bold_cb); bir.addWidget(italic_cb); bir.addStretch()
            root.addLayout(bir)

        # ── OK / Cancel ───────────────────────────────────────────────────
        sep = QFrame(); sep.setFrameShape(_HLINE); sep.setFrameShadow(_SUNKEN)
        root.addWidget(sep)
        btn_row = QHBoxLayout()
        btn_ok     = QPushButton('OK');     btn_ok.setFixedWidth(70)
        btn_cancel = QPushButton('Cancel'); btn_cancel.setFixedWidth(70)
        btn_row.addStretch(); btn_row.addWidget(btn_ok); btn_row.addWidget(btn_cancel)
        root.addLayout(btn_row)
        btn_cancel.clicked.connect(dlg.reject)

        def _apply():
            nc = color_val[0]
            # Apply colour
            if is_text:
                obj.set_color(nc)
                bp = obj.get_bbox_patch()
                if bp: bp.set_edgecolor(nc)
            elif is_arrow:
                obj.arrow_patch.set_edgecolor(nc)
                obj.arrow_patch.set_facecolor(nc)
            elif is_line:
                obj.set_color(nc)
            elif is_patch:
                obj.set_edgecolor(nc)
            # Apply width / style
            if lw_spin is not None:
                nlw = lw_spin.value()
                if is_arrow: obj.arrow_patch.set_linewidth(nlw)
                elif is_line: obj.set_linewidth(nlw)
                elif is_patch: obj.set_linewidth(nlw)
            if ls_combo is not None:
                nls = ls_combo.currentData()
                if is_arrow: obj.arrow_patch.set_linestyle(nls)
                elif is_line: obj.set_linestyle(nls)
                elif is_patch: obj.set_linestyle(nls)
            # Apply text style
            if is_text:
                if font_combo: obj.set_fontfamily(font_combo.currentText())
                if size_spin:  obj.set_fontsize(size_spin.value())
                if bold_cb:    obj.set_fontweight('bold' if bold_cb.isChecked() else 'normal')
                if italic_cb:  obj.set_fontstyle('italic' if italic_cb.isChecked() else 'normal')
                bp = obj.get_bbox_patch()
                if bp: bp.set_edgecolor(nc)
            self.canvas_plot.draw_idle()
            dlg.accept()

        btn_ok.clicked.connect(_apply)
        dlg.raise_()
        dlg.activateWindow()
        dlg.exec()

    def _open_xs_menu(self):
        """Show a dropdown listing all placed cursors; selecting one opens XSectionDialog."""
        if not self._ch_cursors:
            QMessageBox.information(
                self, 'Cross-Section',
                'No chainage cursors placed yet.\nUse the ⌇ cursor tool to place cursors first.')
            return
        menu = QMenu(self)
        for i, cursor in enumerate(self._ch_cursors):
            name = cursor.get('name', f'XS-{i+1:03d}')
            ch   = cursor['chainage']
            act  = menu.addAction(f'{name}  —  Ch: {ch:.1f} m')
            act.setData(i)
        chosen = menu.exec(QCursor.pos())
        if chosen is not None:
            self._open_xs_dialog(chosen.data())

    def _open_xs_dialog(self, cursor_idx):
        """Open (or re-raise) the cross-section dialog for the given cursor index."""
        if cursor_idx >= len(self._ch_cursors):
            return
        cursor = self._ch_cursors[cursor_idx]
        dlg = XSectionDialog(self, cursor)
        self._xs_dialogs.append(dlg)
        dlg.finished.connect(lambda _r, d=dlg: self._on_xs_dialog_closed(d))
        dlg.show()
        dlg.raise_()
        # Highlights this marker on the main chart (see
        # _refresh_chainage_cursors' active_ids) so it's obvious which one
        # a just-opened window is looking at.
        self._refresh_main_chart_xs_highlight()

    def _on_xs_dialog_closed(self, dlg):
        if dlg in self._xs_dialogs:
            self._xs_dialogs.remove(dlg)
        self._refresh_main_chart_xs_highlight()

    def _refresh_main_chart_xs_highlight(self):
        """Redraws just the chainage-cursor markers on the main chart so
        the highlighted one(s) (see _refresh_chainage_cursors' active_ids)
        stay in sync with whichever marker each open Cross-Section window
        is currently showing — called whenever that can have changed: a
        window opening, closing, or paging via its own US/DS buttons."""
        self._refresh_chainage_cursors()
        if MATPLOTLIB_AVAILABLE:
            self.canvas_plot.draw_idle()

    def _close_all_xs_dialogs(self):
        """Close every open cross-section window. Each XSectionDialog owns
        its own map markers (a perpendicular-line rubber band and a hover
        dot, both on this same canvas — see XSectionDialog._map_band /
        _xs_hover_band) which it only cleans up in its own closeEvent. If
        the profile/pipe chain those cross-sections were built from gets
        cleared or replaced while a dialog is still open, its markers were
        never told to go away and were left behind as a 'ghost' on the map
        — this is what actually fixes that, by closing the dialogs (which
        triggers their own cleanup) whenever the base profile goes away:
        Clear on either tab, and switching tabs."""
        for dlg in list(self._xs_dialogs):
            try:
                dlg.close()
            except Exception:
                pass
        self._xs_dialogs = []

    def _make_perp_line_geom(self, chainage, left_m, right_m, direction=None, align_geom=None):
        """Return a QgsGeometry line perpendicular to the profile at the given chainage.

        'Left' is the CCW direction from the tangent (left when walking along profile).
        The returned line runs from the left end to the right end.

        direction, if given, is a unit (tx, ty) tangent overriding the
        normal finite-difference estimate entirely — used for a MITER
        station at a sharp Modify Terrain corner (see
        _terrain_vertex_miter_bisector / _terrain_xs_sample_ground),
        where the sampling line needs to follow the two legs' bisector
        rather than whatever this function would otherwise estimate from
        a window straddling the corner.

        align_geom, if given, is used INSTEAD of self.profile_geom —
        every other caller leaves this at its default (None ->
        self.profile_geom, unchanged behaviour); Embankment Surface's
        own End Adjustment closure (see _embank_build_channel_corridor_
        data) passes its own EXTENDED alignment geometry here so a
        chainage past the real alignment's own start/end can still be
        sampled, rather than being clamped back onto it.
        """
        geom = align_geom if align_geom is not None else self.profile_geom
        if geom is None:
            return None
        total  = geom.length()
        # Clamp first — a caller can pass a chainage slightly (or wildly)
        # outside [0, total], e.g. a chainage list left over from before
        # the alignment was redrawn/shortened. QgsGeometry.interpolate()
        # returns a NULL geometry beyond the line's own length rather than
        # clamping itself, and .asPoint() on that raises ValueError — this
        # used to only get clamped for ch1/ch2 below, not for `chainage`
        # itself (used further down for the perpendicular's centre point).
        chainage = max(0.0, min(chainage, total))
        if direction is not None:
            tx, ty = direction
        else:
            delta  = min(0.5, chainage, total - chainage)
            delta  = max(delta, 0.001)
            ch1    = max(0.0, chainage - delta)
            ch2    = min(total, chainage + delta)
            pt1    = geom.interpolate(ch1).asPoint()
            pt2    = geom.interpolate(ch2).asPoint()
            dx, dy = pt2.x() - pt1.x(), pt2.y() - pt1.y()
            dist   = math.sqrt(dx * dx + dy * dy)
            if dist < 1e-10:
                return None
            tx, ty = dx / dist, dy / dist   # tangent unit vector
        px, py = -ty, tx                # perpendicular CCW = "left"
        ctr    = geom.interpolate(chainage).asPoint()
        cx, cy = ctr.x(), ctr.y()
        l_pt   = QgsPointXY(cx + px * left_m,  cy + py * left_m)
        r_pt   = QgsPointXY(cx - px * right_m, cy - py * right_m)
        return QgsGeometry.fromPolylineXY([l_pt, r_pt])

    def _refresh_chainage_cursors(self):
        """Rebuild all permanent chainage cursor artists from self._ch_cursors."""
        import matplotlib.transforms as _mt
        # Remove stale artists (axes may have been cleared)
        for artist_list in self._ch_cursor_artists:
            for _a in artist_list:
                try: _a.remove()
                except Exception: pass
        self._ch_cursor_artists = []

        if not self._ch_cursors or not MATPLOTLIB_AVAILABLE:
            return
        all_p = [self.ax] + self._extra_axes
        xs = (np.array(self._profile_chainages, dtype=float)
              if self._profile_chainages else None)

        _bbox_kw = dict(boxstyle='round,pad=0.2', facecolor='white',
                        edgecolor='#212121', alpha=0.85, linewidth=0.5)
        _bbox_dy = dict(boxstyle='round,pad=0.2', facecolor='white',
                        edgecolor='#D32F2F', alpha=0.85, linewidth=0.5)

        # Whichever marker(s) an open Cross-Section window is CURRENTLY
        # showing — identity-matched (id()), not by value, since stepping
        # via the US/DS buttons (_step_to_marker) re-points a dialog's
        # own .cursor at a DIFFERENT dict from this same list rather than
        # mutating it in place. Drawn with a highlighted style below so
        # it's obvious at a glance which marker a given popped-out window
        # is looking at, especially useful once several are open at once.
        active_ids = {id(dlg.cursor) for dlg in self._xs_dialogs if dlg.cursor is not None}

        for cursor in self._ch_cursors:
            is_active = id(cursor) in active_ids
            ch      = cursor['chainage']
            ax_idx  = cursor['ax_idx']
            if ax_idx >= len(all_p):
                ax_idx = 0
            ax_c = all_p[ax_idx]

            # Cut/fill ΔY at this chainage
            cf_val = None
            if xs is not None and len(xs) > 1:
                cfg_j = self._win_cfgs[ax_idx] if ax_idx < len(self._win_cfgs) else None
                if (cfg_j is not None
                        and cfg_j['cutfill_cb'].isChecked()
                        and cfg_j['cf_y1'].count() > 0
                        and cfg_j['cf_y2'].count() > 0):
                    y1k = cfg_j['cf_y1'].currentText()
                    y2k = cfg_j['cf_y2'].currentText()
                    pd  = self._profile_data_store
                    if y1k in pd and y2k in pd and y1k != y2k:
                        y1a = np.array([v if v is not None else np.nan
                                        for v in pd[y1k]], dtype=float)
                        y2a = np.array([v if v is not None else np.nan
                                        for v in pd[y2k]], dtype=float)
                        _v = float(np.interp(ch, xs, y2a - y1a))
                        if np.isfinite(_v):
                            cf_val = _v

            blend = _mt.blended_transform_factory(ax_c.transData, ax_c.transAxes)

            # Active (currently shown in an open Cross-Section window) —
            # a brighter orange, thicker line, sitting above everything
            # else — vs. the normal subdued grey dash-dot for every other
            # placed marker.
            if is_active:
                vline = ax_c.axvline(x=ch, color='#FF6F00', linewidth=1.8,
                                     linestyle='-.', zorder=12, alpha=0.95)
            else:
                vline = ax_c.axvline(x=ch, color='#212121', linewidth=0.5,
                                     linestyle='-.', zorder=8, alpha=0.85)

            # Top-left: X = chainage [+ ΔY on next line when cut/fill active]
            # Both in one text box so they sit side-by-side along the cursor line
            # and never crowd each other or the opposite side.
            if cf_val is not None:
                top_text  = f'X = {ch:.1f} m\nΔY: {cf_val:+.3f} m'
                top_bbox  = dict(boxstyle='round,pad=0.2', facecolor='white',
                                 edgecolor='#D32F2F', alpha=0.85, linewidth=0.5)
                top_color = '#212121'
            else:
                top_text  = f'X = {ch:.1f} m'
                top_bbox  = _bbox_kw
                top_color = '#212121'
            if is_active:
                top_bbox = dict(top_bbox, facecolor='#FFE0B2', edgecolor='#FF6F00', linewidth=1.2)

            lbl_top = ax_c.text(
                ch, 0.97, top_text,
                transform=blend, rotation=90, rotation_mode='anchor',
                fontsize=7, color=top_color, fontweight=('bold' if is_active else 'normal'),
                ha='right', va='top', zorder=13,
                bbox=top_bbox)

            # Bottom-right: XS name
            name_bbox = (dict(_bbox_kw, facecolor='#FFE0B2', edgecolor='#FF6F00', linewidth=1.2)
                         if is_active else _bbox_kw)
            lbl_name = ax_c.text(
                ch, 0.03, cursor.get('name', ''),
                transform=blend, rotation=90, rotation_mode='anchor',
                fontsize=7, color='#212121', fontweight=('bold' if is_active else 'normal'),
                ha='left', va='bottom', zorder=13,
                bbox=name_bbox)

            self._ch_cursor_artists.append([vline, lbl_top, lbl_name])

    def _add_cursor_map_point(self, chainage, name=''):
        """Place a short dashed perpendicular line and name at its right end."""
        if self.profile_geom is None:
            self._ch_cursor_map_bands.append(None)
            self._ch_cursor_annotations.append(None)
            return

        # Build perpendicular geometry — reuse right endpoint for the label
        geom = self._make_perp_line_geom(chainage, 10.0, 10.0)
        r_pt = None
        try:
            if geom is None:
                raise ValueError('no perp geom')
            band = QgsRubberBand(self.canvas, _LINE_GEOM)
            band.setColor(QColor(21, 101, 192, 230))
            band.setWidth(2)
            try:
                band.setLineStyle(Qt.PenStyle.DashLine)
            except AttributeError:
                band.setLineStyle(Qt.DashLine)  # type: ignore[attr-defined]
            band.setToGeometry(geom, None)
            self._ch_cursor_map_bands.append(band)
            pts = geom.asPolyline()          # [l_pt, r_pt]
            r_pt = pts[-1] if pts else None  # right end of the perp line
        except Exception:
            self._ch_cursor_map_bands.append(None)

        # Text label at the right end of the perpendicular line
        ann = None
        if name and r_pt is not None:
            try:
                from qgis.core import (QgsAnnotationPointTextItem,
                                        QgsTextFormat, QgsTextBufferSettings)
                from qgis.PyQt.QtGui import QFont, QColor as _QColor
                item = QgsAnnotationPointTextItem(name, r_pt)
                fmt = QgsTextFormat()
                font = QFont('Sans Serif', 7)
                font.setBold(True)
                fmt.setFont(font)
                fmt.setColor(_QColor('#1565C0'))
                buf = QgsTextBufferSettings()
                buf.setEnabled(True)
                buf.setSize(1.5)
                buf.setColor(_QColor(255, 255, 255))
                fmt.setBuffer(buf)
                item.setFormat(fmt)
                ann_layer = QgsProject.instance().mainAnnotationLayer()
                item_id = ann_layer.addItem(item)
                ann = (ann_layer, item_id)
            except Exception:
                ann = None
        self._ch_cursor_annotations.append(ann)

    @staticmethod
    def _remove_ann(ann):
        if ann is None:
            return
        try:
            if isinstance(ann, tuple):        # (QgsAnnotationLayer, item_id)
                layer, item_id = ann
                layer.removeItem(item_id)
            else:                              # legacy QgsTextAnnotation
                QgsProject.instance().annotationManager().removeAnnotation(ann)
        except Exception:
            pass

    def _remove_cursor_map_point(self, idx):
        """Remove the map marker and annotation at the given cursor index."""
        if idx < len(self._ch_cursor_map_bands):
            band = self._ch_cursor_map_bands.pop(idx)
            if band is not None:
                try: self.canvas.scene().removeItem(band)
                except Exception: pass
        if idx < len(self._ch_cursor_annotations):
            self._remove_ann(self._ch_cursor_annotations.pop(idx))

    def _clear_cursor_map_points(self):
        """Remove all permanent cursor map markers and annotations."""
        for band in self._ch_cursor_map_bands:
            if band is not None:
                try: self.canvas.scene().removeItem(band)
                except Exception: pass
        self._ch_cursor_map_bands = []
        for ann in self._ch_cursor_annotations:
            self._remove_ann(ann)
        self._ch_cursor_annotations = []

    # ------------------------------------------------------------------ profile markers
    # Point markers dropped by clicking the 'marker' sketch tool on the
    # profile chart — unlike a chainage cursor (a reference LINE across
    # the chart), these are a single POINT on both the chart and the map
    # canvas (interpolated along self.profile_geom at the clicked
    # chainage), persisted independently of the sketch Clear button, and
    # exported as their own 'marker' shapefile when the plot is saved
    # (see _write_markers_shp).

    def _add_marker_map_point(self, pt):
        """Place a small X marker on the map canvas at pt (QgsPointXY)."""
        try:
            vm = QgsVertexMarker(self.canvas)
            try:
                vm.setIconType(QgsVertexMarker.IconType.ICON_X)
            except AttributeError:
                vm.setIconType(QgsVertexMarker.ICON_X)  # type: ignore[attr-defined]
            vm.setColor(QColor(211, 47, 47))
            vm.setIconSize(12)
            vm.setPenWidth(2)
            vm.setCenter(QgsPointXY(pt))
            self._profile_marker_bands.append(vm)
        except Exception:
            self._profile_marker_bands.append(None)

    def _remove_marker_map_point(self, idx):
        """Remove the map marker at the given profile-marker index."""
        if idx < len(self._profile_marker_bands):
            band = self._profile_marker_bands.pop(idx)
            if band is not None:
                try: self.canvas.scene().removeItem(band)
                except Exception: pass

    def _clear_marker_map_points(self):
        """Remove all placed profile-marker map markers."""
        for band in self._profile_marker_bands:
            if band is not None:
                try: self.canvas.scene().removeItem(band)
                except Exception: pass
        self._profile_marker_bands = []

    def _refresh_profile_markers(self):
        """Rebuild all placed profile-marker chart artists from
        self._profile_markers — called after every _plot() (the axes may
        have just been cleared) and after placing a new marker."""
        for art in self._profile_marker_artists:
            try: art.remove()
            except Exception: pass
        self._profile_marker_artists = []

        if not self._profile_markers or not MATPLOTLIB_AVAILABLE:
            return
        all_p = [self.ax] + self._extra_axes
        for m in self._profile_markers:
            ax_idx = m.get('ax_idx', 0)
            ax_m = all_p[ax_idx] if ax_idx < len(all_p) else self.ax
            art, = ax_m.plot(
                [m['chainage']], [m['y']],
                marker='o', markersize=8, linestyle='none',
                markerfacecolor='#D32F2F', markeredgecolor='white',
                markeredgewidth=1.2, zorder=12, clip_on=False)
            self._profile_marker_artists.append(art)

    def _sketch_on_press(self, event):
        self._sketch_pressed = True
        ax = event.inaxes
        fx, fy = event.xdata, event.ydata
        self._sketch_press_data = (fx, fy)

        if self._sketch_mode in ('pen', 'line'):
            ctrl = self._ctrl_tracker.ctrl_held
            if not ctrl:
                try:
                    ctrl = bool(QApplication.queryKeyboardModifiers() & _CTRL_MOD)
                except Exception:
                    ctrl = False

            if self._pen_poly_mode:
                # Already building a click-polyline (Pen or Line, same
                # mechanism) — a double-click OR a plain click without Ctrl
                # both finish it now; Ctrl+click keeps extending it.
                if event.dblclick or not ctrl:
                    self._pen_poly_mode  = False
                    self._pen_poly_pts   = ([], [])
                    self._pen_poly_art   = None
                    self._sketch_pressed = False
                    self.canvas_plot.draw_idle()
                    return
                self._pen_poly_pts[0].append(fx)
                self._pen_poly_pts[1].append(fy)
                self._pen_poly_art.set_data(*self._pen_poly_pts)
                self._sketch_pressed = False
                self.canvas_plot.draw_idle()
                return

            if ctrl:
                # Start a new click-polyline — same for Pen and Line.
                self._sketch_pressed = False
                self._pen_poly_mode  = True
                self._pen_poly_pts   = ([fx], [fy])
                line, = ax.plot(
                    [fx, fx], [fy, fy],
                    color=self._sketch_color, linewidth=self._sketch_lw,
                    linestyle=self._sketch_ls,
                    solid_capstyle='round', solid_joinstyle='round', zorder=10
                )
                self._pen_poly_art = line
                self._sketch_objects.append(line)
                self.canvas_plot.draw_idle()
                return

            # No Ctrl, not mid-polyline — normal click-and-drag behaviour,
            # tool-specific (freehand for Pen, one straight segment for Line).
            if self._sketch_mode == 'pen':
                self._sketch_pen_pts = ([fx], [fy])
                line, = ax.plot(
                    self._sketch_pen_pts[0], self._sketch_pen_pts[1],
                    color=self._sketch_color, linewidth=self._sketch_lw,
                    linestyle=self._sketch_ls,
                    solid_capstyle='round', solid_joinstyle='round', zorder=10
                )
            else:
                line, = ax.plot(
                    [fx, fx], [fy, fy],
                    color=self._sketch_color, linewidth=self._sketch_lw,
                    linestyle=self._sketch_ls,
                    solid_capstyle='round', zorder=10
                )
            self._sketch_current = (line, ax)
            self._sketch_objects.append(line)

        elif self._sketch_mode == 'arrow':
            ann = ax.annotate(
                '', xy=(fx, fy), xytext=(fx, fy),
                xycoords='data', textcoords='data',
                arrowprops=dict(arrowstyle='->', color=self._sketch_color,
                                lw=self._sketch_lw, linestyle=self._sketch_ls),
                zorder=10
            )
            self._sketch_current = (ann, ax)
            self._sketch_objects.append(ann)

        elif self._sketch_mode == 'rect':
            rect = _MplRect(
                (fx, fy), 0, 0,
                linewidth=self._sketch_lw, linestyle=self._sketch_ls,
                edgecolor=self._sketch_color,
                facecolor='none', zorder=10
            )
            ax.add_patch(rect)
            self._sketch_current = (rect, ax, fx, fy)
            self._sketch_objects.append(rect)

        elif self._sketch_mode == 'text':
            self._sketch_pressed = False
            text, ok = QInputDialog.getText(
                self.canvas_plot, 'Add Annotation', 'Text:')
            if ok and text.strip():
                ann = ax.text(
                    fx, fy, text.strip(),
                    color=self._sketch_color, fontsize=9, fontweight='bold',
                    zorder=10,
                    bbox=dict(boxstyle='round,pad=0.25', facecolor='white',
                              edgecolor=self._sketch_color, alpha=0.85)
                )
                self._sketch_objects.append(ann)
                self.canvas_plot.draw_idle()
            return

        elif self._sketch_mode == 'level':
            self._sketch_pressed = False
            # Hide snap indicator while placing (keep the persistent artist alive)
            if self._level_snap_art is not None:
                self._level_snap_art.set_visible(False)
            snapped_x, snapped_y, snap_col, _ = _snap_level(ax, event.xdata, event.ydata)
            col = snap_col or self._sketch_color
            # Custom path: tip at (0,0) so the point touches the data coordinate
            lvl_tri, = ax.plot(
                [snapped_x], [snapped_y],
                marker=_get_tri_tip_path(), markersize=14, linestyle='none',
                markerfacecolor=col, markeredgecolor=col,
                markeredgewidth=1.0, zorder=11)
            lvl_ann = ax.annotate(
                f'{snapped_y:.3f}',
                xy=(snapped_x, snapped_y), xycoords='data',
                xytext=(7, 2), textcoords='offset points',
                fontsize=7, color=col, va='bottom', ha='left',
                zorder=11, annotation_clip=False,
                bbox=dict(boxstyle='round,pad=0.2', facecolor='white',
                          edgecolor='none', alpha=0.85))
            self._sketch_objects.append(lvl_tri)
            self._sketch_objects.append(lvl_ann)
            self.canvas_plot.draw_idle()
            return

        elif self._sketch_mode == 'circle':
            if not MATPLOTLIB_AVAILABLE:
                return
            ellipse = _MplEllipse(
                (fx, fy), 0, 0,
                linewidth=self._sketch_lw, linestyle=self._sketch_ls,
                edgecolor=self._sketch_color,
                facecolor='none', zorder=10
            )
            ax.add_patch(ellipse)
            self._sketch_current = (ellipse, ax, fx, fy)
            self._sketch_objects.append(ellipse)

        elif self._sketch_mode == 'cursor':
            self._sketch_pressed = False
            all_p = [self.ax] + self._extra_axes
            ax_idx = all_p.index(ax) if ax in all_p else 0
            name = f'XS-{len(self._ch_cursors) + 1:03d}'
            self._ch_cursors.append({'chainage': event.xdata, 'ax_idx': ax_idx, 'name': name})
            self._add_cursor_map_point(event.xdata, name)
            self._refresh_chainage_cursors()
            self.canvas_plot.draw_idle()
            return

        elif self._sketch_mode == 'marker':
            self._sketch_pressed = False
            if self.profile_geom is None:
                return
            all_p = [self.ax] + self._extra_axes
            ax_idx = all_p.index(ax) if ax in all_p else 0
            name = f'M-{len(self._profile_markers) + 1:03d}'
            pt = self.profile_geom.interpolate(fx).asPoint()
            # Snap the dot onto whichever plotted line on this axis is
            # nearest the click, rather than using the raw click height —
            # otherwise it floats at wherever the mouse happened to land.
            snap_y = fy
            if self._profile_chainages:
                best = None
                for col in self._plot_cols_per_ax.get(ax_idx, []):
                    vals = self._profile_data_store.get(col)
                    if not vals:
                        continue
                    clean = [v if v is not None else float('nan') for v in vals]
                    yv = float(np.interp(fx, self._profile_chainages, clean))
                    if np.isfinite(yv) and (best is None or abs(yv - fy) < abs(best - fy)):
                        best = yv
                if best is not None:
                    snap_y = best
            self._profile_markers.append({
                'chainage': fx, 'y': snap_y, 'ax_idx': ax_idx,
                'point': pt, 'name': name,
            })
            self._add_marker_map_point(pt)
            self._refresh_profile_markers()
            self.canvas_plot.draw_idle()
            return

        elif self._sketch_mode == 'eraser':
            self._sketch_erase_at(event)
            self._sketch_pressed = True  # keep pressed so drag-erase works
            return

        elif self._sketch_mode == 'move':
            self._sketch_drag_info = None
            for obj in reversed(self._sketch_objects):
                try:
                    hit, _ = obj.contains(event)
                except Exception:
                    hit = False
                if not hit:
                    continue
                # Build drag info depending on object type
                if isinstance(obj, _MplEllipse):
                    cx, cy = obj.center
                    self._sketch_drag_info = {
                        'obj': obj, 'type': 'ellipse',
                        'ox': cx - fx, 'oy': cy - fy,
                    }
                elif isinstance(obj, _MplRect):
                    bx, by = obj.get_xy()
                    self._sketch_drag_info = {
                        'obj': obj, 'type': 'rect',
                        'ox': bx - fx, 'oy': by - fy,
                    }
                elif hasattr(obj, 'arrow_patch') and obj.arrow_patch is not None:
                    hx, hy = float(obj.xy[0]), float(obj.xy[1])
                    tx, ty = obj.get_position()
                    self._sketch_drag_info = {
                        'obj': obj, 'type': 'arrow',
                        'hox': hx - fx, 'hoy': hy - fy,
                        'tox': tx - fx, 'toy': ty - fy,
                    }
                elif hasattr(obj, 'get_text') and obj.get_text():
                    px, py = obj.get_position()
                    self._sketch_drag_info = {
                        'obj': obj, 'type': 'text',
                        'ox': px - fx, 'oy': py - fy,
                    }
                elif hasattr(obj, 'get_xdata'):
                    self._sketch_drag_info = {
                        'obj': obj, 'type': 'line2d',
                        'x0': list(obj.get_xdata()),
                        'y0': list(obj.get_ydata()),
                        'px': fx, 'py': fy,
                    }
                if self._sketch_drag_info:
                    break
            self._sketch_pressed = self._sketch_drag_info is not None
            return

        elif self._sketch_mode == 'edit':
            self._sketch_pressed = False
            _hit_obj = None
            for obj in reversed(self._sketch_objects):
                hit = False
                try:
                    hit, _ = obj.contains(event)
                except Exception:
                    pass
                if not hit:
                    # Fallback: display-coord bbox check (reliable for Text)
                    try:
                        renderer = self.figure.canvas.renderer
                        if hasattr(obj, 'get_window_extent'):
                            bb = obj.get_window_extent(renderer)
                            hit = bb.contains(event.x, event.y)
                    except Exception:
                        pass
                if hit:
                    _hit_obj = obj
                    break
            if _hit_obj is not None:
                # Defer past matplotlib's callback so Qt can handle the dialog normally
                QTimer.singleShot(0, lambda o=_hit_obj: self._sketch_edit_object(o))
            return

        self.canvas_plot.draw_idle()

    def _sketch_on_motion(self, event):
        _no_current_ok = self._sketch_mode in ('eraser', 'move', 'edit')
        if not self._sketch_current and not _no_current_ok:
            return
        ax = event.inaxes
        if ax is None or event.xdata is None or event.ydata is None:
            return
        fx, fy = event.xdata, event.ydata

        if self._sketch_mode == 'pen':
            line, _ax = self._sketch_current
            self._sketch_pen_pts[0].append(fx)
            self._sketch_pen_pts[1].append(fy)
            line.set_data(self._sketch_pen_pts[0], self._sketch_pen_pts[1])

        elif self._sketch_mode == 'line':
            line, _ax = self._sketch_current
            x0, y0 = self._sketch_press_data  # already ax-frac
            line.set_data([x0, fx], [y0, fy])

        elif self._sketch_mode == 'arrow':
            ann, _ax = self._sketch_current
            ann.xy = (fx, fy)

        elif self._sketch_mode == 'rect':
            rect, _ax, x0, y0 = self._sketch_current  # x0, y0 already ax-frac
            rect.set_xy((min(x0, fx), min(y0, fy)))
            rect.set_width(abs(fx - x0))
            rect.set_height(abs(fy - y0))

        elif self._sketch_mode == 'circle':
            ellipse, _ax, x0, y0 = self._sketch_current  # x0, y0 already ax-frac
            dx = abs(fx - x0)
            dy = abs(fy - y0)
            if event.key == 'shift':
                dx = dy = max(dx, dy)
            ellipse.set_width(2 * dx)
            ellipse.set_height(2 * dy)

        elif self._sketch_mode == 'eraser':
            self._sketch_erase_at(event)
            return

        elif self._sketch_mode == 'move':
            d = self._sketch_drag_info
            if d is None:
                return
            obj = d['obj']
            if d['type'] == 'ellipse':
                obj.set_center((fx + d['ox'], fy + d['oy']))
            elif d['type'] == 'rect':
                obj.set_xy((fx + d['ox'], fy + d['oy']))
            elif d['type'] == 'arrow':
                obj.xy = (fx + d['hox'], fy + d['hoy'])
                obj.set_position((fx + d['tox'], fy + d['toy']))
            elif d['type'] == 'text':
                obj.set_position((fx + d['ox'], fy + d['oy']))
            elif d['type'] == 'line2d':
                ddx = fx - d['px']
                ddy = fy - d['py']
                obj.set_data([v + ddx for v in d['x0']],
                             [v + ddy for v in d['y0']])

        self.canvas_plot.draw_idle()

    # ------------------------------------------------------------------ vector rows

    def _add_vector_row(self, rows_list=None, layout=None,
                         on_data_change=None, on_style_change=None,
                         on_field_changed=None, refresh_previews=None):
        """See _add_raster_row's docstring — same reasoning: defaults
        reproduce the original Profile-tab behaviour exactly; the 1D
        Profile tab's ground-overlay rows pass their own callbacks."""
        rows_list        = self._vector_rows if rows_list is None else rows_list
        layout           = self._vector_layout if layout is None else layout
        on_data_change   = self._trigger_update if on_data_change is None else on_data_change
        on_style_change  = self._refresh_plot if on_style_change is None else on_style_change
        on_field_changed = self._on_zfield_changed if on_field_changed is None else on_field_changed
        refresh_previews = self._refresh_col_previews if refresh_previews is None else refresh_previews

        vec = {'z_fields': []}
        frame = QFrame()
        frame.setStyleSheet(
            'QFrame{border:1px solid #BDBDBD;border-radius:3px;margin-top:2px;}'
        )
        fl = QVBoxLayout(frame)
        fl.setContentsMargins(4, 4, 4, 4); fl.setSpacing(2)

        hdr = QHBoxLayout()
        hdr.addWidget(QLabel('Layer:'))
        lc = QgsMapLayerComboBox()
        lc.setFilters(_VECTOR_FILTER)
        lc.setAllowEmptyLayer(True)
        lc.setCurrentIndex(0)
        lc.layerChanged.connect(lambda _: (refresh_previews(), on_data_change()))
        lc.wheelEvent = lambda e: e.ignore()
        rm = _rm_btn('Remove vector layer')
        rm.clicked.connect(lambda: self._remove_vector_row(vec, rows_list, on_data_change))
        hdr.addWidget(lc, 1); hdr.addWidget(rm)
        fl.addLayout(hdr)

        zf_widget = QWidget()
        zf_layout = QVBoxLayout(zf_widget)
        zf_layout.setContentsMargins(0, 0, 0, 0); zf_layout.setSpacing(2)
        fl.addWidget(zf_widget)

        add_z = QPushButton('+ Add Z-field')
        add_z.setStyleSheet('color:#43A047;font-size:10px;border:none;')
        add_z.clicked.connect(
            lambda: self._add_zfield_row(vec, on_style_change, on_field_changed,
                                          refresh_previews, on_data_change)
        )
        zf_layout.addWidget(add_z)

        vec.update({'widget': frame, 'layer_combo': lc, 'zf_layout': zf_layout})
        layout.insertWidget(layout.count() - 1, frame)
        rows_list.append(vec)
        self._add_zfield_row(vec, on_style_change, on_field_changed, refresh_previews, on_data_change)

    def _remove_vector_row(self, vec, rows_list=None, on_change=None):
        rows_list = self._vector_rows if rows_list is None else rows_list
        on_change = self._trigger_update if on_change is None else on_change
        rows_list.remove(vec)
        vec['widget'].setParent(None); vec['widget'].deleteLater()
        on_change()

    def _add_zfield_row(self, vec, on_style_change=None, on_field_changed=None,
                         refresh_previews=None, on_data_change=None):
        on_style_change  = self._refresh_plot if on_style_change is None else on_style_change
        on_field_changed = self._on_zfield_changed if on_field_changed is None else on_field_changed
        refresh_previews = self._refresh_col_previews if refresh_previews is None else refresh_previews
        on_data_change   = self._trigger_update if on_data_change is None else on_data_change

        _auto_ls = ['-', '--', ':', '-.']
        _pos  = len(vec['z_fields'])
        hex_c = vec['z_fields'][0]['color'].name() if _pos > 0 else self._next_color()
        zf = {'color': QColor(hex_c), '_col': None, 'legend_label': None}
        w = QWidget()
        h = QHBoxLayout(w); h.setContentsMargins(0, 0, 0, 0); h.setSpacing(3)
        tog = QCheckBox(); tog.setChecked(True)
        tog.stateChanged.connect(on_style_change)
        badge = QLabel()
        badge.setPixmap(_vector_type_pix(14))
        badge.setFixedSize(16, 16)
        badge.setToolTip('Vector layer')
        fc = QgsFieldComboBox()
        try: fc.setFilters(_NUMERIC_FILTER)
        except Exception: pass
        fc.setLayer(vec['layer_combo'].currentLayer())
        vec['layer_combo'].layerChanged.connect(fc.setLayer)
        fc.fieldChanged.connect(lambda _: on_field_changed())
        fc.wheelEvent = lambda e: e.ignore()
        ls_combo = QComboBox()
        ls_combo.setFixedWidth(88)
        for code, label in _LINESTYLES:
            ls_combo.addItem(label, code)
        _default_ls = _auto_ls[_pos] if _pos < len(_auto_ls) else '-'
        _ls_idx = next((i for i, (c, _) in enumerate(_LINESTYLES) if c == _default_ls), 0)
        ls_combo.setCurrentIndex(_ls_idx)
        ls_combo.currentIndexChanged.connect(on_style_change)
        ls_combo.wheelEvent = lambda e: e.ignore()
        c_btn = _color_btn(hex_c)
        c_btn.clicked.connect(lambda: self._pick_zfield_color(vec, zf, on_style_change))

        _lw = QDoubleSpinBox()
        _lw.setRange(0.5, 5.0); _lw.setValue(1.5); _lw.setSingleStep(0.5)
        _lw.setDecimals(1); _lw.setFixedWidth(48)
        _lw.setToolTip('Line width')
        _lw.valueChanged.connect(on_style_change)

        _al = QSpinBox()
        _al.setRange(10, 100); _al.setValue(100); _al.setSuffix('%')
        _al.setFixedWidth(52)
        _al.setToolTip('Opacity')
        _al.valueChanged.connect(on_style_change)

        r_btn = QPushButton('−'); r_btn.setFixedSize(22, 22)
        r_btn.setStyleSheet('color:#E53935;font-weight:bold;font-size:16px;')
        r_btn.clicked.connect(lambda: self._remove_zfield_row(vec, zf, on_data_change, refresh_previews))
        h.addWidget(tog); h.addWidget(badge)
        h.addWidget(QLabel('Z:')); h.addWidget(fc, 1)
        h.addWidget(ls_combo); h.addWidget(_lw); h.addWidget(_al)
        h.addWidget(c_btn); h.addWidget(r_btn)
        zf.update({'widget': w, 'toggle': tog, 'combo': fc,
                   'ls_combo': ls_combo, 'color_btn': c_btn,
                   'lw_spin': _lw, 'al_spin': _al})
        layout = vec['zf_layout']
        layout.insertWidget(layout.count() - 1, w)
        vec['z_fields'].append(zf)
        refresh_previews()

    def _on_zfield_changed(self):
        self._refresh_col_previews()
        if self._active_tab == 0 and self.profile_geom is not None:
            self._run()
        else:
            self._trigger_update()

    def _refresh_col_previews(self):
        """Update Profile Window dropdowns from current field config without running extraction."""
        raster_entries, vector_entries, _ = self._collect_entries()
        col_names = [col for _, col in raster_entries] + [col for _, _, col in vector_entries]
        if col_names:
            self._update_win_col_combos(col_names)

    def _remove_zfield_row(self, vec, zf, on_change=None, refresh_previews=None):
        on_change        = self._trigger_update if on_change is None else on_change
        refresh_previews = self._refresh_col_previews if refresh_previews is None else refresh_previews
        if len(vec['z_fields']) <= 1: return
        vec['z_fields'].remove(zf)
        zf['widget'].setParent(None); zf['widget'].deleteLater()
        refresh_previews()
        on_change()

    def _pick_zfield_color(self, vec, zf, on_change=None):
        on_change = self._refresh_plot if on_change is None else on_change
        c = QColorDialog.getColor(zf['color'], self)
        if c.isValid():
            zf['color'] = c
            zf['color_btn'].setStyleSheet(
                f'background-color:{c.name()};border:1px solid #888;border-radius:2px;')
            on_change()

    # ------------------------------------------------------------------ placeholder tabs
    #
    # Reserves a tab slot with a short description of the planned workflow
    # so it's visible/positioned correctly ahead of the actual tool being
    # built — same idea as the old 'Add Network' stub.

    def _build_placeholder_tab(self, title, detail=''):
        tab = QWidget()
        l = QVBoxLayout(tab)
        l.addStretch()
        lbl = QLabel(f'{title} — coming soon')
        lbl.setStyleSheet('color:gray;font-style:italic;font-size:12px;font-weight:bold;')
        lbl.setAlignment(Qt.AlignmentFlag.AlignCenter
                         if hasattr(Qt, 'AlignmentFlag') else Qt.AlignCenter)
        l.addWidget(lbl)
        if detail:
            dlbl = QLabel(detail)
            dlbl.setWordWrap(True)
            dlbl.setStyleSheet('color:gray;font-size:10px;padding:0 24px;')
            dlbl.setAlignment(Qt.AlignmentFlag.AlignCenter
                              if hasattr(Qt, 'AlignmentFlag') else Qt.AlignCenter)
            l.addWidget(dlbl)
        l.addStretch()
        return tab

    def _default_output_folder(self):
        """Return ~/Downloads/ProfilePlot_YYYY-MM-DD, creating it if needed."""
        downloads = os.path.join(os.path.expanduser('~'), 'Downloads')
        folder = os.path.join(downloads, 'ProfilePlot_' + datetime.now().strftime('%Y-%m-%d'))
        os.makedirs(folder, exist_ok=True)
        return folder

    def _browse_result_folder(self):
        start = self.csv_edit.text().strip() or os.path.join(os.path.expanduser('~'), 'Downloads')
        folder = QFileDialog.getExistingDirectory(self, 'Select Result Folder', start)
        if folder:
            self.csv_edit.setText(folder)

    def _cols_for_active_windows(self):
        """Return ordered column names visible across all enabled profile windows."""
        all_cols = list(self._profile_data_store.keys())
        shown, seen = [], set()
        all_p = [self.ax] + self._extra_axes
        for j, cfg in enumerate(self._win_cfgs):
            if j >= len(all_p):
                break
            if j > 0 and not cfg['enabled_cb'].isChecked():
                continue
            checked = cfg['col_combo'].checked_cols()
            for c in (checked if checked else all_cols):
                if c not in seen and c in self._profile_data_store:
                    shown.append(c); seen.add(c)
        return shown

    def _write_result_csv(self, folder, prefix):
        path = os.path.join(folder, f'{prefix}_data.csv')
        cols = self._cols_for_active_windows()
        with open(path, 'w', newline='', encoding='utf-8') as f:
            w = csv.writer(f)
            w.writerow(['Chainage_m'] + cols)
            for i, ch in enumerate(self._profile_chainages):
                row = [ch]
                for col in cols:
                    v = self._profile_data_store[col][i]
                    row.append('' if v is None else round(v, 4))
                w.writerow(row)
        return path

    def _write_profile_shp(self, folder, prefix):
        path = os.path.join(folder, f'{prefix}_line.shp')
        writer = QgsVectorFileWriter(
            path, 'UTF-8', QgsFields(),
            QgsWkbTypes.LineString,
            QgsProject.instance().crs(),
            'ESRI Shapefile'
        )
        feat = QgsFeature()
        feat.setGeometry(self.profile_geom)
        writer.addFeature(feat)
        del writer
        return path

    def _write_markers_shp(self, folder, prefix):
        """Writes every point placed with the Marker sketch tool to its
        own 'marker' shapefile — one point feature per marker, in the
        project's CRS (the markers' own stored QgsPointXY values are
        already in that CRS — interpolated from self.profile_geom, which
        is itself in the project CRS)."""
        path = os.path.join(folder, f'{prefix}_marker.shp')
        fields = QgsFields()
        fields.append(QgsField('name', QVariant.String, len=50))
        fields.append(QgsField('chainage', QVariant.Double))
        writer = QgsVectorFileWriter(
            path, 'UTF-8', fields,
            QgsWkbTypes.Point,
            QgsProject.instance().crs(),
            'ESRI Shapefile'
        )
        for m in self._profile_markers:
            feat = QgsFeature(fields)
            feat.setGeometry(QgsGeometry.fromPointXY(m['point']))
            feat.setAttributes([m.get('name', ''), m.get('chainage', 0.0)])
            writer.addFeature(feat)
        del writer
        return path

    def _save_plot(self):
        if not MATPLOTLIB_AVAILABLE:
            return
        folder = self.csv_edit.text().strip() or self._default_output_folder()
        if not os.path.isdir(folder):
            QMessageBox.warning(self, 'Advanced Profile Tool',
                f'Result folder does not exist:\n{folder}')
            return
        prefix = 'profile_' + datetime.now().strftime('%Y%m%d_%H%M%S')
        saved, errors = [], []
        try:
            png_path = os.path.join(folder, f'{prefix}_plot.png')
            self.figure.savefig(png_path, dpi=150, bbox_inches='tight')
            saved.append(f'Plot:      {png_path}')
        except Exception as exc:
            errors.append(f'PNG failed: {exc}')
        try:
            saved.append(f'Data:      {self._write_result_csv(folder, prefix)}')
        except Exception as exc:
            errors.append(f'CSV failed: {exc}')
        if self.profile_geom is not None:
            try:
                saved.append(f'Line:      {self._write_profile_shp(folder, prefix)}')
            except Exception as exc:
                errors.append(f'SHP failed: {exc}')
        if self._profile_markers:
            try:
                saved.append(f'Markers:   {self._write_markers_shp(folder, prefix)}')
            except Exception as exc:
                errors.append(f'Marker SHP failed: {exc}')
        self.lbl_status.setText(f'Results saved to: {folder}')
        msg = '\n'.join(saved)
        if errors:
            msg += '\n\nErrors:\n' + '\n'.join(errors)
        QMessageBox.information(self, 'Results Saved', msg)

    def _run(self):
        if self._active_tab == _TAB_NETWORK:
            self._build_1d_profile(show_warnings=True)
            return
        if self.profile_geom is None:
            QMessageBox.warning(self, 'Advanced Profile Tool', 'Draw a profile line first.')
            return
        raster_entries, vector_entries, col_meta = self._collect_entries()
        if not raster_entries and not vector_entries:
            QMessageBox.warning(self, 'Advanced Profile Tool',
                'No layers selected. Check at least one raster or add a vector Z-field.')
            return
        if QgsProject.instance().crs().isGeographic():
            QMessageBox.critical(self, 'Advanced Profile Tool — CRS Error',
                'Project CRS is Geographic (degrees).\n'
                'Switch to a Projected Metric CRS first.')
            return
        if _check_raster_layers_geographic(self, raster_entries):
            return
        self.btn_run.setEnabled(False)
        self.progress.setRange(0, 0)  # indeterminate while extracting
        self.lbl_status.setText('Refreshing…')
        QApplication.processEvents()
        try:
            profile_data, chainages = self._extract(
                self.profile_geom, raster_entries, vector_entries,
                self.interval_spin.value()
            )
        except Exception as exc:
            QMessageBox.critical(self, 'Advanced Profile Tool — Error', str(exc))
            self.btn_run.setEnabled(True)
            self.progress.setRange(0, 100)
            self.progress.setValue(0)
            self.lbl_status.setText('Failed — see error dialog.')
            return

        self.lbl_status.setText(
            f'Done — {len(chainages)} pts, {len(profile_data)} layer(s). '
            f'Click "Save Plot" to export results.'
        )
        self.progress.setRange(0, 100)
        self.progress.setValue(100)
        if MATPLOTLIB_AVAILABLE:
            self._plot(chainages, profile_data, col_meta)
            if self.btn_save_png is not None:
                self.btn_save_png.setEnabled(True)
        self.btn_run.setEnabled(True)

    # ------------------------------------------------------------------ extraction

    def _extract(self, line_geom, raster_entries, vector_entries, interval):
        if line_geom.isMultipart():
            parts = line_geom.asMultiPolyline()
            if not parts: raise ValueError('Profile line geometry is empty.')
            line_geom = QgsGeometry.fromPolylineXY(parts[0])

        total = line_geom.length()
        chainages, pts = [], []
        ch = 0.0
        while ch <= total + 1e-9:
            ech = min(ch, total)
            p = line_geom.interpolate(ech).asPoint()
            chainages.append(round(ech, 6)); pts.append(QgsPointXY(p))
            ch += interval
        if chainages and chainages[-1] < total - 1e-6:
            p = line_geom.interpolate(total).asPoint()
            chainages.append(round(total, 6)); pts.append(QgsPointXY(p))

        n = len(chainages); data = {}

        for rl, col_name in raster_entries:
            provider = rl.dataProvider()
            nodata = (provider.sourceNoDataValue(1)
                      if provider.sourceHasNoDataValue(1) else None)
            vals = []
            for i, pt in enumerate(pts):
                if i % 500 == 0: QApplication.processEvents()
                try:
                    v, ok = provider.sample(pt, 1)
                    if ok and (nodata is None or abs(v - nodata) > 1e-6):
                        vals.append(v)
                    else:
                        vals.append(None)
                except Exception:
                    vals.append(None)
            data[col_name] = vals

        lyr_fields = defaultdict(list); lyr_obj = {}
        for vl, field, col_name in vector_entries:
            lyr_fields[vl.id()].append((field, col_name)); lyr_obj[vl.id()] = vl

        # Pre-compute all profile points as a single numpy array (reused per layer)
        pts_xy = (np.array([(pt.x(), pt.y()) for pt in pts], dtype=float)
                  if (MATPLOTLIB_AVAILABLE and _mpath is not None and n > 0 and lyr_fields)
                  else None)

        # Bounding box of the entire profile line — used to pre-filter features at
        # the provider level before they reach Python (huge saving for large datasets).
        profile_bbox = line_geom.boundingBox()

        for lid, field_pairs in lyr_fields.items():
            vl = lyr_obj[lid]
            field_indices = [vl.fields().indexOf(f) for f, _ in field_pairs
                             if vl.fields().indexOf(f) >= 0]
            req = (QgsFeatureRequest()
                   .setSubsetOfAttributes(field_indices)
                   .setFilterRect(profile_bbox))
            vals_map = {col_name: [None] * n for _, col_name in field_pairs}

            geom_type_int = vl.geometryType()

            # ------------------------------------------------------------------
            # Fast path — polygon layers (e.g. ICM 2D mesh results)
            #
            # Two-phase strategy optimised for contiguous polygon meshes:
            #
            # Phase 1 — load once:
            #   Build a matplotlib Path per feature and insert into a spatial
            #   index.  Path is constructed once and reused for every profile
            #   point — O(N_features) ring-array allocations total.
            #   Holes handled via make_compound_path (winding-number rule;
            #   OGC ring orientation: exterior CCW, holes CW).
            #
            # Phase 2 — per profile point:
            #   Spatial-index bbox query returns only the 1–4 candidate
            #   elements that actually overlap the search radius around the
            #   current profile point.  Path.contains_point (single point,
            #   C-level) is called on each candidate until a hit is found,
            #   then we break immediately.  For a contiguous mesh (ICM) each
            #   point is in exactly one element → typically 1–2 C calls per
            #   profile point, not N_features calls.
            # ------------------------------------------------------------------
            if pts_xy is not None and geom_type_int == _POLYGON_GEOM:
                # ---- Phase 1: build Path cache + spatial index ---------------
                sp_idx     = QgsSpatialIndex()
                path_cache = {}          # fid -> ([Path, …], {col_name: z})
                feat_count = 0
                for feat in vl.getFeatures(req):
                    feat_count += 1
                    if feat_count % 200 == 0:
                        QApplication.processEvents()
                    geom = feat.geometry()
                    if geom.isEmpty():
                        continue
                    fld_vals = {}
                    for field, col_name in field_pairs:
                        raw = feat[field]
                        if raw in (None, ''):
                            continue
                        try:
                            fld_vals[col_name] = float(raw)
                        except (TypeError, ValueError):
                            pass
                    if not fld_vals:
                        continue
                    polys = (geom.asMultiPolygon() if geom.isMultipart()
                             else [geom.asPolygon()])
                    feat_paths = []
                    for poly in polys:
                        if not poly:
                            continue
                        ring_paths = []
                        for ring in poly:
                            if len(ring) < 3:
                                continue
                            ring_xy = np.array([(p.x(), p.y()) for p in ring],
                                               dtype=float)
                            ring_paths.append(_mpath.Path(ring_xy))
                        if not ring_paths:
                            continue
                        feat_paths.append(
                            _mpath.Path.make_compound_path(*ring_paths)
                            if len(ring_paths) > 1 else ring_paths[0]
                        )
                    if not feat_paths:
                        continue
                    path_cache[feat.id()] = (feat_paths, fld_vals)
                    sp_idx.insertFeature(feat)

                # ---- Phase 2: per-point lookup  ------------------------------
                # A zero-area point rectangle is sufficient: for any polygon
                # that geometrically contains point P, its bounding box also
                # contains P, so the spatial index always returns it.
                # No search-radius estimate needed — no overcounting risk.
                for i, pt in enumerate(pts):
                    if i % 500 == 0:
                        QApplication.processEvents()
                    x, y  = pt.x(), pt.y()
                    cands = sp_idx.intersects(QgsRectangle(x, y, x, y))
                    for fid in cands:
                        entry = path_cache.get(fid)
                        if entry is None:
                            continue
                        feat_paths, fld_vals = entry
                        for p in feat_paths:
                            if p.contains_point((x, y)):
                                for col_name, z in fld_vals.items():
                                    if vals_map[col_name][i] is None:
                                        vals_map[col_name][i] = z
                                break   # this fid contains the point
                        else:
                            continue    # no path in this fid matched
                        break           # first matching fid wins; mesh is contiguous

            # ------------------------------------------------------------------
            # Fast path — point layers: nearest profile-point assignment
            # ------------------------------------------------------------------
            elif pts_xy is not None and geom_type_int == _POINT_GEOM:
                snap_sq = (interval * 1.5) ** 2
                for feat in vl.getFeatures(req):
                    geom = feat.geometry()
                    if geom.isEmpty():
                        continue
                    fp_list = (geom.asMultiPoint() if geom.isMultipart()
                               else [geom.asPoint()])
                    for fp in fp_list:
                        dx = pts_xy[:, 0] - fp.x()
                        dy = pts_xy[:, 1] - fp.y()
                        d2 = dx * dx + dy * dy
                        i  = int(np.argmin(d2))
                        if d2[i] > snap_sq:
                            continue
                        for field, col_name in field_pairs:
                            raw = feat[field]
                            if raw in (None, ''):
                                continue
                            try:
                                z = float(raw)
                            except (TypeError, ValueError):
                                continue
                            if vals_map[col_name][i] is None:
                                vals_map[col_name][i] = z

            # ------------------------------------------------------------------
            # Fallback — line layers or no-numpy fallback
            # Uses half the sampling interval as snap tolerance so each profile
            # sample point picks up the nearest line/polygon feature within reach.
            # geometry.distance() is GEOS-based and correct for all geometry types.
            # ------------------------------------------------------------------
            else:
                snap_dist = interval * 0.5
                sp_idx    = QgsSpatialIndex()
                feat_map  = {}
                for f in vl.getFeatures(req):
                    feat_map[f.id()] = f
                    sp_idx.insertFeature(f)
                for i, pt in enumerate(pts):
                    if i % 500 == 0:
                        QApplication.processEvents()
                    x, y  = pt.x(), pt.y()
                    # Expand search rect by snap_dist so line features are caught
                    cands = sp_idx.intersects(
                        QgsRectangle(x - snap_dist, y - snap_dist,
                                     x + snap_dist, y + snap_dist)
                    )
                    if not cands:
                        continue
                    pt_geom  = QgsGeometry.fromPointXY(pt)
                    best_fid = None
                    best_d   = snap_dist + 1.0
                    for fid in cands:
                        d = feat_map[fid].geometry().distance(pt_geom)
                        if d <= snap_dist and d < best_d:
                            best_d   = d
                            best_fid = fid
                    if best_fid is None:
                        continue
                    cand = feat_map[best_fid]
                    for field, col_name in field_pairs:
                        raw = cand[field]
                        if raw not in (None, ''):
                            try:
                                vals_map[col_name][i] = float(raw)
                            except (TypeError, ValueError):
                                pass

            for _, col_name in field_pairs:
                data[col_name] = vals_map[col_name]

        return data, chainages

    # ------------------------------------------------------------------ cross-section window

    def _draw_layer_fill(self, xs_w, z_w, e_cap, col_str, hatch_pat, valid, cutfill_active):
        """Draw one layer's airspace fill from the profile up to e_cap.

        Returns the PolyCollection so the caller can store and later remove it.
        """
        clip      = valid & (z_w < e_cap)
        e_cap_arr = np.full(len(xs_w), e_cap)
        if cutfill_active:
            return self.ax.fill_between(
                xs_w, z_w, e_cap_arr, where=clip, interpolate=True,
                facecolor='none', edgecolor=col_str,
                hatch=hatch_pat, linewidth=0.5, alpha=0.85, zorder=6,
            )
        else:
            return self.ax.fill_between(
                xs_w, z_w, e_cap_arr, where=clip, interpolate=True,
                facecolor=col_str, edgecolor='none',
                linewidth=0, alpha=0.22, zorder=6,
            )

    def _draw_xsec_window(self, profile_data, col_meta, xs, d_d, z_top):
        """
        Draw the cross-section assessment rectangle and per-layer airspace shading.

        Rectangle bounds (auto-calculated by _calc_stage_area):
          Left / Right : xsec_from, xsec_to  (vertical lines — a-a and b-b)
          Bottom (d-d) : min(both layers in window)       — line 4-3
          Top    (1-2) : max(both layers in window) + 2 m — line 1-2

        Airspace shading per layer (above each profile up to the rectangle top):
          - Only cross-section enabled  → solid fill with layer colour, light alpha
          - Cross-section + cut/fill    → hatched (Layer 1 = ///, Layer 2 = ..)
        """
        ch_from = self.xsec_from.value()
        ch_to   = self.xsec_to.value()
        if ch_from >= ch_to or d_d is None or z_top is None or z_top <= d_d or _MplRect is None:
            return

        mask = (xs >= ch_from) & (xs <= ch_to)
        if not np.any(mask):
            return

        xs_w    = xs[mask]
        idx_win = np.where(mask)[0]
        cutfill_active = True  # always shade in cross-section view

        # --- Resolve layer keys --------------------------------------------------
        y1_key = self.cutfill_y1.currentText() if self.cutfill_y1.count() > 0 else ''
        y2_key = self.cutfill_y2.currentText() if self.cutfill_y2.count() > 0 else ''
        visible = [c for c in profile_data if col_meta.get(c, {}).get('visible', True)]
        if y1_key not in profile_data:
            y1_key = visible[0] if visible else ''
        if y2_key not in profile_data:
            y2_key = visible[1] if len(visible) > 1 else y1_key

        def _zw(key):
            vals = profile_data.get(key, [])
            return np.array(
                [vals[i] if (i < len(vals) and vals[i] is not None) else np.nan
                 for i in idx_win],
                dtype=float,
            )

        # --- Per-layer airspace fill (profile → z_top) ---------------------------
        # Layer 1: diagonal-line hatch (///)   when cut/fill also active
        # Layer 2: dot hatch (..)              when cut/fill also active
        # Both:    solid semi-transparent fill  when only xsec is active
        layer_pairs = []
        if y1_key in profile_data:
            c1 = col_meta.get(y1_key, {}).get('color', QColor('#2196F3'))
            layer_pairs.append((y1_key, _zw(y1_key), c1, '///'))
        if y2_key in profile_data and y2_key != y1_key:
            c2 = col_meta.get(y2_key, {}).get('color', QColor('#F44336'))
            layer_pairs.append((y2_key, _zw(y2_key), c2, '..'))

        # Store window arrays for dynamic hover redraw
        self._xsec_xs_w      = xs_w
        self._xsec_fill_data = []
        self._xsec_fill_cols = []   # ax.clear() already removed any previous fills

        for lyr_key, z_w, color, hatch_pat in layer_pairs:
            col_str = color.name() if hasattr(color, 'name') else '#2196F3'
            valid   = np.isfinite(z_w)
            short   = lyr_key if len(lyr_key) <= 20 else lyr_key[:19] + '…'
            lbl     = f'Area [{short}]'

            # Static legend proxy — persists even when fills are dynamically removed/re-added
            self.ax.plot([], [], 's', color=col_str, alpha=0.5,
                         markersize=9, label=lbl)

            # Store fill parameters for hover redraws
            self._xsec_fill_data.append({
                'z_w': z_w, 'col_str': col_str,
                'hatch': hatch_pat, 'valid': valid,
            })

            # Initial fill at full z_top (shows total airspace before any hover)
            fc = self._draw_layer_fill(xs_w, z_w, z_top, col_str,
                                       hatch_pat, valid, cutfill_active)
            self._xsec_fill_cols.append(fc)

        # --- Assessment rectangle outline ----------------------------------------
        rect = _MplRect(
            (ch_from, d_d), ch_to - ch_from, z_top - d_d,
            fill=False, linestyle=(0, (6, 4)),
            edgecolor='#546E7A', linewidth=1.4, alpha=0.9, zorder=8,
        )
        self.ax.add_patch(rect)

        # Vertical boundary lines (a-a left, b-b right)
        self.ax.axvline(ch_from, linestyle=':', color='#546E7A',
                        linewidth=1.0, alpha=0.7, zorder=7)
        self.ax.axvline(ch_to,   linestyle=':', color='#546E7A',
                        linewidth=1.0, alpha=0.7, zorder=7)

        # d-d horizontal line (base datum / lower limit)
        self.ax.hlines(d_d, ch_from, ch_to, colors='#455A64',
                       linestyles='--', linewidth=1.0, alpha=0.75, zorder=9)

        # Corner labels: a (top-left), b (top-right), d / d-d (bottom)
        kw = dict(fontsize=7, clip_on=False, zorder=11)
        self.ax.text(ch_from, z_top, ' a',  color='#546E7A', va='bottom', **kw)
        self.ax.text(ch_to,   z_top, 'b ',  color='#546E7A', va='bottom', ha='right', **kw)
        self.ax.text(ch_from, d_d,   ' d',  color='#455A64', va='top',    **kw)
        self.ax.text(ch_to,   d_d,   'd ',  color='#455A64', va='top',    ha='right', **kw)
        mid_ch = (ch_from + ch_to) / 2
        self.ax.text(mid_ch, d_d, 'd-d', color='#455A64',
                     va='top', ha='center', fontsize=7, zorder=11)

    # ------------------------------------------------------------------ independent airspace stage-area

    def _calc_stage_area(self, profile_data, col_meta):
        """
        Independent airspace calculus per layer (Riemann column summation).

        Layer 1 = cutfill_y1 selection, Layer 2 = cutfill_y2 selection.
        Falls back to first two visible layers when combos are unset.

        BOUNDARY DEFINITIONS (within window_from … window_to):
          Z_datum = min(both layers in window) — rectangle bottom  (d-d / line 4-3)
          Z_top   = max(both layers in window) + 2.0 m — rectangle top  (line 1-2)
          Z_cap   = user-controlled water-level slider (c-c, must lie inside rectangle)

        INDEPENDENT LAYER INTEGRATION:
          A_layer(E) = Σ_i max(0, E − Z_layer_i) × delta_s_i
          Each layer's rating curve starts from its own profile minimum so that a
          higher-sitting layer begins its Stage-Area curve detached from the datum.

        Returns:
          (curves_dict, z_datum, z_top)
            curves_dict: {col_name: (elevations_array, areas_array, QColor)}
            z_datum: float — bottom of the assessment rectangle
            z_top:   float — top  of the assessment rectangle (auto = max + 2 m)
          or (None, None, None) on failure.
        """
        if not self._profile_chainages:
            return None, None, None

        ch_from  = self.xsec_from.value()
        ch_to    = self.xsec_to.value()
        interval = self.interval_spin.value()

        if ch_from >= ch_to or interval <= 0:
            return None, None, None

        arr  = np.array(self._profile_chainages)
        mask = (arr >= ch_from) & (arr <= ch_to)
        indices = np.where(mask)[0]
        if len(indices) < 2:
            return None, None, None

        # --- Resolve Layer 1 and Layer 2 -----------------------------------------
        y1_key  = self.cutfill_y1.currentText() if self.cutfill_y1.count() > 0 else ''
        y2_key  = self.cutfill_y2.currentText() if self.cutfill_y2.count() > 0 else ''
        visible = [c for c, m in col_meta.items()
                   if m.get('visible', True) and c in profile_data]
        if y1_key not in profile_data:
            y1_key = visible[0] if visible else ''
        if y2_key not in profile_data:
            y2_key = visible[1] if len(visible) > 1 else y1_key
        if y1_key not in profile_data:
            return None, None, None

        def _win(key):
            vals = profile_data.get(key, [])
            return np.array(
                [vals[i] if (i < len(vals) and vals[i] is not None) else np.nan
                 for i in indices],
                dtype=float,
            )

        z1_w = _win(y1_key)
        z2_w = _win(y2_key)

        # --- Rectangle bounds: global min/max across BOTH layers in window -------
        all_finite = np.concatenate([z1_w[np.isfinite(z1_w)],
                                     z2_w[np.isfinite(z2_w)]])
        if len(all_finite) < 2:
            return None, None, None

        z_datum    = float(all_finite.min())       # line 4-3 (lower limit)
        z_both_max = float(all_finite.max())
        _diff = z_both_max - z_datum
        z_top = z_both_max + (0.2 * _diff if _diff > 0 else 0.5)  # line 1-2

        # --- Update UI ------------------------------------------------------------
        if hasattr(self, 'lbl_dd'):
            self.lbl_dd.setText(f'Base datum (d-d): {z_datum:.3f} m  [auto]')

        e_top = z_top   # rating curve spans from each layer's own floor up to z_top

        # --- Per-point step widths from actual chainage spacing in window ---------
        ch_win  = arr[mask]
        delta_s = np.gradient(ch_win) if len(ch_win) > 1 else np.array([interval])

        # --- Rating curve: independent airspace per layer -------------------------
        # A_layer(E) = Σ_i max(0, E − Z_layer_i) × delta_s_i
        # Each layer's elevation range starts from its own profile minimum so that
        # a higher-sitting layer begins its curve detached from the datum floor.
        curves = {}

        layer_pairs = [(y1_key, z1_w)]
        if y2_key != y1_key:
            layer_pairs.append((y2_key, z2_w))

        for key, z_w in layer_pairs:
            finite_z = z_w[np.isfinite(z_w)]
            if len(finite_z) < 2:
                continue
            z_layer_min = float(finite_z.min())
            elevations  = np.linspace(z_layer_min, e_top, 300)
            areas = np.array([
                float(np.nansum(np.maximum(0.0, E - z_w) * delta_s))
                for E in elevations
            ])
            color = col_meta.get(key, {}).get('color', QColor('#2196F3'))
            curves[key] = (elevations, areas, color)

        return curves, z_datum, z_top

    # ------------------------------------------------------------------ plot

    def _plot(self, chainages, profile_data, col_meta):
        self._last_col_meta = col_meta
        if self._sketch_pending_specs is not None:
            _sketch_save = self._sketch_pending_specs
            self._sketch_pending_specs = None
        else:
            _sketch_save = self._sketch_serialise()
        self._reset_axes()
        xs   = np.array(chainages, dtype=float)
        keys = list(profile_data.keys())
        all_p = [self.ax] + self._extra_axes   # all active profile axes

        # Auto-update window spinbox ranges and smart overlap defaults
        if len(chainages) > 1:
            max_ch = chainages[-1]
            for spin in (self.xsec_from, self.xsec_to):
                spin.blockSignals(True)
                spin.setMaximum(max_ch)
                spin.blockSignals(False)

            if self.xsec_to.value() > max_ch or self.xsec_to.value() == 100.0:
                y1_k = self.cutfill_y1.currentText()
                y2_k = self.cutfill_y2.currentText()
                vis  = [c for c in profile_data
                        if col_meta.get(c, {}).get('visible', True)]
                if y1_k not in profile_data:
                    y1_k = vis[0] if vis else ''
                if y2_k not in profile_data:
                    y2_k = vis[1] if len(vis) > 1 else y1_k

                def _extent(key):
                    vals  = profile_data.get(key, [])
                    vidx  = [i for i, v in enumerate(vals) if v is not None]
                    return (chainages[vidx[0]], chainages[vidx[-1]]) if vidx else (None, None)

                starts, ends = [], []
                for k in dict.fromkeys([y1_k, y2_k]):
                    s, e = _extent(k)
                    if s is not None:
                        starts.append(s); ends.append(e)

                if starts and ends and max(starts) < min(ends):
                    self.xsec_from.blockSignals(True)
                    self.xsec_to.blockSignals(True)
                    self.xsec_from.setValue(max(starts))
                    self.xsec_to.setValue(min(ends))
                    self.xsec_from.blockSignals(False)
                    self.xsec_to.blockSignals(False)
                else:
                    self.xsec_to.blockSignals(True)
                    self.xsec_to.setValue(max_ch)
                    self.xsec_to.blockSignals(False)

        # Draw data on every active profile axis (filtered per-window assignment)
        self._plot_cols_per_ax = {}
        self._cf_ann_texts = {}
        for j, ax_j in enumerate(all_p):
            cfg_j    = self._win_cfgs[j] if j < len(self._win_cfgs) else None
            win_cols = set(cfg_j['col_combo'].checked_cols()) if cfg_j else set()  # empty = All

            # Per-window cut/fill shading
            if (cfg_j is not None
                    and cfg_j['cutfill_cb'].isChecked()
                    and cfg_j['cf_y1'].count() > 0 and cfg_j['cf_y2'].count() > 0):
                _y1k = cfg_j['cf_y1'].currentText()
                _y2k = cfg_j['cf_y2'].currentText()
                if _y1k in profile_data and _y2k in profile_data and _y1k != _y2k:
                    _cf1 = np.array([v if v is not None else np.nan
                                     for v in profile_data[_y1k]], dtype=float)
                    _cf2 = np.array([v if v is not None else np.nan
                                     for v in profile_data[_y2k]], dtype=float)
                    _cfv = np.isfinite(_cf1) & np.isfinite(_cf2)
                    ax_j.fill_between(xs, _cf1, _cf2, where=_cfv & (_cf2 > _cf1),
                                       color='#F44336', alpha=0.12, interpolate=True, zorder=1)
                    ax_j.fill_between(xs, _cf1, _cf2, where=_cfv & (_cf2 < _cf1),
                                       color='#1565C0', alpha=0.12, interpolate=True, zorder=1)

            # ΔY annotation (shown on hover, hidden until mouse enters)
            _ann = ax_j.text(
                0.99, 0.98, '', transform=ax_j.transAxes,
                fontsize=8, ha='right', va='top', color='#D32F2F',
                bbox=dict(boxstyle='round,pad=0.2', facecolor='white',
                          alpha=0.8, edgecolor='none'),
                visible=False, zorder=20,
            )
            self._cf_ann_texts[j] = _ann

            for col, vals in profile_data.items():
                if win_cols and col not in win_cols:
                    continue   # skip columns not assigned to this window
                meta = col_meta.get(col, {})
                if not meta.get('visible', True):
                    continue
                color = meta.get('color', QColor('#2196F3'))
                ls    = meta.get('linestyle', '-')
                lw    = meta.get('linewidth', 1.5)
                alpha = meta.get('alpha', 1.0)
                ys    = np.array([v if v is not None else np.nan for v in vals], dtype=float)
                ax_j.plot(xs, ys, label=meta.get('label') or _prune_mid(col), color=color.name(),
                          linewidth=lw, linestyle=ls, alpha=alpha)
                self._plot_cols_per_ax.setdefault(j, []).append(col)
            if cfg_j is None or cfg_j.get('legend_cb') is None or cfg_j['legend_cb'].isChecked():
                # Fixed corner, NOT loc='best' — matplotlib recomputes a
                # 'best' legend's position on every single draw (it tries
                # to dodge the data), so with the cursor vline and ΔY
                # annotation moving on every hover tick, the box itself
                # was relocating under the pointer and could never be
                # double-clicked. A fixed corner never moves.
                ax_j.legend(fontsize=8, loc='upper right')

        # Per-window Y limits — each window scales to its own visible columns only
        for j, ax_j in enumerate(all_p):
            cfg      = self._win_cfgs[j] if j < len(self._win_cfgs) else None
            auto     = (cfg is None) or cfg['auto_cb'].isChecked()
            if not auto:
                ymin_v = cfg['ymin'].value()
                ymax_v = cfg['ymax'].value()
                if ymin_v < ymax_v:
                    ax_j.set_ylim(ymin_v, ymax_v)
                    continue
            # Auto: gather only values from columns displayed in this window
            win_cols_j = set(cfg['col_combo'].checked_cols()) if cfg else set()
            _y_win = []
            for col, vals in profile_data.items():
                if win_cols_j and col not in win_cols_j:
                    continue
                _y_win.extend(v for v in vals if v is not None)
            if _y_win:
                _y_min_j = min(_y_win);  _y_max_j = max(_y_win)
                _span_j  = _y_max_j - _y_min_j
                _pad_j   = max(0.3, _span_j * 0.08)
                ax_j.set_ylim(_y_min_j - _pad_j, _y_max_j + _pad_j)

        xsec_active = self.xsec_cb.isChecked()
        d_d   = None
        z_top = None

        # Cross-section analysis (main axis / stage-area panel only)
        if xsec_active and self.ax_xsec is not None:
            curves, d_d, z_top = self._calc_stage_area(profile_data, col_meta)
            self._xsec_curves_store = curves or {}
            self._xsec_z_top        = z_top

            if curves:
                for col_key, (elevs, areas, color) in curves.items():
                    col_str = color.name() if hasattr(color, 'name') else str(color)
                    lbl = col_key if len(col_key) <= 16 else col_key[:15] + '…'
                    self.ax_xsec.plot(areas, elevs,
                                      color=col_str, linewidth=1.8, zorder=5, label=lbl)
                if d_d is not None:
                    self.ax_xsec.axhline(
                        y=d_d, color='#455A64', linestyle='--', linewidth=0.9, alpha=0.7
                    )

            self._xsec_hline = self.ax_xsec.axhline(
                y=0, color='#D32F2F', alpha=0.55, linewidth=1.0,
                linestyle='--', visible=False
            )

        # Cross-section window outline + cc horizontal hover lines
        if xsec_active:
            self._draw_xsec_window(profile_data, col_meta, xs, d_d, z_top)
            self._cc_hlines = [
                ax_j.axhline(y=0, color='#0288D1', alpha=0.75, linewidth=1.2,
                              linestyle='-.', visible=False)
                for ax_j in all_p
            ]
        else:
            self._cc_hlines         = []
            self._xsec_fill_data    = []
            self._xsec_fill_cols    = []
            self._xsec_curves_store = {}
            self._xsec_z_top        = None

        self.ax.set_xlim(left=0)

        if xsec_active and self.ax_xsec is not None:
            self.ax_xsec.set_ylim(self.ax.get_ylim())
            self.ax_xsec.autoscale_on = False

        # Check levels on all profile axes; text + area annotation on main axis only
        for cl in self._check_levels:
            for ax_j in all_p:
                ax_j.axhline(y=cl, color='#1B5E20', linestyle='--',
                              linewidth=1.2, alpha=0.85, zorder=7)
            self.ax.text(
                0.01, cl, f'CL {cl:.3f} m',
                transform=_blended_tf(self.ax.transAxes, self.ax.transData),
                fontsize=7, color='#1B5E20', va='bottom',
            )
            if self.ax_xsec is not None:
                self.ax_xsec.axhline(y=cl, color='#1B5E20', linestyle='--',
                                     linewidth=1.2, alpha=0.85, zorder=7)
                if self._xsec_curves_store:
                    a_strs = []
                    for ck, (elevs, areas, _c) in self._xsec_curves_store.items():
                        a = float(np.interp(cl, elevs, areas,
                                            left=0.0, right=float(areas[-1])))
                        a_strs.append(f'{a:.2f}')
                    self.ax_xsec.text(
                        0.04, cl, '  '.join(a_strs) + ' m²',
                        transform=_blended_tf(self.ax_xsec.transAxes,
                                              self.ax_xsec.transData),
                        fontsize=7, color='#1B5E20', va='bottom',
                    )

        # Floating area text in stage-area panel
        self._xsec_area_text = None
        if self.ax_xsec is not None:
            self._xsec_area_text = self.ax_xsec.text(
                0.04, 0, '',
                transform=_blended_tf(self.ax_xsec.transAxes, self.ax_xsec.transData),
                fontsize=8, color='#D32F2F', va='center', ha='left',
                bbox=dict(boxstyle='round,pad=0.25', facecolor='white',
                          alpha=0.80, edgecolor='none'),
                visible=False, zorder=20,
            )

        # Cursor lines on all profile axes (legends already added in the drawing loop)
        self._cursor_lines = [
            ax_j.axvline(x=0, color='#D32F2F', alpha=0.75, linewidth=1.2, visible=False)
            for ax_j in all_p
        ]

        # Store
        self._profile_chainages  = list(chainages)
        self._profile_data_store = {k: list(v) for k, v in profile_data.items()}
        self._xsec_dd = d_d

        self._update_win_col_combos(keys)

        self._do_tight_layout()
        self._sketch_restore(_sketch_save)
        self._refresh_chainage_cursors()
        self._refresh_profile_markers()
        # Sync cut/fill state to any open cross-section dialogs
        for _xsd in list(self._xs_dialogs):
            try:
                _xsd._refresh_cutfill()
            except Exception:
                pass
        self.canvas_plot.draw()


# ---------------------------------------------------------------------------
# Cross-section floating dialog
# ---------------------------------------------------------------------------

class XSectionDialog(QDialog):
    """Floating cross-section plot at a chainage cursor, perpendicular to the profile."""

    def __init__(self, parent_dock, cursor):
        super().__init__(parent_dock.iface.mainWindow())
        self.parent_dock = parent_dock
        self._canvas     = parent_dock.canvas   # stored at init; safe to use in closeEvent
        self.cursor      = cursor
        self.left_m      = 10.0
        self.right_m     = 10.0
        self._map_band            = None   # rubber band for the XS line on map canvas
        self._xs_map_line_color   = QColor(57, 255, 20)
        self._xs_map_line_width   = 3
        self._xs_map_line_opacity = 255
        self._xs_hover_band = None   # rubber band for moving hover point on map canvas
        # Sketch state
        self._xs_sketch_mode       = None
        self._xs_sketch_objects    = []
        self._xs_sketch_color      = '#E53935'
        self._xs_sketch_lw         = 2.0
        self._xs_sketch_ls         = '-'
        self._xs_sketch_pressed    = False
        self._xs_level_snap_art    = None
        self._xs_sketch_press_data = None
        self._xs_sketch_current    = None
        self._xs_sketch_pen_pts    = None
        self._xs_sketch_drag_info  = None
        self._xs_pen_poly_mode     = False
        self._xs_pen_poly_pts      = ([], [])
        self._xs_pen_poly_art      = None
        self._xs_sketch_btns       = {}
        # Cached data for hover interpolation
        self._xs_dist         = []
        self._xs_data         = {}
        self._xs_meta         = {}
        self._cf1_arr         = None
        self._cf2_arr         = None
        self._xs_visible_cols    = []   # visible cols in window 0 (for hover)
        self._xs_vcols_per_win   = []   # visible cols per window
        self._xs_extra_axes      = []   # extra XS axes (mirrors profile _extra_axes)
        # Scroll-zoom / middle-drag pan state — same convention as the
        # main chart's own _on_scroll_zoom/_on_mouse_press, scoped to
        # whichever stacked window's axis the mouse is actually over;
        # x stays in sync across every window on its own (they already
        # share x via sharex in _rebuild_xs_figure), y is independent.
        self._xs_pan_ax         = None
        self._xs_pan_press_px   = None
        self._xs_pan_xlim0      = None
        self._xs_pan_ylim0      = None
        self._xs_pan_transform  = None
        # Hover artists
        self._cursor_vline  = None        # single compat ref (= _cursor_vlines[0])
        self._cursor_vlines = []          # one per axis
        self._xpos_ann      = None
        self._cf_ann        = None        # compat ref (= _cf_anns[0])
        self._cf_anns       = []          # one per axis
        self._cf_pairs      = []          # [(cf1, cf2), ...] per window
        self._xs_legend_inline_editor    = None  # _InlineValueEdit over a legend label, or None
        self._xs_legend_inline_commit_fn = None

        self._resample_timer = QTimer(self)
        self._resample_timer.setSingleShot(True)
        self._resample_timer.timeout.connect(self._do_resample)

        name = cursor.get('name', 'XS')
        ch   = cursor['chainage']
        self.setWindowTitle(f'Cross-Section  {name}   Ch: {ch:.1f} m')
        self.resize(680, 440)

        # Connect finished (fires on both Accept and Reject / X-button close)
        # as a belt-and-suspenders complement to closeEvent
        self.finished.connect(self._on_finished)

        self._setup_ui()
        self._update_map_band()
        self._do_resample()

    # ------------------------------------------------------------------ UI

    def _setup_ui(self):
        outer = QVBoxLayout(self)
        outer.setContentsMargins(8, 8, 8, 8)
        outer.setSpacing(6)

        hdr = QHBoxLayout()
        hdr.addWidget(QLabel('Left extent:'))
        self.left_spin = QDoubleSpinBox()
        self.left_spin.setRange(0.5, 99999.0)
        self.left_spin.setValue(self.left_m)
        self.left_spin.setSuffix(' m')
        self.left_spin.setDecimals(1)
        self.left_spin.setFixedWidth(90)
        self.left_spin.valueChanged.connect(lambda: self._resample_timer.start(400))
        self.left_spin.editingFinished.connect(self._apply_extent)
        hdr.addWidget(self.left_spin)
        hdr.addSpacing(16)
        hdr.addWidget(QLabel('Right extent:'))
        self.right_spin = QDoubleSpinBox()
        self.right_spin.setRange(0.5, 99999.0)
        self.right_spin.setValue(self.right_m)
        self.right_spin.setSuffix(' m')
        self.right_spin.setDecimals(1)
        self.right_spin.setFixedWidth(90)
        self.right_spin.valueChanged.connect(lambda: self._resample_timer.start(400))
        self.right_spin.editingFinished.connect(self._apply_extent)
        hdr.addWidget(self.right_spin)
        hdr.addStretch()
        lbl_hint = QLabel('Press Enter or Tab after typing to apply extent')
        lbl_hint.setStyleSheet('font-size:9px; color:#90A4AE;')
        hdr.addWidget(lbl_hint)
        hdr.addSpacing(12)
        self._lbl_xy = QLabel('')
        self._lbl_xy.setMinimumWidth(160)
        self._lbl_xy.setAlignment(Qt.AlignmentFlag.AlignCenter
                                   if hasattr(Qt, 'AlignmentFlag')
                                   else Qt.AlignCenter)  # type: ignore
        self._lbl_xy.setStyleSheet(
            'font-family: monospace; font-size: 10px; padding: 1px 6px;'
            'border: 1px solid #1565C0; border-radius: 3px; color: #1565C0;'
            'background: white;')
        self._lbl_xy.setVisible(False)
        hdr.addWidget(self._lbl_xy)
        hdr.addSpacing(8)
        hdr.addSpacing(8)
        self._btn_xs_prev_us = QPushButton('◀ US')
        self._btn_xs_prev_us.setFixedWidth(52)
        self._btn_xs_prev_us.setToolTip(
            'Jump this window to the PREVIOUS chainage-cursor marker\n'
            'upstream of the one currently shown (same Left/Right extent\n'
            'kept as-is).'
        )
        self._btn_xs_prev_us.clicked.connect(lambda: self._step_to_marker(-1))
        hdr.addWidget(self._btn_xs_prev_us)
        self._btn_xs_next_ds = QPushButton('DS ▶')
        self._btn_xs_next_ds.setFixedWidth(52)
        self._btn_xs_next_ds.setToolTip(
            'Jump this window to the NEXT chainage-cursor marker\n'
            'downstream of the one currently shown (same Left/Right\n'
            'extent kept as-is).'
        )
        self._btn_xs_next_ds.clicked.connect(lambda: self._step_to_marker(1))
        hdr.addWidget(self._btn_xs_next_ds)

        btn_save = QPushButton('Save XS')
        btn_save.setFixedWidth(70)
        btn_save.setToolTip('Save cross-section plot as PNG')
        btn_save.clicked.connect(self._save_png)
        hdr.addWidget(btn_save)
        outer.addLayout(hdr)

        # ── Map XS line style ──────────────────────────────────────────────
        _mxs = QHBoxLayout()
        _mxs.setSpacing(4)
        _mxs.setContentsMargins(2, 0, 2, 0)
        _mxs.addWidget(QLabel('Map XS line:'))
        self._xs_lw_spin = QDoubleSpinBox()
        self._xs_lw_spin.setRange(0.5, 10.0)
        self._xs_lw_spin.setValue(3.0)
        self._xs_lw_spin.setSingleStep(0.5)
        self._xs_lw_spin.setDecimals(1)
        self._xs_lw_spin.setFixedWidth(58)
        self._xs_lw_spin.setToolTip('XS rubber band width on map canvas (px)')
        self._xs_lw_spin.valueChanged.connect(self._apply_xs_map_line_style)
        _mxs.addWidget(self._xs_lw_spin)
        _mxs.addWidget(QLabel('px'))
        _mxs.addSpacing(8)
        _mxs.addWidget(QLabel('Opacity:'))
        self._xs_op_spin = QSpinBox()
        self._xs_op_spin.setRange(5, 100)
        self._xs_op_spin.setValue(100)
        self._xs_op_spin.setSuffix('%')
        self._xs_op_spin.setFixedWidth(60)
        self._xs_op_spin.setToolTip('XS rubber band opacity on map canvas')
        self._xs_op_spin.valueChanged.connect(self._apply_xs_map_line_style)
        _mxs.addWidget(self._xs_op_spin)
        _mxs.addSpacing(8)
        self._xs_line_color_btn = _color_btn('#39FF14', 'Map XS line colour')
        self._xs_line_color_btn.clicked.connect(self._pick_xs_map_line_color)
        _mxs.addWidget(self._xs_line_color_btn)
        _mxs.addStretch()
        outer.addLayout(_mxs)

        # ── Sketch toolbar ────────────────────────────────────────────────
        if MATPLOTLIB_AVAILABLE:
            _sk = QHBoxLayout()
            _sk.setSpacing(3)
            _sk.setContentsMargins(2, 0, 2, 2)
            _tool_style = (
                'QPushButton{font-size:10px;border:1px solid #B0BEC5;'
                'border-radius:3px;background:#FAFAFA;padding:0 2px;}'
                'QPushButton:checked{background:#1565C0;color:white;border-color:#1565C0;}'
                'QPushButton:hover:!checked{background:#E3F2FD;}'
            )
            for _mode, _label, _tip in [
                ('pen',    'Pen',  'Freehand pen — drag.\nOr Ctrl+click a chain of '
                                    'points; double-click (or click without Ctrl) to finish.'),
                ('line',   'Line', 'Straight line — drag.\nOr Ctrl+click a chain of '
                                    'points; double-click (or click without Ctrl) to finish.'),
                ('arrow',  '→',    'Arrow — drag tail to head'),
                ('text',   'Text', 'Text annotation — click'),
                ('level',  '▽',    'Level marker — click to place a horizontal water-level line with inverted triangle'),
                ('rect',   'Rect', 'Rectangle — drag'),
                ('circle', '○',    'Ellipse — drag from centre'),
                ('eraser', '✕',    'Eraser — click or drag'),
                ('move',   '⇔',    'Move annotation — drag'),
                ('edit',   '✎',    'Edit — click an annotation to change its colour, thickness or text style'),
            ]:
                _sb = QPushButton(_label)
                _sb.setCheckable(True)
                _sb.setFixedSize(38, 22)
                _sb.setToolTip(_tip)
                _sb.setStyleSheet(_tool_style)
                _sb.clicked.connect(
                    lambda chk, m=_mode:
                    self._xs_sketch_activate(m) if chk else self._xs_sketch_deactivate()
                )
                _sk.addWidget(_sb)
                self._xs_sketch_btns[_mode] = _sb

            _sk.addSpacing(8)
            _lw = QDoubleSpinBox()
            _lw.setRange(0.5, 10.0); _lw.setValue(2.0); _lw.setSingleStep(0.5)
            _lw.setDecimals(1); _lw.setFixedWidth(58)
            _lw.setToolTip('Line thickness')
            _lw.valueChanged.connect(lambda v: setattr(self, '_xs_sketch_lw', v))
            _sk.addWidget(_lw)
            _lsc = QComboBox()
            _lsc.addItems(['Solid', 'Dashed', 'Dotted', 'DashDot'])
            _lsc.setFixedWidth(72)
            _lsc.setToolTip('Line style')
            _lsc_map = {'Solid': '-', 'Dashed': '--', 'Dotted': ':', 'DashDot': '-.'}
            _lsc.currentTextChanged.connect(
                lambda t: setattr(self, '_xs_sketch_ls', _lsc_map.get(t, '-')))
            _sk.addWidget(_lsc)
            _sk.addSpacing(6)
            for _c in ('#E53935', '#1565C0', '#2E7D32', '#F57F17',
                       '#6A1B9A', '#00695C', '#212121', '#FFFFFF'):
                _cb = QPushButton()
                _cb.setFixedSize(18, 18)
                _cb.setStyleSheet(
                    f'background:{_c};border:1px solid #888;border-radius:2px;')
                _cb.setToolTip(_c)
                _cb.clicked.connect(
                    lambda _chk, c=_c: setattr(self, '_xs_sketch_color', c))
                _sk.addWidget(_cb)
            _sk.addStretch()
            _clr = QPushButton('Clear')
            _clr.setFixedSize(45, 22)
            _clr.setStyleSheet(
                'font-size:10px;border:1px solid #EF9A9A;border-radius:3px;'
                'background:#FFF3F3;color:#C62828;')
            _clr.clicked.connect(self._xs_sketch_clear)
            _sk.addWidget(_clr)
            outer.addLayout(_sk)

        if MATPLOTLIB_AVAILABLE:
            self.figure    = Figure(figsize=(7, 4))
            self.ax        = self.figure.add_subplot(111)
            self.canvas_xs = FigureCanvas(self.figure)
            self.canvas_xs.setFocusPolicy(_STRONG_FOCUS)
            self.canvas_xs.installEventFilter(self.parent_dock._ctrl_tracker)
            self.canvas_xs.mpl_connect('motion_notify_event', self._on_hover)
            self.canvas_xs.mpl_connect('axes_leave_event',    self._on_leave)
            self.canvas_xs.mpl_connect('button_press_event',   self._xs_on_legend_press)
            self.canvas_xs.mpl_connect('button_press_event',   self._xs_sketch_on_press)
            self.canvas_xs.mpl_connect('motion_notify_event',  self._xs_sketch_on_motion)
            self.canvas_xs.mpl_connect('button_release_event', self._xs_sketch_on_release)
            self.canvas_xs.mpl_connect('scroll_event',         self._on_xs_scroll_zoom)
            self.canvas_xs.mpl_connect('button_press_event',   self._on_xs_pan_press)
            self.canvas_xs.mpl_connect('motion_notify_event',  self._on_xs_pan_motion)
            self.canvas_xs.mpl_connect('button_release_event', self._on_xs_pan_release)
            outer.addWidget(self.canvas_xs, 1)
        else:
            outer.addWidget(QLabel('Matplotlib is not available.'))

    # ------------------------------------------------------------------ zoom/pan

    def _on_xs_scroll_zoom(self, event):
        """Scroll-to-zoom, same convention as the main chart's own
        _on_scroll_zoom — scoped to whichever stacked window's axis is
        under the cursor. X stays in sync across every window on its own
        (they already share x via sharex, set up in _rebuild_xs_figure);
        Y zooms independently per window."""
        all_xs = [self.ax] + self._xs_extra_axes
        if event.inaxes not in all_xs or event.xdata is None:
            return
        f = 0.8 if event.button == 'up' else 1.25
        x, y = event.xdata, event.ydata
        ax = event.inaxes
        xl, xr = ax.get_xlim()
        yb, yt = ax.get_ylim()
        ax.set_xlim([x - (x - xl) * f, x + (xr - x) * f])
        ax.set_ylim([y - (y - yb) * f, y + (yt - y) * f])
        self.canvas_xs.draw_idle()

    def _on_xs_pan_press(self, event):
        """Middle-mouse-drag pan — same 'hold the scroll wheel and drag'
        gesture as the main chart and the embedded Modify Terrain
        preview, own state so it never interferes with the sketch tool
        (left-click only) or hover (no button held)."""
        if event.button != 2:
            return
        all_xs = [self.ax] + self._xs_extra_axes
        if event.inaxes not in all_xs:
            return
        self._xs_pan_ax        = event.inaxes
        self._xs_pan_press_px  = (event.x, event.y)
        self._xs_pan_xlim0     = self._xs_pan_ax.get_xlim()
        self._xs_pan_ylim0     = self._xs_pan_ax.get_ylim()
        self._xs_pan_transform = self._xs_pan_ax.transData.inverted().frozen()

    def _on_xs_pan_motion(self, event):
        if self._xs_pan_press_px is None or self._xs_pan_transform is None:
            return
        if event.x is None or event.y is None:
            return
        x0d, y0d = self._xs_pan_transform.transform(self._xs_pan_press_px)
        x1d, y1d = self._xs_pan_transform.transform((event.x, event.y))
        dx, dy = x0d - x1d, y0d - y1d
        xl0, xr0 = self._xs_pan_xlim0
        yb0, yt0 = self._xs_pan_ylim0
        self._xs_pan_ax.set_xlim([xl0 + dx, xr0 + dx])
        self._xs_pan_ax.set_ylim([yb0 + dy, yt0 + dy])
        self.canvas_xs.draw_idle()

    def _on_xs_pan_release(self, event):
        if event.button == 2:
            self._xs_pan_ax = self._xs_pan_press_px = self._xs_pan_xlim0 = \
                self._xs_pan_ylim0 = self._xs_pan_transform = None

    # ------------------------------------------------------------------ extent

    def _step_to_marker(self, direction):
        """Jumps THIS window to the next placed chainage-cursor marker
        upstream (direction=-1, 'US' button) or downstream (direction=1,
        'DS' button) of whichever one it's currently showing — paging
        between the user's OWN markers (self.parent_dock._ch_cursors),
        not sampling at some arbitrary step distance. self.left_m/
        right_m (the Left/Right extent) are left exactly as they are —
        per explicit request, whatever extent was set for the first
        section shown carries over to every marker paged to afterwards."""
        cursors = sorted(self.parent_dock._ch_cursors, key=lambda c: c['chainage'])
        cur_ch = self.cursor['chainage']
        if direction > 0:
            candidates = [c for c in cursors if c['chainage'] > cur_ch + 1e-9]
            target = candidates[0] if candidates else None
            end_msg = 'This is already the most downstream marker.'
        else:
            candidates = [c for c in cursors if c['chainage'] < cur_ch - 1e-9]
            target = candidates[-1] if candidates else None
            end_msg = 'This is already the most upstream marker.'
        if target is None:
            QMessageBox.information(self, 'Cross-Section', end_msg)
            return
        self.cursor = target
        name = target.get('name', 'XS')
        ch = target['chainage']
        self.setWindowTitle(f'Cross-Section  {name}   Ch: {ch:.1f} m')
        self._update_map_band()
        self._do_resample()
        # Moves this window's highlight on the main chart to the new
        # marker (see _refresh_chainage_cursors' active_ids).
        self.parent_dock._refresh_main_chart_xs_highlight()

    def _update_xs_nav_buttons(self):
        """Enables/disables the US/DS paging buttons based on whether a
        marker actually exists further in that direction — called after
        every resample so it stays correct if markers are added/removed
        elsewhere while this window is open."""
        cursors = self.parent_dock._ch_cursors
        cur_ch = self.cursor['chainage']
        self._btn_xs_prev_us.setEnabled(any(c['chainage'] < cur_ch - 1e-9 for c in cursors))
        self._btn_xs_next_ds.setEnabled(any(c['chainage'] > cur_ch + 1e-9 for c in cursors))

    def _apply_extent(self):
        """Immediate apply — called on editingFinished (Enter / Tab)."""
        self._resample_timer.stop()
        self.left_m  = self.left_spin.value()
        self.right_m = self.right_spin.value()
        self._update_map_band()
        self._do_resample()

    # ------------------------------------------------------------------ save

    def _save_png(self):
        if not MATPLOTLIB_AVAILABLE:
            return
        name = self.cursor.get('name', 'XS')
        ch   = self.cursor['chainage']
        out_folder = self.parent_dock._default_output_folder()
        default = os.path.join(out_folder, f'{name}_Ch{ch:.0f}.png')
        path, _ = QFileDialog.getSaveFileName(
            self, 'Save Cross-Section Plot', default,
            'PNG Image (*.png);;All Files (*)')
        if path:
            try:
                self.figure.savefig(path, dpi=150, bbox_inches='tight')
            except Exception as e:
                QMessageBox.warning(self, 'Save Failed', str(e))

    # ------------------------------------------------------------------ map band

    def _pick_xs_map_line_color(self):
        c = QColorDialog.getColor(self._xs_map_line_color, self)
        if c.isValid():
            self._xs_map_line_color = c
            self._xs_line_color_btn.setStyleSheet(
                f'background-color:{c.name()};border:1px solid #888;border-radius:2px;')
            self._apply_xs_map_line_style()

    def _apply_xs_map_line_style(self):
        """Apply width/opacity/colour spinbox values to the XS rubber band."""
        self._xs_map_line_width   = self._xs_lw_spin.value()
        self._xs_map_line_opacity = int(self._xs_op_spin.value() * 255 / 100)
        if self._map_band:
            c = QColor(self._xs_map_line_color); c.setAlpha(self._xs_map_line_opacity)
            self._map_band.setColor(c)
            self._map_band.setWidth(int(round(self._xs_map_line_width)))
            self._canvas.refresh()

    def _update_map_band(self):
        self._clear_map_band()
        try:
            geom = self.parent_dock._make_perp_line_geom(
                self.cursor['chainage'], self.left_m, self.right_m)
            if geom is None:
                return
            self._map_band = QgsRubberBand(self._canvas, _LINE_GEOM)
            _xc = QColor(self._xs_map_line_color); _xc.setAlpha(self._xs_map_line_opacity)
            self._map_band.setColor(_xc)
            self._map_band.setWidth(int(round(self._xs_map_line_width)))
            try:
                self._map_band.setLineStyle(Qt.PenStyle.DashLine)
            except AttributeError:
                self._map_band.setLineStyle(Qt.DashLine)  # type: ignore[attr-defined]
            self._map_band.setToGeometry(geom, None)
        except Exception:
            pass

    @staticmethod
    def _delete_band(band):
        """Forcefully destroy a QgsRubberBand — removes it from canvas immediately."""
        if band is None:
            return
        try:
            import sip
            sip.delete(band)
            return
        except Exception:
            pass
        # Fallback: reset geometry (makes it invisible) + hide
        for fn in (lambda: band.reset(), lambda: band.setVisible(False)):
            try:
                fn()
            except Exception:
                pass

    def _clear_map_band(self):
        band, self._map_band = self._map_band, None
        self._delete_band(band)

    def _clear_xs_hover_band(self):
        band, self._xs_hover_band = self._xs_hover_band, None
        self._delete_band(band)

    def _on_finished(self, _result=None):
        """Called when the dialog closes (either X-button or programmatic)."""
        self._resample_timer.stop()
        self._clear_map_band()
        self._clear_xs_hover_band()

    def closeEvent(self, event):
        self._on_finished()
        super().closeEvent(event)

    # ------------------------------------------------------------------ resample

    def _do_resample(self):
        self.left_m  = self.left_spin.value()
        self.right_m = self.right_spin.value()
        self._update_map_band()          # keep map canvas line in sync with both spinboxes
        if not MATPLOTLIB_AVAILABLE:
            return
        try:
            geom = self.parent_dock._make_perp_line_geom(
                self.cursor['chainage'], self.left_m, self.right_m)
            if geom is None:
                return
            raster_entries, vector_entries, col_meta = \
                self.parent_dock._collect_entries()
            if not raster_entries and not vector_entries:
                self._xs_dist = []; self._xs_data = {}; self._xs_meta = {}
                self._cf1_arr = None; self._cf2_arr = None
                self._draw_xs(); return
            interval = self.parent_dock.interval_spin.value()
            data, chainages = self.parent_dock._extract(
                geom, raster_entries, vector_entries, interval)
            xs_dist = [ch - self.left_m for ch in chainages]

            self._xs_dist = xs_dist
            self._xs_data = data
            self._xs_meta = col_meta
            self._refresh_cutfill()
        except Exception:
            pass
        self._update_xs_nav_buttons()

    def _refresh_cutfill(self):
        """Re-evaluate cut/fill for all active windows, refresh meta, redraw."""
        if not MATPLOTLIB_AVAILABLE:
            return
        try:
            # Refresh style meta (linewidth, alpha, linestyle) without re-extracting data
            try:
                _, _, col_meta = self.parent_dock._collect_entries()
                self._xs_meta = col_meta
            except Exception:
                pass
            pdock    = self.parent_dock
            data     = self._xs_data
            n_wins   = pdock._n_active_wins()
            cf_pairs = []
            for j in range(n_wins):
                cfg = pdock._win_cfgs[j] if j < len(pdock._win_cfgs) else None
                cf1, cf2 = None, None
                if (cfg is not None
                        and cfg['cutfill_cb'].isChecked()
                        and cfg['cf_y1'].count() > 0 and cfg['cf_y2'].count() > 0):
                    y1k = cfg['cf_y1'].currentText()
                    y2k = cfg['cf_y2'].currentText()
                    if y1k in data and y2k in data and y1k != y2k:
                        cf1 = np.array([v if v is not None else np.nan
                                        for v in data[y1k]], dtype=float)
                        cf2 = np.array([v if v is not None else np.nan
                                        for v in data[y2k]], dtype=float)
                cf_pairs.append((cf1, cf2))
            self._cf_pairs  = cf_pairs
            # Backward-compat single refs (window 0)
            self._cf1_arr, self._cf2_arr = cf_pairs[0] if cf_pairs else (None, None)
            self._draw_xs()
        except Exception:
            pass

    # ------------------------------------------------------------------ draw

    def _rebuild_xs_figure(self, n_wins):
        """Rebuild the XS figure with n_wins stacked subplots sharing the x-axis."""
        self.figure.clear()
        if n_wins == 1:
            self.ax = self.figure.add_subplot(111)
            self._xs_extra_axes = []
        else:
            gs = self.figure.add_gridspec(n_wins, 1, hspace=0.40)
            self.ax = self.figure.add_subplot(gs[0])
            self._xs_extra_axes = [
                self.figure.add_subplot(gs[i], sharex=self.ax)
                for i in range(1, n_wins)
            ]
        self._cursor_vlines     = []
        self._cf_anns           = []
        self._xs_level_snap_art = None   # recreated by level tool on next activation

    def _draw_xs(self):
        pdock  = self.parent_dock
        n_wins = pdock._n_active_wins()

        # Rebuild axes if window count changed
        all_xs = [self.ax] + self._xs_extra_axes
        if n_wins != len(all_xs):
            _saved_sketches = list(self._xs_sketch_objects)
            self._rebuild_xs_figure(n_wins)
        else:
            _saved_sketches = list(self._xs_sketch_objects)

        all_xs = [self.ax] + self._xs_extra_axes

        # Clear all axes
        for _ax in all_xs:
            _ax.clear()

        self._cursor_vlines   = []
        self._cf_anns         = []
        self._xpos_ann        = None
        self._xs_vcols_per_win = [[] for _ in range(n_wins)]

        xs       = np.array(self._xs_dist, dtype=float) if self._xs_dist else np.array([])
        data     = self._xs_data
        col_meta = self._xs_meta
        import matplotlib.transforms as _mt

        for j, ax_j in enumerate(all_xs):
            cfg_j     = pdock._win_cfgs[j] if j < len(pdock._win_cfgs) else None
            win_cols  = set(cfg_j['col_combo'].checked_cols()) if cfg_j else set()
            win_label = cfg_j['name_edit'].text().strip() if cfg_j else ''

            vis_cols_j = []
            for col, vals in data.items():
                if win_cols and col not in win_cols:
                    continue
                meta = col_meta.get(col, {})
                if not meta.get('visible', True):
                    continue
                color = meta.get('color', QColor('#2196F3'))
                if isinstance(color, QColor):
                    color = color.name()
                ls    = meta.get('linestyle', '-')
                lw    = meta.get('linewidth', 1.5)
                alpha = meta.get('alpha', 1.0)
                ys = np.array([v if v is not None else np.nan for v in vals], dtype=float)
                ax_j.plot(xs, ys, label=meta.get('label') or _prune_mid(col),
                          color=color, linewidth=lw, linestyle=ls, alpha=alpha)
                vis_cols_j.append(col)
            self._xs_vcols_per_win[j] = vis_cols_j

            # Cut/fill shading for this window
            if j < len(self._cf_pairs):
                cf1, cf2 = self._cf_pairs[j]
                if cf1 is not None and cf2 is not None and len(xs) == len(cf1):
                    valid = np.isfinite(cf1) & np.isfinite(cf2)
                    ax_j.fill_between(xs, cf1, cf2, where=valid & (cf2 > cf1),
                                      color='#F44336', alpha=0.20, interpolate=True,
                                      label='_nolegend_')
                    ax_j.fill_between(xs, cf1, cf2, where=valid & (cf2 < cf1),
                                      color='#1565C0', alpha=0.20, interpolate=True,
                                      label='_nolegend_')

            # Centre line
            ax_j.axvline(x=0, color='#212121', linewidth=0.8, linestyle='-.', alpha=0.7, zorder=5)

            ax_j.set_ylabel(win_label or 'Z value', fontsize=9)
            ax_j.grid(True, alpha=0.3)
            _show_lgd = cfg_j is None or cfg_j.get('legend_cb') is None or cfg_j['legend_cb'].isChecked()
            if vis_cols_j and _show_lgd:
                ax_j.legend(fontsize=8, loc='upper right')   # fixed corner — see _plot()'s own note

            # Hover cursor vline (hidden until mouse enters)
            vl = ax_j.axvline(x=0, color='#D32F2F', linewidth=0.8,
                               linestyle='--', alpha=0.0, zorder=15)
            self._cursor_vlines.append(vl)

            # ΔY annotation per axis
            cf_ann = ax_j.text(
                0.98, 0.97, '', transform=ax_j.transAxes,
                fontsize=8, ha='right', va='top', color='#D32F2F',
                bbox=dict(boxstyle='round,pad=0.3', facecolor='white',
                          alpha=0.88, edgecolor='none'),
                visible=False, zorder=20)
            self._cf_anns.append(cf_ann)

        # Left / Right direction labels on bottom axis only
        if len(xs) > 1:
            blend_bot = _mt.blended_transform_factory(all_xs[-1].transData,
                                                      all_xs[-1].transAxes)
            all_xs[-1].text(-self.left_m * 0.98, 0.02, '← Left',
                            transform=blend_bot, fontsize=7.5, color='#546E7A',
                            ha='left', va='bottom')
            all_xs[-1].text(self.right_m * 0.98, 0.02, '+ Right →',
                            transform=blend_bot, fontsize=7.5, color='#546E7A',
                            ha='right', va='bottom')

        # Title on top axis, X-label on bottom axis
        name = self.cursor.get('name', 'XS')
        ch   = self.cursor['chainage']
        self.ax.set_title(f'{name}   Ch: {ch:.1f} m', fontsize=10, fontweight='bold')
        all_xs[-1].set_xlabel('Distance from centre  [ − Left  |  + Right ]  [m]', fontsize=9)

        # Backward-compat single refs
        self._cursor_vline = self._cursor_vlines[0] if self._cursor_vlines else None
        self._cf_ann       = self._cf_anns[0]       if self._cf_anns       else None
        self._xs_visible_cols = self._xs_vcols_per_win[0] if self._xs_vcols_per_win else []

        # Re-attach sketch objects to first axis after clear
        for _obj in _saved_sketches:
            try:
                if isinstance(_obj, (_MplRect, _MplEllipse)):
                    self.ax.add_patch(_obj)
                else:
                    self.ax.add_artist(_obj)
            except Exception:
                pass
        self._xs_sketch_objects = _saved_sketches

        try:
            self.figure.tight_layout()
        except Exception:
            pass
        self.canvas_xs.draw()

    # ------------------------------------------------------------------ hover

    def _on_hover(self, event):
        # Level tool: update persistent snap indicator (+) in place
        if self._xs_sketch_mode == 'level':
            if (self._xs_level_snap_art is not None
                    and event.inaxes == self.ax and event.xdata is not None):
                snapped_x, snapped_y, snap_col, snap_type = _snap_level(self.ax, event.xdata, event.ydata)
                col = snap_col or '#888888'
                self._xs_level_snap_art.set_data([snapped_x], [snapped_y])
                if snap_type == 'vertex':
                    self._xs_level_snap_art.set_marker('s')
                    self._xs_level_snap_art.set_markersize(8)
                    self._xs_level_snap_art.set_markerfacecolor('none')
                else:
                    self._xs_level_snap_art.set_marker('+')
                    self._xs_level_snap_art.set_markersize(13)
                self._xs_level_snap_art.set_markeredgecolor(col)
                self._xs_level_snap_art.set_alpha(1.0 if snap_col else 0.5)
                self._xs_level_snap_art.set_visible(True)
                self.canvas_xs.draw_idle()
            return

        if self._xs_sketch_mode is not None:   # other sketch modes suppress hover display
            return
        all_xs = [self.ax] + self._xs_extra_axes
        if (event.inaxes not in all_xs or not self._xs_dist
                or not self._cursor_vlines or event.xdata is None):
            return
        j  = all_xs.index(event.inaxes)   # which window is being hovered
        x  = event.xdata
        xs = np.array(self._xs_dist, dtype=float)

        # Move ALL cursor vlines to same x
        for vl in self._cursor_vlines:
            vl.set_xdata([x, x])
            vl.set_alpha(0.7)

        # Update top-bar (x, y) label using first visible col of hovered window
        if hasattr(self, '_lbl_xy'):
            vis_j  = self._xs_vcols_per_win[j] if j < len(self._xs_vcols_per_win) else []
            _y_disp = ''
            if vis_j:
                _col0 = vis_j[0]
                _ys0  = np.array(
                    [v if v is not None else np.nan
                     for v in self._xs_data.get(_col0, [])], dtype=float)
                if len(_ys0) == len(xs):
                    _yv = float(np.interp(x, xs, _ys0))
                    if np.isfinite(_yv):
                        _y_disp = f'{_yv:.3f}'
            _x_disp = f'{x:+.2f}'
            self._lbl_xy.setText(
                f'(x, y) = ({_x_disp}, {_y_disp})' if _y_disp else f'x = {_x_disp} m')
            self._lbl_xy.setVisible(True)

        # Update legend on every axis with interpolated values — unless
        # that window's 'Freeze' checkbox (shared with the main dock's
        # Profile Windows config) is on, same reasoning as the main
        # chart's _on_chart_hover.
        pdock = self.parent_dock
        for jj, ax_jj in enumerate(all_xs):
            lgd = ax_jj.get_legend()
            if not lgd:
                continue
            _cfg_jj = pdock._win_cfgs[jj] if jj < len(pdock._win_cfgs) else None
            if _cfg_jj is not None and _cfg_jj.get('freeze_cb') is not None \
                    and _cfg_jj['freeze_cb'].isChecked():
                continue
            vis_jj = self._xs_vcols_per_win[jj] if jj < len(self._xs_vcols_per_win) else []
            texts  = lgd.get_texts()
            for i, col in enumerate(vis_jj):
                if i >= len(texts):
                    break
                vals = self._xs_data.get(col, [])
                ys   = np.array([v if v is not None else np.nan for v in vals], dtype=float)
                v    = float(np.interp(x, xs, ys))
                base = self._xs_meta.get(col, {}).get('label') or _prune_mid(col)
                texts[i].set_text(f'{base} [{v:.3f}]' if np.isfinite(v) else base)

        # ΔY per window
        for jj, cf_ann_jj in enumerate(self._cf_anns):
            if jj < len(self._cf_pairs):
                cf1, cf2 = self._cf_pairs[jj]
                if cf1 is not None and cf2 is not None and cf_ann_jj is not None:
                    dy = float(np.interp(x, xs, cf2 - cf1))
                    if np.isfinite(dy):
                        cf_ann_jj.set_text(f'ΔY: {dy:+.3f} m')
                        cf_ann_jj.set_visible(True)

        self.canvas_xs.draw_idle()

        # Move hover point on map canvas along the XS line
        try:
            geom = self.parent_dock._make_perp_line_geom(
                self.cursor['chainage'], self.left_m, self.right_m)
            if geom is not None:
                dist_along = max(0.0, self.left_m + x)   # x is signed; left_m + x = offset from left end
                pt = geom.interpolate(dist_along).asPoint()
                if self._xs_hover_band is None:
                    self._xs_hover_band = QgsRubberBand(
                        self._canvas, _POINT_GEOM)
                    self._xs_hover_band.setIcon(_ICON_CIRCLE)
                    self._xs_hover_band.setIconSize(10)
                    self._xs_hover_band.setColor(QColor(211, 47, 47, 230))
                    try:
                        self._xs_hover_band.setFillColor(QColor(211, 47, 47, 180))
                    except Exception:
                        pass
                self._xs_hover_band.reset(_POINT_GEOM)
                self._xs_hover_band.addPoint(QgsPointXY(pt))
        except Exception:
            pass

    def _on_leave(self, event):
        if self._xs_level_snap_art is not None:
            self._xs_level_snap_art.set_visible(False)
        for vl in self._cursor_vlines:
            vl.set_alpha(0.0)
        for cf_ann in self._cf_anns:
            if cf_ann is not None:
                cf_ann.set_visible(False)
        if hasattr(self, '_lbl_xy'):
            self._lbl_xy.setVisible(False)
        # Reset all legend texts to plain column names
        all_xs = [self.ax] + self._xs_extra_axes
        for jj, ax_jj in enumerate(all_xs):
            lgd = ax_jj.get_legend()
            if not lgd:
                continue
            vis_jj = self._xs_vcols_per_win[jj] if jj < len(self._xs_vcols_per_win) else []
            texts  = lgd.get_texts()
            for i, col in enumerate(vis_jj):
                if i < len(texts):
                    texts[i].set_text(self._xs_meta.get(col, {}).get('label') or _prune_mid(col))
        # Hide hover point on map canvas
        if self._xs_hover_band is not None:
            try:
                self._xs_hover_band.reset(_POINT_GEOM)
            except Exception:
                pass
        self.canvas_xs.draw_idle()

    # ------------------------------------------------------------ legend labels

    def _xs_on_legend_press(self, event):
        if event.button != 1 or self._xs_sketch_mode is not None:
            return
        hit = self._xs_hit_test_legend(event)
        if hit is not None and event.dblclick:
            self._xs_edit_legend_label(*hit)

    def _xs_hit_test_legend(self, event):
        all_xs = [self.ax] + self._xs_extra_axes
        for j, ax_j in enumerate(all_xs):
            if event.inaxes is not ax_j:
                continue
            lgd = ax_j.get_legend()
            if lgd is None:
                return None
            cols = self._xs_vcols_per_win[j] if j < len(self._xs_vcols_per_win) else []
            for k, txt in enumerate(lgd.get_texts()):
                if k >= len(cols):
                    break
                contains, _ = txt.contains(event)
                if contains:
                    return (j, k, cols[k])
            return None
        return None

    def _xs_edit_legend_label(self, ax_idx, text_idx, col):
        all_xs = [self.ax] + self._xs_extra_axes
        if ax_idx >= len(all_xs):
            return
        lgd = all_xs[ax_idx].get_legend()
        if lgd is None:
            return
        texts = lgd.get_texts()
        if text_idx >= len(texts):
            return
        current = self._xs_meta.get(col, {}).get('label') or _prune_mid(col)
        self._open_xs_legend_inline_editor(
            texts[text_idx], current,
            lambda text, c=col: self._xs_commit_legend_label(c, text))

    def _xs_commit_legend_label(self, col, text):
        """Writes back to the SAME raster/vector row the main dock's Layer
        Profile tab built this column from (this dialog only ever samples
        self.parent_dock's default row lists — see _refresh_data) so the
        label stays in sync wherever this column shows up."""
        pdock = self.parent_dock
        row = None
        for r in pdock._raster_rows:
            if r.get('_col') == col:
                row = r
                break
        if row is None:
            for vec in pdock._vector_rows:
                for zf in vec['z_fields']:
                    if zf.get('_col') == col:
                        row = zf
                        break
                if row is not None:
                    break
        if row is None:
            return
        row['legend_label'] = text.strip() or None
        self._refresh_cutfill()
        if pdock._active_tab == _TAB_LAYER:
            pdock._refresh_plot()

    def _open_xs_legend_inline_editor(self, artist, initial_text, commit_fn):
        self._close_xs_legend_inline_editor(commit=False)
        try:
            renderer = self.canvas_xs.get_renderer()
            bbox = artist.get_window_extent(renderer)
        except Exception:
            return
        canvas_h = self.canvas_xs.height()
        x = max(0, int(bbox.x0) - 4)
        y = max(0, int(canvas_h - bbox.y1) - 3)
        w = max(70, int(bbox.width) + 20)
        h = max(20, int(bbox.height) + 8)

        editor = _InlineValueEdit(self.canvas_xs)
        editor.setText(initial_text)
        editor.setGeometry(x, y, w, h)
        editor.setAlignment(Qt.AlignmentFlag.AlignLeft if hasattr(Qt, 'AlignmentFlag') else Qt.AlignLeft)
        editor.setStyleSheet(
            'background:#FFFDE7;border:2px solid #F57F17;'
            'font-size:8pt;font-weight:bold;padding:0px;'
        )
        editor.editingFinished.connect(lambda: self._close_xs_legend_inline_editor(commit=True))
        editor.escapePressed.connect(lambda: self._close_xs_legend_inline_editor(commit=False))
        self._xs_legend_inline_editor    = editor
        self._xs_legend_inline_commit_fn = commit_fn
        editor.show()
        editor.setFocus()
        editor.selectAll()

    def _close_xs_legend_inline_editor(self, commit):
        editor = self._xs_legend_inline_editor
        if editor is None:
            return
        self._xs_legend_inline_editor = None
        fn = self._xs_legend_inline_commit_fn
        self._xs_legend_inline_commit_fn = None
        try:
            editor.blockSignals(True)
            text = editor.text()
        except Exception:
            text = None
        try:
            editor.setParent(None)
            editor.deleteLater()
        except Exception:
            pass
        if commit and fn is not None and text is not None:
            fn(text)

    # ------------------------------------------------------------------ sketch

    def _xs_sketch_activate(self, mode):
        for m, b in self._xs_sketch_btns.items():
            if m != mode:
                b.setChecked(False)
        self._xs_sketch_mode = mode
        if mode == 'level':
            if self._xs_level_snap_art is not None:
                try: self._xs_level_snap_art.remove()
                except Exception: pass
                self._xs_level_snap_art = None
            if MATPLOTLIB_AVAILABLE and hasattr(self, 'ax'):
                try:
                    self._xs_level_snap_art, = self.ax.plot(
                        [], [], marker='+', markersize=13, markeredgewidth=1.5,
                        markerfacecolor='none', markeredgecolor='#888888',
                        linestyle='none', zorder=30, clip_on=False, visible=False)
                except Exception:
                    pass
        try:
            _cs = Qt.CursorShape
            _cur = {
                'move':   _cs.SizeAllCursor,
                'eraser': _cs.ForbiddenCursor,
                'edit':   _cs.PointingHandCursor,
            }.get(mode, _cs.CrossCursor)
        except AttributeError:
            _cur = {
                'move':   Qt.SizeAllCursor,    # type: ignore
                'eraser': Qt.ForbiddenCursor,  # type: ignore
                'edit':   Qt.PointingHandCursor,  # type: ignore
            }.get(mode, Qt.CrossCursor)  # type: ignore
        self.canvas_xs.setCursor(_cur)

    def _xs_sketch_deactivate(self):
        for b in self._xs_sketch_btns.values():
            b.setChecked(False)
        self._xs_sketch_mode = None
        self._xs_sketch_pressed = False
        self._xs_sketch_current = None
        if self._xs_pen_poly_mode:
            self._xs_pen_poly_mode = False
            self._xs_pen_poly_pts  = ([], [])
            self._xs_pen_poly_art  = None
        if self._xs_level_snap_art is not None:
            try:
                self._xs_level_snap_art.remove()
            except Exception:
                pass
            self._xs_level_snap_art = None
            self.canvas_xs.draw_idle()
        self.canvas_xs.unsetCursor()

    def _xs_sketch_clear(self):
        for obj in self._xs_sketch_objects:
            try: obj.remove()
            except Exception: pass
        self._xs_sketch_objects = []
        self.canvas_xs.draw_idle()

    def _xs_sketch_erase_at(self, event):
        for obj in reversed(self._xs_sketch_objects):
            try:
                hit, _ = obj.contains(event)
            except Exception:
                hit = False
            if hit:
                try: obj.remove()
                except Exception: pass
                self._xs_sketch_objects.remove(obj)
                self.canvas_xs.draw_idle()
                break

    def _xs_sketch_on_press(self, event):
        if self._xs_sketch_mode is None or event.button != 1:
            return
        if event.inaxes != self.ax or event.xdata is None:
            return
        self._xs_sketch_pressed = True
        fx, fy = event.xdata, event.ydata
        self._xs_sketch_press_data = (fx, fy)
        ax = self.ax

        if self._xs_sketch_mode in ('pen', 'line'):
            ctrl = False
            try:
                ctrl = self.parent_dock._ctrl_tracker.ctrl_held
                if not ctrl:
                    ctrl = bool(QApplication.queryKeyboardModifiers() & _CTRL_MOD)
            except Exception:
                ctrl = False

            if self._xs_pen_poly_mode:
                # Already building a click-polyline — a double-click OR a
                # plain click without Ctrl both finish it now; Ctrl+click
                # keeps extending it.
                if event.dblclick or not ctrl:
                    self._xs_pen_poly_mode  = False
                    self._xs_pen_poly_pts   = ([], [])
                    self._xs_pen_poly_art   = None
                    self._xs_sketch_pressed = False
                    self.canvas_xs.draw_idle()
                    return
                self._xs_pen_poly_pts[0].append(fx)
                self._xs_pen_poly_pts[1].append(fy)
                self._xs_pen_poly_art.set_data(*self._xs_pen_poly_pts)
                self._xs_sketch_pressed = False
                self.canvas_xs.draw_idle()
                return

            if ctrl:
                self._xs_sketch_pressed = False
                self._xs_pen_poly_mode  = True
                self._xs_pen_poly_pts   = ([fx], [fy])
                line, = ax.plot(
                    [fx, fx], [fy, fy],
                    color=self._xs_sketch_color, linewidth=self._xs_sketch_lw,
                    linestyle=self._xs_sketch_ls,
                    solid_capstyle='round', solid_joinstyle='round', zorder=10
                )
                self._xs_pen_poly_art = line
                self._xs_sketch_objects.append(line)
                self.canvas_xs.draw_idle()
                return

            # No Ctrl, not mid-polyline — normal click-and-drag behaviour.
            if self._xs_sketch_mode == 'pen':
                self._xs_sketch_pen_pts = ([fx], [fy])
                line, = ax.plot([fx], [fy],
                                color=self._xs_sketch_color, linewidth=self._xs_sketch_lw,
                                linestyle=self._xs_sketch_ls,
                                solid_capstyle='round', solid_joinstyle='round', zorder=10)
            else:
                line, = ax.plot([fx, fx], [fy, fy],
                                color=self._xs_sketch_color, linewidth=self._xs_sketch_lw,
                                linestyle=self._xs_sketch_ls,
                                solid_capstyle='round', zorder=10)
            self._xs_sketch_current = (line,)
            self._xs_sketch_objects.append(line)

        elif self._xs_sketch_mode == 'arrow':
            ann = ax.annotate('', xy=(fx, fy), xytext=(fx, fy),
                              xycoords='data', textcoords='data',
                              arrowprops=dict(arrowstyle='->',
                                              color=self._xs_sketch_color,
                                              lw=self._xs_sketch_lw,
                                              linestyle=self._xs_sketch_ls),
                              zorder=10)
            self._xs_sketch_current = (ann,)
            self._xs_sketch_objects.append(ann)

        elif self._xs_sketch_mode == 'rect':
            rect = _MplRect((fx, fy), 0, 0,
                             linewidth=self._xs_sketch_lw, linestyle=self._xs_sketch_ls,
                             edgecolor=self._xs_sketch_color, facecolor='none', zorder=10)
            ax.add_patch(rect)
            self._xs_sketch_current = (rect, fx, fy)
            self._xs_sketch_objects.append(rect)

        elif self._xs_sketch_mode == 'circle':
            ell = _MplEllipse((fx, fy), 0, 0,
                               linewidth=self._xs_sketch_lw, linestyle=self._xs_sketch_ls,
                               edgecolor=self._xs_sketch_color, facecolor='none', zorder=10)
            ax.add_patch(ell)
            self._xs_sketch_current = (ell, fx, fy)
            self._xs_sketch_objects.append(ell)

        elif self._xs_sketch_mode == 'level':
            self._xs_sketch_pressed = False
            if self._xs_level_snap_art is not None:
                self._xs_level_snap_art.set_visible(False)
            snapped_x, snapped_y, snap_col, _ = _snap_level(ax, event.xdata, event.ydata)
            col = snap_col or self._xs_sketch_color
            lvl_tri, = ax.plot(
                [snapped_x], [snapped_y],
                marker=_get_tri_tip_path(), markersize=14, linestyle='none',
                markerfacecolor=col, markeredgecolor=col,
                markeredgewidth=1.0, zorder=11)
            lvl_ann = ax.annotate(
                f'{snapped_y:.3f}',
                xy=(snapped_x, snapped_y), xycoords='data',
                xytext=(7, 2), textcoords='offset points',
                fontsize=7, color=col, va='bottom', ha='left',
                zorder=11, annotation_clip=False,
                bbox=dict(boxstyle='round,pad=0.2', facecolor='white',
                          edgecolor='none', alpha=0.85))
            self._xs_sketch_objects.append(lvl_tri)
            self._xs_sketch_objects.append(lvl_ann)
            self.canvas_xs.draw_idle()
            return

        elif self._xs_sketch_mode == 'text':
            self._xs_sketch_pressed = False
            text, ok = QInputDialog.getText(self, 'Add Annotation', 'Text:')
            if ok and text.strip():
                ann = ax.text(fx, fy, text.strip(),
                              color=self._xs_sketch_color, fontsize=9, fontweight='bold',
                              zorder=10,
                              bbox=dict(boxstyle='round,pad=0.25', facecolor='white',
                                        edgecolor=self._xs_sketch_color, alpha=0.85))
                self._xs_sketch_objects.append(ann)
                self.canvas_xs.draw_idle()
            return

        elif self._xs_sketch_mode == 'eraser':
            self._xs_sketch_erase_at(event)
            return

        elif self._xs_sketch_mode == 'move':
            self._xs_sketch_drag_info = None
            for obj in reversed(self._xs_sketch_objects):
                try: hit, _ = obj.contains(event)
                except Exception: hit = False
                if not hit:
                    continue
                if isinstance(obj, _MplEllipse):
                    cx, cy = obj.center
                    self._xs_sketch_drag_info = {'obj': obj, 'type': 'ellipse',
                                                  'ox': cx - fx, 'oy': cy - fy}
                elif isinstance(obj, _MplRect):
                    bx, by = obj.get_xy()
                    self._xs_sketch_drag_info = {'obj': obj, 'type': 'rect',
                                                  'ox': bx - fx, 'oy': by - fy}
                elif hasattr(obj, 'arrow_patch') and obj.arrow_patch is not None:
                    hx, hy = float(obj.xy[0]), float(obj.xy[1])
                    tx, ty = obj.get_position()
                    self._xs_sketch_drag_info = {'obj': obj, 'type': 'arrow',
                                                  'hox': hx - fx, 'hoy': hy - fy,
                                                  'tox': tx - fx, 'toy': ty - fy}
                elif hasattr(obj, 'get_text') and obj.get_text():
                    px, py = obj.get_position()
                    self._xs_sketch_drag_info = {'obj': obj, 'type': 'text',
                                                  'ox': px - fx, 'oy': py - fy}
                elif hasattr(obj, 'get_xdata'):
                    self._xs_sketch_drag_info = {'obj': obj, 'type': 'line2d',
                                                  'x0': list(obj.get_xdata()),
                                                  'y0': list(obj.get_ydata()),
                                                  'px': fx, 'py': fy}
                if self._xs_sketch_drag_info:
                    break
            self._xs_sketch_pressed = self._xs_sketch_drag_info is not None
            return

        elif self._xs_sketch_mode == 'edit':
            self._xs_sketch_pressed = False
            _hit_obj = None
            for obj in reversed(self._xs_sketch_objects):
                try: hit, _ = obj.contains(event)
                except Exception: hit = False
                if hit:
                    _hit_obj = obj
                    break
            if _hit_obj is not None:
                QTimer.singleShot(0, lambda o=_hit_obj: self._xs_sketch_edit_object(o))
            return

        self.canvas_xs.draw_idle()

    def _xs_sketch_on_motion(self, event):
        # Ctrl+pen polyline: live rubber band without holding mouse button
        if (self._xs_pen_poly_mode and self._xs_pen_poly_art is not None
                and event.inaxes == self.ax
                and event.xdata is not None and event.ydata is not None):
            xs = list(self._xs_pen_poly_pts[0]) + [event.xdata]
            ys = list(self._xs_pen_poly_pts[1]) + [event.ydata]
            self._xs_pen_poly_art.set_data(xs, ys)
            self.canvas_xs.draw_idle()
            return
        if not self._xs_sketch_pressed or self._xs_sketch_mode is None:
            return
        if event.inaxes != self.ax or event.xdata is None:
            return
        fx, fy = event.xdata, event.ydata
        cur = self._xs_sketch_current

        if self._xs_sketch_mode == 'pen' and cur:
            line, = cur
            self._xs_sketch_pen_pts[0].append(fx)
            self._xs_sketch_pen_pts[1].append(fy)
            line.set_data(self._xs_sketch_pen_pts[0], self._xs_sketch_pen_pts[1])

        elif self._xs_sketch_mode == 'line' and cur:
            line, = cur
            x0, y0 = self._xs_sketch_press_data
            line.set_data([x0, fx], [y0, fy])

        elif self._xs_sketch_mode == 'arrow' and cur:
            ann, = cur
            ann.xy = (fx, fy)

        elif self._xs_sketch_mode == 'rect' and cur:
            rect, x0, y0 = cur
            rect.set_xy((min(x0, fx), min(y0, fy)))
            rect.set_width(abs(fx - x0))
            rect.set_height(abs(fy - y0))

        elif self._xs_sketch_mode == 'circle' and cur:
            ell, x0, y0 = cur
            dx, dy = abs(fx - x0), abs(fy - y0)
            if event.key == 'shift':
                dx = dy = max(dx, dy)
            ell.set_width(2 * dx)
            ell.set_height(2 * dy)

        elif self._xs_sketch_mode == 'eraser':
            self._xs_sketch_erase_at(event)
            return

        elif self._xs_sketch_mode == 'move':
            d = self._xs_sketch_drag_info
            if d is None:
                return
            obj = d['obj']
            if d['type'] == 'ellipse':
                obj.set_center((fx + d['ox'], fy + d['oy']))
            elif d['type'] == 'rect':
                obj.set_xy((fx + d['ox'], fy + d['oy']))
            elif d['type'] == 'arrow':
                obj.xy = (fx + d['hox'], fy + d['hoy'])
                obj.set_position((fx + d['tox'], fy + d['toy']))
            elif d['type'] == 'text':
                obj.set_position((fx + d['ox'], fy + d['oy']))
            elif d['type'] == 'line2d':
                ddx, ddy = fx - d['px'], fy - d['py']
                obj.set_data([v + ddx for v in d['x0']],
                             [v + ddy for v in d['y0']])

        self.canvas_xs.draw_idle()

    def _xs_sketch_edit_object(self, obj):
        """Open a property-editor dialog for an XS sketch object and apply changes."""
        try:
            self._xs_sketch_edit_object_impl(obj)
        except Exception as exc:
            QMessageBox.critical(self, 'Sketch Edit Error', str(exc))

    def _xs_sketch_edit_object_impl(self, obj):
        is_text  = (hasattr(obj, 'get_text') and bool(obj.get_text())
                    and not (hasattr(obj, 'arrow_patch') and obj.arrow_patch is not None))
        is_arrow = hasattr(obj, 'arrow_patch') and obj.arrow_patch is not None
        is_line  = hasattr(obj, 'get_xdata')
        is_patch = isinstance(obj, (_MplRect, _MplEllipse))

        if is_text:
            cur_color = _to_hex_color(obj.get_color())
        elif is_arrow:
            cur_color = _to_hex_color(obj.arrow_patch.get_edgecolor())
        elif is_line:
            cur_color = _to_hex_color(obj.get_color())
        elif is_patch:
            cur_color = _to_hex_color(obj.get_edgecolor())
        else:
            cur_color = '#000000'

        def _cur_lw():
            if is_arrow: return obj.arrow_patch.get_linewidth()
            if is_line:  return obj.get_linewidth()
            if is_patch: return obj.get_linewidth()
            return 2.0

        def _cur_ls():
            _norm = {'solid': '-', 'dashed': '--', 'dotted': ':', 'dashdot': '-.'}
            if is_arrow: raw = obj.arrow_patch.get_linestyle()
            elif is_line:  raw = obj.get_linestyle()
            elif is_patch: raw = obj.get_linestyle()
            else: return '-'
            return _norm.get(raw, raw)

        dlg = QDialog(self)
        dlg.setWindowTitle('Edit Annotation')
        dlg.setMinimumWidth(260)
        try:
            dlg.setWindowFlag(Qt.WindowType.WindowStaysOnTopHint)
        except AttributeError:
            dlg.setWindowFlag(Qt.WindowStaysOnTopHint)  # type: ignore
        root = QVBoxLayout(dlg)
        root.setSpacing(8)
        root.setContentsMargins(12, 12, 12, 12)

        _lbl_style = 'font-size:10px; color:#546E7A;'

        color_val = [cur_color]
        cr = QHBoxLayout()
        _clbl = QLabel('Colour:'); _clbl.setStyleSheet(_lbl_style)
        cr.addWidget(_clbl)
        color_swatch = QPushButton()
        color_swatch.setFixedSize(50, 22)
        color_swatch.setStyleSheet(
            f'background:{cur_color};border:1px solid #888;border-radius:3px;')
        def _pick():
            c = QColorDialog.getColor(QColor(color_val[0]), dlg)
            if c.isValid():
                color_val[0] = c.name()
                color_swatch.setStyleSheet(
                    f'background:{c.name()};border:1px solid #888;border-radius:3px;')
        color_swatch.clicked.connect(_pick)
        cr.addWidget(color_swatch); cr.addStretch()
        root.addLayout(cr)

        lw_spin  = None
        ls_combo = None
        if not is_text:
            lwr = QHBoxLayout()
            _wlbl = QLabel('Width:'); _wlbl.setStyleSheet(_lbl_style)
            lwr.addWidget(_wlbl)
            lw_spin = QDoubleSpinBox()
            lw_spin.setRange(0.5, 10.0); lw_spin.setSingleStep(0.5)
            lw_spin.setDecimals(1); lw_spin.setFixedWidth(65)
            lw_spin.setValue(_cur_lw())
            lwr.addWidget(lw_spin); lwr.addStretch()
            root.addLayout(lwr)

            lsr = QHBoxLayout()
            _slbl = QLabel('Style:'); _slbl.setStyleSheet(_lbl_style)
            lsr.addWidget(_slbl)
            ls_combo = QComboBox(); ls_combo.setFixedWidth(130)
            for _v, _n in [('-',  '─── Solid'), ('--', '-- Dashed'),
                           (':',  '··· Dotted'), ('-.', '-·- Dash-dot')]:
                ls_combo.addItem(_n, _v)
            _cur = _cur_ls()
            for _i in range(ls_combo.count()):
                if ls_combo.itemData(_i) == _cur:
                    ls_combo.setCurrentIndex(_i); break
            lsr.addWidget(ls_combo); lsr.addStretch()
            root.addLayout(lsr)

        font_combo = size_spin = bold_cb = italic_cb = None
        if is_text:
            fr = QHBoxLayout()
            _flbl = QLabel('Font:'); _flbl.setStyleSheet(_lbl_style)
            fr.addWidget(_flbl)
            font_combo = QComboBox(); font_combo.setFixedWidth(140)
            for _fn in ['sans-serif', 'serif', 'monospace',
                        'DejaVu Sans', 'Arial', 'Courier New']:
                font_combo.addItem(_fn)
            try:
                _ff = (obj.get_fontfamily() or ['sans-serif'])[0]
                _fi = font_combo.findText(_ff)
                if _fi >= 0: font_combo.setCurrentIndex(_fi)
            except Exception:
                pass
            fr.addWidget(font_combo); fr.addStretch()
            root.addLayout(fr)

            sr = QHBoxLayout()
            _szlbl = QLabel('Size:'); _szlbl.setStyleSheet(_lbl_style)
            sr.addWidget(_szlbl)
            size_spin = QSpinBox()
            size_spin.setRange(6, 72); size_spin.setFixedWidth(60)
            size_spin.setValue(int(obj.get_fontsize()))
            sr.addWidget(size_spin); sr.addStretch()
            root.addLayout(sr)

            bir = QHBoxLayout()
            bold_cb   = QCheckBox('Bold')
            italic_cb = QCheckBox('Italic')
            bold_cb.setChecked(str(obj.get_fontweight()) in ('bold', '700', '800', '900'))
            italic_cb.setChecked(obj.get_fontstyle() == 'italic')
            bir.addWidget(bold_cb); bir.addWidget(italic_cb); bir.addStretch()
            root.addLayout(bir)

        sep = QFrame(); sep.setFrameShape(_HLINE); sep.setFrameShadow(_SUNKEN)
        root.addWidget(sep)
        btn_row = QHBoxLayout()
        btn_ok     = QPushButton('OK');     btn_ok.setFixedWidth(70)
        btn_cancel = QPushButton('Cancel'); btn_cancel.setFixedWidth(70)
        btn_row.addStretch(); btn_row.addWidget(btn_ok); btn_row.addWidget(btn_cancel)
        root.addLayout(btn_row)
        btn_cancel.clicked.connect(dlg.reject)

        def _apply():
            nc = color_val[0]
            if is_text:
                obj.set_color(nc)
                bp = obj.get_bbox_patch()
                if bp: bp.set_edgecolor(nc)
            elif is_arrow:
                obj.arrow_patch.set_edgecolor(nc)
                obj.arrow_patch.set_facecolor(nc)
            elif is_line:
                obj.set_color(nc)
            elif is_patch:
                obj.set_edgecolor(nc)
            if lw_spin is not None:
                nlw = lw_spin.value()
                if is_arrow: obj.arrow_patch.set_linewidth(nlw)
                elif is_line: obj.set_linewidth(nlw)
                elif is_patch: obj.set_linewidth(nlw)
            if ls_combo is not None:
                nls = ls_combo.currentData()
                if is_arrow: obj.arrow_patch.set_linestyle(nls)
                elif is_line: obj.set_linestyle(nls)
                elif is_patch: obj.set_linestyle(nls)
            if is_text:
                if font_combo: obj.set_fontfamily(font_combo.currentText())
                if size_spin:  obj.set_fontsize(size_spin.value())
                if bold_cb:    obj.set_fontweight('bold' if bold_cb.isChecked() else 'normal')
                if italic_cb:  obj.set_fontstyle('italic' if italic_cb.isChecked() else 'normal')
                bp = obj.get_bbox_patch()
                if bp: bp.set_edgecolor(nc)
            self.canvas_xs.draw_idle()
            dlg.accept()

        btn_ok.clicked.connect(_apply)
        dlg.raise_()
        dlg.activateWindow()
        dlg.exec()

    def _xs_sketch_on_release(self, event):
        self._xs_sketch_pressed = False
        self._xs_sketch_current = None
        self._xs_sketch_pen_pts = None
        self._xs_sketch_drag_info = None


class AdvancedProfilePlugin:

    def __init__(self, iface):
        self.iface   = iface
        self.toolbar = None
        self.action  = None
        self.dock    = None

    def initGui(self):
        self.toolbar = self.iface.addToolBar('Advanced Profile Tool')
        self.toolbar.setObjectName('AdvancedProfileToolToolbar')
        import os as _os
        _icon_path = _os.path.join(_os.path.dirname(__file__), 'icon.svg')
        _icon = QIcon(_icon_path) if _os.path.exists(_icon_path) else QIcon()
        self.action = QAction(_icon, 'Advanced Profile Tool', self.iface.mainWindow())
        self.action.setCheckable(True)
        self.action.setToolTip('Advanced Profile Tool')
        self.action.triggered.connect(self._toggle_dock)
        self.toolbar.addAction(self.action)
        self.iface.addPluginToMenu('&Advanced Profile Tool', self.action)
        self.dock = NormalProfileDock(self.iface, self.iface.mainWindow())
        self.iface.addDockWidget(_RIGHT_DOCK, self.dock)
        self.dock.hide()

        # Chart dock — registered here (after iface is ready) so Qt properly
        # docks it into the main window. Canvas/toolbar are wired in next line.
        self._chart_dock = QDockWidget('Advanced Profile Tool — Chart', self.iface.mainWindow())
        self._chart_dock.setObjectName('AdvancedProfileToolChart')
        self._chart_dock.setMinimumWidth(500)
        self._chart_dock.setMinimumHeight(300)
        self.iface.addDockWidget(_BOTTOM_DOCK, self._chart_dock)
        self._chart_dock.hide()
        self.dock._setup_chart_dock(self._chart_dock)

        self.dock.visibilityChanged.connect(self.action.setChecked)

    def unload(self):
        if self.dock:
            # Close all open cross-section dialogs and remove their map canvas bands
            for _dlg in list(getattr(self.dock, '_xs_dialogs', [])):
                try:
                    _dlg._clear_map_band()
                    _dlg._clear_xs_hover_band()
                except Exception:
                    pass
                try:
                    _dlg.close()
                except Exception:
                    pass
            try:
                self.dock._hover_band.reset(_POINT_GEOM)
            except Exception:
                pass
            try:
                self.dock._clear_cursor_map_points()
            except Exception:
                pass
            # Profile tab's drawn/selected line is its own separate
            # QgsRubberBand instance on the map canvas — the cleanup above
            # doesn't touch it. Without this, every plugin reload orphaned
            # it if it happened to be on screen at the time, permanently —
            # the dock instance holding the only Python reference able to
            # remove it was about to be replaced, but the graphics item
            # itself doesn't go away on its own.
            for _band_attr in ('_perm_band', '_nwk_perm_band',
                               '_nwk_ghost_map_band', '_nwk_ghost_pipe_band'):
                _band = getattr(self.dock, _band_attr, None)
                if _band is not None:
                    try:
                        self.dock.canvas.scene().removeItem(_band)
                    except Exception:
                        pass
            # The auto-built Flow Direction Arrows layer stops being
            # refreshed once this dock is gone — leaving it in the project
            # would just show stale, no-longer-live data, so remove it on
            # unload too.
            _arrow_lyr = getattr(self.dock, '_nwk_flow_arrow_layer', None)
            if _arrow_lyr is not None:
                try:
                    if QgsProject.instance().mapLayer(_arrow_lyr.id()) is not None:
                        QgsProject.instance().removeMapLayer(_arrow_lyr.id())
                except Exception:
                    pass
            self.iface.removeDockWidget(self.dock)
            self.dock.deleteLater()
            self.dock = None
        if hasattr(self, '_chart_dock') and self._chart_dock:
            try:
                self.iface.removeDockWidget(self._chart_dock)
                self._chart_dock.deleteLater()
            except Exception:
                pass
            self._chart_dock = None
        if self.action:
            self.iface.removePluginMenu('&Advanced Profile Tool', self.action)
            self.action = None
        if self.toolbar:
            self.toolbar.deleteLater()
            self.toolbar = None

    def _toggle_dock(self, checked):
        if checked:
            self.dock.show(); self.dock.raise_()
        else:
            self.dock.hide()
            if hasattr(self, '_chart_dock') and self._chart_dock:
                self._chart_dock.hide()
