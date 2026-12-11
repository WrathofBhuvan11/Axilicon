"""Lean Chip Engine: compiles a Yosys netlist into a Lean DUT model."""

from .emit import compile_netlist
from .errors import EngineError, NetlistError, UnsupportedError
from .netlist import load

__all__ = ["compile_netlist", "load", "EngineError", "NetlistError", "UnsupportedError"]
__version__ = "0.1.0"
