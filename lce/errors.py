"""Errors raised by the Lean Chip Engine.

The engine is fail-closed: anything it does not fully understand stops the
run with one of these errors instead of producing a possibly wrong model.
"""


class EngineError(Exception):
    """Base class for every error the engine reports."""


class UnsupportedError(EngineError):
    """A cell, port or feature the engine has no rule for yet."""


class NetlistError(EngineError):
    """The netlist itself is malformed: missing drivers, loops, bad widths."""


def where(src: str | None) -> str:
    """Format a Yosys `src` attribute for an error message."""
    return f" (at {src})" if src else ""
