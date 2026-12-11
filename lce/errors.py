"""Engine errors. Anything the engine can't model exactly stops the run."""


class EngineError(Exception):
    """Base class for every error the engine reports."""


class UnsupportedError(EngineError):
    """No rule yet for this cell, port or feature."""


class NetlistError(EngineError):
    """Malformed netlist: missing drivers, loops, bad widths."""


def where(src: str | None) -> str:
    """Format a Yosys `src` attribute for messages."""
    return f" (at {src})" if src else ""
