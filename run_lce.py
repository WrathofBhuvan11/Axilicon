"""Run the Lean Chip Engine as a script:  python3 run_lce.py design.json -o ../chip_datasets/x/rtl_lean/Rtl.lean

Same as `python -m lce ...`, but works through the conda wrapper in WSL,
which rewrites any argument that names an existing path (including `lce`).
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from lce.__main__ import main  # noqa: E402

sys.exit(main())
