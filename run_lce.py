"""python3 run_lce.py design.json -o Rtl.lean

Same as `python -m lce`, but survives the WSL conda wrapper, which rewrites
any argument that names an existing path (including `lce`).
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from lce.__main__ import main  # noqa: E402

sys.exit(main())
