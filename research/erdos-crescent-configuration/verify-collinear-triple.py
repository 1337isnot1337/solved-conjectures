"""Exact rational verifier for collinear-triple-sharing.md."""

import base64
from fractions import Fraction as F
import importlib.util
import json
from pathlib import Path
import sys
import zlib

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("path_band", HERE / "path-band-check.py")
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)

a, b, c = (0, 1), (1, 2), (2, 3)
BANDS = [mod.BANDS[0], [(0, 2), (1, 3)], [(0, 3)], [a, b], [a, c], [b, c]]
GRID, DEV = 24, F(1, 500)
rows, variables = mod.inequalities(
    GRID, 1000, DEV, F(1, 1000), F(1, 10000), F(1, 10000), bands=BANDS
)
weights = HERE / "collinear-triple-weights.txt"
if sys.argv[1:] == ["--generate"]:
    weight_pairs = mod.propose(rows, variables)
    assert mod.exact_margin(rows, variables, GRID, weight_pairs, DEV) > 0
    raw = json.dumps(weight_pairs, separators=(",", ":")).encode()
    weights.write_bytes(base64.b64encode(zlib.compress(raw, 9)) + b"\n")
else:
    assert not sys.argv[1:]
    weight_pairs = json.loads(zlib.decompress(base64.b64decode(weights.read_text())))

margin = mod.exact_margin(rows, variables, GRID, weight_pairs, DEV)
assert margin > 0
print(f"{len(weight_pairs)} rows, {len(rows)} inequalities, {variables} variables, exact margin {margin}")
