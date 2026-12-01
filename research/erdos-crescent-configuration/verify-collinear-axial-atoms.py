"""Exact rational verifier for collinear-axial-atoms.md."""

from fractions import Fraction as F
import importlib.util
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("path_band", HERE / "path-band-check.py")
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)

BANDS = [mod.BANDS[0], [(0, 1), (1, 2), (2, 3)], [(0, 2), (1, 3)], [(0, 3)]]
GRID, DEV = 12, F(1, 500)
rows, variables = mod.inequalities(
    GRID, 1000, DEV, F(1, 1000), F(1, 10000), F(1, 10000),
    bands=BANDS, degree_one_targets=(1, 2),
)
weights = HERE / "collinear-axial-weights.json"
if sys.argv[1:] == ["--generate"]:
    weight_pairs = mod.propose(rows, variables)
    assert mod.exact_margin(rows, variables, GRID, weight_pairs, DEV) > 0
    weights.write_text(json.dumps(weight_pairs, separators=(",", ":")) + "\n")
else:
    assert not sys.argv[1:]
    weight_pairs = json.loads(weights.read_text())

margin = mod.exact_margin(rows, variables, GRID, weight_pairs, DEV)
assert margin > 0
print(f"{len(weight_pairs)} rows, {len(rows)} inequalities, {variables} variables, exact margin {margin}")
