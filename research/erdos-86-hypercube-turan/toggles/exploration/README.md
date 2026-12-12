# Working archive of calculations for Erdős 86 and 288

**Unpublished exploratory code, 12 December 2026.** The [actual cube proof and exact verification](../README.md) and the [prime-square manuscript](../../../erdos-288-harmonic-intervals/prime-square-separation.md) have separate scope and checks. This archive preserves how the candidate bounds were found. The exploratory solver outputs may change with numerical libraries. Nothing here upgrades the partial results in [#1203](https://github.com/1337isnot1337/solved-conjectures/issues/1203) or [#1132](https://github.com/1337isnot1337/solved-conjectures/issues/1132) to solutions.

## Ternary experiments

Use a disposable directory with Python 3, NumPy, SciPy, Clarabel and a C++ compiler. The scripts write intermediates in the working directory, including local pickle files. Generate these yourself. Do not load untrusted intermediates. The archive contains source and text data only.

- `gen.cpp` enumerates the four-dimensional label classes. Its output is retained as `cls4.txt`. The flag matrices come from `python3 flags.py prep`. The variants `sym.py` and `inter.py` use a symmetry splitting with the solvers in `flags.py` and `interior.py`. The actual rounding in `round.py` takes both sets of solver output and the generated bases. The included `certificate.json` is the intermediate output before final presentation. Compare with the [checked certificate](../certificate.json).
- `tri.py` builds the three-dimensional local programs. The `edge.py` and `edgeonly.py` experiments and the corresponding `roundtri.py` and `ro.py` roundings use those program files. The earlier `paths.json` is retained separately. The output `pathsonly.json` agrees byte for byte with the [exact path certificates](../paths.json). Use the [exact checker](../check.py) on the published files to determine the rigorous bound.
- Rebuilding all numerical outputs from scratch and reconciling alternate normalizations remain outside the checks on this archive. A feasible distribution for the relaxation need not lift to high dimensions.

## Prime-square check

[This exact arithmetic script](../../../erdos-288-harmonic-intervals/check-prime-square-draft.py) checks sample moment cancellations and the Taylor remainder for four parameters with assertions enabled. Its evenly spaced test points need not be primes. It cannot establish the asymptotic existence or prime-selection steps of the [manuscript](../../../erdos-288-harmonic-intervals/prime-square-separation.md).
