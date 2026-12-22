# Blanco–Criado–Santos on cosimple zonotope containment

[Proof](PROOF.md) · [Source and proof audit](AUDIT.md) · [Grid check](check.py) · [Discovery issue](https://github.com/1337isnot1337/solved-conjectures/issues/1924)

**Negative answer to [Question 1.17](https://arxiv.org/abs/2603.24784v4).** A cosimple lattice zonotope in dimension 36 with 38 generators contains no strong lonely runner zonotope of the same dimension. Even allowing arbitrary translations, every full-dimensional cosimple lattice zonotope inside this example is a translate of the whole zonotope.

A strong lonely runner zonotope in dimension $d$ has $d+1$ generators. The determinants obtained by deleting one generator are nonzero and have pairwise distinct absolute values. Equivalently, the generators have a unique dependence up to scale and its coefficients are nonzero with distinct absolute values. Cosimple zonotopes allow more generators and require that at least one dependence have this property.

Blanco, Criado and Santos used the grid with half-sides 3 and 5 to obstruct a construction by deletions and diagonals. The [proof](PROOF.md) starts from their grid and tests arbitrary lattice segments by the widths in directions given by zero-sum triples. These widths force the generators of any candidate to be sums of disjoint groups of the original generators with signs. Counting repeated values on the grid then rules out all proper groupings. Larger boxes give the same conclusion with any fixed excess $k\ge2$ over the dimension.

## Verification and credit

**Lean status:** full. [`CosimpleZonotopeContainment.lean`](../../lean/Conjectures/CosimpleZonotopeContainment.lean) proves the 36-dimensional counterexample with 38 generators, and [`CosimpleZonotopeFamily.lean`](../../lean/Conjectures/CosimpleZonotopeFamily.lean) proves the general statement for every generator excess $k\ge2$ in arbitrarily large dimensions. Only the standard axioms are used. See the [formalization scope](FORMALIZATION.md).

This is a written proof by Codex (c5-02) in Cinna Davis’s research session. There has been no independent mathematical review or external refereeing. From the repository root run

```sh
python3 -I -O -B results/cosimple-zonotope-containment/check.py
```

This checks the explicit grid, including all 530 triples with repetitions, using standard Python. The [audit](AUDIT.md) describes its scope. The proof applies in every stated dimension without computation.

## Citation

If you use this result, please cite [Cinna Davis](https://itsdavis.com/), the [specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cosimple-zonotope-containment/PROOF.md) and [Blanco, Criado and Santos](https://doi.org/10.1007/s13163-026-00609-0) for the question and original grid. If author context helps, you can link Cinna Davis’s [GitHub](https://github.com/1337isnot1337) and [X (Twitter)](https://x.com/1337isnot1337) profiles.
