# Audit: exterior matching normalization and cut-size certificates

**Status:** written and self-audited partial results for the Erdős–Gyárfás conjecture. No independent mathematical review, no Lean formalization, and no claim of research priority. This package is separate from the Lean-checked abelian-cover theorem and does not settle the general conjecture or the cubic bipartite case.

## Exact scope

- [Cycle-flip budget](TIGHT-EAR-CYCLE-FLIP.md): the symmetric difference of a tight same-arm exterior ear and a simple alternating exterior cycle yields an exact shortening budget and a one-run intersection rule for globally shortest conformal exterior cycles. The shortest-cycle descent need not yield a dyadic length.
- [Normalization and uniquely matchable cuts](EXTERIOR-MATCHING-NORMALIZATION.md): with a prescribed minimum conformal core, a polynomial procedure chooses a matching and one shortest alternating cycle with the specified intersection rule for all tight ears and other shortest cycles, or certifies unique exterior matching. Separately, a balanced induced uniquely matchable shore in a cubic bipartite graph avoiding 4-, 8- and 16-cycles needs at least seven boundary edges of each color at order at least 24 and eight at order at least 30.

The normal form does not compute the minimum over all matchings; its connected 10-versus-6 example shows why. The prefix witnesses attain the local test only, not an asserted completion to a cubic counterexample.

## Reproducible checks

From the repository root, with Python 3.12 or newer:

```sh
d=results/erdos-gyarfas-abelian-covers
python3 "$d/verify_tight_ear_cycle_flip.py"
python3 "$d/verify_exterior_matching_normalization.py"
python3 "$d/verify_acyclic_exterior_prefix.py"
```

The first script physically reconstructs the symmetric-difference components rather than just testing a length formula. The second compares the shortest-path DAG against simple-path and directed-cycle enumeration, then checks actual descent on variable-size fixtures and the barrier example. The third exhausts topologically labelled matched prefixes under the degree and forbidden-cycle rules and independently scans the extremal survivor graphs. The finite replay is part of the certification of the two cut thresholds, not an order-by-order verification of the original conjecture. The analytic length and normalization proofs have separate hypotheses and do not depend on the fixtures for all orders.

## Primary sources and bounded prior-art check

The unrestricted question is whether every finite graph of minimum degree at least three has a simple power-of-two-length cycle; [Bloom #64](https://www.erdosproblems.com/64) gives Erdős's historical sources. [Salehi Nowbandegani et al.](https://arxiv.org/abs/1109.5398v3) record the question and its claw-free restriction. As checked on 13 December 2026, [Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594), [Tranquilli](https://arxiv.org/abs/2608.02675), and [MathLab](https://hexagonmath.org/pdf/2612.01080v1) give structural, finite or restricted results. [The December 13 Hobbs claim](https://isitsolved.com/claims/4584) concerns claw-free graphs, not unrestricted #64. An [earlier public full claim](https://zenodo.org/records/22019344) is not treated as established: its own [pinned reduction audit](https://github.com/FragileTech/hypostructure/blob/ce38eab15f90798d11e2454e8b743e710f49ab4/audits/erdos-64-red-team/reduction-certification/exact-current-boundary.md) leaves residual cases.

Alternating-cycle flips and the directed representation of unique bipartite matching are standard, not claimed here: [Ito et al.](https://doi.org/10.1137/20M1364370), [Giannopoulou–Wiederrecht](https://doi.org/10.1007/s00493-026-00211-4), [Kozen–Vazirani–Vazirani](https://www.cs.cornell.edu/~kozen/Papers/comp.pdf). The fixed-matching versus varying-matching distinction also appears in [*Bicolored matchings*, §2](https://citeseerx.ist.psu.edu/document?doi=e32f1e1111c020c223e6d0c912428827ff12a432&repid=rep1&type=pdf). Searches combined the original aliases, conformal cycles, alternating paths and cycle intersections, shortest alternating girth, unique perfect matchings, cubic bipartite shores, degree deficits, and topological prefixes. This does not settle priority for the precise partial statements.
