# Meyniel’s conjecture

**Status:** Partial result on an open problem.

**Lean status:** partial. [`MeynielGuardedTerritory.lean`](../../lean/Conjectures/MeynielGuardedTerritory.lean) proves the integral and fractional two-turn staging bounds from the staging assumptions using only the standard axioms. The guards are modelled by confining the robber to the territory. The other results are not formalized. See the [formalization scope](FORMALIZATION.md).

Capacitated staging gives a cop-number bound for already guarded territories, with square-root capture for a common stage and uniformly cheaply dominated residual balls. The unrestricted conjecture remains open.

**General bound.** [Sebastian Siebertz and Alexandra Wesolek, Theorem 1](https://zenodo.org/records/25604552/files/Siebertz-Wesolek-Meyniel.pdf#page=1) report $`\sqrt n\ln n+O((\ln n)^2)`$ cops for every connected graph on $`n`$ vertices. The two-turn argument here starts from guarded territories and gives a square-root bound under additional structural conditions.

**A different quotient hypothesis.** [Yi Yu’s Theorem 1](https://zenodo.org/records/24812168/files/ext_wikipedia_meynielconjecture_meyniel_conjecture_sc_ext1.pdf#page=2) gives a bound in terms of the Euler genus of the bag quotient and the local costs. For $m$ bags inducing ambient geodesic paths and quotient genus at most $g$ in the Euler convention, the bound is $`1+2\sqrt{(2g+3)m}`$. The argument here uses guarded territories.

- [Guarded staging proof](PROOF.md)
- [Mobile quotient formations](MOBILE-FORMATIONS.md)
- [Residual-component endgames and clique-supported patches](MOBILE-RESIDUAL-COMPONENTS.md)
- [Moving shadow guards](MOBILE-SHADOW-GUARDS.md)
- [Residual stage-mass density](STAGE-MASS-DENSITY.md)
- [Sharp obstruction for fixed stages](SHARP-STAGE-MASS-OBSTRUCTION.md)
- [Audit and prior work](AUDIT.md)

Direct written self-audit only; no independent mathematical review or priority claim. The two-turn staging bounds are [proved in Lean](FORMALIZATION.md).
