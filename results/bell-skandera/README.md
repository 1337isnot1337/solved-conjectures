# Bell–Skandera conjecture

**Related work.** [Vadim Genkin, Theorem 1.2](https://doi.org/10.5281/zenodo.24827064), proved the claim through degree 12 on 4 December. The [all-degree argument here](https://github.com/1337isnot1337/solved-conjectures/issues/342#issuecomment-7650635192) dates to 12 December. [Liu and Zhang](https://arxiv.org/abs/2612.23850), submitted 15 December, give a stronger conclusion. The realizing simplicial complex can be chosen **balanced**. The present proof asserts ordinary simplicial realizability.

**Written proof in all degrees.** If a polynomial has only real roots, nonnegative integer coefficients and constant term one, then its coefficients count the faces of a finite simplicial complex. The coefficient of degree $j$ counts sets of size $j$, including the empty set at degree zero. The complex is closed under taking subsets.

[Read the proof](PROOF.md) · [Sources and proof checks](CHECKS.md) · [Exact arithmetic](check_constants.py) · [Research record](https://github.com/1337isnot1337/solved-conjectures/tree/ca2f787d2079f8945d70d83682c70c3df21c3735/research/bell-skandera)

For example, $`1+3z+z^2`$ is realized by three vertices and one edge. In higher degrees the counts must fit together at every level. The Kruskal–Katona theorem gives the exact integer inequalities governing this compatibility.

[Bell and Skandera, Conjecture 4.1](https://www.lehigh.edu/~mas906/papers/logc.pdf#page=8), asked for ordinary simplicial complexes in 2007. Their multicomplex theorem permits repeated elements within a face. This proof establishes the set version and hence [Mu and Welker’s equivalent coefficient inequalities](PROOF.md#the-equivalent-muwelker-inequalities).

## How the proof works

First factor the polynomial over the integers. Joins of complexes put the factors back together. For each irreducible factor, normalize the coefficient of degree $j$ by dividing it by $`\binom dj`$, where $d$ is the degree.

* When the next normalized coefficient is at most $21/25$ times the current one, a construction with disjoint simplices works. The rounding loss in the proportion of smaller faces is at most one third.
* For larger ratios, two integer resultants give a lower bound on the value at one. Newton’s inequalities turn it into bounds on individual coefficients. Interpolation gives the discrete inequalities apart from a short table in degrees four through seven.

Run `python3 -I -O -B results/bell-skandera/check_constants.py` from the repository root. The [script](check_constants.py) checks the numerical inequalities and the table with exact arithmetic. The [argument](PROOF.md) proves why those checks suffice. No independent review or external refereeing is claimed.

**Lean status:** full. [`BellSkandera.lean`](../../lean/Conjectures/BellSkandera.lean) and its submodules prove the theorem in every degree with no assumed theorem. The equivalent Mu–Welker inequalities are not stated in Lean. See the [formalization scope](FORMALIZATION.md).

## Prove2Me submissions

- [Bell and Skandera’s simplicial face numbers](../../integrations/prove2me/missions/bell-skandera/goal.lean) · [@vincentmele](https://prove2.me/submissions/f5a398db-cf9a-4902-ae4d-711d73a6c453) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/bell-skandera.lean)

  Every real-rooted polynomial with nonnegative integer coefficients and constant term one is the face polynomial of a finite simplicial complex, with the coefficient of degree j counting its faces of size j. @FarzanAhmedHossain used Claude Opus 5.6 to formalize the Bell–Skandera proof by OpenAI Codex and Cinna Davis. @vincentmele ported it and translated the hypothesis on complex zeros between the two polynomial evaluation maps. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/7d4e9871c40829aad7f457a2b312de08907efb6b/lean/Conjectures/BellSkandera.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
