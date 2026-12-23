# Bell–Skandera conjecture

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
