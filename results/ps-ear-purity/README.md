# Klee–Nugent’s conjecture on PS ear decompositions

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

**Counterexample.** [Klee and Nugent’s Conjecture 10](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i3p17/pdf/#page=6) fails in every dimension at least five. In dimension five the example uses ten vertices. Begin with the join of the boundaries of three triangles. Add two balls, each meeting the earlier complex exactly in its boundary. The h-vector of the resulting complex is

```math
 (1,4,9,11,10,6,3).
```

If this counted the monomials in a pure order ideal, the ideal would have three maximal monomials of degree six using four variables in all. The six quintic divisors and ten quartic divisors sharply constrain their supports. Requiring nine quadratic divisors then forces at least twelve cubic divisors. There are only eleven.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ps-ear-purity/PROOF.md) gives the family and the full argument in every dimension from five onward without any computation. These complexes violate circuit elimination. [Stanley’s conjecture for matroids](https://github.com/1337isnot1337/solved-conjectures/issues/336) remains open.

## How small can a counterexample be?

* [Boundaries in the sphere](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ps-ear-purity/SPHERE.md) gives a pure construction whenever every ball boundary lies in the initial sphere. Thus at least two added balls are necessary.
* [Size thresholds](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ps-ear-purity/THRESHOLDS.md) shows that **with exactly two added balls**, a counterexample requires both dimension at least five and at least ten vertices. This proof uses a finite list of [explicit monomial triples](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ps-ear-purity/ps-two-ball-witnesses.txt). It makes no such size claim with more added balls.
* [The least number of variables](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ps-ear-purity/VARIABLES.md) is three. For any number of added balls, at most two variables guarantee purity. A second family on three variables gives counterexamples from dimension six on, again starting at ten vertices.

## Verification

The [source and review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ps-ear-purity/AUDIT.md) covers the 2014 formulation, the 2020 conjecture, search limits, independent internal reviews, and the distinction from Chari’s and Stanley’s matroid questions. There has been no external refereeing.

**Lean status:** full. The [Lean proof](FORMALIZATION.md) covers the counterexamples, the positive cases and the sharp bounds for decompositions with exactly two added balls.

Run the [direct check](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ps-ear-purity/check_ps_five.py) and [certificate verifier](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ps-ear-purity/check_ps_thresholds.py) from the repository root with Python 3.10 or later.

```sh
python3 -I -B -O results/ps-ear-purity/check_ps_five.py
python3 -I -B -O results/ps-ear-purity/check_ps_thresholds.py
```

The first program reconstructs the faces directly and excludes all 95,284 triples of distinct sextics in four variables for the ten-vertex example. The second verifies 225 positive profiles for the two-ball thresholds.
