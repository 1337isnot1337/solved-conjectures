# Smooth strictly convex spaces with infinite midpoint sets on the unit sphere

Tracking issue: https://github.com/1337isnot1337/solved-conjectures/issues/3526

Swanepoel conjectured in 2011 that there is a smooth, strictly convex 4-dimensional normed space with an infinite set $`S`$ of vectors of norm greater than $`1`$ such that all midpoints of pairs from $`S`$ are unit vectors.

- [PROOF.md](PROOF.md) proves the conjecture. Together with Swanepoel's results for dimensions $`2`$ and $`3`$ it shows that such $`d`$-dimensional spaces exist exactly for $`d\ge4`$. It also shows that such a set is always finite if the unit sphere is $`C^2`$ with positive curvature.
- [SOURCES.md](SOURCES.md) gives the exact target and the search for earlier work.
- [check.py](check.py) checks the inequalities of Lemma 5 in exact arithmetic for the first seven indices. The proof does not depend on it.

Status: written proof, passed by three independent readers, see [REVIEW.md](REVIEW.md). No Lean proof.
