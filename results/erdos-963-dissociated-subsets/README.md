# Erdős’s dissociated-subset problem

Every set of $n\ge1$ distinct real numbers contains at least $`\lfloor\log_2 n\rfloor-6`$ elements whose subset sums are all different. Erdős asked for $`\lfloor\log_2 n\rfloor`$. That sharper bound remains open.

The [proof](PROOF.md) rounds three independent real multiples of each number. A random congruence groups the numbers by powers of two. Choosing a representative with small rounding errors from each group keeps every possible relation intact, and the distinct powers of two then rule out any relation. The resulting error in the size bound is independent of $n$.

**Lean status:** none. The written proof includes the full probability calculation. The [exact checks](checks.py) cover the constants and finite examples of the pair estimates. The [scope and review record](REVIEW.md) gives the limits of those checks. There has been no independent mathematical review.

[Erdős, 1965, p. 188](https://users.renyi.hu/~p_erdos/1965-02.pdf#page=8) · [Problem 963](https://www.erdosproblems.com/963) · [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1101)
