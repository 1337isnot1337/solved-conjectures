# Finch’s continuous convex maximization problem

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

For which continuous functions $`f:[1,\infty)\to\mathbb R`$ can the integral of $`1/f`$ be large? In [Finch’s problem](https://arxiv.org/pdf/math/9912036#page=1), the constraints are
```math
 f(x)\ge x\quad(1\le x<2),\qquad
 f(x)\ge (y+1)(x-f(y))\quad(x\ge2,\ 1\le y\le x).
```

**The integral is at most 4. Finch’s proposed function does not maximize it.** Every feasible function agreeing with his on $`[2,3]`$ can be improved by more than $`10^{-7}`$. The exact supremum and whether it is attained remain open here.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/finch-continuous-maximum/PROOF.md) first bounds the size of each level set of $`x/f(x)`$ on a logarithmic scale. For the counterexample, raising $`f`$ near 1 lets us lower it between $`9/4`$ and $`5/2`$. We pay for that decrease farther out, where $`f`$ already exceeds 20 and changing the denominator costs much less. The proof also justifies the implicit recursion on p. 1 by the maximum on p. 4.

## The integer coincidences

Finch [conjectured](https://arxiv.org/pdf/math/9912036#page=5) that his proposed continuous function $`a`$ and the discrete sequence $`a_k`$ agree at infinitely many integers. **They agree at every point of nonanalyticity, and all those points are integers.** One example fills the last entry of his table,
```math
 a(245395)=a_{245395}=269919540.
```
The [junction argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/finch-continuous-maximum/JUNCTIONS.md) gives three explicit sequences of such points. A supporting line shared by the continuous graph and the discrete points produces another shared line at a larger integer.

See the [sources and checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/finch-continuous-maximum/AUDIT.md) for the independent written reviews and the distinction from the earlier solution of the discrete maximization problem.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3685) with Claude Opus 5.6.

**Lean status:** full. The integral bound, the counterexample and the integer coincidences are [proved in Lean](FORMALIZATION.md). The exact supremum stays open.
