# A local probability certificate for fractional feedback weights

**Status:** completed weighted consequence of the fractional cycle-packing theorem. Direct written self-audit; no independent review, priority claim, formalization, or resolution of the integral conjecture.

Let $`D`$ be a finite nonempty simple loopless digraph and let $`y_v\ge0`$ satisfy $`\sum_{v\in C}y_v\ge1`$ on every directed cycle. Define $`b(0)=0`$ and, for $`w>0`$, set
```math
b(w)=\frac{1}{\max(2,\lceil 1/w\rceil)-1}.
```

**Theorem.** There is a probability vector $`p`$ indexed by the vertices of $`D`$ such that for every vertex $`v`$,
```math
\sum_{u:\,u\to v}p_u+b(y_v)p_v\le 2y_v.
```
In particular,
```math
2\sum_v y_v\ \ge\ \sum_u \bigl(d^+(u)+b(y_u)\bigr)p_u
\ \ge\ \min_u\bigl(d^+(u)+b(y_u)\bigr).
```
If an optimal fractional feedback solution has every weight at least $`1/g`$ for an integer $`g\ge2`$, the fractional packing number is at least $`d/2+1/(2(g-1))`$, where $`d=\delta^+(D)`$. This last condition on the weights is additional, not automatic.

**Proof.** Fix a positive real vector $`x`$ and an integer scale $`L`$ large enough for every $`n_v=\lfloor Lx_v\rfloor`$ to be positive. Replace $`v`$ by $`n_v`$ vertices, each of weight $`y_v`$. Between distinct classes include all arcs in the direction of each original arc. For $`y_v=0`$ use no arcs inside the class. Otherwise put $`g_v=\max(2,\lceil1/y_v\rceil)`$ and use cyclic steps
```math
1,2,\ldots,\left\lfloor\frac{n_v-1}{g_v-1}\right\rfloor
```
in that class. These steps give no loops. A cycle of fewer than $`g_v`$ arcs would have total positive advance at most $`n_v-1`$, which cannot be zero modulo $`n_v`$. Hence every internal cycle receives total weight at least $`g_vy_v\ge1`$; if there are no steps or no internal cycles the claim is vacuous.

A cycle crossing classes projects, after suppressing consecutive occurrences in a single class, to a nonempty closed directed walk of the original digraph. The original walk contains a directed cycle. Each projected occurrence corresponds to at least one visited clone with that weight, so the original feedback constraint and nonnegativity give weight at least one on the lifted cycle. The weights are therefore feasible in the blown-up digraph.

The class of $`u`$ has out-degree equal to $`\sum_{u\to v}n_v`$ plus the chosen step count, or just the first term if $`y_u=0`$. By [Bang-Jensen, Wang and Wang, Theorem 5.2](https://arxiv.org/html/2610.11517v1#S5), its minimum out-degree is at most twice the total feedback weight. Divide by $`L`$ and let $`L`$ tend to infinity on the finite vertex set. This proves
```math
\min_u\left(\sum_{u\to v}x_v+b(y_u)x_u\right)\le 2\sum_v x_v y_v.
```
By continuity this holds also for nonnegative $`x`$. Restrict $`x`$ to the probability simplex. The minimum over rows equals the minimum over probability vectors on the rows. Finite minimax interchanges this minimum with the maximum over $`x`$ in its simplex. In consequence one row probability vector $`p`$ satisfies the displayed inequality after row averaging for **all** $`x`$ in the simplex. Take $`x`$ concentrated on each single vertex to obtain the coordinate bounds. Sum them for the scalar consequence. If $`y_v\ge 1/g`$ then $`b(y_v)\ge1/(g-1)`$ for every $`v`$, proving the conditional estimate. □

Attribution: the scalar degree bound is due to Bang-Jensen, Wang and Wang; the cyclic step construction and finite minimax are standard. A bounded search did not establish priority for the exact local probability formulation. The certificate controls a fractional dual and does not establish an integral rounding rule or an unconditional additive half-unit gap. Audit checked size rounding, classes with zero weight, internal and cross-class cycles, and the direction of the minimax inequality.

Research provenance: [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/790df2065cc52bc45e67c522622ae017122a5039/research/bermond-thomassen-fractional-local-certificate.md), blob `fc3e35d4798ceee41feb5bd9248db56d4548f1da`.
