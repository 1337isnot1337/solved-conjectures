# Triangular budgets for two-turn capture

**Source update, 29 December 2026.** For the unrestricted cop number see [Erde’s weak bound](https://arxiv.org/abs/2611.36721v2), [Geneson’s multiscale Lean result](https://github.com/jgeneson/weak-meyniel/blob/1e9a3da2cfde870e4ab0849f6a6aa5fd6b6eb9b3/Meyniel/TwoThirds.lean#L14-L26) with exponent $`2/3+o(1)`$, and [Siebertz and Wesolek, Theorem 1](https://zenodo.org/records/25604552/files/Siebertz-Wesolek-Meyniel.pdf#page=1), which gives $`\sqrt n\ln n+O((\ln n)^2)`$. The logarithmic factor still matters for Meyniel’s conjecture. The two-turn bound below uses extra assumptions on staging and guarded territory.

This sharpens the [guarded staging theorem](../meyniel-capacitated-two-move-staging.md#integral-and-fractional-bounds) for [issue 2026](https://github.com/1337isnot1337/solved-conjectures/issues/2026). The robber must stay in the territory. The bound counts the additional team once it is in position. The cost of setting up that team and of keeping the robber confined remains outside the theorem.

## Bound

Let $`R`$ be a territory of $`N`$ vertices of a finite simple graph. There are $`m`$ stages $`z_i`$. For each $`x\in R`$ suppose the weights $`\omega_i(x)`$ are nonnegative and sum to one, with positive weight only if $`d(z_i,x)\le 2`$. Write $`M_i=\sum_{x\in R}\omega_i(x)`$. The [Lean theorem](MeynielTriangular.lean) `capture_discrete` gives capture within two cop turns with the following number of cops for **any** nonnegative integers $`q_i`$.

```math
\left\lfloor\sum_i\left(\frac{M_i}{q_i+1}+\frac{q_i}{2}\right)\right\rfloor
```

For a common $`q`$ this becomes $`\lfloor N/(q+1)+mq/2\rfloor`$. If $`m>0`$ take $`q=b(\lfloor N/m\rfloor)`$, where $`b(n)`$ is the largest integer $`k\ge 0`$ with $`k(k+1)\le 2n`$. This choice gives the exact maximum of the integral budget over load vectors, as proved below.

For example, for 35 vertices and eight stages, $`q=2`$ gives $`\lfloor 59/3\rfloor=19`$ for every admissible profile (`eight_stages`). With equal masses the [earlier fractional bound](https://github.com/1337isnot1337/solved-conjectures/blob/3936c8bb676af3bcd0d8f643068239ce7bf85915/results/meyniel-cop-number/PROOF.md#integral-and-fractional-bounds) gives $`8\lceil\sqrt{35/4}\rceil=24`$. The earlier integral bound, applied after assigning each vertex to one supported stage, gives at most 22. The comparison concerns sufficient team sizes. The graph may admit a cheaper strategy.

## Proof

**Integral loads.** Assign each vertex to one supported stage. Let $`U`$ be the remaining territory and $`n_i`$ the remaining load at stage $`i`$. Budget $`b(n_i)`$ mobile cops there. Whenever a vertex of $`U`$ has more than $`b(n_i)`$ remaining vertices of one part in its closed neighbourhood, place a static cop there and delete that closed neighbourhood from $`U`$. If $`b(n_i)=k`$ then $`n_i\lt (k+1)(k+2)/2`$. Removing at least $`k+1`$ vertices of that part leaves fewer than $`k(k+1)/2`$, so the budget falls by at least one. All other budgets are nonincreasing.

A robber already in a deleted neighbourhood is caught on the first turn. Otherwise each possible next position still in $`U`$ can be assigned a distinct mobile cop from its own stage, since the deletion rule has stopped. The cops move one step along paths of length at most two to those positions, waiting when needed. On the second turn the assigned cop captures, or a static cop captures if the robber moved into a deleted neighbourhood. This proves `capture_triangular` using the existing Hall assignment and endgame.

**Fractional loads.** For integers $`k=b(n)`$ and $`q\ge 0`$ the product $`(k-q)(k-q-1)`$ is nonnegative. Together with $`k(k+1)\le 2n`$ this gives

```math
b(n)\le \frac{n}{q+1}+\frac q2.
```

Assign each vertex to a supported stage minimizing $`p_i=1/(q_i+1)`$. Its price is at most its fractional average price. Thus the resulting integral loads satisfy $`\sum_i n_i p_i\le\sum_i M_i p_i`$. Sum the affine bounds, use this inequality for their linear terms and round down once. The proof in `round_prices` and `capture_affine` works for any affine majorant of the integral budget at each stage.

For $`t(M)=(\sqrt{8M+1}-1)/2`$ take $`q=\lfloor t(M)\rfloor`$. Then $`(t(M)-q)(t(M)-q-1)\le 0`$, so the affine bound at mass $`M`$ is at most $`t(M)\le\sqrt{2M}`$. The smooth estimate also gives a team of size $`K`$ with $`K(K+m)\le 2mN`$ by Cauchy–Schwarz and $`t(M)(t(M)+1)=2M`$.

## Exact maximum over integral loads

For $`m>0`$ and $`q=b(\lfloor N/m\rfloor)`$, `sharp_stage_budget` proves

```math
\max_{\substack{n_1+\cdots+n_m=N\\n_i\in\mathbb N}}
\sum_i b(n_i)
=\left\lfloor\frac{2N+m q(q+1)}{2(q+1)}\right\rfloor .
```

The common affine bound gives the upper estimate. Put $`T=q(q+1)/2`$ vertices at each stage. The remainder $`r=N-mT`$ satisfies $`0\le r\lt m(q+1)`$. Give another $`q+1`$ vertices to each of $`\lfloor r/(q+1)\rfloor`$ stages and put the surplus on one stage. The total budget is at least $`mq+\lfloor r/(q+1)\rfloor`$, which equals the upper estimate. For 35 vertices the loads $`(3,3,3,3,3,6,6,8)`$ attain 19. This maximum allows all load vectors. A given graph can restrict feasible assignments, and the calculation gives no lower bound on its cop number.

## Attribution and scope

The argument builds on [Lu and Peng](https://doi.org/10.1002/jgt.20642), [Wagner’s two-turn method](https://arxiv.org/abs/1312.7555) and the repository’s [guarded territory result](https://github.com/1337isnot1337/solved-conjectures/pull/2100). The [one-shore argument](https://github.com/1337isnot1337/solved-conjectures/issues/2026#issuecomment-7876159468) and [internal-edge extension](https://github.com/1337isnot1337/solved-conjectures/issues/2026#issuecomment-7876324535) by 1337isnot1337 already use the triangular threshold. The extension does so when the shore $`X`$ is independent. [Audit item 6](https://github.com/1337isnot1337/solved-conjectures/blob/3936c8bb676af3bcd0d8f643068239ce7bf85915/results/meyniel-cop-number/AUDIT.md#L12) observes that Jensen rounding relates fractional and integral costs.

This proof applies triangular budgets to the general guarded two-turn model, rounds by minimum supported price and computes the exact worst-case sum over integer loads. It adapts the greedy and Hall steps of [Farzan Ahmed Hossain’s Lean proof](https://github.com/1337isnot1337/solved-conjectures/pull/2696) and imports its game definitions and endgame unchanged. The unrestricted Meyniel conjecture remains open. No priority claim is made.

## Reproduction

The [replay script](verify_staging.sh) uses Lean 4.35.0 and the repository’s pinned Mathlib. It reads [the dependency](https://github.com/1337isnot1337/solved-conjectures/blob/3936c8bb676af3bcd0d8f643068239ce7bf85915/lean/Conjectures/MeynielGuardedTerritory.lean) from Git at `3936c8bb676af3bcd0d8f643068239ce7bf85915`. In a shallow clone, fetch that commit first with `git fetch https://github.com/1337isnot1337/solved-conjectures.git 3936c8bb676af3bcd0d8f643068239ce7bf85915`. With the Mathlib dependencies available, run from the repository root

```sh
cd lean
lake env bash ../research/meyniel-guarded-staging/verify_staging.sh
```

The local run compiled both files in a temporary directory with warnings treated as errors, checked all 21 new theorem and lemma reports for `propext`, `Classical.choice` and `Quot.sound`, and replayed both modules with `leanchecker`. This is a separate research verification.
