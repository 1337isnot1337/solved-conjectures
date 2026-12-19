# Bollobás–Eldridge–Catlin: exact packing with many moderate-degree vertices

**Status:** Proved an exact-product subcase without a supplied partition, a cap-ratio bound, or a degree gap. Both graphs must have clique-like neighborhoods and a fixed positive fraction of moderate-degree vertices. Direct written self-audit only; no independent mathematical review, Lean, priority claim, or unrestricted resolution.

Fix $`C\ge0`$ and $`0<\tau,\gamma<1`$. Let both graphs have order AB−1 with cap-plus-one parameters A,B sufficiently large. Assume every open neighborhood of H misses at most CA unordered pairs and every open neighborhood of F at most CB. At least γ of the vertices in each graph, as a fraction of its order, have degrees at most $`(1-\tau)A`$ and $`(1-\tau)B`$ respectively. Then the graphs pack.

## Extract many genuinely subcap parts

Use the [pivot extraction](https://github.com/1337isnot1337/solved-conjectures/blob/386cfddaeca99118f422a3c7148b2c10a9a74fb5/research/bec-near-clique-pivot-no-degree-gap.md) with core threshold $`\theta=\tau/8`$: a pivot u of maximum residual degree d groups core neighbors v with $`|N[u]\setminus N[v]|\le\theta d`$. Use parameters μ and λ with $`0<\lambda\ll\mu\ll1`$, both fixed: stop at residual degree below μA, and absorb satellites with at least λd core neighbors. The proof of that reduction is unchanged with θ in place of 1/10. Each core misses only O(1) pivot neighbors, each block adds O(1) satellites, and each extracted vertex has only O(1) later neighbors. Every vertex has at most $`\lambda A+O(1)`$ earlier neighbors, counted collectively. Constants may depend on C,τ,μ,λ.

If $`d\ge(1-\tau/2)A`$, each core vertex has residual degree at least $`d-\theta d>(1-\tau)A`$ for sufficiently large A. No moderate-degree vertex is in such a core. Since each extraction uses $`\Omega(A)`$ vertices and adds O(1) satellites, such early extractions use only $`O(n/A)`$ moderate-degree satellites. Thus at least $`\gamma n/2`$ moderate vertices lie in later blocks or in the final leftover. Later blocks have order at most $`(1-\tau/2)A+O(1)`$. Group the leftover into pieces of order $`\lfloor(1-\tau/2)A\rfloor`$, with at most one smaller terminal piece; treat this terminal piece as special only if it is smaller than half the regular leftover size. The entire process thus puts at least $`\gamma n/2`$ vertices in pieces of order at most $`(1-\tau/3)A`$ for large A. Every other piece has size at most A+O(1), and nonspecial piece orders are at least a fixed positive fraction of A. Apply the same construction to F with scale B.

The source part count therefore exceeds B by at least a fixed positive fraction of B, and the target part count exceeds A by at least a fixed positive fraction of A. Indeed if d₀ vertices are in pieces of order at most $`(1-\tau/3)A`$ and the remaining pieces have order at most A+C₀, then the count is at least $`d_0/[(1-\tau/3)A]+(n-d_0)/(A+C_0)`$. Use $`d_0\ge\gamma n/2`$ and $`n=AB-1`$. Removing at most one special part does not affect either positive fraction.

## A robust simple-grid interval margin

Let the regular source count be P and its size bounds be $`[m,M]`$, and the regular target count Q and bounds $`[l,N]`$. Thus $`M=A+O(1),N=B+O(1)`$ may be chosen as upper bounds, $`m,l`$ are positive cap fractions, and each special part is kept separate, regardless of the lower bound chosen for regular parts. Its order is strictly below the corresponding upper bound M or N. Forbid the single special-row/special-column cell if both exist.

The [interval grid calculation](https://github.com/1337isnot1337/solved-conjectures/blob/4ad32c9de20c9b480bc37907806bce24561fd7c0/research/bec-interval-simple-grid-surplus-counts.md) extends as follows. An upper bound on k-row demand is

~~~math
H(k)=\min\{kM,\ n-m(P-k)_+\}.
~~~

On integers $`k\ge1`$ a guaranteed column capacity is $`G(k)=\sum_{j\ {\rm regular}}\min(k,\beta_j)+\min(k-1,t)`$, where t is the special target order, zero if absent. This even accounts for the missing cell. G is concave for real $`k\ge1`$. For $`k\le l`$ the regular columns alone give $`kQ\ge kM`$. At $`k=P\ge N`$, $`G(k)=n`$, since $`t<l\le N`$. Thus it remains only to check the crossing $`k_0=(n-Pm)/(M-m)`$ when $`l\le k_0\le N`$. The other endpoints and the case $`k\ge P`$ are automatic.

As before let $`r=P-N`$, $`s=Q-M`$ and $`\sigma=MN-n`$. The convex secant bound on regular columns gives deficit at most $`\frac{n-Ql}{N-l}(N-k_0)`$, where using n rather than n−t weakens the bound harmlessly. The special column contributes deficit at most $`N-k_0`$, since t is an integer strictly below N. The same affine-crossing algebra therefore shows that a sufficient cut condition is

~~~math
(rm+\sigma)\bigl(sl+\sigma-(N-l)\bigr)\ge (M-m)(N-l)\sigma.
~~~

Here $`r=\Omega(B)`$ and $`s=\Omega(A)`$, while $`\sigma=O(A+B)`$ and both lower part bounds are positive cap fractions. The left side is Ω of $`A^2B^2`$ and the right side is O of $`AB(A+B)`$, so the condition holds as both caps grow, regardless of their ratio. The integral grid realization follows.

## Pack despite the special remainder

Pin every special-piece label at its grid positions; these occupy distinct opposite parts. No position is pinned twice because its intersection with the other special piece is forbidden. Permute all other labels independently in their own parts. The [pinned remainder audit](https://github.com/1337isnot1337/solved-conjectures/blob/7bf040c883a1167abdf466c1b141a5d96bf63069/research/bec-near-clique-recognition-low-degree.md) applies in its weighted form:

- For any label, earlier exterior neighbors have total free weight $`O(\lambda/\mu)+o(1)`$, since each regular extracted piece has order at least $`\mu A/2`$ on H or $`\mu B/2`$ on F. A vertex in an extracted piece has only O(1) later neighbors. A leftover vertex has at most μA or μB residual neighbors, and their regular parts have order at least A/4 or B/4. Hence total exterior free weight is $`O(\lambda/\mu+\mu)+o(1)`$.
- A free label's special neighbors number O(1) if it was extracted, and at most μA or μB if it is a regular leftover label. Dividing by its free pool size gives $`O(\mu)+o(1)`$ for its unary pinned-column bans. At a fixed free position the one possible opposite-carrier pin has small exterior free weight into that regular piece by the first bound.
- Internal–internal conflicts are excluded by simplicity. After unary bans a mixed internal/exterior event needs two free endpoints on the exterior edge. If both edges are exterior, the other position cannot carry two pins, and each original part contains at most one opposite pin. The anchored weight charge is therefore small using the exterior free sums in the first bound.

Choose μ small, then λ sufficiently smaller. The resulting lopsided canonical-injection bound is arbitrarily small, so packing follows. The theorem imposes no restriction on how many degree values occur between the moderate and maximum thresholds.

**Sources and limits.** The conjecture is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. The cut argument uses classical bipartite degree realization, and the random step uses [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). See [Kim–Liu](https://arxiv.org/abs/2612.10346) for general asymptotic and bounded-cap exact packing. The missing-neighborhood-pair and positive-fraction moderate-degree hypotheses are both genuine restrictions. A targeted primary-source check did not establish priority.
