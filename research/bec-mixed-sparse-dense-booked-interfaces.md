# Combining sparse and dense unmarked interfaces in BEC booking

**Status:** Exact-threshold structural partial. Direct written self-audit only, no independent review, Lean certification, unrestricted resolution, or priority claim.

Keep the common hypotheses of the [growing-degree](https://github.com/1337isnot1337/solved-conjectures/blob/9d186ea56737748c56affdd5c81887c275673f6a/research/bec-growing-unmarked-booked-degree.md) and [quadratic-interface](https://github.com/1337isnot1337/solved-conjectures/blob/856e92825cb35830c9a840fd6eae7ed0c4e695a8/research/bec-quadratic-unmarked-clique-interfaces.md) variants for booked blue cliques, except for their exclusive unmarked-interface conditions and pruning amounts. In particular keep at least $s/3$ unmarked slots per booked clique, the tighter light condition, and all marked and buffer tests. Designate each inter-clique interface of unmarked slots as sparse or dense. The designations concern clique pairs, not individual edges.

For sparse interfaces fix a constant $k_S\ge1$ and put $\delta_S=1/(100000k_S\log s)$. In their quotient require maximum degree at most $\delta_S s/1024$. Require at most $s/2048$ edges per sparse interface, and for each unmarked slot at most $k_S$ neighbors in one sparse neighbor clique and at most $s/16384$ over all sparse neighbor cliques.

For dense interfaces let q be a positive integer bound on their quotient maximum degree and put $\delta_D=256q/s$. Every unmarked slot may have at most $s/(2^{20}q^2)$ neighbors in any one dense neighbor clique. Write $M_{AD}$ for the number of unmarked blue edges on a dense interface from A to D and define
```math
F_A=\left\lceil2048q\delta_D\sum_{D\ {\rm dense\ neighbor\ of}\ A} M_{AD}\right\rceil.
```
Require the filler capacity $|A|+H_A+F_A\le s+1$, where $H_A$ is the foreign-mark charge. A clique with only sparse interfaces pays no new filler charge. Then the graphs pack against arbitrary red of maximum degree at most s.

## One random layout, two thresholds

Take the s disjoint independent prospective filler pools of size $s+1$. In a uniform layout onto the booked quotient padded to order s, forbid a sparse quotient edge from receiving a red pool pair with at least $\delta_S s^2$ red edges. Forbid a dense quotient edge from receiving a red pool pair with at least $\delta_D s^2$ red edges. For a threshold $\delta_i$, the corresponding heavy red graph has degree at most $2/\delta_i$. The canonical two-assignment event loads for each of the two prohibitions are bounded by $2\Delta_i/(\delta_i(s-1))$, where $\Delta_i$ is the appropriate blue quotient degree bound. Thus at any row or column their joint load is at most
```math
\frac{2s}{1024(s-1)}+\frac{2s}{256(s-1)}<1/64
```
for large s. Both families can be avoided together by the canonical local lemma. Under this conditioning, every canonical specification of $\ell$ assignments has probability inflated by at most $\exp(\ell/8)$ by the [conditional estimate](https://github.com/1337isnot1337/solved-conjectures/blob/71db76b14ba3254b21543679a7315a11f7770575/research/bec-unmarked-booked-interfaces.md#preserve-the-light-row-bound-after-conditioning).

For a candidate pair comprising a blue unmarked slot and a red source pool, use the [growing-degree moment argument](https://github.com/1337isnot1337/solved-conjectures/blob/9d186ea56737748c56affdd5c81887c275673f6a/research/bec-growing-unmarked-booked-degree.md#obtain-a-light-layout-simultaneously) on sparse neighbors only. Its red coefficients have maximum $\delta_S$ after dropping sparse-heavy pairs; blue weights are at most $k_S$ with mean at most $1/16384$. With parameter $100000\log s$, the conditional tail at $1/2048$ is below $s^{-30}$, since $100000(1/2048-e^{1/8}(e-1)/16384)>30$. Simultaneously choose a layout satisfying the resulting weighted sums for all slot/pool pairs. No dropped red pair occurs along a sparse interface, and the certified sums do not condition on where the candidate source pool lands. The resulting sparse column load is at most $9(1+1/s)/2048$, even after subsetting the filler pools.

## Prune only on dense interfaces

Choose the marked preimages as before. For each dense neighbor D of A, drop from A's prospective filler pool any row with more than $s^2/(2048q M_{AD})$ red neighbors in the full prospective pool of D. Their number is at most $2048q\delta_D M_{AD}$ because that red pool pair has fewer than $\delta_D s^2$ edges. The union fits in $F_A$, leaving enough exact fillers after also removing those banned by marks.

Under independent uniform filler bijections, sparse interfaces contribute at most $9/2048$ probability at any red row by their per-interface edge cap and the total red degree bound. For each dense interface the pruned row bound contributes at most $9/(2048q)$, hence dense interfaces contribute at most another $9/2048$ in total. For a blue column, the dense contribution is at most
```math
9q\,\frac{s}{2^{20}q^2}\delta_D=9/4096.
```
Together with the sparse column load, all endpoint loads are below $1/64$. Consequently the [light-preserving filler packing](https://github.com/1337isnot1337/solved-conjectures/blob/71db76b14ba3254b21543679a7315a11f7770575/research/bec-unmarked-booked-interfaces.md#preserve-the-light-row-bound-after-conditioning) applies. It yields both the unmarked-interface packing and the light row bounds for the later core step. Marked, core and reserve placement results remain unchanged.

## Equality with both interface regimes

Use the [growing sparse-star example](https://github.com/1337isnot1337/solved-conjectures/blob/9d186ea56737748c56affdd5c81887c275673f6a/research/bec-growing-unmarked-booked-degree.md#equality-with-growing-unmarked-degree) with $h\sim s/8$. Take two additional booked cliques of order $s-t+1$ from the blue buffer, where $t=\lfloor s/2^{24}\rfloor$. Give them no marks and connect two sets of t unmarked slots across that pair by a complete bipartite interface. This is the only dense interface, with $q=1$. Its incident slots have total blue degree s. Each new clique has $F_A=\lceil (524288/s)t^2\rceil$, below t for large s, within the capacity from the reduction in clique order. The original sparse star satisfies the new bounds for $k_S=1$. The total booked clique count remains below $s/8$. The buffer loses only order s slots, so its width and load estimates stay valid, and the red maximum degree s again gives product $Ls+1$.

The prescribed unmarked quotient now has order-$`s/\log s`$ maximum degree and one quadratic interface. The uniform sparse-interface bound fails on the quadratic edge count. The uniform dense-interface theorem's $2^{22}q^3k<s$ test fails when q and k must simultaneously cover the entire quotient and the quadratic interface. This tests the specified booking, not alternate decompositions.

## Audit and source comparison

Checked the simultaneous sparse and dense layout constraints, the independent use of these constraints in the two column counts, the pruning of each row against full pools, and the stage at which each conditional moment is taken. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) and [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) cover fixed actual degree; Kim–Liu also prove general fixed-slack packing. A written proof of Kun's exact large-order announcement remains unverified. The supplied smooth core and the distinct sparse and dense budgets remain substantive restrictions.
