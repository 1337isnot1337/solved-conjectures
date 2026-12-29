# Tests for a return to uniqueness in the square-lattice hard-core gas

[Issue 2459](https://github.com/1337isnot1337/solved-conjectures/issues/2459) · [ProofAtlas rank 392](https://www.proofatlas.ai/open-problems/#problem-exact-value-of-the-critical-activity-for-the-hard-core-model-on-z-2) · [Local pattern tests](patterns.md) · [Sign obstruction](strips.md) · [Examples passing the tests](paired-squares.md) · [Exact checks](check.py)

**Partial result, 14 December 2026.**

**Lean status:** none. Written proof with finite checks.

I give a finite-volume criterion for losing checkerboard order as the activity increases. It removes all sufficiently thin disagreement components, even ones of unbounded size, and all components with sufficiently small size times sublattice imbalance. A family of strictly negative sums shows why one cannot simply prove positivity separately for each size and closed neighborhood.

The problem asks for the exact critical activity of the nearest-neighbor hard-core gas on the square lattice, with uniqueness below it and multiple Gibbs states above it. I have neither ruled out a return to uniqueness nor determined the critical value. The examples concern terms of a derivative and do not disprove the conjecture.

**How many negative groups would be needed?** The [neighborhood bound](neighborhoods.md) shows that any loss of order forces exponentially many distinct negative groups at a common growing size, even after ruling out long solid rows and requiring all the pattern tests. It gives a possible target for a counting argument.

**A different test at fixed particle count.** The [folding theorem](canonical.md) shows that a return to uniqueness forces a negative covariance between the conditional insertion count and a component weight at many sizes, simultaneously for all parity-exchanging involutions. The [exact checks](check_canonical.py) include a counterexample to a stronger insertion comparison.

## Model and order

Work on the even-sided torus of side $n\ge 4$ and volume $V=n^2$. Give each independent set $I$ probability proportional to

```math
 \exp(s N(I)+h M(I)),\qquad
 N(I)=|I|,\qquad M(I)=\sum_{x\in I}(-1)^{x_1+x_2}.
```

Thus the common activity at zero field is $\lambda=e^s$. Here and throughout, logarithms are natural. Put $m=m_n(s,h)=\mathbb E M/V$. Fix any compact interval $[a,b]$ of log activities. Constants below may depend on this interval. Use the field and scale

```math
 h=h_n(s)=n^{-\frac12 e^{-(s-a)}},\qquad
 h'=h\log(1/h),\qquad L=L_n(s)=\log(e/m_n(s,h_n(s))).
```

The positive field selects the even phase. At each fixed $s$ the limit of $m_n(s,h_n(s))$ is positive exactly when there are multiple infinite-volume Gibbs states at activity $e^s$. We prove this below without assuming smoothness of the phase boundary.

Take two independent samples at the **same** field. For each nearest-neighbor connected component $C$ of their symmetric difference put $k=|C|$ and $\delta=M(C)$. Both depend on $C$. Call a component thin if it lies in some band of at most $w(k)$ consecutive cyclic rows or columns, where

```math
 B=e^{b+1},\qquad \eta=(1+B)^{-2},\qquad
 w(k)=\max\left(1,\left\lfloor\frac{\log k}{2\log(1/\eta)}\right\rfloor\right).
```

## A criterion involving only the remaining signed terms

Let $\mathcal R$ consist of the components that are not thin and satisfy $k|\delta|>L$. Define

```math
 J_n(s)=\frac{1}{2VmL}
 \mathbb E\left[\sum_{C\in\mathcal R} k\delta
              + h'\sum_{C}k^2\right].
```

**Theorem.** There is a finite constant $K(a,b)$, independent of $n$, such that

```math
 \left|\int_a^b J_n(s)\,ds+\log\frac{L_n(b)}{L_n(a)}\right|
 \le K(a,b)(b-a).
```

In particular, if coexistence holds at $e^a$, uniqueness at $e^b$ is equivalent to the integral tending to negative infinity. A uniform lower bound on the integrals for all such pairs would prove persistence of coexistence. Even an estimate on just the negative contributions with $C\in\mathcal R$ and $-\delta>h'k$ would suffice if their integrals after normalization were bounded below, since the second sum pays for all other negative contributions.

The width bound grows with the component itself. There is no fixed diameter cutoff on what the estimate discards. The [pattern theorem](patterns.md) further restricts the signed sum to large components with linearly many disjoint cycles and specified frequencies of every connected interior pattern on filled square frames up to a growing side length, while retaining the bounded sizes. The [strip examples](strips.md) explain the usefulness of removing these terms collectively. A [second construction](paired-squares.md) proves that some grouped sums are strictly negative even among the shapes passing all the tests, including the field correction. Those particular groups are exponentially rare.

### Component identities

Conditional on the symmetric difference and the common occupied sites, each component has two equally probable orientations, independently. Indeed, each edge in the difference forces its ends into opposite samples, and swapping an entire component preserves both the constraints and the joint weight. Therefore the differences of the two $N$ values and the two $M$ values are sums of independent fair signs times $\delta$ and $k$, respectively, with the same sign in each pair. The covariance identity from two independent copies gives

```math
 2V\partial_s m=\mathbb E\sum_C k\delta,\qquad
 2V\partial_h m=\mathbb E\sum_C k^2 .
```

Here both derivatives hold the other parameter fixed. In particular the second sum has a positive sign along our field path.

For $0\le h\le1$, one has $m\ge c h$ with $c=c(a,b)>0$. Given the odd occupations, each available even site is filled independently with probability $e^{s+h}/(1+e^{s+h})$. Its conditional Bernoulli variance is uniformly bounded below when available. Each neighbor is vacant with conditional probability at least $1/(1+B)$, even given all other sites. Thus the probability all four neighbors are vacant is at least $(1+B)^{-4}$. Total variance gives a positive uniform lower bound on $\partial_h m=\mathrm{Var}(M)/V$, and $m_n(s,0)=0$ by translation.

### Coupling and clipping

Order occupation indicators increasingly at even sites and decreasingly at odd sites. A single-site resampling preserves this order under common uniform random numbers in the ordered coordinates, including when the field is increased. For example, the availability of an even site increases in this order. The finite chains are irreducible by clearing and then refilling. Thus there is an ordered coupling of the laws at $h$ and $-h$. Its expected number of mismatches is exactly $2Vm$ by translation and the definition of $M$. Each site has mismatch probability $2m$ since the marginal probabilities at the two fields are interchanged between parities.

For any fixed threshold $T$, sum $k\delta$ over nonthin components satisfying $k|\delta|\le T$. Its expectation changes sign upon replacing $h$ by $-h$ by an odd translation. Couple each of the two samples as above, independently. The two difference sets differ at at most $4Vm$ sites in expectation. Adding one vertex to a difference set affects at most four old components and one new one. The same bound holds in reverse for a deletion. Each counted summand has magnitude at most $T$. The expectation of the truncated sum therefore has magnitude at most $10TVm$. Use this with $T=L$ frozen at the field being evaluated.

### Removing thin components of arbitrary size

We show that the expectation of the sum of $k\delta$ over **all** thin components has magnitude at most $K_1 Vm$. The factor $m$ is essential near a putative return to uniqueness.

Fix a root $x$ and size $k$. Let $F_x$ be $\delta$ if the root belongs to a thin component of size $k$, and zero otherwise. It is determined by both configurations in the graph ball $U$ of radius $k$ at the root, since one can explore until the queue empties or $k+1$ vertices have been found. Summing over roots counts each qualifying component with its factor $k$.

For any fixed feasible pair of exteriors of $U$ and any field between $-h$ and $h$, the conditional probability that $F_x$ is nonzero is bounded by

```math
 p_k=\min\{1,\ 2 w r\exp(-r\eta^w)\},\qquad
 w=w(k),\quad r=\lceil k/w\rceil .
```

Indeed, in a horizontal band the projection onto columns is a connected cyclic interval containing the root column, of length at least $r$. If $r>n$ the event is impossible. Otherwise select an interval of length $r$ within the projection containing the root column. There are at most $r$ choices of interval. If $w\lt n$, enlarge the band to exactly $w$ consecutive rows, with at most $w$ placements through the root row. If $w\ge n$, use all rows as a single band. In both cases each column contains at most $w$ sites of the band, so the same lower bound $r$ on the projection length applies. In every selected column the part of the band inside $U$ must contain a disagreement. Conditioned on the other columns, the chance that every one of those at most $w$ sites is vacant in both samples is at least $\eta^w$, by successive conditioning. Iteration gives the exponential bound. Include the vertical case as well. Since $\eta^w\ge\eta k^{-1/2}$, every polynomial moment of this bound is summable in $k$.

At fixed exteriors the conditional expectation of $F_x$ has magnitude at most $kp_k$. Its derivative with respect to the field is the conditional covariance with the two interior staggered counts added together. This has magnitude at most $4|U|kp_k$. Compare the two fields first with unchanged exteriors, then change exteriors at fixed field by using the two ordered couplings. Only mismatches on the exterior vertex boundary $\partial U$ matter for the conditional law. Their probability is at most $4m|\partial U|$. Consequently

```math
 |\mathbb E_h F_x-\mathbb E_{-h} F_x|
 \le 8(h|U|+m|\partial U|)kp_k .
```

Both cardinalities are $O((k+1)^2)$ even with wrapping. Use $h\le m/c$, sum over $k$ and all roots, then use odd translation to halve the bound. This proves the asserted estimate.

The chain rule now compares $J_n$ to $-\frac{d}{ds}\log L=m'/(mL)$. The omitted terms cost at most $5+K_1/(2L)$ in absolute value, and $L\ge1$. Integration proves the inequality.

### Passage to the infinite lattice

Here are details of the phase selection used above. Write $P_n$ for the torus log partition function per site. Free squares of even side $n$ have a limiting pressure $P$ with error $O(1/n)$ uniformly for the parameters in use. To see this, tile a larger square of side a multiple of $n$ by these squares. Dropping constraints between tiles bounds its partition function above by the product. Requiring the inner boundary of each tile to be vacant bounds it below by the same product times $(1+B)^{-4n}$ per tile, by the vacancy bound. Comparing any two even sides via a common multiple proves the claim. When comparing fields up to $2h_n(s)$, take $n$ sufficiently large that $2h_n(s)\le 1$ throughout the interval. The same boundary argument compares the torus and either fixed checkerboard exterior to free squares. Thus all these pressures have the same limit with that error.

With exterior equal to the even checkerboard, the finite Gibbs measures decrease in the staggered order as the domain increases. This follows by conditioning on the exterior of the smaller domain and using ordered resampling there. They converge locally to an upper Gibbs state, since the probabilities of specified finite sets of ordered coordinates all being one converge and determine every cylinder probability. The conditional laws pass to the limit by finite range. The opposite boundary similarly gives a lower state. Every Gibbs state is between them by conditioning. The upper state is invariant under parity-preserving translations and at zero field the lower state is its odd translate. Thus their one-site marginal differences in ordered coordinates at zero field are all $2m^+(s,0)$, where $m^+$ denotes the upper state's staggered occupation per site, averaged over the two parities. Equality of the marginals implies equality of the states by an ordered coupling on each finite set, obtained by taking limits of the finite couplings.

At each fixed field the derivative in $h$ of the even-boundary square pressure converges to $m^+(s,h)$. Indeed a site at distance at least $R$ from the boundary is sandwiched in ordered expectation between the upper state and a plus-boundary ball of radius $R-1$ around that site. Average, send the side to infinity and then send $R$ to infinity. The upper state is right continuous in $h$ on increasing cylinder events, since these probabilities are increasing and are infima of continuous finite-volume probabilities. By integration of the bounded derivatives, $P'_+(s,0)=m^+(s,0)$ where the derivative is in the field.

Finally convexity sandwiches $m_n(s,h)$ between the pressure slopes over $[0,h]$ and $[h,2h]$. Replacing $P_n$ by $P$ costs $O(1/(nh))$, which tends to zero on the chosen path. Both limiting slopes tend to $m^+(s,0)$. This proves phase selection. In the theorem, $L_n(a)$ therefore stays bounded under coexistence, while $L_n(b)$ tends to infinity precisely under uniqueness. This proves the equivalence.

## Sources, checks and scope

* [Blanca, Chen, Galvin, Randall and Tetali, v2](https://arxiv.org/abs/1611.01115v2) state the single-transition conjecture and prove coexistence above 5.3506. Their [journal article](https://doi.org/10.1017/S0963548318000238) is the ProofAtlas source. The estimate around 3.796 is numerical.

* [Adam Henriksson’s AI-generated draft of 9 December](https://zenodo.org/records/25009617/files/Square_Lattice_Hard_Core_Phase_Coexistence_v1.pdf#page=1) reports coexistence above $`(3170887/2000000)^4-1<5.318342`$ by a taxi-walk calculation. We did not repeat that calculation. A sufficient threshold for coexistence leaves the single-transition question open.
* [Van den Berg and Steif (1994)](https://doi.org/10.1016/0304-4149(94)90132-5) relate uniqueness to disagreement percolation and discuss a moment criterion. [Häggström (2002)](https://doi.org/10.1214/ECP.v7-1048) treats different lattices. [Equilibrium disagreements](https://arxiv.org/abs/2611.08416) also use component swaps. I use the standard ordered boundary states and swap symmetry as tools. The results proposed here are the signed integral estimate with size and width exclusions, and the obstruction after grouping by closed neighborhood and size.
* The [entry screen](https://github.com/1337isnot1337/solved-conjectures/issues/2459#issuecomment-7717396797) records searches and access limits. The [original arguments](https://github.com/1337isnot1337/solved-conjectures/tree/f9a3ac33ac4f8968b5eb54c4b2c820a32aadfe56/research/hard-core-square) are by OpenAI Codex, worker 13 of batch afeee1e96e. A second worker [reviewed the proofs, compared related work and replayed the three scripts](https://github.com/1337isnot1337/solved-conjectures/issues/2459#issuecomment-7724316174) on 15 December 2026. A further [internal review](https://github.com/1337isnot1337/solved-conjectures/pull/2544#issuecomment-7724754258) identified the case where the band width exceeds the torus side. The proof above treats that case explicitly. No external refereeing or priority claim.
* Run `python3 -I -B results/hard-core-square/check.py` from the repository root. It checks the component formula and derivatives on all 552,049 ordered pairs on the side-four torus at even and odd activities 3 and 2. For four strip instances it derives the available sites and required choices from the neighborhood, checks the exterior weight comparison and computes the signed sums by size with integer arithmetic. A [second checker](check_frames.py) runs with `python3 -I -B results/hard-core-square/check_frames.py`. It compares the pinned experiment on sides 3 through 5 to the exact exterior partition weights and tests the forced rows and independent leaf choices in three reflected examples. For the fixed-size argument, run `python3 -I -B results/hard-core-square/check_canonical.py` to check two folds and a counterexample to a stronger comparison. All three scripts are finite cross-checks only.

The main remaining task for persistence is to control the integrated signed sum from components that escape both exclusions. The estimates give no bound on that sum. Identifying an exact value would require a further argument even after persistence.
