# Row-specific safe positions for marked BEC attachments

**Status:** Structural partial at the Bollobás–Eldridge–Catlin threshold. Written self-audit only; no independent review, Lean certification, unrestricted resolution, or priority claim.

Use the [safe-half theorem](https://github.com/1337isnot1337/solved-conjectures/blob/ca0eef1321e151cbf2543f0701f5b1d22c373400/research/bec-marked-slots-split-core.md) with the same light-edge restrictions. Replace its two conditions on marked booked slots as follows. Each marked slot has at most $\lfloor w/2\rfloor$ neighbors in any one core cluster, and at most $p/128$ marked slots have neighbors in any one core cluster. Their neighborhoods may cover an entire cluster. Let P count the unordered pairs of distinct marked slots that both touch some common core cluster, counted once per pair, and let $\lambda$ bound the common-neighbor count of any two distinct red vertices (zero when all such counts vanish).

Let the ordinary buffer size be Q, and suppose the integer $r=\lambda P$ is below Q. Define $\mu'=s(Q-r)/(Lw+Q-r)$ and use the usual reserve-width lower bound with this value. In the final buffer-load inequality keep the original Q, a, b and D, and replace T by
~~~math
T'=\min\{s,r+\lceil\mu'+10\sqrt{\mu'\log s}\rceil\}.
~~~
Under these conditions the graphs pack.

## Reserve only the red overlap

As before, fix the good light booking by randomizing the bijections from the equitable subsets, so all light red rows are good into every cluster. For every pair of marked blue slots counted by P, take the common red neighbors of their two booked preimages. Their union outside the booked subsets has size at most r. Put this union in the reserve, padding it to r with any unbooked red vertices. Sample the rest of the reserve and create the frugal independent core classes on the residual population as in the forced-reserve theorem. The width is now $\mu'$, since the r padded vertices are excluded from the random sample. For each vertex, including fixed preimages and forced reserve members, the random part of its reserve-neighbor count obeys the usual hypergeometric upper bound with mean at most $\mu'$. The forced part contributes at most r, and the total is at most s, giving T' by the same union bound.

No remaining red vertex has two booked marked neighbors that touch a single core cluster. In whatever cluster C receives its red class, each red row therefore has either no restriction from marked slots, or at least $\lceil w/2\rceil$ allowed blue slots. At most $(p/128)(5s/p)=5s/128$ red rows of a class can have any marked restriction for the paired cluster, by frugality. Call them tagged. There is a locally legal bijection: greedily place the tagged rows in their respective lists, then match the unrestricted rows to the unfilled slots.

## Conditional estimate by switching

Fix a layout that bounds the original unrestricted core-core endpoint loads by $1/96$. The single-assignment light loads are at most $1/256$ as in the safe-half theorem. In each core cluster now use the uniform distribution over its bijections respecting the row-specific marked lists, independently between clusters.

Use as bad events the remaining possible one-assignment light collisions and two-assignment core-core collisions. For either kind, an event specifies at most one row-slot assignment in each cluster it touches: a red edge cannot have both vertices inside one independent red class. Join two events if they share any red row or any blue slot. For an event A, impose avoidance of any collection of its nonneighbors, and consider a legal bijection satisfying these avoidance conditions and A. For each assignment $x\mapsto y$ in A, swap the images of x and the current red preimage of a slot $y'$ such that $y'$ is allowed for x and its preimage is untagged. There are at least
~~~math
w/2-5s/128\ge(43/96)w\ge4w/9
~~~
choices in each named cluster, using $w\ge3s/4$. The identity choice, if available, is harmless. Each swap respects the marked lists, since the other row is unrestricted. Any changed assignment involves x or y, so no event avoiding all endpoints of A can be newly created. The choices in different named clusters can be made simultaneously.

Given an output, the old permutation is determined by swapping back x and the output preimage of y in each named cluster. The chosen $y'$ is the output image of x. Thus the map from (input, choices) to outputs is injective. With $\ell$ named assignments, this proves the upper bound $(9/(4w))^\ell$ on the conditional probability of A under avoidance of any collection of its nonneighbors, whenever the conditioning event has positive probability.

These bounds replace the unconditional event probabilities in the [asymmetric lopsided local lemma](https://doi.org/10.37236/981). The resulting sum at each endpoint is at most
~~~math
\frac{(9/4)^2}{96}+\frac{9/4}{256}=\frac{63}{1024}<\frac1{16}.
~~~
Use weights twice the conditional upper bounds: for any event, the sum of neighboring weights is at most one half, as an event has at most four endpoints. This gives a core placement avoiding every remaining bad event. Now pack the entire buffer by the old argument using T', without restrictions on the images of forced reserve members. All collisions are accounted for.

## Equality example with no common safe slot

Let $s=q+1$ for growing odd primes q, take $L=s+2$, and choose h even, asymptotic to a sufficiently large fixed multiple of $\sqrt{s}\log s$. Use the [safe-half construction](https://github.com/1337isnot1337/solved-conjectures/blob/ca0eef1321e151cbf2543f0701f5b1d22c373400/research/bec-marked-slots-split-core.md#example-beyond-the-forced-reserve-capacity-test) with the number m of booked cliques rounded down to an even integer. Here $w=s-h$ is even. Pair the marked slots; instead of sending stars of order $w/2$ into distinct clusters for each slot, send each pair into its own cluster with the two neighborhoods being complementary halves. The degrees stay as before and P is exactly $m/2$. Use the nonisolated sparse cycle-power buffer, with no buffer attachments.

For a red example, take the graph on the one-dimensional subspaces of $\mathbb F_q^3$ in which two distinct lines are adjacent if orthogonal for the standard dot product. Any two distinct lines have only one possible common neighbor, since their orthogonal hyperplanes intersect in a unique line. Each line has at most $q+1$ neighbors, with equality for the line spanned by $(1,0,0)$ because it is not orthogonal to itself. Pad the graph from $q^2+q+1$ vertices to Ls with isolated red vertices. Here $\lambda=1$ and the degree product is exactly $Ls+1$.

The rounded sizes give $Q\sim sh/4$, $r=m/2\sim3h/4$, and $\mu'\sim h/4$, so $T'\sim h$. With blue buffer degree at most $s/1000$, the limiting buffer-load upper bound is $4/1000$. The width bound holds for sufficiently large fixed implicit constant in h. Every marked cluster has no slot at all avoiding both marked neighborhoods. The earlier common-safe-half hypothesis fails, and so do the earlier tests requiring $ms<Q$ or isolated blue vertices. These are comparisons for the prescribed decompositions only.

## Audit and attribution

Checked the overlap union counts, the availability of the restricted probability space, injectivity of the swap count under arbitrary nonneighbor avoidance, and the conditional probability budgets. The use of switching is in the spirit of Lu and Székely; the switching estimate above is proved explicitly rather than invoking unconditional canonical event probabilities for restricted permutations. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) and [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) supply fixed-degree comparisons; Kim–Liu give the general fixed-slack asymptotic result. A written proof of Kun's announced exact large-order bound remains unverified. The supplied smooth core, light edges, local marked degree and overlap budget remain genuine restrictions.
