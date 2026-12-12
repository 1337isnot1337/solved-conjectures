# Choosing repeated magnitudes on the two banks of every minimum cyclic cut

In a cubic nowhere-zero five-flow, the repeated outward value at a vertex has magnitude one or two. Fix any attained currents on specified physical edges. There is a polynomial procedure for choosing the remaining currents so that a region whose vertices all have one undesired repeated magnitude has order at most quadratic in its boundary size. In a smallest counterexample whose cyclic edge connectivity is smaller than its girth, every private boundary word at any edge has one extension in which both repeated magnitudes occur in both banks of every minimum cyclic cut. The guaranteed number of sites of each magnitude in each bank grows exponentially with the girth.

## Shifting the actual currents

Work on a finite simple cubic graph with a conserved modular current $`f`$. Allow zero edges provided that their endpoints are excluded from the sites to be changed. Each remaining site has a triple of outward values $`(x,x,-2x)`$ up to permutation. At each such site specify a preferred magnitude, independently either one or two. Some physical edges may be protected, in which case their current must remain fixed. The procedure can be confined to any specified set of sites, changing only edges whose ends belong to that set.

First consider sites with repeated magnitude two that prefer magnitude one. Call these sites $`U`$, restricting to the permitted set. Call an edge heavy when it has magnitude two. A site in $`U`$ has two heavy incidences, both with the same outward value, and one light incidence. Give the site sign plus or minus according as its repeated outward value is $`+2`$ or $`-2`$. Every edge joining two sites of $`U`$ joins opposite signs: this follows from negation of the two outward values, whether that edge is light or heavy.

Inside $`U`$ retain only unprotected edges. If the heavy subgraph contains a cycle, its signed currents alternate between $`+2,-2`$ in cyclic order. Shifting by one changes them to $`-2,-1`$. Every cycle site now has repeated magnitude one. Recompute the class after a change.

When there is no heavy cycle, the heavy subgraph partitions $`U`$ into paths, including isolated sites. Contract these paths. Direct every internal light edge from its minus site to its plus site. A directed cycle in this quotient, including a loop or a two-edge cycle, lifts to a simple physical cycle. At each visited path it enters a plus site and leaves a minus site, traversing a heavy segment of odd length $`2r_i+1`$. Different visited paths are disjoint. The signed currents on the segment are $`+2,-2,\ldots,+2`$, and the light arc to the next segment has current $`-1`$.

If some $`r_i>0`$, shift the whole cycle by $`-1`$. Each segment together with its following light arc then has $`r_i+1`$ heavy edges instead of $`2r_i+1`$. If all $`r_i=0`$, shift by $`+2`$, which gives only light edges on the cycle. In both cases the number of heavy edges drops and every changed incidence was at a site of $`U`$. The heavy incidence count at any cubic site is one plus the indicator that its repeated magnitude is two. Thus at least one site acquires its preferred magnitude, and no site loses its preference. All edges off the cycle retain their physical currents.

Apply the same operations to sites of repeated magnitude one preferring two by multiplying the current by two before the search and dividing afterward. The protected values in the final current are unchanged. Search both classes until neither operation is available. Each successful shift increases the number of agreements, so there are at most as many shifts as vertices. Heavy paths, their quotient and a directed cycle can be found by graph searches. This chooses an actual extension starting from any given row, including a row with some fixed zeros. [Alternating switches with repeated values fixed](MATCHING-SWITCHES-AND-THE-TWO-WIRES-OF-A-SMOOTHING.md) allow other changes.

## A quadratic bound for every region of undesired sites

Let $`W`$ be any nonempty subset of one of the two undesired classes in the final current. Define
```math
 b=|\delta(W)|+2|\{\text{protected edges with both ends in }W\}|.
```
Take the graph induced on $`W`$ and remove its protected edges. Thus $`b`$ counts its missing incidences relative to ambient degree three. Interchange the scales in this proof if necessary so the repeated magnitude on $`W`$ is two. The heavy paths in $`W`$ are pieces of the paths in the final class. Their directed light quotient is still acyclic: a directed cycle in the smaller quotient would project to a directed closed walk in the original quotient, with at least one light edge.

Suppose there are $`p`$ path pieces and $`\ell`$ missing light incidences. Each path has two missing heavy incidences, counting both at an isolated site, so $`b=2p+\ell`$. On path $`i`$ the plus and minus site counts differ by at most one. Consequently its outdegree minus indegree in the light quotient has absolute value at most $`1+\ell_i`$, where $`\ell_i`$ counts its missing light incidences. Its directed unit edges decompose into at most $`(p+\ell)/2`$ paths. At each site pair incoming and outgoing edges as far as possible. Acyclicity leaves only paths, and their number is half the sum of the absolute imbalances. Each has at most $`p-1`$ edges. Every site of $`W`$ has one light incidence. It follows that
```math
 |W|\le (p+\ell)(p-1)+\ell=p(b-p-1)
             \le \left\lfloor\frac{(b-1)^2}{4}\right\rfloor .
```
For a region $`S`$ of regular sites with a common preferred magnitude, let $`k`$ be its number of sites attaining that magnitude. If $`W=S`$ minus those $`k`$ sites is nonempty and the procedure was allowed on $`S`$, substitute $`|W|=|S|-k`$ and $`b\le|\delta(S)|+3k+2|E_{\rm protected}(S)|`$. Thus regions of bounded boundary and increasing order must attain the preferred magnitude at increasingly many sites, simultaneously for either prescribed preference.

If all sites of a fixed physical region $`W`$ have one magnitude in every extension of prescribed edge values, choose their opposite preference. The same quadratic bound holds for that fixed region across the whole family of starting rows.

## A cyclic region needs at least its girth in boundary incidences

If the original subgraph induced by $`W`$ has a cycle of shortest length $`g`$, then $`b\ge g`$. Its edges connect opposite signs, including protected edges, so $`g=2h`$ is even. Suppose $`b<g`$. If removing protected edges leaves a forest, $`|W|\le b-2`$ by degree counting, contrary to the original cycle. Otherwise take a cyclic component after removal and prune its leaves. It retains a cycle, and its number of missing incidences does not increase: removing a leaf exposes one incidence and discards two. Denote the resulting order and boundary by $`s,b'`$, where $`b'\le b`$. The quadratic bound applies on this vertex set since any protected internal edge still counts as two missing incidences. In particular $`s\le(h-1)^2`$.

If the pruned connected graph is unicyclic then $`b'=s\ge g`$. Otherwise it contains two edge-disjoint cycles possibly joined by a path, or a theta with three internally disjoint paths. In the latter case their pairwise length sums are at least $`g`$, and in either case $`s\ge3g/2-1`$. Its average degree $`3-b'/s`$ is therefore greater than $`7/3`$. The irregular Moore bound for minimum degree at least two and girth at least $`2h`$ gives
```math
 s\ge 2\sum_{j=0}^{h-1}(4/3)^j
   =6((4/3)^h-1)>(h-1)^2 .
```
For the strict inequality one can check $`2\le h\le6`$ directly. From $`h=6`$ onward the difference of the two sides is increasing, since $`2(4/3)^h>2h-1`$ there and the left side of this last inequality grows by more than two per step. [Alon, Hoory and Linial, Theorem 1](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf).

## Hitting the improving circuits in a supplied row

Before any optimization, suppose $`S`$ is a regular region of one repeated magnitude, with $`b`$ missing incidences counting protected internal edges twice. Consider the physical improving cycles above for the opposite preference. If a set $`T`$ of $`k`$ sites meets them all, there is no eligible heavy cycle or directed quotient cycle in $`S-T`$. Indeed either one there would give a physical improving cycle avoiding $`T`$ in the original row. The structural bound applies to this restricted graph without taking any step. Whenever $`S-T`$ is nonempty this gives
```math
                       |S|\le k+(b+3k-1)^2/4 .
```
Every maximal family of vertex-disjoint improving cycles covers such a hitting set. Its shifts on different circuits can be made independently in the starting row. For a growing homogeneous region of bounded boundary, the number of sites in the union of such a family is at least of order $`\sqrt{|S|}`$.

## Sizes of cyclic shores narrower than the girth

Write $`g`$ for the girth of a cubic graph, $`g\ge12`$, and $`p`$ for its cyclic edge connectivity. Suppose $`p<g`$. Every shore of a minimum cyclic cut is connected since a cyclic component of a disconnected bank would have smaller width. Prune the leaf sites in a shore. Its remaining core is connected, still cyclic, and its effective boundary does not increase. Write $`s`$ for the pruned order. A unicyclic core would be a cycle with boundary $`s\ge g`$, so the core contains a bicycle and $`s\ge3g/2-1`$. Consequently its average degree $`d`$ is at least $`3-p/s>7/3`$.

Put $`h=\lfloor g/2\rfloor\ge6`$. For even girth at least $`2h`$, and also for greater odd girth, use the irregular Moore lower bound $`s\ge2\sum_{j=0}^{h-1}(d-1)^j`$. Starting from $`d>7/3`$ and using $`p\le2h`$ gives successively $`s>2p,3p,5p`$ and $`d>5/2,8/3,14/5`$. The three inequalities needed for these steps are
```math
 6((4/3)^h-1)>4h,\qquad
 4((3/2)^h-1)>6h,\qquad
 3((5/3)^h-1)>10h.
```
They hold at six and their successive increments exceed those of the linear bounds thereafter. Thus
```math
                 s>\tfrac52((9/5)^h-1).
```
In particular $`d-1\ge2-O(h(9/5)^{-h})`$ uniformly in $`p`$. Substituting this again in the Moore sum gives $`s\ge(2-o(1))2^h`$ as $`h`$ grows. Indeed all powers up to $`h-1`$ are then at least $`(1-o(1))2^j`$ uniformly in $`j`$.

For $`h\ge7`$ the displayed lower bound on $`s`$ exceeds $`3+(h+4)^2`$, hence exceeds $`3+(p+8)^2/4`$. The first inequality holds at seven and the difference increases since $`2(9/5)^h>2h+9`$. At $`g=13`$ the odd Moore bound gives $`s>1+\tfrac72((9/5)^6-1)>103`$, which suffices for $`p\le12`$. At $`g=12`$ one has $`s>82`$ from the same even-girth bound, and $`p\le11`$ gives $`d-1>13/7`$. Then $`s>2\sum_{j=0}^5(13/7)^j>3+19^2/4`$. Therefore every original minimum cut bank has order greater than $`3+(p+8)^2/4`$ for every $`p<g`$. This also exceeds $`4p-4`$. By the [uncrossing theorem for minimum cyclic shores](PRESERVING-THE-MINIMUM-CYCLIC-CUTS-OF-NEAR-FIVE-CORES.md#minimum-shores-that-no-other-minimum-cut-divides), inclusion-minimal banks, called atoms, are disjoint and each bank of every minimum cyclic cut contains one. This argument uses no upper cutoff on $`p`$.

## One private row meeting all minimum cuts

Let $`G`$ be a smallest cubic nonflow with $`p<g`$. Fix an arbitrary physical edge $`e=uv`$ and any nonzero $`x,y`$. Start with the [attained private flow](PLATEAU-COMPONENTS.md#alternative-cubic-splittings-give-exact-five-snarks) whose only zero is $`e`$ and whose ordered outward socket pairs at $`u,v`$ are $`(x,-x)`$ and $`(y,-y)`$. Here $`g\ge12`$ by the [minimum-counterexample girth theorem](README.md#target-and-sources).

Work separately inside each atom of order $`a`$, changing no edge outside it or incident to $`u,v`$. If it already contains regular sites of both types, its row can stand. Otherwise freeze a regular site of the common type by omitting it from the permitted sites, and prefer the other type on the remaining regular sites. Were the final atom still homogeneous on its regular sites, the undesired set would have at least $`a-3`$ sites and boundary at most $`p+9`$. The quadratic bound contradicts $`a>3+(p+8)^2/4`$. Operations in distinct atoms use disjoint sites and keep every crossing edge fixed. Thus one private row has both types in both banks of all minimum cuts, while preserving the original prescribed socket values and zero.

More quantitatively, each atom can simultaneously receive at least
```math
 k(a)=\max\!\left(1,\left\lfloor(2\sqrt{a}-p-4)/6\right\rfloor\right)
```
regular sites of each type. For the assertion beyond one, abbreviate $`k=k(a)`$. If the atom needs modification, freeze $`k`$ of its majority type and prefer the other type throughout its remaining regular sites. Such sites exist since $`2k\le a-2`$. Failure would leave at most $`k-1`$ sites of the desired type. Omitting them, the frozen sites and the zero endpoints leaves at least $`a-(2k+1)`$ undesired sites and at most $`p+3(2k+1)`$ boundary incidences. The structural bound would require
```math
                a\le2k+1+(p+6k+2)^2/4 .
```
But $`p+6k+2\le2\sqrt a-2`$ and $`k<\sqrt a-1`$. These give the strict opposite inequality. Since the atom order is at least $`(2-o(1))2^{\lfloor g/2\rfloor}`$, the lower bound on sites of each type is $`\Omega(2^{g/4})`$ as $`g`$ grows, uniformly over $`p<g`$ and over all attainable private socket choices.

For the small widths $`6\le p\le8`$, at least two sites of each type already follow from the [108-site atom bound](THE-UNMARKED-INTERIOR-OF-A-MINIMUM-CYCLIC-SHORE.md#the-geometry-of-the-marked-vertices). Freeze two majority sites. Failure leaves at most one agreeing site; omitting it, the two frozen sites and any zero endpoints leaves at least 103 undesired sites. With at most four omissions their boundary is at most $`p+12`$. With five omissions both adjacent endpoints $`u,v`$ were present, so at least two of the fifteen possible extra incidences are internal to the omitted set. The boundary is at most $`p+13\le21`$. The quadratic bound gives at most 100 sites, a contradiction.

These are simultaneous choices of actual starting rows on the original graph. A proof of five-flow existence must still achieve the [terminal repair conditions](WHAT-THE-CUT-CORE-SEES-AT-THE-ORIGINAL-FOUR-PORT-SPLIT.md) for a suitable row or supply another physical closure. [Exact checks of the three shifts, region bounds and numerical inequalities](verify_five_flow_magnitude_regions.py).
