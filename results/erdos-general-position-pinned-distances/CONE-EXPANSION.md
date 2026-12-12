# Concentration of active bisectors at prescribed scales

**Written partial theorem for [issue 969](https://github.com/1337isnot1337/solved-conjectures/issues/969).** The hypothesis on the planar set $`P`$ of $`n`$ distinct sites is only that a positive-radius circle centered at a site contains at most three sites. Write $`D`$ for the sum of the numbers of positive distances at the individual sites. A full class consists of a pin and the three sites, called bases, at a common positive distance from it. We seek the mean gap $`D>(1/3+c)n^2`$ for large $`n`$. It implies the maximum gap in [Erdős 1987, p. 168, after (4)](https://users.renyi.hu/~p_erdos/1987-27.pdf#page=2). The unrestricted gap remains open.

For subsets $`A,S\subseteq P`$ put $`a=|A|/n`$ and $`b=|S|/n`$. For each perpendicular bisector $`L`$ of a pair from $`S`$, allow deletion of **one carrier**, a line through both endpoints of a reflected pair. Count incidences between pins in $`A`$ and remaining unordered pairs in $`S`$ occurring in a full class at that pin. The third base can be anywhere in $`P`$. Let $`I(A,S)`$ be the minimum count over the carrier choices, separately for each bisector and each choice of subsets.

**Theorem.** There is an absolute $`\kappa>0`$ with the following property. For every sufficiently large fixed integer $`m`$, put $`F=\exp(\kappa\sqrt{\log m})`$. Along any sequence with $`n\to\infty`$ and $`D=(1/3+o(1))n^2`$, eventually there exist $`A,S`$ with
```math
 b\ge m^{-2},\qquad
 I(A,S)> F n^2\left(a^{2/3}b^{4/3}+b^2\right).
```
In particular $`a>F^3 b`$ since a pin contributes at most $`|S|`$ pairs. Both sets have positive relative size for fixed $`m`$. This forces concentration even if the deletion is chosen using the actual active incidences. Equivalently, for each such $`m`$ there is a uniform mean gap if the displayed strict inequality fails for all the indicated subsets.

Two sufficient conditions and a quantitative hull bound follow.

- The mean gap holds if every subset $`S`$ of size $`s\ge1`$ has at most $`H s^2\exp(c_0\sqrt{\log(n/s)})`$ noncollinear isosceles trapezoids, including rectangles. Here $`H`$ is arbitrary and fixed, and $`c_0>0`$ is an absolute constant.
- Under a fixed global quadratic trapezoid bound, a **weak three-halves** tail of the remaining pair weights on subsets suffices. This replaces the [previous logarithmically strengthened moment](THIN-EXCEPTIONAL-PAIRS.md), still allowing a sparse exceptional family. A global quadratic bound by itself gives a logarithmic rate for the vanishing fraction of sampled convex hull vertices in the iterated limit. Whether it gives a mean gap remains open.

The key step is quantitative. A set with few pairs outside a narrow double cone must expand substantially on adding neighborhoods measured by their site mass. The larger set still has few pairs outside a slightly wider cone. The proof uses several finite scales before taking any limits in the scale parameter.

## Local counts and a restriction on marked sides

Suppose the theorem fails along a subsequence for a fixed large $`m`$. Throughout, $`n`$ tends to infinity with $`m`$ fixed. Estimates uniform over subsets can be applied to subsets depending on $`n`$. The bound assumed is
```math
 I(A,S)/n^2\le F(a^{2/3}b^{4/3}+b^2) \qquad(b\ge m^{-2}).
```
All but $`o(n^2)`$ ordered pin–base pairs belong to full classes, since $`3D-n(n-1)`$ counts twice the singles plus the doubles. The maximum line size $`M_n`$ and maximum circle size are $`o(n)`$ by the [line estimate](ARBITRARY-COLLINEARITIES.md#appendix-a-collinear-sites) and [circle estimate](CIRCLE-CONCENTRATION.md). The line estimate on mixed triples itself has no global-position hypothesis. For a pin and base on a given line, a full class needs another base off the line. Hence a positive fraction of sites on a line would force quadratically many mixed triples there.

Call a side selected if its pair lies on the deleted carrier of its axis in a given minimization. Call it large if the carrier has more than $`n^{5/9}`$ sites of $`P`$. The selected sides that are not large contribute at most
```math
 O\left(n^2(a^{2/3}b^{4/3}+b^2)+n^{17/9}\right)
```
incidences. This is the [single-carrier calculation](ARBITRARY-COLLINEARITIES.md#a-local-bound-for-three-bases) through its cutoff. In a dyadic band of carrier populations in $`S`$ between $`u`$ and $`2u`$, the total pair weight is $`O(|S|^2/u+|S|u)`$ and the load per axis is at most $`u`$. Only the one-carrier choice is needed here. Summing the weighted point–line bound gives the stated estimate. It follows that the number $`T(A,S)`$ of full classes with pin in $`A`$ and **all three bases** in $`S`$ satisfies
```math
 T(A,S)/n^2 \ll F(a^{2/3}b^{4/3}+b^2)+o_n(1) \qquad(b\ge m^{-2}).
```
Indeed two large sides force a base at the intersection of two of $`O(n^{4/9})`$ large lines. Such intersections cost $`O(n^{17/9})`$ classes. These are the estimates in the [sparse-trapezoid proof](SPARSE-TRAPEZOIDS.md#local-triangle-count).

We also need the following consequence of the [marked-carrier argument](ARBITRARY-COLLINEARITIES.md#appendix-c-the-marked-carrier-obstruction). Take a bounded number of carrier selections, where the bound may depend on $`m`$. Put weight $`0\le w(x,y)\le1`$ on ordered pin–base pairs depending only on the pin $`x`$ and the distance to $`y`$. Assume its mean over independent sites is bounded below by a positive constant, possibly depending on $`m`$. In the independent weighted law assume that for every event $`B`$,
```math
 \Pr_w(B)\le 1.02\Pr_w(B^{\mathrm{op}})+10^{-3},
```
where the superscript swaps the sites. Draw a full class with this weight and permute its bases uniformly. Then for sufficiently large $`n`$ the probability of having a large selected side from any selection is **at most** $`0.99`$.

Here are the details of this use of the earlier argument. Assign to each large line the sites on no other large line. The exceptional intersections have negligible probability for every label. Discard each orientation accounting for more than $`\sqrt{M_n/n}\,n`$ assigned sites. A pin can use at most one selected line of a given orientation per selection, since the perpendicular through it is fixed. The discarded ordered incidences are $`O_m(n M_n/\sqrt{M_n/n})=o(n^2)`$. Write $`J_0`$ for the union of remaining assigned sets. Mark the two ends of a retained selected side with both ends assigned. If the asserted bound fails, the probability of at least two marks is at least $`0.989`$ along a subsequence. Each pin–base marginal differs by $`o_n(1)`$ in total variation from the independent weighted law. The swap inequality therefore gives $`p=\Pr_w(X\in J_0)>0.64`$ for the pin. The event that $`X\in J_0`$ and the first base is marked has probability at least $`2(p-0.011)/3`$. For any $`K>1`$, the event that both sites are assigned and the target set is larger than $`K`$ times the source set has probability at most $`(1.02p+0.001)/2.02+o_n(1)`$, by disjointness from its swap. This leaves a fixed positive probability with target size at most $`K`$ times source size.

Conversely a source larger than $`K`$ times the target costs $`O(n^2/K+nM_n)`$ incidences per selection. For nonperpendicular lines a target pair specifies at most one source point, and perpendicular lines use at most one target per source point per selection. Choose $`K`$ sufficiently large after fixing the weight lower bound. Thus one selection gives $`\Omega(n^2)`$ marked incidences between assigned sets of comparable sizes. As in [the size comparison](ARBITRARY-COLLINEARITIES.md#comparing-the-sizes-of-the-source-and-target-carriers), some pair of comparable dyadic bands gives $`\Omega(n^2)`$ such incidences. Both bands have positive relative mass, their line counts diverge, and each orientation accounts for a vanishing fraction of their lines. This contradicts [Appendix B](ARBITRARY-COLLINEARITIES.md#appendix-b-reflected-partners-on-two-line-families) with the [one-selected-carrier modification](SPARSE-TRAPEZOIDS.md#farthest-samples-and-coincident-pairs). In particular that argument restricts each target's popular midpoints to axes selecting that carrier, so preimages across parallel targets are disjoint. This proves the restriction.

## A large set in a double cone, up to few pairs

Write $`\mu`$ for the counting measure on $`P`$ divided by $`n`$. A double cone consists of an angular sector and its negative. Its aperture refers to one of the sectors. For a set $`E\subseteq P`$ write $`B_\theta(E)`$ for the $`\mu\otimes\mu`$ mass of ordered pairs of distinct sites in $`E`$ whose difference lies outside a specified double cone of aperture $`\theta`$. All cones below have the same central direction once it is chosen.

Let $`h_m`$ denote the number of convex hull vertices in $`m`$ independent site draws. Apply the [farthest-site sampling argument](ARBITRARY-COLLINEARITIES.md#farthest-site-sampling-forces-many-convex-hull-vertices). For clarity, in the farthest-site diagram of $`2m`$ draws use its pieces of ambient pins determined by the active lower and upper bounds. Write $`a_i`$ for the assigned pin masses and $`b_i`$ for the masses of sites strictly beating the owner at some pin of the piece. A strict record at an assigned pin puts the entire full class of bases in that conflict set. The fixed samples are in general position with probability $`1-o_n(1)`$. The defining-site sampling estimate from that argument gives $`\mathbb E\sum_i b_i^j\ll m^{-j}\mathbb E h_m`$ for $`j=2,4`$ on regular samples. Indeed conditional on distinct draws the subcollections have the uniform subset laws there, and repeated draws cost a vanishing probability at fixed sample size. The record probability is $`1/(2m+1)+o_n(1)`$ by symmetry since the local cap bounds the probability of any tie by $`O(m^2/n)`$. In pieces with $`b_i<m^{-2}`$ simply sum $`a_i b_i`$ at cost at most $`m^{-2}`$. In the others apply the local bound on $`T`$ and use $`\sum_i a_i^{2/3}b_i^{4/3}\le(\sum_i b_i^4)^{1/3}`$. Comparing to the probability of a strict record yields
```math
 \frac1{2m+1}\le m^{-2}
 +O\left(F m^{-4/3}(\mathbb E h_m)^{1/3}
          +F m^{-2}\mathbb E h_m\right)+o_n(1).
```
Consequently $`\mathbb E h_m/m\gg F^{-3}`$.

Partition directions into eight sectors of aperture $`\pi/4`$ with no finite pair on a boundary. For some sector the expected maximal chain fraction is $`\gg F^{-3}`$ since hull edges in a sector are consecutive. In the two linear coordinates whose nonnegative half-planes define this sector, a chain is coordinatewise ordered. Partition each coordinate order of $`P`$ into $`q=\lfloor m^{1/4}\rfloor`$ intervals of ranks as equal in size as possible. The expected sum of absolute errors in the empirical masses of the $`q^2`$ boxes of this grid is at most $`q/\sqrt m`$ by the variance bound and Cauchy–Schwarz. Thus for some sample the union $`E`$ of the boxes met by a chain satisfies
```math
 \mu(E)\ge F^{-4},\qquad B_{\pi/4}(E)\le m^{-1/5}.
```
Indeed its true mass is at least the chain fraction minus the sum of errors, and a pair in this union outside the cone must share a row or column, costing at most $`2/q+O(1/n)`$.

## Mass in a small fraction of a neighborhood

For $`m^{-1/5}\le t\le 1/4`$ let $`R_t(y)`$ be the least radius capturing $`t`$ mass at $`y\in P`$. Balls are closed. Their masses at these radii lie in $`[t,t+3/n]`$ by the local cap. Set
```math
 h=F^{-20},\qquad \gamma=F^{-120},\qquad d=F^{-66}.
```
We claim, uniformly in this range,
```math
 \mu\{y:\mu(B(y,hR_t(y)))<\gamma t\}\ll F^{-6}+o_n(1). \tag{1}
```
Pure packing would miss sites on very widely separated scales. We use the local full-class bound on the portions between successive dense clusters.

Use nested dyadic squares with a common random translation, uniform modulo a square of the largest needed side. For each $`y`$ use the side length in $`[32R_t(y),64R_t(y))`$. With probability at least one half the corresponding square $`Q`$ has the site at least $`4R_t(y)`$ from every edge. This gives $`\mu(Q)\ge t`$. It suffices to bound the mass of the sites in (1) with this padding for any translation. Work between the largest and smallest needed levels, extending down by the number $`k`$ of levels specified next. Use half-open squares at boundaries.

Choose $`k`$ minimal with $`2^k\ge 1000/h`$ and use each depth residue modulo $`k`$ separately. Children now lie $`k`$ levels deeper. There are $`4^k=O(F^{40})`$ children of diameter less than $`h R_t(y)/2`$. Call a child substantial if it has mass at least $`dt`$. All children together below that threshold have mass at most $`F^{-24}t`$ for large $`m`$.

In one depth residue at most $`1/(dt)`$ squares have at least two substantial children. Indeed the forest of squares with mass at least $`dt`$ has at most $`1/(dt)`$ leaves. For each such branching square the sites counted in (1) with that square are confined to children of mass below $`\gamma t`$. Over all branching squares their mass is $`O(F^{40}\gamma/d)=O(F^{-14})`$.

Otherwise there is a unique substantial child $`C`$ of $`Q`$. Its mass is at least $`(1-F^{-24})t`$. A site $`y`$ under consideration has distance more than $`h R_t(y)/2`$ from every pin in $`C`$, since otherwise its small ball contains $`C`$. Some point of $`C`$ is within $`R_t(y)`$ of $`y`$, by the small mass of $`Q\setminus C`$. Thus every pin $`x`$ in $`C`$ is within $`(1+h/2)R_t(y)`$ of $`y`$. The circle centered at $`x`$ through $`y`$ misses $`C`$ because its radius exceeds the child's diameter, and lies inside $`Q`$ by the padding. Hence all its bases belong to $`Q\setminus C`$.

For the same depth residue, these differences $`Q\setminus C`$ are disjoint. Any smaller nested square of mass at least $`t`$ lies in the unique substantial child. The relevant squares can be partitioned into at most $`1/t`$ chains under inclusion, for instance by assigning each square to a minimal relevant descendant including itself when minimal. The minimal squares are disjoint. In each chain all the children $`C`$ contain the smallest such child. Choose there a common pin set of mass $`t/3+O(1/n)`$. In this chain pack the differences into groups of mass at most $`2F^{-24}t`$, ending a group upon reaching $`F^{-24}t`$ unless the chain ends first. The number of groups over all chains is at most $`(F^{24}+1)/t`$.

Enlarge each group's base set if necessary to mass $`2F^{-24}t+O(1/n)`$, which exceeds $`m^{-2}`$. For the common pins the full classes in this set number at most
```math
 O(F^{1-32}t^2 n^2)+o_n(n^2)
```
by the local estimate. Every pair of a common pin with a counted site yields one of these classes, except for the $`o_n(n^2)`$ nonfull pairs overall, and a class serves at most three pairs. Dividing by the pin mass and summing bounds the counted mass by $`O(F^{-7})+o_n(1)`$ for this residue. The group count is bounded with $`m`$ fixed, regardless of the number of physical scales. Summing over $`k=O(\log F)`$ residues and averaging the translations proves (1).

## Expansion while widening the cone

There is an absolute $`\xi>0`$ such that if
```math
 \beta=\mu(E)\ge F^{-4},\qquad B_\theta(E)\le B,\qquad
 t=F^{360}B\in[m^{-1/5},1/4],\qquad
 \pi/4\le\theta\le \pi/3,
```
there is a set $`T`$ with
```math
 \mu(T)\ge (1+\xi)\beta,\qquad B_{\theta+20/F}(T)\le F^{400} B. \tag{2}
```

We use two elementary covering facts. If a family of balls centered at distinct sites has one ball per center, one can cover the centers by a subfamily of overlap at most six. Choose in nonincreasing radius order, skipping already covered centers. At a common point the directions to any two selected centers make angle greater than $`\pi/3`$ since the center distance exceeds both radii. Coincidence with a center is harmless. Consequently the mass of centers at which some centered ball has fraction above $`u`$ from a set $`Z`$ is at most $`6\mu(Z)/u`$. Likewise the mass of $`e\in E`$ at which some ball has fraction below $`u`$ from $`E`$ is at most $`6u`$, counting just $`E`$ in the covering balls.

Also for every fixed site $`z`$ the centers $`y`$ with $`z\in B(y,R_t(y))`$ have mass $`O(t)`$. Divide directions about $`z`$ into eight cones. In each, all such centers lie in the ball of the farthest such center at its indicated radius, by the cosine rule. Include $`z`$ itself separately.

Retain centers $`e\in E`$ for which (1)'s small ball has mass at least $`\gamma t`$ and every ball at $`e`$ has $`E`$ fraction at least $`F^{-5}`$. This loses $`O(F^{-5})+o_n(1)`$ mass. Write $`r_e=R_t(e)`$ and let $`T`$ be the union of $`B(e,r_e/F)`$ over retained centers.

For each $`y\in T`$ choose a witnessing center $`e`$ and replace $`y`$ by a random site from $`E\cap B(e,h r_e)`$ with the uniform law. This set has mass at least $`F^{-125}t`$. The image of $`\mu|_T`$ has density $`O(F^{125})`$ relative to $`\mu|_E`$. Indeed $`R_t`$ is 1-Lipschitz by ball inclusion, so all replacements lie within $`R_t(y)`$ of $`y`$, and the reverse count just proved applies. For two sites with chosen centers $`e,e'`$, pairs at distance less than $`\max(r_e,r_{e'})/2`$ cost at most $`2(t+3/n)`$ by the centered ball bound, charging to the larger radius. Otherwise replacements change the difference by at most $`4(1/F+h)`$ times its norm. The direction changes by at most $`10/F`$ radians for large $`m`$. With independent replacements every violation of the wider cone therefore yields a violation of the original cone. This bounds the new bad mass by $`2(t+3/n)+O(F^{250}B)`$, sufficient for (2).

### If the neighborhoods do not expand

Suppose $`\mu(T)<(1+\xi)\beta`$. Then $`\mu(T\setminus E)\le 2\xi\beta`$ for large $`m,n`$. Choose a small absolute $`\eta>0`$ below, and then $`\xi<\eta/100`$. The covering facts give a retained center $`e`$ where every centered ball has fraction at most $`\eta`$ from $`T\setminus E`$ and where the original bad pairs in $`B(e,r_e)^2`$ have mass at most $`C tB/\beta`$ for an absolute $`C`$. Indeed the integral over centers of that pair mass is $`O(tB)`$ by the reverse count on the first endpoint. Markov's inequality with a large enough $`C`$ excludes at most $`\beta/4`$ of centers in absolute mass, and the fraction test excludes at most $`12\xi\beta/\eta`$.

Let $`R`$ maximize $`\mu(B(e,r))/r^{10}`$ on $`[h r_e,r_e]`$, and put $`p_0=\mu(B(e,R))`$. This maximum exists for closed balls in a finite set. We have
```math
 p_0\ge \gamma t,\qquad R/r_e\le h(2/\gamma)^{1/10}\le 2F^{-8},
 \qquad \mu(B(e,uR))\le u^{10}p_0\quad(1\le u\le r_e/R).
```
Fix $`\tau=1/100`$ and a sufficiently large absolute integer $`M`$. Then $`V=B(e,(M+1)R)\cap P`$ lies in $`T`$. Its mass $`p`$ satisfies $`p_0\le p\le (M+1)^{10}p_0`$. Use the weight
```math
 w(x,y)=\exp(-|x-e|/R)\,
 \mathbf1_{\{|x-e|\le MR,\ |x-y|\le\tau R\}}.
```
Its independent mean is at least $`c_\tau p_0^2`$ by partitioning the radius-$`R`$ ball into $`O(\tau^{-2})`$ pieces of diameter at most $`\tau R`$ and using Cauchy–Schwarz. Thus it is also at least $`c_M p^2`$. Swapping the sites changes the weight by a factor at most $`e^\tau<1.02`$ where both weights are positive. The failure at the cutoff costs at most
```math
 e^{-M+\tau}(M+1)^{20}p_0^2
```
in unnormalized mass. Choose $`M`$ so this is less than $`10^{-3} c_\tau p_0^2`$. The restriction on marked sides now applies.

### Most sides cannot be nearly coincident in rank

In the weighted full-class law all four sites belong to $`V`$. Each pin–base marginal is the independent weighted law up to $`o_n(1)`$. The probability that any label is outside $`E`$ is $`O_M(\eta)+o_n(1)`$. Take $`\eta`$ small enough that the main term is below $`10^{-3}`$. In $`E\cap V`$ the mass of bad pairs is at most
```math
 C t B/\beta\le C F^{-116} p^2,
```
using $`p\ge F^{-120}t`$. Thus the chance of any bad pin–base pair within it is $`O_M(F^{-116})+o_n(1)`$.

Perturb the two bounding directions outward by an arbitrarily small amount, avoiding all finite pair directions and keeping the aperture below $`\pi/2`$. In the corresponding two linear orders, incomparability implies an original bad pair. Set $`\sigma=F^{-12}`$. Sites having more than $`\sigma p n`$ incomparable neighbors in $`E\cap V`$ have mass at most $`C F^{-116}p/\sigma`$. Their probability at any of the four labels is $`O_M(F^{-116}/\sigma)+o_n(1)`$.

For any remaining incomparable pair, the gap in the first order of $`E\cap V`$ is at most $`2\sigma p n+1`$. Every intervening site must be incomparable with at least one endpoint, by transitivity. Divide the first order into blocks of $`\lceil\sigma p n\rceil`$ sites. Each such pair lies in a union of at most five consecutive blocks. We can use $`O(1/\sigma)`$ sets of mass at most $`6\sigma p`$ and at least $`\sigma p`$ by padding a short group when necessary. Here $`\sigma p\ge m^{-2}`$.

For each of these sets choose the minimizing carriers with pin set $`V`$. The total normalized incidence count in them outside the large selected sides is at most
```math
 O\left(\sigma^{-1}F(p^{2/3}(\sigma p)^{4/3}+(\sigma p)^2)\right)+o_n(1)
 =O(F^{-3}p^2)+o_n(1).
```
This uses the small selected-carrier bound too. Each incidence is in at most one full class. After weighting and normalizing, the probability of any of these incidences is $`O_M(F^{-3})+o_n(1)`$.

Four distinct mutually comparable sites cannot form a full class. Two bases would be on the same side of the pin in the order, and the two successive displacements in that direction have positive dot product. The farther base in the order then has strictly larger distance. Thus after excluding all the small errors, some base pair must be incomparable and be a large selected side in one of our sets. Its probability exceeds $`0.99`$ for large $`m,n`$, contradicting the marked-side restriction. This proves (2).

## Iteration

Fix $`J=\lceil 5\log F/\log(1+\xi)\rceil`$. Choose the absolute $`\kappa>0`$ so small that
```math
 m^{-1/5} F^{400(J+1)}\le m^{-1/10}
```
for sufficiently large $`m`$. This is possible since $`(\log F)^2=\kappa^2\log m`$. Also $`20J/F<\pi/12`$ eventually. Starting with the sampled chain set, apply (2) successively with $`B=m^{-1/5}F^{400j}`$ for $`0\le j<J`$. Every mass and aperture condition holds. All steps are finite with $`m`$ fixed. The final mass is at least $`F^{-4}(1+\xi)^J>1`$, a contradiction.

## Consequences for trapezoids and pair weights

Use $`Q(S)`$ for the number of unordered noncollinear isosceles trapezoids including rectangles. For each axis choose a carrier with the most reflected pairs of $`S`$. Write $`u_L`$ for the number of pairs off that carrier and $`r_L=|A\cap L|`$. The [transverse-pair and rich-line estimates](SPARSE-TRAPEZOIDS.md#counting-incidences-off-a-chosen-carrier) give
```math
 \sum_L u_L^2\le 6Q(S),\qquad
 \sum_{r_L>K}r_L^2\ll a^2 n^2/K+an M_n \qquad(K\ge2).
```

**Subsets with a growing quadratic coefficient.** Suppose $`Q(S)\le H |S|^2\exp(c_0\sqrt{\log(n/|S|)})`$ for every nonempty $`S`$. On the range $`b\ge m^{-2}`$ put $`G=1+H\exp(c_0\sqrt{2\log m})`$. Charging axes of richness at most $`K`$ directly and applying Cauchy–Schwarz to the rest gives
```math
 I(A,S)/n^2 \ll Kb^2+\sqrt G\,ab/\sqrt K+o_n(1).
```
For $`a\le b`$ the trivial $`ab`$ bound suffices. Otherwise take $`K=\max(2,\lceil G^{1/3}(a/b)^{2/3}\rceil)`$. This gives a coefficient $`O(G^{1/3})`$ in the local bound of the theorem. Taking for instance $`c_0=\kappa`$ and fixing $`m`$ sufficiently large makes the coefficient smaller than $`F/2`$. Since $`b\ge m^{-2}`$ the error is absorbed for large $`n`$. This proves the first gap by contradiction.

**Weak three-halves tail.** Fix $`C,H<\infty`$. Suppose $`Q(P)\le C n^2`$. Allow an exceptional family of unordered pairs $`\mathcal E`$ and for each $`S`$ let $`v_L(S)`$ count the pairs included in $`u_L`$ and outside $`\mathcal E`$. Assume
```math
 \#\{L:v_L(S)\ge z\}\le H |S|^2 z^{-3/2}\qquad(z\ge1).
```
Then there are $`\delta,c>0`$ and $`n_0`$ depending only on $`C,H`$ giving the mean gap whenever $`|\mathcal E|\le\delta n^2`$ and $`n\ge n_0`$. In fact it suffices to check the tail for subsets of size at least a fixed $`b_0 n`$ with $`b_0>0`$ sufficiently small in terms of $`C,H`$.

Otherwise take a near-extremal sequence with $`|\mathcal E|=o(n^2)`$. As in the [sparse-pair incidence estimate](THIN-EXCEPTIONAL-PAIRS.md#incidences-of-sparse-pair-families), the unchosen exceptional pairs and all unchosen pairs on axes with $`u_L>\sqrt n`$ cost $`o(n^2)`$ uniformly. Indeed the latter family has size $`O_C(n^{3/2})`$, and any family of $`o(n^2)`$ unchosen pairs costs $`o(n^2)`$ by the two displayed estimates with fixed $`K`$ followed by $`K\to\infty`$.

In a remaining dyadic band $`z\le v_L(S)<2z`$ let $`N_z`$ count its axes. Then
```math
 N_z/n^2\le\min(Hb^2 z^{-3/2},6Cz^{-2}).
```
Apply Szemerédi–Trotter as in the [earlier weighted estimate](THIN-EXCEPTIONAL-PAIRS.md#the-remaining-weights). The linear terms cost $`O(b^2)+O(n^{-1/2})`$ after normalization. The mixed terms are bounded by
```math
 O_{C,H}\left(a^{2/3}\sum_{z\ \mathrm{dyadic}}\min(b^{4/3},z^{-1/3})\right)
 \ll_{C,H} a^{2/3}b^{4/3}(1+\log(1/b)),
```
splitting at $`z=b^{-4}`$. On $`b\ge m^{-2}`$ this is a loss $`O_{C,H}(1+\log m)`$, smaller than $`F/2`$ for sufficiently large fixed $`m`$. Take $`b_0=m^{-2}`$ and apply the theorem.

## A hull estimate assuming just the global quadratic bound

There is a further consequence for the outstanding case $`Q(P)\le C n^2`$ with arbitrary fixed $`C`$. Under this hypothesis alone on trapezoids, along a hypothetical sequence approaching the one-third mean barrier,
```math
 \limsup_{n\to\infty}\frac{\mathbb E h_m}{m}
 \ll_C (\log m)^{-\alpha}
```
for an absolute $`\alpha>0`$ and large fixed $`m`$. This quantifies the [vanishing hull fraction](RADIAL-SCALE-TREE.md) in the iterated limit. There is no asserted rate in $`n`$ or for sample sizes depending on $`n`$.

Choose one most numerous carrier per axis in the **whole** set. Any family of at most $`q n^2`$ unchosen pairs with fixed $`0<q\le1`$ costs $`O_C(q^{1/3})+o_n(1)`$ in normalized incidences, using the transverse-pair and rich-line estimates above with $`K=\lceil 2 q^{-2/3}\rceil`$. Selected sides of small carriers still have the single-carrier bound for any subsets, and the marked-side restriction holds for this one selection.

We give the changes to the expansion proof, which no longer has a local incidence hypothesis. Use a large fixed parameter $`F`$ in place of the previous function of $`m`$ and put $`t=1/F`$. Keep the definitions of $`h,\gamma,d`$. For (1) the branching estimate stays the same. In one depth residue keep the unary groups of differences **without padding**. For full classes with all three sides selected, the bound used in (1) still holds, since the single-carrier and intersection estimates suffice and apply with any base-set size. All other classes have an unchosen side in some group. The groups in that residue are disjoint, each has mass at most $`2 F^{-24}t`$, so the union of within-group pairs costs at most
```math
 O_C\big((2 F^{-24}t)^{1/3}\big)+o_n(1)
```
in normalized incidences. Each pin–pair incidence gives at most one class. Dividing by the common pin mass of order $`t`$ costs $`O_C(F^{-22/3})+o_n(1)`$ in base mass. This proves (1) with constants depending on $`C`$.

Start expansion at any aperture between $`\pi/4`$ and $`\pi/3`$ with $`\beta\ge F^{-4}`$ and bad mass at most $`F^{-800}`$. The transport proof gives new bad mass $`O(1/F)`$. If the mass does not increase by the factor $`1+\xi`$, the same record ball has $`p\ge F^{-121}`$ and bad pairs in $`E\cap V`$ of mass $`O(t F^{-800}/\beta)=O(F^{-797})`$. Their relative mass is at most $`O(F^{-555})`$. Use the rank blocks as before for small selected carriers. For the unchosen incomparable pairs use the sparse-family estimate directly, before dividing by the weight normalization. Their weighted cost is at most
```math
 O_{C,M}\big(F^{-797/3}F^{242}\big)+o_n(1),
```
which tends to zero in the required order of limits. The same marking contradiction proves the growth factor. In particular the choice of $`\xi`$ is absolute.

Set $`F_0=m^{1/4000}`$ and $`F_{j+1}=F_j^{1/1600}`$. Iterate for $`J_*=\lfloor(\log\log m)/(2\log 1600)\rfloor`$ steps. The sampled rank boxes give initial bad mass at most $`m^{-1/5}=F_0^{-800}`$ and true mass at least $`\mathbb E h_m/(8m)-m^{-1/4}`$. At each step the new bad mass is at most $`F_{j+1}^{-800}=F_j^{-1/2}`$ for large $`m,n`$. Also $`\log F_{J_*}\ge\sqrt{\log m}/4000`$, so the sum of all aperture increases tends to zero. If the initial mass exceeds $`(1+\xi)^{-J_*}`$ it exceeds $`F_j^{-4}`$ throughout, and growth gives a final mass above one. Thus the hull estimate follows with $`\alpha=\log(1+\xi)/(2\log 1600)`$. For each fixed $`m`$ only finitely many choices of parameters occur before $`n`$ tends to infinity.

## Scope, sources and checks

The proof uses the repository's [arbitrary-collinearity argument](ARBITRARY-COLLINEARITIES.md) for the weighted incidence, sampling and reflected-carrier steps. The new parts are the quantitative forced concentration after active deletions, the scale estimate (1), and the expansion and iteration (2). The [radial profiles](RADIAL-PROFILES.md) already exploit separated radii under a global quadratic hypothesis. The expansion here uses finite groups of differences of nested squares, with no compactness assumption on the spatial distribution. The [exact-axis example](https://github.com/1337isnot1337/solved-conjectures/blob/2381601cc1c9bd9b1333d7908c9ee5cbf5f48cd5/research/erdos-site-centered-pinned-distances/AXIS-CONDITIONAL-LAW.md) explains why estimating just a limiting pair-weight law is insufficient.

Codex developed this argument during Cinna Davis's research session. The [target and bounded prior search](https://github.com/1337isnot1337/solved-conjectures/issues/969#issuecomment-7651454805) distinguish the two earlier global-position theorems, the [capacity-two comparison](https://www.ulam.ai/research/erdos655-overview.pdf) and the [rational-coordinate theorem](https://doi.org/10.5281/zenodo.24764922). The [weak pinned-distance theorem](https://github.com/openai/math/tree/main/preprints/The-weak-pinned-planar-distance-theorem-September-23-2026) concerns polynomially large classes. Here every class has size at most three.

Run `python3 check_cone_expansion.py` for [exact finite checks](check_cone_expansion.py). These test the combinatorial and geometric steps and parameter inequalities. The asymptotic theorem rests on the written proof. No independent review, external refereeing or Lean verification is claimed.
