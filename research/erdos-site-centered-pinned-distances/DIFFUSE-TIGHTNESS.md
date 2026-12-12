# A diffuse planar limit must retain the whole mass

**Research draft for [issue 969](https://github.com/1337isnot1337/solved-conjectures/issues/969).** Assume the finite sets of $n$ planar sites have at most three sites on every positive-radius circle centered at a site, at most $Cn^2$ noncollinear isosceles trapezoids including rectangles for fixed $C$, and mean pinned count $(1/3+o(1))n$ as $n$ tends to infinity. Normalize the counting measures by $n$ throughout.

**Proposed conditional lemma, pending review.** If a vague limit after arbitrary similarities has a nonzero nonatomic part, then it is a nonatomic probability measure. In particular no purely atomic planar limit with two or more atoms admits even a positive diffuse portion at any smaller scale inside one of its atoms.

The countable extraction of clouds and the transfer of the diameter argument need independent review. This would give a conditional obstruction. It leaves open a single tight diffuse limit, hierarchies with only atomic finite limits, and the question with no trapezoid bound.

## Tools from the earlier arguments

Use the limiting law of a uniform full radius with its three bases in random order. Each pin and individual base have the independent uniform site law up to vanishing total variation. The [atomic-limit argument](ATOMIC-LIMITS.md) gives three facts.

1. Every vague finite part is purely atomic or nonatomic. In the latter case it charges no line.
2. With any countable list of compact metric site attributes passed to a common subsequential limit, at most one of the three base pairs can lie in a relation of independent product measure zero. One can take a countable union of such relations. Such a side, except for arbitrarily small total probability, lies on the assigned marked carrier of the earlier proof.
3. Every uniformly positive fraction of sites in balls of radius $O(a_n)$ has a subsequential tight limit in those coordinates. If the ambient finite limit there is nonatomic the restricted limit is likewise nonatomic and charges no line. This last fact follows simply by domination.

We also use the [radial profile decomposition](RADIAL-PROFILES.md). About any prescribed centers, countably many bins of the form $[d_n,2d_n)$ account for the whole mass in the limit, after extraction. A single site at the center costs vanishing mass. The [rank-chain exclusion](RADIAL-SCALE-TREE.md#remaining-farthest-hull-step) rules out a positive limiting mass on a closed chain of one of the eight rank orders in a generic fixed frame. Only the chain exclusion itself is used, with no conjectured farthest-cell estimate.

Here is a consequence. If a positive fraction of sites belongs to strips of widths $O(a_n)$, some balls of radii $O(a_n)$ capture a positive fraction of those sites along a subsequence. Otherwise the probability that two independent sites restricted to the strips are within $K a_n$ tends to zero for each fixed $K$. Pass to a limit of the strip directions. Independent pair directions in the restricted sets then approach that direction or its negative in probability. Choose a generic fixed frame so that both directions are strictly inside the comparability cones for one rank order. The limiting rank law of the restricted sites is supported on a chain. Indeed comparability is closed, and two incomparable support points would have neighborhoods of positive measure consisting of incomparable cross-pairs. This gives a forbidden positive mass on a closed chain.

## An atomic pin at the relevant scale forbids a diffuse base

Suppose the pin $y$ is in a positive-mass cloud of radius $o(t_n)$ around $b_n$. A base $x$ is in a bounded chart $x=c_n+e_n X$ with a positive diffuse limit charging no line. Assume $|b_n-c_n|=1+o(1)$ and $e_n,t_n$ tend to zero. Work on these chart memberships and take a limit of $b_n-c_n$. For another base $z$ of the same radius, equality gives
```math
\frac{|b_n-z|^2-|b_n-c_n|^2}{2 e_n}
= (c_n-b_n)\cdot X + \frac{e_n}2 |X|^2
+\frac{(y-b_n)\cdot(z-x)}{e_n}.
```
Whenever $|z-c_n|=O(d_n)$ with $d_n\ge e_n$ and $t_n d_n=O(e_n)$, the last term vanishes. Record the left side as an extended-real attribute of $z$. Its limiting equality to a nonconstant projection of $X$ is null for an independent pair $x,z$. This also works with any positive limiting separation instead of one.

In particular if $t_n=e_n$, both other bases are bounded in parent coordinates by the triangle inequality. Both pairs containing $x$ would be product-null, impossible on a positive-probability event. By pin–base independence **no positive pin mass can collapse at the diffuse base scale at positive finite parent separation**. The same proof works when the pin mass has diameter $o(e_n)$ regardless of its earlier choice of scale.

Conversely, at any scale $t_n$ with $e_n=o(t_n)$, no positive mass in a bounded $t_n$-chart at positive finite parent separation from $c_n$ can be diffuse. Otherwise use that diffuse portion as base and the original $x$ cloud as collapsing pins. Thus the finite limit in any such chart is purely atomic.

## All external atoms must split into diffuse clouds of the same scale

Consider a purely atomic parent limit with at least two atoms. First discard any escaping mass at the parent scale. Choose radii $R_n$ growing slowly enough that both closed disks of radii $R_n$ and $3R_n$ capture the limiting finite mass up to vanishing error. This follows by using a diagonal sequence of common continuity radii. Restrict to the smaller disk. When a pin and a base belong to it, all mates lie in the larger disk by the triangle inequality. The vanishing annulus mass and the single-base marginal bounds imply that only $o(n^2)$ internal pin–base pairs lose a mate. Thus the restricted sequence retains near-extremality and a fixed global quadratic bound, and now has tight parent law after renormalization. All local positive-density clouds at finite parent coordinates survive. Relabel this sequence and its order.

Suppose inside an atom $i$ there is a diffuse base cloud as above, in parent coordinates $c_n\to i$ and $e_n\to0$. Restrict to a fixed bounded portion of positive mass in that chart. Fix a different parent atom $j$, and restrict to its shrinking cloud. Memberships of parent clouds can be chosen to capture their full masses by slow diagonal shrinkage. We prove that up to zero limiting mass the cloud at $j$ is covered by countably many tight clouds at scale $e_n$, each with diffuse limiting law.

For any positive-mass residual subset of the cloud at $j$, let $y$ be a pin there and $x$ a base in the chosen portion at $i$. This has positive limiting probability. For either other base $z$, its distance from $c_n$ is bounded. Split the possible $z$ into countably many profile bins around $c_n$, passing to limits of their scale ratios. If $|z-c_n|=O(e_n)$, the displayed identity with $b_n=j$ and $y-j=o(1)$ already makes $x,z$ product-null. In the remaining bins write
```math
 d_n\le |z-c_n|<2d_n,\qquad e_n=o(d_n),\qquad t_n=e_n/d_n .
```
For a given $z$, every possible $y$ lies in a strip of width $O(t_n)$ about the perpendicular bisector of $z,c_n$. Indeed $`|\,|y-z|^2-|y-c_n|^2\,|=O(e_n)`$, and the gradient of this affine difference has norm $2|z-c_n|$. The constant is uniform within the bounded charts.

If $d_n$ stays bounded below, positive probability in this bin forces a positive residual pin mass in some strips of width $O(e_n)$, by independence of $y,z$. The strip consequence gives a positive mass in bounded $e_n$-balls. Every such limiting portion is diffuse by the collapsing-pin obstruction.

If $d_n\to0$, then $e_n=o(t_n)$. At this larger scale every positive-mass bounded portion at $j$ has purely atomic limit. Extract positive chunks of the residual pins collapsing in $o(t_n)$-balls as long as some $O(t_n)$-ball retains positive mass. On each such chunk the displayed identity makes $x,z$ product-null for this bin. The unextracted remainder has vanishing probability of contributing. Indeed a positive limiting supremum of its strip masses would, by the strip consequence, allow another positive chunk, and pin–base independence bounds the probability by the supremum strip mass up to vanishing error.

For precision, one can perform the extraction at any fixed scale $a_n$ by taking the supremum $q$ of subsequential limiting residual masses in balls of radius $K a_n$ for arbitrary fixed finite $K$. If $q>0$, choose a further subsequence and such a ball retaining at least $q/2$. Remove its residual sites and decompose their tight limit into point atoms when that limit is atomic, using shrinking balls for each atom. The removed limiting masses sum to at most one, so the successive suprema tend to zero. A diagonal subsequence preserves each fixed removal and convergence. If residual strips of some fixed width multiple kept uniformly positive mass after arbitrarily many removals, one could choose a diagonal sequence with that property and with the largest mass of balls of radius $K a_n$ tending to zero for every fixed $K$, contradicting the strip consequence. This procedure applies separately to countably many bins by nested extraction. The product-null statement uses the union over countably many atomic chunks and bin labels and the corresponding extended-real attributes. The strips enter only as finite membership events whose probabilities are bounded by the pin–base product comparison.

Finally perform the same extraction at scale $e_n$ on the whole cloud at $j$. If positive mass remained after all removals, choose the diagonal residual with vanishing masses in every fixed multiple of $e_n$ and positive total mass. The bins with $d_n$ bounded below then have zero probability. In all other bins $x,z$ is product-null almost surely. This would apply simultaneously to both other bases, a contradiction. Thus the claimed countable covering holds. Apply the argument once in reverse, using any one diffuse portion at $j$ as the starting chart, to cover $i$ as well. All countably many parent atoms can be treated on a common subsequence.

## Reduction to the earlier diameter contradiction

When the pin belongs to one parent atom and two bases belong to a common different parent atom, those two bases form a product-null pair. To see this, restrict all three labels to any fixed three of the tight clouds, with bounded coordinates. Use the displayed identity with $b_n$ the pin cloud center and $c_n$ the first base cloud center. Now $|y-b_n|=O(e_n)$ and $|z-x|=o(1)$ even for two different clouds at the same parent atom. Hence the error still vanishes. Take the countable union of cloud labels and bounded chart restrictions.

The [heavy-partner argument](ATOMIC-CHILDREN.md#heavy-reflected-partners-and-infinite-atomic-supports) now applies to every atom. Three bases cannot all belong to the same other atom, so for every pair of distinct parent atoms $i,j$ the other atoms on the circle centered at $i$ through $j$ have total mass at least half the mass of $j$. For each $j$, removing a tail of mass smaller than this gives a finite set of bisectors covering the other atoms. Infinite support would put infinitely many atoms on one line. Applying the cover to an atom on that line is impossible since none of its bisectors is that line.

For the resulting finite parent the [diameter graph and symmetric diameter weight](ATOMIC-CHILDREN.md#the-diameter-graph) finish unchanged. Every diameter endpoint needs at least two neighbors by the preceding mass inequality, and hence exactly two by the planar diameter argument there. On a diameter radius two bases must therefore lie at the same parent atom. The product-null property just proved supplies the marked side in that argument, with arbitrarily small loss. The earlier weighted marked-carrier contradiction only needs this side, pin–base independence, and symmetry of the radius weight. The initial restriction ensures there are no pairs escaping together at bounded mutual distance with positive limiting probability. This rules out the alleged diffuse portion.

Finally if a nonzero diffuse vague limit lost positive mass to infinity, the radial profile decomposition about its chart origin would give a bin of positive limiting mass at scale tending to infinity. Dividing by that scale gives a positive atom at zero and positive finite mass off zero. The whole finite limit is then purely atomic, contradicting what we just proved with the original diffuse portion at zero.
