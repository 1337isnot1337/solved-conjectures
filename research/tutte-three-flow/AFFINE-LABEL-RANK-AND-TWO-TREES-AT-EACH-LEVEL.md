# Affine label rank and two trees at each level

Consider the connected two-coloring regions of the [physical partition tests](TWO-PARTITION-TESTS-FOR-ALL-TERNARY-DEMANDS-ON-THE-ORIGINAL-GRAPH.md), together with any individual vertices outside them. The wire graph $`X`$ has one site for each occupied label $`h`$ of a region and for each individual vertex. The graph $`Y`$ identifies the sites of each region. A region has at least two distinct occupied labels throughout. Loops and parallel wires are allowed.

**When each region has three occupied labels, two spanning trees on $`X`$ and two on $`Y`$, all using disjoint physical wires, suffice to realize every balanced ternary demand on the original graph.** Two other sufficient conditions are edge connectivities five on $`X`$ and eight on $`Y`$, or four on $`X`$ and fourteen on $`Y`$. These connectivity tests allow arbitrarily many regions and arbitrary contact parity.

These conclusions use the four-basis result in Yang Yu's preprint, version 2. Its Theorem 3 and stated consequence apply to the multiset union of any four bases of a finite-dimensional vector space over $`\mathbb F_3`$. The June 2026 version is identified as a preprint on arXiv. The [two other partition tests](TWO-PARTITION-TESTS-FOR-ALL-TERNARY-DEMANDS-ON-THE-ORIGINAL-GRAPH.md) instead use the published four-spanning-tree theorem for ordinary graphs. [Yu, Theorem 3 and the additive-basis consequence](https://arxiv.org/html/2510.01300v2). [Han, Lai and Li, four spanning trees and ternary group connectivity](https://doi.org/10.1002/jgt.22231).

## The matrix on physical wires

For each region $`B`$ assign its label sites the values $`u_B+a_Bh`$, with $`u_B,a_B\in\mathbb F_3`$. Each individual vertex gets an unrestricted value. Let $`V`$ be this space of functions modulo global constants. The two occupied labels determine both parameters before the common constant is removed. Every wire $`e=st`$ gives a column in $`V^*`$ by evaluation difference $`\phi(s)-\phi(t)`$. Add one column per region given by its slope $`a_B`$.

A balanced physical demand $`b`$ defines a linear functional on $`V`$. Evaluate it by summing $`b_v\phi(v)`$ over the physical vertices, using $`u_B+a_Bh(v)`$ also at unoccupied interior labels. The balance makes the sum independent of the global constant. Suppose this functional is a signed sum of all the wire and slope columns, with every coefficient a unit. Assign the wire coefficients as currents. Comparing the coefficients of the regional constants shows that the remaining demand on each region is balanced. The same equality gives the required demand at each individual vertex. The coefficient of the slope in each region says that the remaining $`h`$ moment is its nonzero extra current. Thus the [two-coloring character criterion](REDUCING-TERNARY-BOUNDARIES-BY-ROOTED-GAIN-COLORINGS.md#two-profiles-and-three-site-replacements) fills every region, including the original demands away from the wires.

Four disjoint column bases suffice for such a representation at every target: Yu's result gives all targets with coefficients zero or one on their union. Replacing each coefficient $`x`$ by $`2x-1`$ scales and translates the target by an invertible affine map. Assign any signs to unused columns and subtract their contribution first.

## The rank of the label relations

For a partition $`\mathcal P`$ of the sites of $`X`$, let $`m`$ be its number of parts, $`d(\mathcal P)`$ the physical wire count across it and $`s(\mathcal P)`$ the number of split regions. Form a ternary matrix with $`m`$ columns. A region having three occupied labels contributes the sum of the three unit rows for the parts containing those sites, including repetitions; a two-label region contributes no relation. Write $`\rho(\mathcal P)`$ for this matrix's rank. The wire and slope columns contain four disjoint bases if and only if

```math
        d(\mathcal P)+s(\mathcal P)\ge4\big(m-1-\rho(\mathcal P)\big)
              \qquad\text{for every }\mathcal P.                        \tag{1}
```

Indeed, the functions in $`V`$ constant on each part form a space of dimension $`m-1-\rho(\mathcal P)`$. Three values of an affine function on $`\mathbb F_3`$ sum to zero, and conversely any three values summing to zero arise this way. Two distinct label arguments impose no constraint on the two values. The final subtraction removes the global constants. At most $`d(\mathcal P)+s(\mathcal P)`$ columns act nontrivially on this space, proving necessity. Each column basis acts nontrivially in at least as many columns as the dimension.

Conversely, for any subspace $`W\subseteq V`$ classify the sites by their common evaluations on a basis of $`W`$, choosing a representative for each function modulo constants. Equality of the evaluation vectors is independent of these representatives. Precisely the wires crossing this partition and the slopes of its split regions act nontrivially on $`W`$. Since $`\dim W\le m-1-\rho(\mathcal P)`$, (1) gives at least $`4\dim W`$ such columns. Apply this to the annihilator of each retained column span: the number of columns outside a retained set is at least four times its rank deficit. This is exactly Edmonds' criterion for four disjoint bases, including full rank on the whole space. [Matroid union and base packing](https://math.mit.edu/~goemans/18453S17/matroid-intersect-notes.pdf).

Consequently any failure to realize a native balanced demand has a partition violating (1). It can always be chosen as the joint evaluation partition of a subspace. Every three-label region then either stays together or meets three different parts, because an affine map on a ternary line is either constant or takes three distinct values.

## Two spanning trees at each level

Assume each region has all three labels occupied. For a joint evaluation partition let $`k`$ be its number of components after joining all parts met by a common region. In a component on $`m_j`$ parts, the triples from its split regions have rank at least $`\lceil(m_j-1)/2\rceil`$. Start at one part and repeatedly choose a triple meeting both the parts reached and some new part. Every such triple reaches at most two new parts. Its row is independent of the previously chosen rows because it has a new nonzero coordinate. The components use disjoint coordinate sets, so $`2\rho(\mathcal P)\ge m-k`$.

Each spanning tree on $`X`$ crosses at least $`m-1`$ parts, and a tree on $`Y`$ crosses at least $`k-1`$ of the joined components. Four disjoint trees as in the theorem therefore give

```math
       d(\mathcal P)\ge 2(m-1)+2(k-1)\ge4(m-1-\rho(\mathcal P)).
```

This rules out every joint evaluation witness and proves the first assertion, even before counting the split regions. The proof uses the actual physical edge set for disjointness.

## Disjoint ordinary cuts in a failure

Divide the parts of a nontrivial joint evaluation partition into the same $`k`$ components. Let $`s_j,\rho_j`$ count split regions and their row rank in a component. Put $`D_j`$ equal to the sum of the native wire cut widths of its parts. Each crossing wire contributes twice over all parts. A failure in (1) requires

```math
             \sum_{j=1}^k
                \big(4(m_j-\rho_j)-D_j/2-s_j\big)>4.                   \tag{2}
```

If $`X`$ is five-edge-connected, every component with $`m_j>1`$ has $`m_j\ge3`$, $`s_j\ge1`$ and $`D_j\ge5m_j`$. Its summand in (2) is at most $`2-m_j/2-s_j\le0`$. A component on one part is a union of whole regions and individual vertices. Its summand is $`(8-D_j)/2`$. These singleton components are pairwise disjoint proper shores in $`Y`$, so failure requires disjoint whole-bank shores of widths at most seven with total positive deficit $`\sum_j(8-D_j)>8`$. In particular edge connectivity eight on $`Y`$ rules out failure. If the joined partition has a single nontrivial component there is no singleton contribution.

If $`X`$ is four-edge-connected, a nontrivial component has summand at most $`2-s_j`$. Only a component with just one split region can have positive summand. In that case its parts form exactly one triple, so $`m_j=3`$ and $`\rho_j=1`$. If the component is proper in $`Y`$, its whole-bank cut width is at most $`D_j`$; width fourteen on $`Y`$ gives $`D_j/2+s_j\ge8=4(m_j-\rho_j)`$. Singleton components again need only width eight. If the component is the entire joined partition, its summand of at most one already contradicts (2). This proves the second connectivity test. A quotient with one vertex has no proper whole-bank cuts and is covered by this last argument.

## A whole-bank shore that can be contracted

Suppose $`X`$ is five-edge-connected and every region has all three occupied labels. Let $`S`$ be a nonempty proper set of vertices of $`Y`$, of boundary width $`b\le8`$, such that every nonempty proper subset of $`S`$ has boundary width at least eight in the ambient $`Y`$. Take all original physical vertices of its regions and individual sites. **Their induced graph realizes every balanced ternary demand.** In particular, any prescribed nonzero currents on the boundary of $`S`$ extend with any interior demand whose total agrees with those currents.

Write $`S_X`$ for the corresponding sites in $`X`$. For any partition of $`S_X`$ into two nonempty sides, summing their ambient cut widths gives at least ten. The sum counts every internal crossing twice and counts the boundary of $`S`$ once. Hence the induced $`X[S_X]`$ has internal cut widths at least $`\lceil(10-b)/2\rceil`$. All three labels of every retained region remain occupied. A lone individual vertex already realizes its only balanced demand.

Apply the affine test to this induced graph. In any nontrivial joint evaluation partition, compute each $`D_j`$ first using the *ambient* widths of its parts. Components on at least three parts have nonpositive summand in (2), by the same five-edge bound. A component on one part is a proper nonempty whole-bank subset of $`S`$ and has ambient width at least eight, so its summand too is nonpositive. Passing to the induced widths decreases the sum of the $`D_j`$ by exactly $`b`$. Thus the entire left side of (2) inside $`S`$ is at most $`b/2\le4`$. Every witness to failure would require it to exceed four. The affine criterion now supplies every physical demand in the induced graph. For prescribed boundary currents, subtract their contributions at their actual endpoints before applying it.

**A globally vertex-minimum four-edge-connected counterexample cannot consist entirely of such three-label regions if $`X`$ is five-edge-connected.** Indeed, if $`Y`$ has no cut of width at most seven, the full graph already realizes every demand. Otherwise take a nonempty inclusion-minimal whole-bank shore of width at most seven. Its induced graph satisfies the preceding theorem and contains an entire genuine region with at least three physical vertices. It is connected, since arbitrary balanced transfers are possible across its vertex set. Contract it and delete loops. Each remaining cut lifts to an original cut, so four-edge connectivity persists. Minimality supplies a three-flow on the smaller graph, and its boundary currents extend over the contracted shore. This use of minimality is for all four-edge-connected graphs, since contraction can change degrees.

If the decomposition also has individual vertices, every whole-bank shore of width at most seven must contain an individual vertex in such a minimum. Otherwise a minimal low-width subshore within it gives the same proper contraction. The disjoint deficient shores in (2) each have ambient width at least five, so each has deficit at most three. Their total deficit exceeds eight. Therefore **at least three distinct individual vertices** lie in these pairwise disjoint shores. This conclusion puts no requirement on the whole-bank edge connectivity.

There is a simpler pre-existing test when only the zero-demand minimum is at issue. The [forest replacement](REDUCING-TERNARY-BOUNDARIES-BY-ROOTED-GAIN-COLORINGS.md#the-physical-replacement) replaces each region by one wire between distinct labels. If $`X`$ is four-edge-connected, so is this replacement. Its vertex count drops whenever some region contains more physical vertices than occupied labels. In a quintic graph a connected three-vertex region with three occupied labels has a site of internal degree at least two, hence a separate label site of wire degree at most three. Thus in a quintic minimum the earlier replacement already excludes such a decomposition at wire connectivity four whenever any genuine region occurs, even with individual vertices present. In a minimum chosen also by edge count, three-vertex regions can themselves be replaced at equal vertex count and fewer edges. The induced-shore theorem above gives the stronger local conclusion of full support for every balanced demand with fixed boundary currents, independently of minimality.

[Exact checks of ternary subspace supports, partitions and signed native targets](verify_affine_wire_partition_ranks.py).
