# Intermediate bounds for discrete problems

These are partial Lean proofs on the research branch. The [tracking note](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7955869392) records the searches and the comparison with existing work. None of these files changes the published verification badges.

## Cycles and cages

* [Gyárfás](Conjectures/GyarfasNearlyBipartite.lean) uses the shift by one along an odd cycle to bound the number of vertices in an independent set. A nearly bipartite graph cannot contain two vertex-disjoint odd cycles. The rest of the [finite reduction](https://github.com/1337isnot1337/solved-conjectures/issues/808) remains open here.
* [Rainbow cycles](Conjectures/RainbowSevenCycle.lean) bounds a compatible edge family by the palette size, transports compatibility to a larger graph and excludes crossing a cut vertex in a simple cycle. The extremal estimates in [the four questions](https://github.com/1337isnot1337/solved-conjectures/issues/1470) require more.
* [Arbitrary girth](Conjectures/BermondBollobasAllGirthsPolys.lean) gives the degree and leading coefficient of the walk polynomials, a range estimate from tree sphere sizes, and truncated logarithmic energy inequalities. These are additional ingredients for [the fixed-degree cage problem](https://github.com/1337isnot1337/solved-conjectures/issues/1543). The full spectral argument is still missing.

[Cyclic indexing](Conjectures/RainbowExtrema.lean) gives a second description of rainbow cycles with indices modulo the cycle length. It proves the palette bound and defines the extremal functions. [Charge and variance](Conjectures/RainbowCombinatorics.lean) proves a lower bound on the edge weight after reweighting by degree. It holds for every real parameter. The four-set estimate assumes the four label implications. [Walk estimates](Conjectures/RainbowWalks.lean) constructs a common closed walk of length seven under the clique hypotheses. A step is still needed to obtain a simple cycle.

[The spectral estimates](Conjectures/CageSpectrum.lean) pair adjacency and error eigenvalues in the four girth and diameter settings. They also cover the trigonometric identity for the walk polynomials, the lower bound outside the spectral band and monotonicity of the Kesten–McKay density as a function of the squared argument. The product estimate assumes a lower bound on the product. The counting argument assumes equal fiber sizes. The graph-sequence argument for [the cage question](https://github.com/1337isnot1337/solved-conjectures/issues/1543) still needs these hypotheses established in context.

### Triangle degree sums

For [Erdős 1033](https://github.com/1337isnot1337/solved-conjectures/issues/1361), the [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/9e935b7aa5cd4d26c99738d41c3c2f9f9e6c2b88/results/erdos-1033-triangle-degree-sums/PROOF.md) credits [Wouter CvB](https://woutercvb.github.io/Erdos1033_smalloptimization.pdf) for the optimized polynomial and construction, following [rickyc and ChatGPT](https://www.erdosproblems.com/forum/thread/1033). The graph lower bound is the new part of the written result.

* [The constant](Conjectures/Erdos1033Defs.lean) is the unique zero of the given polynomial in $`(1.46387722696,1.46387722697)`$. The [optimizer](Conjectures/Erdos1033ScalarOpt.lean) uses a tighter rational enclosure for the denominator and the double root.
* The [sum of squares](Conjectures/Erdos1033Maximum.lean), [four boundary estimates](Conjectures/Erdos1033Boundary.lean) and [motion along a line](Conjectures/Erdos1033Cut.lean) prove the entire [scalar maximum](https://github.com/1337isnot1337/solved-conjectures/blob/9e935b7aa5cd4d26c99738d41c3c2f9f9e6c2b88/results/erdos-1033-triangle-degree-sums/optimization.md). For $`L\ge1`$, $`a,c\ge0`$, $`1+a+2c\ge y`$ and $`a+c\le(y-1/2)/2`$, the objective is at most $`1/2`$. Equality holds precisely at the prescribed optimizer. The weighted mean degree there is $`1/2`$.
* [Both top-edge certificates](Conjectures/Erdos1033TopEdge.lean) apply on the closed parameter triangle. The regularity estimate uses $`u<m`$.
* In the [two-block calculation](https://github.com/1337isnot1337/solved-conjectures/blob/9e935b7aa5cd4d26c99738d41c3c2f9f9e6c2b88/results/erdos-1033-triangle-degree-sums/two-block-scalar.md), [completion of squares](Conjectures/Erdos1033TwoBlockScalar.lean) reduces the analytic case to a quartic. The [sign proof](Conjectures/Erdos1033Quartic.lean) uses the four intervals between $`0,1,r,8,100`$ that would contain distinct roots if the value at $`r\in[1,8]`$ were positive. That contradicts the zero discriminant.

The [upper construction](Conjectures/Erdos1033UpperBound.lean) now gives an explicit threshold. For every integer $`n\ge 1000`$ there is a simple graph on $`n`$ vertices with more than $`n^2/4`$ edges in which every triangle has degree sum at most $`yn+300`$.

1. The [four parts](Conjectures/Erdos1033Butterfly.lean) are disjoint finite types. In the $`AX`$ rectangle, [consecutive runs](Conjectures/Erdos1033Runs.lean) fill out whole periods of the columns and part of a final period. Inside $`W`$ the [circulant](Conjectures/Erdos1033Circulant.lean) gives each vertex the same number of neighbors on either side.
2. The [floors](Conjectures/Erdos1033Rounding.lean) leave room for the circulant. The [degree loss](Conjectures/Erdos1033DegreeBounds.lean) is at most ten in each of the first three parts. Each vertex in $`W`$ gains at least 97, and no vertex gains more than 100.
3. The [total degree](Conjectures/Erdos1033Orders.lean) is strictly greater than $`n^2/2`$. The only triangle types are $`APX`$, $`AWW`$ and $`WWW`$. Their ideal degree sums are $`yn`$, $`yn`$ and $`3tn<yn`$, respectively. Relabeling preserves every degree.

The general graph lower bound and the remaining finite certificates are outside this checkpoint.

## The regular simplex as a sphere cover

For [the covering problem](https://github.com/1337isnot1337/solved-conjectures/issues/1590), write $`r=\lfloor n/2\rfloor`$, $`s=\lceil n/2\rceil`$ and $`\lambda=\sqrt{rs/((r+1)(s+1))}`$. The known [simplex benchmark](https://github.com/1337isnot1337/solved-conjectures/blob/9e935b7aa5cd4d26c99738d41c3c2f9f9e6c2b88/results/simplex-sphere-cover/proof.md) is $`D_n=\sqrt{2+2\lambda}`$. The [source notes](https://github.com/1337isnot1337/solved-conjectures/blob/9e935b7aa5cd4d26c99738d41c3c2f9f9e6c2b88/results/simplex-sphere-cover/sources.md) discuss earlier work by Hadwiger, Voronov and others.

* [Faces](Conjectures/SimplexCoverFaces.lean) gives the inner products of centered face vectors. The two balanced complementary faces away from a fixed index attain distance $`D_n`$ after normalization.
* [Disjoint supports](Conjectures/SimplexCoverSupport.lean) gives a Cauchy–Schwarz estimate for arbitrary centered vectors, including zero. The [transfer argument](Conjectures/SimplexCoverCell.lean) allocates each coordinate excess to the vector with the larger coordinate, then subtracts the mean of the transfer. The two resulting vectors have disjoint excesses. Their sum is unchanged and the sum of their squared norms cannot decrease. This proves the diameter bound without differentiating at an extremal pair.
* [An orthonormal basis](Conjectures/SimplexCoverAmbient.lean) identifies the centered hyperplane with $`\mathbb R^n`$. The $`n+1`$ spherical cells cover the unit sphere and each has diameter exactly $`D_n`$ for $`n\ge2`$. [Radial extension](Conjectures/SimplexCoverDefs.lean) gives a cover of the unit ball of diameter at most $`D_n`$ in each part. In the normalization of the paper, $`u_{\rm sphere}\le u_{\rm ball}\le D_n/2`$.

### Eight sets in four dimensions

The [four-dimensional example](https://github.com/1337isnot1337/solved-conjectures/blob/9e935b7aa5cd4d26c99738d41c3c2f9f9e6c2b88/results/simplex-sphere-cover/limit.md) uses eight sets in antipodal pairs. It is separate from the five-set minimax problem.

* Start with the [deformed corners](Conjectures/SimplexCoverCube.lean) of a four-dimensional cube. The [covering proof](Conjectures/SimplexCoverLayers.lean) subtracts a multiple of the corner until a coordinate reaches zero. Subtracting each lowest positive level then expresses the remainder as a nonnegative combination of partial corners.
* The [coordinate estimates](Conjectures/SimplexCoverSigns.lean) bound the inner products of the generators. If two signs agree at a second coordinate, use [reflection in the distinguished axis](Conjectures/SimplexCoverReflect.lean). Otherwise use the [midpoint axis](Conjectures/SimplexCoverAxis.lean). The [resulting inequality](Conjectures/SimplexCoverOpposite.lean) gives $`x\cdot y\ge-63/130`$ for unit vectors from one set.
* [Odd extension](Conjectures/SimplexCoverOdd.lean) gives a real 1-Lipschitz function from the signed norm on each pair of cones. For every vector $`x\in\mathbb R^4`$, one of the four functions satisfies $`|f_i(x)|\ge \sqrt{67/260}\,\|x\|`$. In particular [the squared absolute margin](Conjectures/SimplexCoverMargin.lean) is at least $`67/260`$.

### Repeating the four-dimensional example

Split $`n=4q+r`$ coordinates into $`q`$ [blocks of four](Conjectures/SimplexCoverBlocks.lean) and $`r`$ singletons. All blocks admit the same margin $`a=\sqrt{67/260}`$. Set $`t=a/(\sqrt{q+r}+2)`$. There are $`n`$ [positive levels](Conjectures/SimplexCoverLevels.lean) and one extra set on which every function is at most $`t`$. Two points in the same set satisfy $`\|x+y\|\ge 2t`$. This gives [covers of the sphere and ball](Conjectures/SimplexCoverRepeat.lean) with largest diameter at most $`2-t^2`$.

For either normalized optimum $`u_n`$, the [deficit estimate](Conjectures/SimplexCoverDeficit.lean) is

```math
 n(1-u_n)\ge \frac{67}{130}\left(1-\frac{8}{\sqrt{n}+8}\right)^2.
```

The right side tends to $`67/130`$. The corresponding deficit for the regular simplex is at most $`1/2`$ in every positive dimension. The new covers therefore [improve on that benchmark](Conjectures/SimplexCoverImprovement.lean) in every sufficiently large dimension. The proof of this last statement does not need a limit for the optimum.

If the normalized deficit converges, the limit is at least $`67/130`$. Existence, the upper bound for the limit, optimality in low dimensions and improvement in **every** dimension from five onward remain outside these checks.

## Density bounds

* [Density Folkman numbers](Conjectures/FolkmanDensity.lean) converts a uniform bound on hitting maximum independent sets into a graph on at most $`B r^3 k (\log(2k))^B`$ vertices. The hypothesis `UniformHittingSpec` is the missing input to that result. The file also proves the vertex lower bound and estimates for balanced clique blow-ups and the relay construction. See [the hitting-set problem](https://github.com/1337isnot1337/solved-conjectures/issues/1631).
* [Linear hypergraphs](Conjectures/YanPengLinearPerfection.lean) proves the clique lower bound in [Yan and Peng's question](https://github.com/1337isnot1337/solved-conjectures/issues/1648). The upper bound remains open in this formalization.
* [Slow bases](Conjectures/RuzsaSlowBases.lean) combines finite stages given support and representation estimates. It also proves carry determination, counts roots of a two-parabola equation and splits an exponential moment. Constructing the stages at the [proposed rate](https://github.com/1337isnot1337/solved-conjectures/issues/1533) remains open in Lean.

### Linear hypergraphs and Steiner systems

Suppose every pair in a family on $`t\ge 2`$ vertices belongs to an edge, and assume the Lagrangian density equals $`(t-1)_r/(t-1)^r`$. Then the [ordinary Turán density](Conjectures/YanPengTuran.lean) has the same value. On $n$ vertices the lower bound uses $`t-1`$ equal parts of size $`\lfloor n/(t-1)\rfloor`$ and allows extra vertices. The proof takes the limit of the edge count divided by $`\binom nr`$. The [Steiner case](Conjectures/YanPengSteiner.lean) includes exact counts for vertex degrees and the number of edges.

The [pair links](Conjectures/YanPengCells.lean) give the edge probability with two draws fixed. Let $x$ be a positive maximizing probability vector, $P$ the edge probability and $c$ any real vector. The [variation argument](Conjectures/YanPengVariation.lean) compares the polynomial at $`x+zc`$ with

```math
 P\left(1+z\sum_i c_i\right)^r.
```

After normalization the comparison has a local maximum at zero. Differentiating twice proves that the matrix with entries $`1-h(u,v)`$ is positive semidefinite, where $h$ is the pair link. Consequently [the square root of the pair link obeys the triangle inequality](Conjectures/YanPengOptimum.lean) on the support. The proof also yields the missing-mass identity in [the cell argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/yan-peng-linear-perfection/CELLS.md).

The [quadratic-range estimates](Conjectures/YanPengQuadratic.lean) bound the number of vertices removed in the pruning step, partition edges by disjoint traces and sum bounds over dyadic levels. These checks leave the embedding argument and the Lagrangian upper bound unproved in Lean.

### Maximum independent sets

The [finite graph proof](Conjectures/DensityFolkmanDefs.lean) uses Mathlib’s clique and independent-set definitions. It proves the complement translation, the balanced blow-up estimates and the [conditional Folkman bounds](https://github.com/1337isnot1337/solved-conjectures/blob/9e935b7aa5cd4d26c99738d41c3c2f9f9e6c2b88/results/bollobas-erdos-tuza-maximum-sets/density-folkman.md) with the lower and upper bounds on the same graph. The logarithmic exponent in the assumed estimate is a natural number here.

The [incidence argument](Conjectures/DensityFolkmanSymplectic.lean) checks both directions of the [lifting step](https://github.com/1337isnot1337/solved-conjectures/blob/9e935b7aa5cd4d26c99738d41c3c2f9f9e6c2b88/results/bollobas-erdos-tuza-maximum-sets/lines.md). A nonempty independent set in the lift maps injectively to one in the base graph at a common point. In the other direction, choosing one available preimage per vertex lifts an independent set into the prescribed subset. With at least one line the independence number is exactly $`s`$ if the base graph has independence number $`s`$ and the incidence maps are injective with independent images. The incidence axioms and the variance bound are hypotheses. The file also proves the count of exceptional points from that variance bound.

The [routing calculations](Conjectures/DensityFolkmanAccounting.lean) count blocked slots at senders and relays. They characterize strict order on selected leaves by the existence of cuts in the binary tree. The last cancellation uses the total charge inequality as an input. Constructing the network and proving the uniform hitting estimate remain open in Lean.

### Positive summands and the endpoint estimates

[Ordered representations](Conjectures/RuzsaCounts.lean) identifies the finite count with a set of pairs. For an arbitrary set both summands must be positive. When every member is positive the extra conditions can be dropped. This distinction matters for sets containing zero.

* [Carries](Conjectures/RuzsaTransfer.lean) shows that equal digit bins and equal residues for a common incoming carry determine the quotient. The transfer calculation gives a congruence for the neighboring digit.
* [Root separation](Conjectures/RuzsaRoots.lean) treats two solutions to the weighted quadratic over a field. The integer determinant estimate uses a separate divisibility hypothesis.
* [Coloring](Conjectures/RuzsaColoring.lean) gives a common safe cut, affine lifting and score inequalities.
* [Moments and boxes](Conjectures/RuzsaMoments.lean) gives the convexity estimates, the submatching expansion and a bound on the error in a truncated box sum. These estimates still need to be assembled into the full construction.

## Expanding sets

[Permutation groups](Conjectures/PermutationGroupExpanders.lean) connects bias to generation and proves the normal extension step, the estimate for skipping identities, and a two-sided estimate for adjoining inverses. The recurrence gives $`T(n)\le 2CBn`$ for $`n\ge1`$ when $`2^a\ge 2C`$. A nonterminal step must have positive child size at most $`n/2^a`$. No estimate on $`T(0)`$ is assumed. This proves part of [the analysis](https://github.com/1337isnot1337/solved-conjectures/issues/1639). A full construction of the generating lists is still needed.

[The abelian bias lemmas](Conjectures/JalanMoshkovitzBiasCore.lean) give a phase triangle inequality, a disjoint-pair selection argument, a symmetrization bound, the crowded-incidence inequality and a lower bound for even walk polynomials. The list balancing and register schedule lemmas are partial steps toward [the construction](https://github.com/1337isnot1337/solved-conjectures/issues/1599).

[Quantitative bounds](Conjectures/PermExpandersAccounting.lean) covers dyadic batching, valency separation for the Johnson action under the stated size hypotheses, and scalar estimates for squaring and rounding. It leaves the group decomposition and the algorithmic argument open.

The [complex regular representation](Conjectures/PermExpandersSpectral.lean) gives an independent bias argument. For a list with bias less than one, its support generates the group. On functions with mean zero the sum of squared displacements over the group is exactly twice the group order times the squared norm.

[Simple coordinates](Conjectures/PermExpandersSyncGroups.lean) proves the selection step in [synchronization](https://github.com/1337isnot1337/solved-conjectures/blob/9e935b7aa5cd4d26c99738d41c3c2f9f9e6c2b88/results/permutation-group-expanders/synchronization.md). For surjections onto simple groups, the retained coordinates give a direct product isomorphic to the quotient by the intersection of **all** kernels. The proof lifts each coordinate separately and verifies commutation modulo that kernel. For a minimal normal subgroup $`F`$, at most $`\lfloor\log_2 |F|\rfloor`$ conjugates of a proper subgroup have trivial intersection. The first subgroup already cuts the order at least in half.

The [finite group calculations](Conjectures/PermExpandersGroupTools.lean) include the odd-order collision rule, a centralizer bound and the exact inverse-pair correction. The subgroup alternative assumes $`|G|\ge L^L`$ with $`L\ge 2`$. It gives an element of order at least $`L`$ or a subgroup with order between $`L`$ and $`L^2`$. That size assumption limits its use in the [rounding argument](https://github.com/1337isnot1337/solved-conjectures/blob/9e935b7aa5cd4d26c99738d41c3c2f9f9e6c2b88/results/permutation-group-expanders/rounding.md).

## A planar distance estimate

The angular integral in [Bessel.lean](Conjectures/Bessel.lean) is nonnegative on $`[0,1]`$ and bounded in absolute value by $`3/\sqrt{t}`$ for $`t\ge1`$. Split the integral at distance $`1/\sqrt{t}`$ from its endpoints and integrate by parts in the middle. If consecutive positive distances grow by a factor of at least four, [the geometric sum](Conjectures/BukhIndependentDistancesExt.lean) gives

```math
 \sum_j \max(0,-J_0(d_j r)) \le 6 \qquad (r\ge 0).
```

The algebraic implication $`q\ge 1+k/6`$ assumes $`q>0`$, $`p\ge 1/q`$ and $`kp\le 6(1-p)`$. Deriving those inputs from a coloring would require a separate argument. The [main independent-distance rate](https://github.com/1337isnot1337/solved-conjectures/issues/1540) already has its own proof.

## Reproduction

From a checkout with the pinned Lean and Mathlib dependencies built, run

```sh
cd lean
lake env python3 -B ../research/discrete-bounds-lean/check.py
```

The checker uses a fresh build directory and treats warnings as errors. It checks that the root imports every file, audits all declarations including private ones, and replays the same modules with the pinned kernel checker. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

OpenAI Codex and Cinna Davis continued the drafts written with Gemini 4 Neon in Antigravity. OpenAI Codex repaired the proofs and checked the files. The written results have separate authorship records. If you use these formalizations, please cite the relevant repository commit.
