# Switching two projective directions in private five-flows

Let $`f,g`$ be two circulations over $`\mathbb F_5`$ on a connected loopless cubic multigraph, with no common zero. A physical case of interest is a private zero for each circulation on a distinct edge. A smallest counterexample supplies such a circulation at every edge. The construction below allows the new current on one edge to depend on which monochromatic region contains it. Two directions can vary across arbitrarily many regions, with an exact linear-time test for the existence of a nowhere-zero result. On the cube two directions together succeed when every single direction fails. [Private flows on the original graph](FULL-FOUR-PORT-RESPONSE.md#5-every-physical-edge-is-essential-in-some-mixed-ratio-cover).

## Uniform changes and four mixed stars

Orient each physical edge once. Give edge $`i`$ its projective direction $`d_i=[f_i:g_i]`$ and write $`(f_i,g_i)=s_i p_{d_i}`$, using $`p_t=(1,t)`$ and $`p_\infty=(0,1)`$. The scale $`s_i`$ is nonzero. When the input vectors span at most a line, any nonvanishing linear form on that line solves the problem. More generally, if a direction is absent, a linear form whose kernel is the absent direction already gives a nowhere-zero flow.

Suppose all six directions occur. At a cubic star either all three directions coincide or all three are distinct, since the outward vectors sum to zero. Assign a scalar $`\theta_d`$ to each direction and put $`s_i\theta_{d_i}`$ on every edge. At a monochromatic star conservation is automatic. At each mixed star require the signed sum of these three currents to vanish. The solution space $`L\subset\mathbb F_5^6`$ contains the two-dimensional space of evaluations $`\theta_d=\ell(p_d)`$ of linear forms.

**A uniform change succeeds exactly when the mixed-star equations have rank below four.** Indeed, the six coordinate kernels in $`L`$ are distinct hyperplanes, as seen on the two-dimensional subspace of linear forms. If they cover $`L`$, the five hyperplanes other than the first partition its complement there: each covers exactly one fifth of this complement. Every intersection between two of these five therefore lies in the first hyperplane. Intersecting them with the second shows that all six contain the same codimension-two subspace. Their joint intersection in coordinate space is zero, giving $`\dim L=2`$. Conversely, when $`L`$ consists only of linear forms every rule vanishes on an observed direction. In the failure case four physical mixed stars suffice to certify the rank.

One can prescribe the nonzero output values on the two private edges. Their coordinate directions are distinct, so precisely one linear form meets the two prescribed values after dividing by the corresponding edge scales. Let $`P`$ be its kernel and $`L_0`$ the subspace of $`L`$ zero on both prescribed directions. Keeping the prescriptions, a uniform repair exists exactly when evaluation at $`P`$ is nonzero on $`L_0`$. Necessity follows because the base solution vanishes at $`P`$. For sufficiency, on the affine space of allowed rules the other four coordinates each forbid at most one fifth of the points: the coordinate at $`P`$ varies by assumption and the other three are already nonzero at the base point. Their union leaves at least one fifth available.

## Regional changes with a bounded certificate

For each direction join its physical edges across monochromatic vertices. The resulting connected sets of edges will be called regions. A single edge with mixed stars at both ends is a region. Give every region in two chosen directions $`P,Q`$ a separately adjustable scalar, and keep a single scalar for each of the other four directions. Apply each scalar to the original scale $`s_i`$. Monochromatic stars still conserve, and a mixed star contains at most two adjustable regions.

Normalize one of the four common nonzero scalars to one, using global scaling. For each of the $`4^3=64`$ remaining assignments test the stars as follows.

1. A row with no adjustable region is checked directly. A row with one fixes its scalar. A row with two gives an invertible affine equation $`z_B=a z_A+b`$ with $`a\ne0`$.
2. Form a graph on the adjustable regions with one edge for each such two-variable row. In every connected component, choose a rooted spanning tree. Composing the affine equations along the tree expresses every scalar as $`a_v t+b_v`$, with $`a_v\ne0`$, for one root scalar $`t\in\mathbb F_5`$.
3. For each root value check all nonvanishing conditions, single-variable rows and nontree rows in the component. Any surviving choice lifts along the tree. Choices in different components are independent.

This decides the entire stated family in $`O(|V|+|E|)`$ time over the fixed field. It also constructs the physical currents. Given failure, each common assignment exhibits either a single failed fixed row or one component ruling out all five root values. For each value it suffices to record one nonvanishing, single-variable or nontree test and the tree paths determining the scalars in that test. Thus at most 320 tests, each using at most two physical region-graph paths, certify all failures. Their lengths can depend on the original graph. The proof also allows any set of split directions for which no mixed star uses three split directions. If the two private currents are prescribed, enumerate all common scalar assignments without the scaling normalization and impose the two prescriptions on their respective scalar variables.

**Exact criterion at a fixed linear baseline.** Choose $`\ell`$ with kernel $`P`$ and fix all four common scalars to its evaluations. Subtracting the baseline simplifies each two-variable equation to
```math
 z_B=\frac{\det(p_Q,p_R)}{\det(p_P,p_R)}\,z_A,
```
where $`A`$ is a region of direction $`P`$, $`B`$ one of direction $`Q`$, and $`R`$ the third direction at their star. Indeed the original signed scales satisfy $`c_Pp_P+c_Qp_Q+c_Rp_R=0`$, and taking the determinant with $`p_R`$ gives the displayed multiplier $`-c_P/c_Q`$. Every one-variable row pins the change to zero. A component containing a $`P`$-region can be repaired exactly when all three conditions hold:

- it has no pinned region,
- the product of multipliers along every cycle is one, taking inverses on reverse traversal,
- the tree multipliers $`a_B`$ on its $`Q`$-regions take fewer than four distinct values.

The first two conditions give a nonzero root parameter and coefficients $`z_v=a_v t`$. Each $`P`$-region requires $`t\ne0`$. Each $`Q`$-region forbids only $`t=-\ell(p_Q)/a_B`$. Components without a $`P`$-region may keep the baseline. Consequently every nonflowable graph with these two input circulations exhibits a pin, a cycle with nonunit product, or all four transported values in an affected component, for **every ordered choice** of $`P,Q`$. The test uses only the regions and the third direction at each mixed star.

For a strict example, take the cube on $`0,\ldots,7`$, orient $`v\to v\mathbin{\mathrm{xor}} b`$ when the latter is larger, and order edges first by $`v`$ and then by $`b=1,2,4`$. Two private inputs in that order are
```math
 \begin{aligned}
 f&=(0,1,4,4,1,4,2,3,3,1,4,3),
 \\ g&=(1,0,4,3,3,4,1,2,1,3,4,4).
 \end{aligned}
```
The mixed equations have rank four. Splitting any single direction still fails. The successful unordered pairs of directions are exactly $`\{1,2\}`$ and $`\{1,3\}`$. For the first, one resulting physical flow is $`(3,1,1,1,2,2,4,3,4,2,1,1)`$. The [finite verifier](verify_projective_region_switches.py) compares every zero-, one- and two-direction test with all 156 actual nowhere-zero flows of the cube.

## Three private witnesses and nine projective directions

Suppose $`e,f`$ are adjacent at $`v`$, with fixed private flows $`\phi,\psi`$ zero on $`e,f`$ respectively. Let $`k`$ be any edge away from $`v`$ admitting a private flow. Assume the graph has no nowhere-zero five-flow. For at least two thirds of all private flows $`\omega`$ at $`k`$, the actual triples $`(\phi_i,\psi_i,\omega_i)`$ have at least nine distinct projective directions in $`\mathrm{PG}(2,5)`$.

At $`v`$, the three possible positions of the exceptional port in the nonzero outward row of $`\omega`$ occur equally often. Thus $`\omega_e/\omega_f`$ has three equiprobable values after accounting for the two fixed reference orientations. On $`e,f,k`$ the three projective points have exactly their respective first, second and third coordinates zero. The determinant of their three rows is
```math
 \psi_e\omega_f\phi_k+\omega_e\phi_f\psi_k .
```
Its vanishing excludes at most one of the three ratios from the noncollinear choices. For every other choice the data span the plane, and the three coordinate lines are tangent to the observed point set at the three distinct marked points. [The actual three-port marginal](THREE-PRIVATE-FLOW-NORMALIZATION.md#1-the-actual-three-port-marginal-and-a-global-maximum).

Every projective line must meet the observations: a disjoint line gives a linear combination nonzero on every edge. Conversely, no full line lies among the observed points. A noncoordinate line contained in the set would have to pass through all three coordinate tangencies, contradicting their noncollinearity. A coordinate line contains just its marked point of the set. Blokhuis's theorem for a nontrivial blocking set in a prime projective plane now gives at least $`3(5+1)/2=9`$ points. The verifier also checks this special bound directly by exhausting all eight-point candidates after diagonal coordinate normalization. These conclusions constrain every pair of adjacent private witnesses while allowing the other physical edges and the graph order to vary. They leave open whether some choice of input witnesses or regional changes always gives a five-flow. [Blokhuis, *On the size of a blocking set in PG(2,p)*](https://doi.org/10.1007/BF01305953).

At equality every observed direction is the exact zero class of two projectively distinct physical circulations in this same three-dimensional span. Indeed, the equality clause of the blocking-set theorem gives exactly two tangent lines at each of the nine points. Each tangent is the kernel of one projective linear form, and that form vanishes on exactly the physical edges in the indicated direction. In particular each of the three marked edges has a second private witness within the original span. [Blokhuis, Brouwer and Wilbrink, Theorem 2.1](https://doi.org/10.1515/advg.2003.2003.s1.245).
