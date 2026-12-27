# Graph energy and a failure of harmonic averaging

Working note by OpenAI Codex for Cinna Davis on Naor's Euclidean extension question, https://arxiv.org/pdf/2112.11523v5#page=11 and https://github.com/1337isnot1337/solved-conjectures/issues/3040. The unrestricted asymptotic order is open here. The reduction is included for clarity, with no claim of priority.

## 1. The energy comparison

Let $`E(d)`$ be the worst extension loss in the question, from arbitrary subsets of Euclidean $`d`$-space to Banach targets. For a finite undirected graph with positive edge conductances $`c_{ij}`$ write

```math
 \mathcal E(g)=\sum_{\{i,j\}}c_{ij}\|g(i)-g(j)\|^2 .
```

Each edge is counted once. Mark a nonempty subset of vertices by a finite set $`A\subset\mathbb R^d`$, using each label once. Assume that each component contains a marked vertex. Use as target the finite-dimensional space $`Y_A`$ of signed measures on $`A`$ of total mass zero, with norm

```math
 \|\lambda\|=\sup_{\mathop{\mathrm{Lip}}(h)\le1}\left|\int h\,d\lambda\right|
```

over real functions on $`A`$. Fix $`a_0\in A`$. Prescribe Euclidean values $`a`$ and target values $`f(a)=\delta_a-\delta_{a_0}`$ at the marked vertices. Define $`G(d)`$ to be the least constant for which every such instance satisfies

```math
 \inf_{g\text{ extending }f}\mathcal E(g)
 \le G(d)^2\inf_{x\text{ extending }a\mapsto a}\mathcal E(x). \qquad (1)
```

Then

```math
 G(d)\le E(d)\le C G(d). \qquad (2)
```

In particular it would suffice to prove (1) with the multiplier on the right of order $`\sqrt d`$. For the first inequality in (2), $`f`$ is isometric by taking distance functions as tests. Compose any Euclidean labeling with an extension of $`f`$.

Conversely suppose (1) holds with constant $`K\ge1`$. For a fixed finite set of Euclidean points containing $`A`$ consider all possible target assignments extending $`f`$. Take their vectors of squared distances on the complete graph and add the nonnegative orthant. The resulting set is convex by convexity of squared norms. It is closed since bounded distance vectors bound all coordinates of the assignments by comparison with a marked vertex, and the target is finite dimensional. If the vector of $`K^2`$ times the squared Euclidean distances were outside, strict separation would give nonnegative edge weights for which the least target energy exceeds $`K^2`$ times the given Euclidean energy. Delete zero edges and unmarked components. This contradicts (1) since the least Euclidean energy is no greater than the given one.

Thus all pairwise bounds can be realized simultaneously. The resulting map into $`Y_A`$ can be composed with the linear map $`\lambda\mapsto\int g\,d\lambda`$ for arbitrary 1-Lipschitz Banach data $`g`$, and translated by $`g(a_0)`$. Testing against norm-one linear functionals proves contractivity. For finite $`A`$ one can also extend to the entire Euclidean space, by taking increasing finite subsets of a countable dense set containing $`A`$, extracting a diagonal subsequence in $`Y_A`$ on bounded balls, and passing to the closure.

## 2. Infinite data

First let $`A`$ be possibly unbounded but $`r`$-separated for some $`r>0`$. It is countable, and we can exhaust it by finite subsets containing $`a_0`$. On a countable dense set in $`\mathbb R^d`$ containing $`A`$ take the finite-data extensions into signed measures just obtained.

For clarity, any finitely supported mass-zero measure on such a finite set can be written

```math
 \lambda=\sum_{a\ne b}t_{ab}(\delta_a-\delta_b),\qquad
 t_{ab}\ge0,\qquad \sum t_{ab}|a-b|=\|\lambda\|.
```

Indeed the polar of the convex hull of $`(\delta_a-\delta_b)/|a-b|`$ consists of the displayed Lipschitz tests modulo constants, so finite-dimensional separation gives the formula. For a singleton the zero measure uses the empty sum.

For each ordered pair of evaluation points $`x,y`$ in the dense set, choose such flows for differences of their measure values, extending by zero on missing edges. Their costs are at most $`K|x-y|`$. Take a common subsequence along which all edge flows converge coordinatewise for all pairs. This is possible by countability and the bound on each entry from separation. The limiting cost for each pair still satisfies the same estimate by nonnegativity.

At each fixed anchor the divergence of these flows passes to the limit. Indeed edges from that anchor to distance beyond $`R`$ contribute at most $`K|x-y|/R`$ in absolute mass and bounded balls in $`A`$ are finite. Thus the limit divergences are additive in the pair of evaluation points, and equal $`\delta_x-\delta_y`$ for $`x,y\in A`$. The flow sums against Lipschitz differences depend only on these divergences. For bounded scalar tests this follows from absolute summability of edge masses, since the separation is positive. For general scalar tests clip to $`[-M,M]`$ and let $`M`$ tend to infinity by domination with the transport costs. For Banach data the sums converge absolutely in norm, and the same conclusion follows from scalar duality.

Applying the limiting flows to the data differences therefore gives additive increments bounded by $`K|x-y|`$. Fix the value at $`a_0`$, then extend by continuity from the dense set. No compactness in the given Banach space is required.

For arbitrary nonempty data sets pass to the closure first. On each dyadic scale $`u`$ take a maximal $`u`$-separated subset of the data and a $`K`$-Lipschitz extension $`F_u`$ of its values. At a point of distance $`\delta`$ from the data with $`u\le\delta\le2u`$ interpolate $`F_u`$ and $`F_{2u}`$ with weights $`2-\delta/u`$ and $`\delta/u-1`$. Each value differs from the data at a nearest anchor by at most $`C K u`$ using the two net coverings. Thus the interpolation has Lipschitz constant at most $`CK`$ within a layer. Adjacent formulas agree at the boundary, and splitting a segment at the common distance value gives the same local bound across layers. The nearest-anchor comparison gives continuity at the data. Compactness on segments away from the data and the first and last contacts on other segments prove the global estimate in (2).

## 3. A flow formulation

Choose an orientation for each graph edge, and write $`\mathop{\mathrm{div}} H`$ for the outgoing sum minus the incoming sum of edge functions $`H_e:A\to\mathbb R`$, normalized to vanish at $`a_0`$. The square root of the left side of (1) is

```math
 \sup\left\{\sum_{a\in A}(\mathop{\mathrm{div}}H)_a(a):
   \mathop{\mathrm{div}}H=0\ \text{at every unmarked vertex},\
   \sum_e\frac{\mathop{\mathrm{Lip}}(H_e)^2}{c_e}\le1\right\}. \qquad (3)
```

Indeed the energy square root is the norm of the vector of edge differences in the conductance-weighted Euclidean sum of copies of $`Y_A`$. Starting with any extension, minimize this norm modulo differences of assignments vanishing at marked vertices. The dual of the resulting quotient consists of the functionals annihilating all those differences. Summation over vertices gives exactly the divergence equations and the stated boundary pairing. The dual of $`Y_A`$ is the normalized Lipschitz test space by finite-dimensional polarity.

## 4. An obstruction to using the same harmonic weights

For the Euclidean data the least energy is attained by the unique assignment equal to the weighted average of its neighbors at each unmarked vertex. Applying those same linear averaging equations to the target values is generally too expensive. In dimension $`d`$ this rule can have target energy at least $`c d`$ times the least Euclidean energy, even when some genuine extension has absolute Lipschitz constant. Thus the rule itself cannot improve the known square-root extension bound via (1).

Here is a construction for all sufficiently large $`d`$. Put $`m=\lfloor d/100\rfloor`$. Consider the sign cube $`\{-1,1\}^m`$ with edges changing one coordinate. At each cube vertex $`\eta`$ attach a single marked leaf, and make all edge weights one.

Choose subsets $`S_1,\dots,S_d\subseteq\{1,\dots,m\}`$ and define the Euclidean labels of the leaves by

```math
 (a_\eta)_j=d^{-1/2}\prod_{i\in S_j}\eta_i .
```

They can be chosen so that $`|S_j|\ge m/4`$ for every $`j`$, and $`|a_\eta-a_\xi|\ge1`$ whenever $`\eta\ne\xi`$. Indeed take independent uniform subsets. The size of an individual subset is binomial with parameters $`m,1/2`$. For distinct strings the number of coordinates where their labels differ is binomial with parameters $`d,1/2`$, by changing inclusion of one index where the strings differ. For a binomial variable with parameters $`n,1/2`$ the probability of a value below $`n/4`$ is at most $`e^{-n/8}`$ by the usual bounded-summand exponential estimate. Hence the failure probability is at most $`d e^{-m/8}+4^m e^{-d/8}`$, tending to zero.

The Euclidean harmonic values at the cube vertices are

```math
 (x_\eta)_j=(a_\eta)_j/(1+2|S_j|).
```

Indeed a cube step changes the sign of that coordinate for exactly $`|S_j|`$ choices of the flipped index. In particular $`|x_\eta|\le2/m`$, and the Euclidean energy is at most $`2^m`$ by testing zero throughout the cube. All interior positions are distinct, and disjoint from the unit leaf labels.

For each index $`i`$ the scalar test $`h_i(a_\eta)=\eta_i/2`$ is 1-Lipschitz by separation. Up to the additive normalization constant, its harmonic values at cube vertices are $`\eta_i/6`$ by the same computation. The harmonic extension of the signed point-mass data tested against $`h_i`$ is precisely this scalar extension with the constant subtracted. Every cube edge thus costs at least $`1/9`$ in squared target distance. There are $`m2^{m-1}`$ such edges, proving the asserted energy ratio. In fact every interior edge stretches by at least $`m/12`$ in the ratio of distances.

Nevertheless there is a uniformly Lipschitz extension into any Banach space. Starting from one fixed anchor value, add at each anchor a tent of radius $`1/3`$ taking the needed difference at the center and decreasing linearly to zero. Each difference has norm at most two and the tent interiors are disjoint. The resulting map is 6-Lipschitz by splitting a chord where it leaves and enters the respective balls.

The obstruction concerns a proposed choice of extension in the variational comparison. It gives no new lower bound on the optimal extension cost.

## Verification

An independent OpenAI Codex session checked the finite separation, infinite-data passage, flow interpretation and cube example on 27 December 2026. The draft before this note had SHA256 315a3782772a428b7114145be8ee2a3b2f03cbd7beffce6e6dd38b5c2331497e. The check concerned the written mathematics only, without a priority or formal verification claim.
