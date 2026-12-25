# How much can distant identifications cost a self-avoiding walk?

**Unreviewed candidate, 25 December 2026.** The planned reviews ended before a verdict. The finite checks cover only the counting steps. See https://github.com/1337isnot1337/solved-conjectures/blob/research/research/square-lattice-saw/CONFINEMENT-AUDIT.md for the record.

Fix $`d\ge5`$. Suppose $`X`$ is an infinite connected simple graph and every induced ball of radius $`R`$ in $`X`$ is a rooted lattice ball in $`\mathbb Z^d`$. Write $`c_n(X,o)`$ for the number of $`n`$-step self-avoiding walks from $`o`$. Write $`\mu`$ for the connective constant of the lattice. All steps are nearest-neighbor, all walks have distinct vertices, and all logarithms are natural.

**Proposed theorem.** Put $`a=2(d-1)/3`$. There are constants $`C,c>0`$ depending only on $`d`$ such that for all sufficiently large $`R`$ and every root,

```math
 \mu\exp(-C R^{-a})\le\liminf_{n\to\infty} c_n(X,o)^{1/n}
 \le\limsup_{n\to\infty} c_n(X,o)^{1/n}\le\mu.
 \tag{1}
```

This order is sharp. For the cylinder $`X_w=\mathbb Z\times(\mathbb Z/w\mathbb Z)^{d-1}`$ with the coordinate steps and all sufficiently large integers $`w`$,

```math
 c w^{-a}\le\log\frac{\mu}{\mu(X_w)}\le C w^{-a}.
 \tag{2}
```

The cylinder is transitive, so its growth limit exists. Taking $`w=3R`$ gives examples for (1). These estimates address the approximation of the growth constants in https://www.erdosproblems.com/528. They leave the exact values open.

In a block of $`m`$ steps the typical longitudinal range is of order $`\sqrt m`$. There are $`w^{d-1}`$ possible transverse positions on each level of the cylinder. The ratio $`m^2/(\sqrt m\,w^{d-1})`$ reaches constant order at $`m`$ of order $`w^a`$. We will use this ratio first to avoid collisions and then to force them.

## Walk estimates and a joining rule

Let $`c_j(x)`$ count lattice walks from zero to $`x`$. Give every walk of length $`j`$ mass $`\mu^{-j}`$ and every tuple product mass. Use

```math
 q_j(x)=\mu^{-j}c_j(x),\qquad
 G(x)=\sum_{j\ge0}q_j(x),\qquad G_{>L}(x)=\sum_{j>L}q_j(x).
```

The zero-step walk is included. We use the bounded total mass $`1\le\sum_x q_j(x)\le A`$ and convergence of the diffusively rescaled uniform walk to nondegenerate isotropic Brownian motion in the uniform topology. See Hara and Slade, https://doi.org/10.1007/BF02099530 and https://doi.org/10.1142/S0129055X9200008X, and the summary in Markering, Theorem 1.2, https://arxiv.org/pdf/2410.01507#page=3. The first bound in (3) follows from Hara's Theorem 1.1 at https://arxiv.org/pdf/math-ph/0504021#page=3. The second follows by convolution. We use Euclidean norm.

```math
 G(x)\le C(1+|x|)^{2-d},\qquad
 (G*G)(x)\le C(1+|x|)^{4-d}.
 \tag{3}
```

For the second estimate split the convolution into the two balls of radius $`|x|/2`$ about the endpoints, the remaining points within $`2|x|`$ of zero, and dyadic shells beyond. A ball of radius $`r\ge1`$ about zero has $`G`$-mass at most $`Cr^2`$. The outer shell sum converges since $`d>4`$. In particular $`G\in\ell^2`$ and $`\|G_{>L}\|_2\to0`$. Constants denoted by $`C`$ may increase.

Place two lattice walks end to start. Call the join distant if a common vertex occurs more than $`L`$ steps from the join in either walk. For any two specified lengths the mass of pairs with a distant join is at most

```math
 2A^2\sum_x G_{>L}(x)G(x)=:\epsilon_L\longrightarrow0.
 \tag{4}
```

Indeed the mass at displacement $`x`$ after $`j`$ steps, read from either end, is at most $`Aq_j(x)`$ by ignoring avoidance between the two parts. Sum over the two times and both choices of long segment.

At a join which is not distant take the first vertex of the earlier walk which lies on the later walk. Keep the earlier walk up to that vertex and the later one from there on. At most $`L`$ steps are removed on each side. The retained pieces meet only at the chosen vertex. If each block has more than $`2L`$ steps, this rule can be applied at both ends of every block using the original joins. If nonconsecutive blocks do not intersect, the result is self-avoiding. For a fixed number of blocks of prescribed lengths, the number of preimages of an output is at most $`H`$ per block, where

```math
 H=(L+1)^2(2d)^{2L}.
 \tag{5}
```

Record the two lengths removed and the ordered deleted directions. The lengths determine where to cut the output. Restoring the recorded steps then recovers each input. Deleting steps only increases the mass of an individual walk.

## Geometry of a locally lattice graph

We recall why $`X`$ is a quotient by lattice isometries. See also Benjamini and Ellis, Theorem 1, https://arxiv.org/abs/1409.7587. Label the edges out of $`o`$ with the signed coordinate vectors using a ball chart. Opposite neighbors have only the center as a common neighbor. Each nonopposite pair has one additional common neighbor, completing a square. Transport the frame along a step by reversing the incoming label, using its opposite for the forward continuation, and transporting the perpendicular labels through their squares. In a lattice chart this is ordinary parallel transport. A radius-three chart contains every neighbor of the far corner of a unit square, so exchanging perpendicular steps preserves both the endpoint and its frame. Immediate backtracking does too.

Consequently words of the same displacement reach the same endpoint and frame. This defines a covering $`\pi:\mathbb Z^d\to X`$ with $`\pi(0)=o`$. Each ball of radius $`R`$ maps onto its counterpart by lifting paths and hence bijectively by equality of sizes. Distinct points in a fiber are separated by more than $`2R`$ lattice steps. A walk in $`X`$ from $`o`$ lifts uniquely from zero. This proves the upper bound in (1).

If $`\pi(u)=\pi(v)`$, align the two frames there by a signed permutation $`S`$. Transport gives $`\pi(v+S(x-u))=\pi(x)`$ for every $`x`$. Thus the isometries preserving $`\pi`$ act transitively on each fiber. Let $`\Lambda`$ be their subgroup of translations, identified with its translation vectors. Its rank is at most $`d-1`$, since a full-rank subgroup would give a finite quotient. Each fiber is a union of at most $`2^d d!`$ translates of $`\Lambda`$, one per possible linear part. Their separation and packing in their respective affine subspaces give, for every $`x`$ and $`t\ge R/\sqrt d`$,

```math
 \#\{y:\pi(y)=\pi(x),\ |y-x|\le t\}\le C(1+t/R)^{d-1}.
```

Summing (3) over dyadic shells starting at $`R/\sqrt d`$ gives

```math
 \sum_{\substack{\pi(y)=\pi(x)\\0\lt |y-x|\le t}}G(y-x)
 \le C t/R^{d-1}.
 \tag{6}
```

Below that starting radius the sum vanishes.

There is a radial coordinate constant on fibers. Let $`W`$ be the orthogonal complement of the span of $`\Lambda`$ and $`P`$ the orthogonal projection onto $`W`$. The linear parts preserve $`W`$ by conjugation of translations. The induced affine isometries of $`W`$ form a finite group since translations in $`\Lambda`$ disappear. Averaging an orbit gives a common fixed point $`b`$. Hence $`f(x)=|Px-b|`$ is constant on fibers. At each lattice point $`x`$ choose a unit vector $`v_x`$ in $`W`$ pointing away from $`b`$ at $`Px`$, choosing any one when $`Px=b`$. Then $`f(x+t v_x)=f(x)+t`$ for $`t\ge0`$, using the same formula on real points.

## Many long blocks project without a collision

Set $`m=\lfloor\eta R^a\rfloor`$ for a small constant $`\eta>0`$. At start $`x`$ use blocks with

```math
 \left|\omega(i)-x-\frac{i}{\sqrt m} v_x\right|\lt\sqrt m/8
 \quad (0\le i\le m).
 \tag{7}
```

For all large $`m`$ their mass is at least a constant $`p>0`$ uniformly in the direction. Use a finite net of directions with mesh $`1/32`$ and the positive Brownian probabilities of the open bands of radius $`1/16`$ about the corresponding line segments after scaling. Each block increases $`f`$ by at least $`7\sqrt m/8`$, with its full range relative to the start inside $`[-\sqrt m/8,9\sqrt m/8]`$. Therefore nonconsecutive blocks have disjoint projections, even when the outward direction changes between blocks.

For a fixed start and fixed length $`j\le2m`$, the mass of lattice self-avoiding walks of diameter at most $`4\sqrt m`$ whose projection repeats a vertex is at most

```math
 C m^{3/2}/R^{d-1}\le C\eta^{3/2}.
 \tag{8}
```

To see this fix the first of the two times and the prefix ending at $`u`$. Sum the intervening segment over all lengths to every other lift of $`\pi(u)`$ within the diameter bound. Its mass is at most $`C\sqrt m/R^{d-1}`$ by (6). The prefix at its fixed length and the suffix at the length left over each cost at most $`A`$. Sum over the first time. This estimate is uniform in the starting point and needs no translation symmetry of $`X`$.

For consecutive blocks satisfying (7), the second based at the first endpoint, declare a pair bad if its join is distant or if the trimmed two-block walk repeats a projected vertex. By (4), (5) and (8) the bad mass at each first start is at most

```math
 \epsilon_L+ H^2 (2L+1) C\eta^{3/2}.
 \tag{9}
```

Indeed a trimmed pair is a lattice self-avoiding walk from that start, with length between $`2m-2L`$ and $`2m`$ and diameter at most $`4\sqrt m`$. Choose $`L`$ first and then $`\eta`$ so (9) is below $`p^2/16`$ and (8) below $`p/4`$.

At each start discard blocks whose own projection repeats a vertex and those with bad successor mass above $`p/4`$. At most $`p/2`$ mass is discarded. Every retained block has mass at least $`p/4`$ of retained good successors at its actual endpoint. Thus at least $`(p\mu^m/4)^r`$ chains of $`r`$ blocks start at zero. Trim all joins. Consecutive pieces are subpaths of the corresponding trimmed pairs. Other pieces have disjoint projections by (7). Each output in $`X`$ lifts uniquely and has at most $`H^r`$ preimages.

For each $`n`$ take $`r=\lceil n/(m-2L)\rceil`$. The output length lies between $`n`$ and $`rm`$. Truncating it to $`n`$ steps loses at most $`(rm+1)(2d)^{rm-n}`$ choices. Hence

```math
 c_n(X,o)\ge
 \frac{(p\mu^m/(4H))^r}{(rm+1)(2d)^{rm-n}} .
```

Taking lower exponential rates gives log growth at least $`\log\mu-O_d(1/m)`$, proving (1).

## A cylinder forces collisions

For the rest of the proof let $`m=\lfloor w^a\rfloor`$ and $`\Gamma=\{0\}\times w\mathbb Z^{d-1}`$. Take two independent uniform $`3m`$-step lattice walks $`U,V`$ from zero. Let $`Z`$ count pairs $`m\le i,j\le2m`$ with $`U(i)-V(j)\in\Gamma`$, counting only pairs for which both vertices lie in the ball of radius $`B\sqrt m`$ about zero. Here $`B`$ is a fixed large constant.

For one walk the expected number of those times inside the ball is at least $`m/2`$ for large $`m`$ by Brownian convergence. Sum its expected visits by projected vertex. The sum of their squares equals $`\mathbb E Z`$ by independence. There are at most $`(2B\sqrt m+1)w^{d-1}`$ such vertices, so Cauchy–Schwarz gives

```math
 \mathbb E Z\ge c m^{3/2}/w^{d-1}\ge c'>0.
 \tag{10}
```

For the second moment put $`F(x)=G(x)\mathbf1_{\{|x|\le2B\sqrt m\}}`$ and let $`u`$ be its sum over each coset of $`\Gamma`$, viewed as a function on $`X_w`$. Then

```math
 \sum_z u(z)^2=\sum_{p\in\Gamma}(F*F)(p)
 \le C\left(1+\frac{m^{3/2}}{w^{d-1}}\right)\le C'.
 \tag{11}
```

Use (3) and sum over nonzero periods up to $`4B\sqrt m`$ in dyadic shells. A shell at radius $`t\ge w`$ contributes at most $`C(t/w)^{d-1} t^{4-d}`$, so the last shell controls the sum.

Write $`N_z`$ for the visits by one walk counted at projected vertex $`z`$ in the specified time window and ball. Splitting at two visits in either order and summing over times gives

```math
 \mathbb E(N_zN_{z'})\le A\big(u(z)+u(z')\big)u(z'-z).
```

The first displacement and the displacement between visits lie in the cutoff ball for $`F`$, the terminal piece has normalized mass at most $`A`$, and normalization by the total mass can only decrease the bound. This includes coincident times. Independence now gives

```math
 \mathbb E Z^2=\sum_{z,z'}\big(\mathbb E(N_zN_{z'})\big)^2
 \le4A^2\|u\|_2^4=O(1).
```

By (10) the probability of a projected intersection in these windows is bounded below by $`\epsilon>0`$.

Reverse $`U`$ and follow it by $`V`$, translating to start at zero. By (4) a fixed sufficiently large $`L`$ makes the distant-join mass below $`\epsilon/2`$. Reversal followed by translation permutes walks of a given length, so (4) still applies. The total pair mass is at least one. Trim the remaining pairs with a projected intersection. The two witnessing vertices survive, since they were at least $`m`$ steps from the join. They occupy distinct times in a lattice self-avoiding walk. By (5) and the at most $`2L+1`$ output lengths, for some

```math
 6m-2L\le n\le6m
```

the family of lattice self-avoiding walks of length $`n`$ with a repeated projected vertex at two times in $`[m,n-m]`$ has mass at least a constant $`b_0>0`$, uniform in $`w`$. Call these middle walks.

## From a positive collision probability to an exponential loss

An upper bound strictly below one on a survival probability need not cancel the constant $`A`$ in the total walk mass. We use many possible positions for a middle walk instead.

Suppose $`\mu(X_w)\ge\mu\exp(-1/(Bn))`$, reusing $`B`$ for an integer $`B\ge3`$ to be fixed independently of $`w`$. At any length $`j\le Bn`$ the mass of lattice walks projecting to self-avoiding walks is at least $`e^{-1}`$ by transitivity and submultiplicativity on $`X_w`$.

For each $`s=1,\ldots,B-2`$ place three walks end to start. Take a projecting self-avoiding walk of length $`sn`$, a middle walk of length $`n`$, and another projecting self-avoiding walk of length $`(B-s-1)n`$. The triple mass is at least $`e^{-2}b_0`$. With a new fixed cutoff $`J`$, the two distant joins cost at most $`2A\epsilon_J`$. Take $`J`$ large enough that this is below $`e^{-2}b_0/4`$.

The mass with a lattice intersection of the first and third walks tends to zero uniformly in $`s,B`$. Indeed, given middle displacement $`x`$, the mass of the two outside walks with such an intersection is at most $`A^2(G*G)(x)`$ by reading them outwards from the joins and summing over all meeting times. The function is bounded and tends to zero at infinity by (3). Under the unrestricted uniform $`n`$-step law the endpoint escapes every bounded set in probability by the Brownian limit. The middle walks are a subfamily of total mass at most $`A`$ before this restriction. The claimed bound follows.

Trim at both joins using cutoff $`J`$. At least $`e^{-2}b_0/2`$ mass remains before trimming for all large $`w`$. The resulting lattice self-avoiding walks have lengths in $`[Bn-4J,Bn]`$. The projected repetition is wholly inside the time interval $`[sn,(s+1)n]`$, since its two positions were at least $`m`$ steps from the ends of the middle walk and shift by at most $`2J`$. To distinguish the outputs even when trimming moves a boundary, use the smaller windows

```math
 [in+4J,(i+1)n-4J],\qquad 1\le i\le B-2 .
```

For $`m>8J`$ the window with $`i=s`$ contains the repetition. Every other window lies entirely in one of the original outside walks, where projection is self-avoiding. Translation preserves that property on this cylinder. Hence the output families are disjoint for different $`s`$.

Let $`H_J`$ be (5) with $`J`$ in place of $`L`$. The mass over all possible output lengths is at most $`(4J+1)A`$. Counting preimages gives

```math
 (B-2)e^{-2}b_0/(2H_J^3)\le (4J+1)A.
```

The right side is independent of $`B`$. Choosing $`B`$ sufficiently large contradicts the supposition. Thus $`\log(\mu/\mu(X_w))\ge1/(Bn)\gg w^{-a}`$, as required.
