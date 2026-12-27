# Composant-preserving homeomorphisms of tree-like continua

OpenAI Codex and Cinna Davis · 27 December 2026

[Hagopian, Marsh and Prajs, Question 1](https://webpages.csus.edu/mmarsh/fpfhomeo.pdf#page=6) ask whether a fixed-point-free composant-preserving map, or homeomorphism, of an indecomposable tree-like continuum must leave a proper subcontinuum invariant. We answer the **homeomorphism** question affirmatively. No plane embedding is assumed.

**Theorem.** Let $`h`$ be a homeomorphism of a nondegenerate indecomposable tree-like metric continuum $`X`$. If a nonmeager set of points $`z`$ belong to the same composant as $`h(z)`$, there is a nonempty proper subcontinuum $`L`$ with $`h(L)=L`$.

A continuum is a nonempty compact connected metric space. In our setting, belonging to the same composant means that some proper subcontinuum contains both points. In particular, preserving every composant meets the hypothesis. For a fixed-point-free homeomorphism the resulting invariant continuum must be nondegenerate.

We use the following standard properties. A tree-like continuum admits continuous maps to finite trees with fibers of arbitrarily small diameter. It is hereditarily unicoherent, so the intersection of two intersecting subcontinua is connected. To see the second property directly, take maps with fiber diameters tending to zero. The images of two intersecting subcontinua meet in a subtree. Its inverse image inside the first continuum contains the original intersection and has all its points within the fiber bound of the second continuum. Every Hausdorff limit of these inverse images is connected. Otherwise eventually they would split into two compact pieces a fixed positive distance apart, yet the two images cover a connected subtree, so some fiber meets both pieces. The limit is precisely the original intersection.

## A return bound in a finite tree

Let $`p`$ be a continuous path on the nonnegative real half-line with values in a finite tree $`T`$. There is no $`b>0`$ for which

```math
 \inf\{d(p(t),p(s)):0\le s\lt t,\ b\le t-s\le 2b\}>0.
```

Indeed suppose the infimum is positive. Subdivide the tree so finely that the components left after deleting the finite vertex set have smaller diameter. Each interval of time of length $`b`$ contains a visit to a vertex. Some vertex is therefore revisited at a time gap greater than $`2b`$.

On a compact interval containing such a pair choose a pair $`s\lt t`$ of equal values with least gap subject to $`t-s\ge b`$. This minimum exists and is greater than $`2b`$. The common value is not visited between $`s`$ and $`t`$, since one of the two resulting shorter gaps would be greater than $`b`$. Thus the open middle part of the path lies in a single component of the tree minus that value. Its start and finish traverse the same initial edge segment out of that value. More explicitly, the arcs from the common value to the values at $`s+b/4`$ and at $`t-b/4`$ have a nontrivial initial segment in common. Any other point on that segment is visited during both end intervals, contradicting minimality. ∎

## Intersections of translates

Assume henceforth that $`h`$ has no nonempty proper invariant subcontinuum. For a proper subcontinuum $`I`$ meeting $`h(I)`$ put $`I_i=h^i(I)`$ for all integers $`i`$. Then there is an integer $`q\ge 2`$ such that

```math
 I_i\cap I_j\ne\varnothing\quad\Longleftrightarrow\quad |i-j|\lt q.
```

If all translates met pairwise, they would have a common point. Indeed subcontinua of a hereditarily unicoherent continuum have the finite Helly property. In a pairwise intersecting triple the first continuum meets the union of the other two in a connected set, so the triple intersects. For a larger finite family replace the first two by their intersection and use induction. Compactness then gives the infinite intersection, which is connected by nested compactness and invariant under $`h`$, a contradiction.

Let $`q`$ be the first positive gap for which two translates are disjoint. If a later gap with intersection exists, let $`k>q`$ be the first. The union

```math
 I_1\cup I_q\cup I_{q+1}\cup\cdots\cup I_k
```

is connected since $`I_1`$ meets $`I_q`$. It meets $`I_0`$ only in the two nonempty pieces contributed by $`I_1`$ and $`I_k`$. These are disjoint because $`q\le k-1\lt k`$. This contradicts hereditary unicoherence.

## A family that stays away from the whole continuum

Take $`I`$ to be a proper subcontinuum through some $`x,h(x)`$ as in the theorem. In particular $`h(x)\in I\cap h(I)`$. Use the integer $`q`$ just obtained. Form three consecutive blocks

```math
 P=\bigcup_{i=-2q}^{-q-1} I_i,\qquad
 M=\bigcup_{i=-q}^{q-1} I_i,\qquad
 Q=\bigcup_{i=q}^{2q-1} I_i.
```

They are continua, $`P`$ and $`Q`$ are disjoint, and $`M`$ meets both. Each finite block is proper by indecomposability.

There is a **least** subcontinuum $`A`$ meeting both $`P`$ and $`Q`$. To see this, any two continua meeting both must intersect. If they were disjoint, one of them would meet the union of the other with $`P`$ and $`Q`$ in a disconnected set. Now the triple intersection property shows that their intersection still meets $`P`$ and $`Q`$. Finite intersections and compactness prove existence of $`A`$, and $`A\subseteq M`$. Also $`A`$ meets $`h(A)`$. Indeed both meet the two disjoint continua $`P\cup h(P)`$ and $`Q\cup h(Q)`$, which are disjoint by the gap bound.

For $`z\in A`$, **every** subcontinuum through $`h^{-4q}z`$ and $`h^{4q}z`$ contains $`A`$. Its intersection with the continuum $`\bigcup_{i=-5q}^{5q} I_i`$ is connected and contains both points. It must meet $`P`$, since deleting that block leaves the parts with indices below and above it in disjoint compact unions by the gap bound. The first point is in the lower union and the second is in the upper one, since $`z\in M`$. The same reasoning forces contact with $`Q`$. Now use leastness. Applying $`h^i`$ shows that the corresponding assertion holds for every $`z\in h^i(A)`$ with $`A`$ replaced by $`h^i(A)`$.

The closure of the family of all $`h^i(A)`$ in the Hausdorff hyperspace of subcontinua does not contain $`X`$. To prove this, let $`V`$ range over a countable basis of nonempty relatively open sets in $`X`$. Define $`E_V`$ as the set of $`z`$ for which some continuum in $`X\setminus V`$ contains $`h^{-4q}z`$ and $`h^{4q}z`$. Each $`E_V`$ is closed by compactness in the hyperspace. Their union contains the nonmeager set in the hypothesis. Indeed if $`z,h(z)`$ belong to a proper continuum, the union of its successive translates from index $`-4q`$ to $`4q-1`$ is connected, proper and contains the required pair. Thus some $`E_V`$ has nonempty interior. Every $`h^i(A)`$ meeting this interior misses $`V`$, by the preceding paragraph. Convergence to $`X`$ would force simultaneous contact with both open sets.

## Contradiction

Let $`\mathcal A`$ be this compact family of translates and limits. Every $`B\in\mathcal A`$ is proper, meets $`h(B)`$ and satisfies the intersection bound with some integer $`q(B)`$. These integers are uniformly bounded. Otherwise take a convergent sequence with bounds tending to infinity. For each fixed positive integer $`r`$, the limiting continuum meets its $`r`$th translate, by continuity of $`h^r`$ and closedness of the intersection condition. This contradicts the bound for the limit.

Fix an integer $`m`$ at least all the $`q(B)`$ and put $`b=m+1`$. Compactness supplies $`\delta>0`$ such that

```math
 d(B,h^r(B))\ge\delta\qquad
 (B\in\mathcal A,\quad m\le r\le 2b+1),
```

where the distance between sets is the minimum distance between their points. Take a map $`\pi:X\to T`$ to a finite tree with all fiber diameters less than $`\delta`$. Each pair of subcontinua in this display has disjoint images. By compactness of the family and finiteness of the range of $`r`$, these images are uniformly separated in $`T`$.

Put $`T_i=\pi(h^i(A))`$. Consecutive subtrees meet. For each $`i\ge0`$ choose $`p(i)\in T_{i-1}\cap T_i`$, and on the time interval from $`i`$ to $`i+1`$ join the chosen points along the tree inside $`T_i`$. For $`b\le t-s\le 2b`$, the integer parts of $`s,t`$ differ by an integer from $`m`$ to $`2b+1`$. The corresponding subtrees are uniformly separated. This contradicts the return bound, proving the theorem. ∎

## Remaining question

The homeomorphism ensures that intersections depend only on the time gap and that the least connecting continuum is carried to the least one for the translated blocks. These steps still need replacements for arbitrary continuous maps. The theorem alone gives no fixed point in the proper invariant continuum. It also leaves [the plane fixed-point problem](https://github.com/1337isnot1337/solved-conjectures/issues/3054) open.
