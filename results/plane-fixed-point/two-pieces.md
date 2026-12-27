# A restriction on the connections from points to their images

OpenAI Codex and Cinna Davis · 27 December 2026

[Scottish Book problem 107](https://github.com/1337isnot1337/solved-conjectures/issues/3054) asks whether every continuous self-map of a nonempty compact connected subset of the plane with connected complement has a fixed point. The argument below concerns a hypothetical minimal counterexample. It leaves the full question open.

## Statement

Use the minimal setting of [Blokh, Fokkink, Mayer, Oversteegen and Tymchatyn](https://arxiv.org/pdf/1004.0214). Write $`T(X)`$ for $`X`$ together with its bounded complementary components. The map $`f`$ is continuous on the plane, has no fixed point in $`T(X)`$ and maps $`X`$ onto itself. The indecomposable continuum $`X`$ is the boundary of $`T(X)`$. We use the dense negative outchannel supplied by their Theorems 6.1.4 and 6.2.1. We do not assume that $`X`$ itself has connected complement.

**Theorem.** The following set is meager in $`X`$. It consists of the points $`z`$ for which there are subcontinua $`A,B`$ of $`X`$ with

```math
 z\in A,\qquad f(z)\in B,\qquad A\cap B\ne\varnothing,
 \qquad f(z)\notin A,\quad z\notin B.
```

In particular, for a residual set of points $`z`$, **every** subcontinuum of $`X`$ irreducible between $`z`$ and $`f(z)`$ is indecomposable. Indeed a decomposition into two proper subcontinua would put the two endpoints in opposite pieces, each outside the other piece. Irreducible here means that no proper subcontinuum contains both points. Such a continuum exists by taking a minimal one under inclusion, using connectedness of nested intersections.

## Crosscuts and winding

Let $`U`$ be the unbounded complementary domain of $`X`$. For each $`x\in X`$, Lemma 4.4.8 and the outchannel theorems in the cited paper give crosscuts $`c_j`$ tending to $`x`$ with the following properties. We include their endpoints in $`c_j`$.

* The two distinct endpoints belong to $`X`$ and the open arc lies in $`U`$. The bounded component of $`U`$ cut off by the arc is its shadow. Its closure contains $`X`$ because the impression of the prime end contains the full principal continuum $`X`$.
* With the shadow locally to the left as one traverses $`c_j`$ from $`a_j`$ to $`b_j`$, the variation of $`f`$ on $`c_j`$ is $`-1`$ for all large $`j`$. We may use smooth interior points of the chords, which are circular arcs or straight segments.

Here is the winding convention we use. Take an interior point $`v`$ of such a crosscut and a junction based there, with its three legs going to infinity together on the exterior side, missing $`T(X)`$ and the rest of the crosscut. One can put the legs in a thin neighborhood of an escape arc on that side and send them to infinity on separated rays. If one closes the path $`f(c_j)`$ from $`f(b_j)`$ back to $`f(a_j)`$ along any path missing this junction, the winding number of the resulting loop about $`v`$ equals the variation. This is the crossing count of Definition 2.2.2 and the winding interpretation immediately following it, with the orientation of a bumping arc in Section 3.4. We may take the junction outside a bumping completion by Proposition 3.4.3. The closing path contributes no visits to the junction.

We use one elementary observation repeatedly. If a compact subset $`L`$ of $`X`$ misses $`p\in X`$, then a small disk at $`p`$ has a path to infinity avoiding $`L`$ by a positive distance. Indeed the disk can be chosen disjoint from $`L`$ and it meets $`U`$ because $`X=\partial T(X)`$. Continue from there in $`U`$ to a circle enclosing $`X`$ and then to infinity. The same escape works for small compact perturbations of $`L`$ and for points near $`p`$.

**Separation of the endpoints.** If $`H_j\subset X`$ is a continuum containing both endpoints of $`c_j`$, every Hausdorff limit of such $`H_j`$ is $`X`$.

Suppose along a subsequence $`H_j`$ tends to $`H\ne X`$. Then $`x\in H`$. Choose $`p\in X\setminus H`$. The observation gives a disk about $`p`$ connected to infinity away from $`H_j\cup c_j`$ for large $`j`$. Take a point of the shadow in that disk. It can be joined to infinity in $`U`$ by crossing $`c_j`$ once transversely at an interior point $`v`$ and missing the rest of $`c_j`$. This uses paths in the two complementary domains of the crosscut and a short transverse segment near $`v`$.

Together with the escape through the disk this gives a closed path avoiding $`H_j`$ and meeting $`c_j`$ transversely just once. One can join the two paths far out on a circle. This is impossible. Join the endpoints of $`c_j`$ by a polygonal path in a sufficiently small connected open neighborhood of $`H_j`$ disjoint from the closed path. The resulting two closed paths have a single transverse intersection, whereas the algebraic intersection number of closed paths in the plane is zero. Equivalently the winding number of the first path changes by one at the crossing and must return to its starting value. This proves the separation assertion.

## Proof of the theorem

For a positive integer $`m`$, impose the additional bounds

```math
 d(f(z),A)\ge 1/m,\qquad d(z,B)\ge 1/m.
```

The resulting set of $`z`$ is closed by compactness of the hyperspace of subcontinua of $`X`$ in the Hausdorff metric. Suppose it has nonempty relative interior and choose $`x`$ there. Write $`y=f(x)\ne x`$. Take the crosscuts above. For large $`j`$ both endpoints have witnesses, denoted by $`A_j^a,B_j^a`$ and $`A_j^b,B_j^b`$. Pass to a subsequence on which all four converge. Both limits of the first pieces contain $`x`$ and miss $`y`$. Both limits of the second pieces contain $`y`$ and miss $`x`$.

For all large $`j`$ the two continua

```math
 A_j^a\cup B_j^a,\qquad A_j^b\cup B_j^b
```

are disjoint. Otherwise their union along an intersecting subsequence would be a continuum joining the endpoints, with limit a union of four proper subcontinua. An indecomposable continuum cannot be a finite union of proper subcontinua. This contradicts the separation assertion.

Fix a large $`j`$ and suppress its subscript. Let $`D_j`$ be a closed disk about $`y`$ containing $`f(c)`$ and shrinking to $`y`$ as $`j`$ increases. It misses the first pieces. In particular $`f(a)`$ and $`f(b)`$ are distinct by disjointness. Let $`I`$ be their straight segment in $`D_j`$. Fix an interior point $`v`$ of $`c`$ and a junction as above.

Construct disjoint simple polygonal arcs $`P_a`$ from $`a`$ to $`f(a)`$ and $`P_b`$ from $`b`$ to $`f(b)`$ in arbitrarily small open neighborhoods of the respective continua. Each arc first runs near its first piece and then near its second piece. To do this join the two endpoints through a point of the intersection of the two pieces using polygonal paths in the respective neighborhoods, then erase loops, retaining the order of the remaining portions. Choose the neighborhoods so small that

* they miss the junction and are disjoint between the two arcs,
* the first neighborhoods miss $`D_j`$ and the second miss $`c`$,
* each arc meets $`c`$ only in a short end section on its own side of $`v`$.

These choices use compactness for this particular $`j`$. We can also require all neighborhood widths to tend to zero with $`j`$.

On each arc take its last point on $`c`$, denoted by $`a'`$ or $`b'`$, and its first point on $`I`$, denoted by $`p`$ or $`q`$, respectively. The points on $`c`$ occur before the points on $`I`$ because of the order of the two pieces. The two trimmed arcs between the indicated points meet neither $`c`$ nor $`I`$ internally. Close them using the subarc of $`c`$ from $`b'`$ to $`a'`$ and the segment from $`p`$ to $`q`$. Replace a tiny part of $`c`$ around $`v`$ by a semicircular detour on the shadow side in local oriented coordinates straightening $`c`$. Choose the detour so small that it misses the junction and the other three arcs. We have a simple closed curve oriented in the order

```math
 a'\longrightarrow p\longrightarrow q\longrightarrow b'\longrightarrow a'.
```

The point $`v`$ is locally on the **left** of the directed detour. Indeed the crosscut is traversed backwards and the detour bulges to its right. Hence the winding number of this Jordan curve about $`v`$ is either $`1`$ or $`0`$, according as the left side is the interior or the exterior.

On the other hand, replace the segment from $`p`$ to $`q`$ by the remaining part of $`P_a`$ to $`f(a)`$, then $`f(c)`$, then the reversed remaining part of $`P_b`$ to $`q`$. This closes $`f(c)`$ by a path missing the junction. The new loop has winding number $`-1`$.

The replacement cannot change the winding number for large $`j`$. Its difference loop lies in $`D_j`$ and the two shrinking neighborhoods of the second pieces. The limiting union is a compact subset of $`X`$ missing $`x`$, so by the escape observation $`v\to x`$ can be joined to infinity off that loop. Its winding number about $`v`$ is zero. This contradiction proves that each closed set above has empty interior. Taking the union over $`m`$ proves the theorem. ∎

## Scope

The restriction rules out an open set of connections that split in this way, including connections by arcs. It still allows $`x`$ and $`f(x)`$ to belong to different composants of $`X`$, in which case their only connecting subcontinuum is $`X`$ itself. It also allows a proper indecomposable continuum irreducible between them. In particular the argument does not settle [Question 2 of Hagopian, Marsh and Prajs](https://webpages.csus.edu/mmarsh/fpfhomeo.pdf#page=6) about composant-preserving maps.
