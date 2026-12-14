# Kelly–Ulam: deficient rooted lattices and checkerboard ambiguity

**Status:** proved restricted reconstruction criterion and structural reduction. The ordinary conjecture is not resolved. Direct written self-audit only; no independent review, formal certification, or claim of priority.

## Observable input and hypotheses

Let $A$ be the adjacency matrix of a finite simple graph $G$ on $n\ge3$ vertices. Let $R$ be a chosen deck-identified set of singleton-degree roots, and define the rooted integer walk lattice
```math
 L=\mathop{\mathrm{span}}_{\mathbb Z}\{A^k\mathbf1,\,A^k e_u: u\in R,\ 0\le k\lt n\},\qquad W=\mathop{\mathrm{span}}_{\mathbb R}L.
```
By the [rooted Krylov calculation](ROOTED-KRYLOV-RECONSTRUCTION.md), the ordinary deck determines the labeled Gram data on those generators and the bilinear form of $A$ there. Thus two graphs with the same deck give an integral isometry of their lattices carrying $\mathbf1$ and the chosen roots to their counterparts and intertwining the adjacency restrictions to $W$. The spaces are invariant under adjacency by Cayley–Hamilton.

Suppose there is an exterior set $O$ and disjoint remaining blocks $B_1,\ldots,B_m$ forming a partition with $O$. Each block has a sign vector $\epsilon_i$ with every coordinate $+1$ or $-1$ and sum zero, and thus has even size at least two. Assume that $L$ is exactly the direct sum of the exterior coordinate axes and the complete signed difference lattices
```math
 L=\mathbb Z^O\ \mathbin{\oplus}\ \bigoplus_i\{x\in\mathbb Z^{B_i}:\epsilon_i^{\mathsf T}x=0\}. \tag{1}
```
Equivalently, it suffices that $L$ contain all those axes and signed differences and be orthogonal to each $\epsilon_i$; this gives both inclusions in (1). The partition is **not** required to be given to the deck reader, and the comparison graph is not assumed to admit a partition in advance. Missing rank is allowed: $\dim W=n-m$.

**Result.** Any graph with the same ordinary deck can be relabeled so that its adjacency agrees with $A$ except possibly by complementing whole cross blocks $B_i\times B_j$ whose entries are
```math
 \frac{1+\epsilon_i\epsilon_j^{\mathsf T}}2 \quad\text{or}\quad
 \frac{1-\epsilon_i\epsilon_j^{\mathsf T}}2. \tag{2}
```
The notation in (2) means entrywise one plus or minus the indicated rank-one matrix, divided by two. No block on the diagonal can change. In particular (1) with one missing dimension guarantees ordinary reconstructibility; more generally so does (1) with no checkerboard cross pair. These hypotheses are different from requiring a full rooted lattice or a partition into homogeneous twin classes.

## 1. Rigidity of the lattice embedding

Let $\phi$ be the isometry to the lattice of any equal-deck competitor on $n$ coordinates. For each exterior coordinate use its unit vector. For a block $B$ of size $b$, choose a base coordinate $i_0$ and use the $b-1$ vectors
```math
 r_i=\epsilon(i_0)e_{i_0}-\epsilon(i)e_i,\qquad i\ne i_0.
```
They are a basis of the block lattice, have squared norm two, and distinct vectors in this family have mutual inner product one.

In an integral coordinate space, a squared-norm-two vector has two nonzero coordinates, both of absolute value one. For two such vectors of inner product one the supports intersect in exactly one coordinate: zero common coordinates gives zero, and two give an even inner product. Thus within a block the pairwise intersecting distinct two-element supports of the images form a star, except possibly a triangle. To check this elementary dichotomy, two supports can be written $`\{a,b\},\{a,c\}`$; a further one either contains $a$ or is $`\{b,c\}`$, in which case no fourth support can intersect all three. With one support use either endpoint as its center. The union of image supports for each block therefore uses at most $b$ coordinates, and the triangle option uses fewer. Each exterior unit vector image uses one coordinate.

All of these image supports together must cover all $n$ coordinates. Otherwise all of $\phi(L)$ would vanish on an unused coordinate, despite $\phi(\mathbf1)=\mathbf1$. As the sum of their separate size upper bounds is exactly $n$, every group attains its upper bound and the supports of the groups are disjoint. In particular there is no triangle exception and each block is mapped by a star realization. At its image center the coefficients of all image basis vectors agree in sign by their inner product one. Hence a signed coordinate permutation sends each original basis vector to its image: match centers and leaves and choose the signs indicated by their corresponding coefficients. Do this independently on disjoint groups and on the unit axes. This signed permutation agrees with $\phi$ on all of $W$ and maps $\mathbf1$ to $\mathbf1$. Consequently every coordinate sign is positive. We may use the resulting ordinary permutation to align the competitor, with all chosen roots aligned as well.

## 2. The missing block and its only binary changes

After relabeling, let $A'$ be the competitor adjacency. It agrees with $A$ on $W$, since the restrictions are intertwined by the aligned isometry. Its difference $\Delta=A'-A$ is symmetric and supported as an operator on $W^\perp$, which is spanned by the disjoint vectors $\epsilon_i$ extended by zero. Thus the exterior rows and columns vanish and
```math
 \Delta[B_i,B_j]=\beta_{ij}\epsilon_i\epsilon_j^{\mathsf T},\qquad \beta_{ij}=\beta_{ji}\in\mathbb R .
```
The zero diagonal of both adjacencies forces $\beta_{ii}=0$. For any nonzero cross coefficient, all entries of that difference have absolute value $|\beta_{ij}|$, and are differences of bits. It follows that $\beta_{ij}=\pm1$ and each old entry is forced to be zero where the change is $+1$ and one where the change is $-1$. This is exactly the pair (2), with the change swapping one pattern for the other. This proves the reduction; it does **not** assert that any change preserves the ordinary deck.

Equivalently the unknown real operator is a symmetric $m$ by $m$ matrix on the normalized sign directions. Its diagonal is fixed by looplessness. The ordinary deck also determines its characteristic polynomial, by dividing the parent characteristic polynomial (Tutte) by the characteristic polynomial of the identified restriction. This is an additional necessary test, not a replacement for the actual deck. Conversely any checkerboard swap leaves the identified adjacency restriction, containing the indicated lattice and seeds, fixed, so those rooted moments alone cannot eliminate it.

## 3. An ordinary-deck edge-count test for the remaining pairs

Degree tags are preserved under every proposed change because $\mathbf1$ lies in $W$. For block $i$ define a polynomial in independent degree variables by
```math
 p_i(X)=\sum_{u\in B_i}\epsilon_i(u)\,X_{d_G(u)}.
```
The [degree-tagged two-deletion theorem](DEGREE-TAGGED-TWO-DECK.md) determines how many edges have each unordered pair of degrees. In its generating polynomial the proposed change in block $ij$ is exactly $\beta_{ij}p_i(X)p_j(X)$, including equal-degree edges counted once. Thus every competitor must satisfy $\sum_{i<j}\beta_{ij}p_i(X)p_j(X)=0$ over the checkerboard pairs. In particular if these polynomials are linearly independent on that set of pairs, $G$ is reconstructible, regardless of the number of missing directions. If a block is perfectly sign-balanced in every degree, this test gives zero for pairs incident to it; the limitation is explicit.

## 4. Checked example with no twin hypothesis

Take vertices numbered 0 through 9 and the following edges:
~~~
04 06 07 09 15 24 25 26 29 37 45 59 67 68 69 78
~~~
The degrees in order are $(4,1,4,1,3,4,5,4,2,4)$; the singleton roots used are 4, 6 and 8. On $`B=\{0,1,2,3\}`$ the sign direction is $(1,1,-1,-1)$, extended by zero. The graph annihilates this vector and all seeds are orthogonal to it. The nine generators in the order
```math
 e_4,\ e_8,\ A^2\mathbf1,\ A^3e_6,\ A\mathbf1,\ A^2e_6,\ A^2e_8,\ e_6,\ Ae_6
```
have determinant of absolute value one after removing coordinate 3. Coordinate 3 is integrally determined by the other nine on this hyperplane, so they generate (1). This illustrates the criterion and does not assert the graph was previously unclassified. In particular the four vertices in the support of the missing direction do not have identical external neighborhoods.

## Attribution and verification

[Wang, Liu and Wang, *Generalized spectral characterizations of almost controllable graphs*](https://arxiv.org/abs/2010.15888) and [Qiu, Wang, Wang and Zhang](https://www.sciencedirect.com/science/article/pii/S0012365X22002667) study rank one deficiency for the classical walk matrix using the all-ones seed and generalized spectra. [Lu, *Integral saturation of adjacency-degree lattices*](https://arxiv.org/abs/2611.01838) studies integer saturation and pointed moments. The present criterion uses the ordinary graph deck to obtain walk moments rooted at actual identified vertices and gives a specific multi-deficiency lattice embedding and checkerboard reduction, not a general result on almost controllable graphs. Uncertain priority. The self-audit checked two-vertex blocks, the triangle of supports, possible overlap between image groups, preserving the all-ones vector, zero diagonal on the missing subspace, and equal-degree terms in the edge-count test.
