# A polynomial threshold for four colors

Let T be an Eulerian triangulation of the closed orientable surface S of genus $`g\ge1`$. Write w for its representativity. In particular each vertex has even degree. Assume faces are triangles with distinct corners. The argument permits parallel edges.

**Theorem.** T has a proper vertex four-coloring if

```math
w\ge 384\,A(4g)A(2g),
```

where $`A(n)=n^{3/2}`$ or $`A(n)=C n\log(2n)`$ with the absolute constant in the [period estimate](PERIODS.md). Thus $`9000g^3`$ suffices explicitly, and there is an absolute threshold function of order at most $`g^2\log^2(2g)`$.

This gives a quantitative form of [Hutchinson–Richter–Seymour, (1.1)](https://web.math.princeton.edu/~pds/papers/coleul/paper.pdf#page=2). Their use of permutations of three labels is especially relevant here. We first handle translations of the three labels on a cover with at most two sheets. Reflections require a second estimate on subsurfaces, now with prescribed boundary values.

## 1. Three local labels and four colors

Fix a proper labeling $`\lambda`$ by $`\mathbb Z/3`$ on the universal cover of T. It exists by propagating a labeling of one face over adjacent faces. The choices are unique across an edge, and going around a vertex is consistent by even degree. The dual cells surrounding the vertices generate the relations on the simply connected cover.

Each deck transformation $`\gamma`$ takes this labeling to one permuted by an affine map

```math
\lambda(\gamma v)=\epsilon_\gamma\lambda(v)+b_\gamma
\pmod 3,\qquad \epsilon_\gamma\in\{1,-1\}.
```

Indeed the permutation is determined on one triangle and then everywhere. The affine maps form a representation by uniqueness. In particular the signs multiply.

At a lifted vertex we will use an injection from the three labels to four actual colors, called a palette. If the palettes of two neighbors agree or differ on only one label, then different input labels give different output colors. For the differing label, the new color must avoid both unchanged colors. It remains to assign palettes that change this slowly and compensate for the action of the deck group.

## 2. A slowly varying real coordinate

There is a continuous function t on the universal cover, affine on lifted triangles, satisfying

```math
t(\gamma x)=\epsilon_\gamma t(x)+m_\gamma,\qquad
m_\gamma\in2\mathbb Z,\qquad m_\gamma\equiv b_\gamma\pmod3.
```

We arrange that the oscillation of t on each triangle is at most

```math
\eta=\frac{12 A(4g)}{w}.
```

Take the connected cover Y corresponding to the kernel of the sign. It is S itself or its double cover, of genus g or $`2g-1`$, respectively. On its fundamental group the translations b give a class modulo three. A closed walk detecting it projects to a noncontractible closed walk in T of the same length. Apply the [period estimate](PERIODS.md) on Y. We obtain a real cocycle a having integral periods reducing to b and edge magnitudes at most $`3A(4g)/w`$.

For the one-sheet case take $`-2a`$. For the two-sheet case, with sheet exchange $`\tau`$, take

```math
a'=2(a-\tau^*a).
```

The latter is anti-invariant. Conjugation by a reflection negates a translation, so the periods of $`\tau^*a`$ reduce to $`-b`$. Thus in either case we have even integral periods reducing to b, since both −2 and 4 equal one modulo three. The edge magnitudes are at most $`\eta`$.

Integrate this cocycle on the universal cover and extend affinely to obtain t. The oscillation bound holds since every pair of corners of a triangle is adjacent. The transformation law holds for positive signs. A negative sign sends t to a constant minus t by anti-invariance. Choose the additive constant of t to make that constant any desired even integer congruent to the corresponding b for one fixed negative transformation. Every other negative transformation differs from this one by a positive transformation, so all transformation laws follow.

In particular the local labels transform just as the real line does under $`t\mapsto\pm t+2j`$, reduced modulo three.

## 3. Cutting out the neighborhoods of the integers

Choose $`1/4<\alpha<1/3`$ so that no lifted vertex is at distance $`\alpha`$ from the integers. This excludes only finitely many values since the distance descends to S. The level curves at that distance are a disjoint union of simple closed polygonal curves. Indeed in each triangle the level is a straight segment or empty, since $`\eta<1/3`$ and consecutive level values on the real line are more than one third apart. In particular an original edge is subdivided at most once.

Call the part at distance at most $`\alpha`$ from the integers the band region and the other closed part the gap region. In a lift of a band the integer i with $`|t-i|\le\alpha`$ is unique. In a lift of a gap we have $`i+\alpha\le t\le i+1-\alpha`$ for a unique i.

We need a bound on the topology of each band component. For each inclusion-maximal disk bounded by a contractible level curve, flatten t to its boundary value on every lift of that disk. This value is constant since the level values on the line are discrete. Assign the disk to the same region as the exterior side of its boundary. This is consistent with the two **closed** ranges just given. On a positive-genus orientable surface the disks for disjoint contractible curves are nested or disjoint. The operation therefore respects all deck transformations and removes all contractible interfaces.

Keep all the original level segments as subdivision edges, even the ones no longer used as interfaces. Triangulate the resulting pieces of each triangle by diagonals. On each new small triangle the new t is either unchanged or constant. The bound $`\eta`$ on each new edge is preserved. Each original edge is still a path of at most two new edges.

Each connected band component X is now a compact orientable subsurface. Its first relative cohomology has rank at most $`2g`$. If X has boundary, every complementary component has nonpositive Euler characteristic, since no boundary curve is contractible. Thus $`\chi(X)\ge 2-2g`$ and the rank is $`1-\chi(X)\le 2g-1`$. If X has no boundary it is S. An empty band region needs no work.

## 4. A phase on the bands

Use values in the circle $`\mathbb R/2\mathbb Z`$ of circumference two. We will define a phase s on the lifted vertices of the subdivision in X such that

- positive transformations preserve s and negative ones add one,
- on the boundary s is zero at $`t=i+\alpha`$ and one at $`t=i-\alpha`$,
- s changes by at most $`1/8`$ in circle distance on each subdivided edge of X.

First assign binary values $`\beta`$ on all lifted vertices of X, with the desired transformation law modulo two and the prescribed boundary values. This is possible orbit by orbit. Deck transformations act freely, and a negative one reverses the side of the band, so the boundary prescription is equivariant. A boundary edge has constant binary value.

Taking differences of $`\beta`$ gives a well-defined relative cocycle u modulo two on X. A closed walk on which u is nonzero has negative sign, hence is essential in S. Its length in subdivided edges is at least w. To check this, replace each subdivided edge by a path of length zero or one in its original triangle, consistently mapping vertices on old edges to one of their endpoints. This preserves the homotopy class, just as in the width argument of the [construction](README.md).

If a path between boundary vertices detects u, lift it to the universal cover of S. Its entire lift stays near one fixed integer i. The two binary boundary values differ, so its t-coordinate changes by $`2\alpha`$. The path has length at least $`2\alpha/\eta`$. Both types of detection therefore require length at least

```math
D=\frac{w}{24 A(4g)}.
```

This is why it is useful to estimate periods only on detecting paths. The boundary may be long and there can be short paths returning to its same side.

Apply the [relative period estimate](PERIODS.md) with p equal to two. There is a real relative cocycle c, with integral class reducing to the class of u, and

```math
\|c\|_\infty\le \frac{2 A(2g)}{D}
=\frac{48 A(4g)A(2g)}{w}\le\frac18.
```

To pass from periods to actual values, take an integral relative cocycle z representing the integral class of c. Write $`c-z=\delta f`$ over the reals and $`z-u=\delta h`$ modulo two. Both vertex functions vanish on the boundary. Pull them back and put

```math
s=\beta+h+f\pmod 2.
```

This has the prescribed transformation law and boundary data, and its differences are c modulo two, as required. This step does not require the lift of X to be connected or simply connected.

## 5. Choosing the palettes

Let the group of line transformations $`L(t)=\pm t+2j`$ act on labels by its reduction $`\bar L`$ modulo three. It acts freely and transitively on the open intervals between consecutive integers. Fix an arbitrary palette on $`(0,1)`$ and transport it to palettes $`F_i`$ on $`(i,i+1)`$ by the rule

```math
F_{L(I)}=F_I\circ\bar L^{-1}.
```

Use these constant palettes on the gaps. At an integer i the reflection $`R_i(t)=2i-t`$ exchanges its two intervals. Hence $`F_{i-1}=F_i\circ\bar R_i`$. The permutation on the three labels is a transposition.

On the band at i use six palettes indexed modulo six. Start at $`P_i(0)=F_i`$ and reach $`P_i(3)=F_{i-1}`$ in three single-label changes. To swap the two indicated colors, move the first to the spare color, the second to the vacated first color, then the first to the vacated second color. Do this at i equal to zero and one. Transport to all other integers by the even translations, with the same inverse action on inputs as for the gaps. Complete each sequence by

```math
P_i(j+3)=P_i(j)\circ\bar R_i.
```

The rule is consistent since the reflection squares to the identity. Consecutive palettes, including the last and first, differ in a single label.

At a band vertex take the palette indexed by $`\lfloor 3s\rfloor`$ modulo six. On each boundary it agrees with the neighboring gap palette. On a negative deck transformation the index increases by three and the integer i goes to an integer of the same parity. Such a line transformation is the reflection about i followed by an even translation. Thus the palette rule compensates exactly for the permutation of the input labels. The same holds directly for positive transformations.

Finally consider an original edge. If it lies in a band its endpoints have phase distance at most $`2/8<1/3`$, since it has at most two pieces. The two indices are equal or consecutive cyclically. If the edge crosses a surviving interface, use that the palette at the crossing agrees with the constant one on the gap side. There is only one crossing and the phase on the band side changes by at most $`1/8`$. An edge entirely in a gap has constant palette. In all cases the endpoint palettes agree or differ in a single label.

Evaluating the assigned palettes at the original lifted labels gives different colors across every original edge by Section 1. The output is invariant under all deck transformations, and so descends to a proper four-coloring of T.
