# Kusner's sharp bound under symmetry of coordinate pairs

**Partial theorem for [issue #1401](https://github.com/1337isnot1337/solved-conjectures/issues/1401), 12 December 2026.** Let $X$ be a set of $m$ points in real $d$-space at pairwise Manhattan distance one, with $d\ge1$. Suppose a group $G$ of signed coordinate permutations preserves the set and is transitive on the unordered pairs of distinct coordinate indices, ignoring signs. Then

```math
 m\le 2d.
```

In case of equality $X$ is a translate of $`\{\pm e_j/2:1\le j\le d\}`$. The symmetry may be taken about any common center by translating it to zero.

This allows multiple orbits on **points**. The [earlier symmetry result](symmetry.md) instead assumes a transitive action on points with commuting invariant matrices there. Neither hypothesis is imposed here. Both results require symmetries in the ambient space. They leave the [unrestricted conjecture](README.md) open.

We can assume $d\ge3$. In dimension one the result is immediate. In dimension two use the isometry $`(x,y)\mapsto(x+y,x-y)`$ to the maximum norm. In a containing unit square, each of four half-size quadrants contains at most one point. If all four are occupied, two in the same horizontal half must have first coordinates one apart. The vertical halves force the same for second coordinates. Thus the points are the four corners.

In any dimension a unit-distance set is finite by boundedness and separation. For $d\ge3$ the hypothesis implies transitivity on individual coordinate indices.

## Two threshold maps

Write $P$ for the ordinary permutation representation of $G$ on the coordinates and $W$ for the signed one, both real and orthogonal. For $t\ge0$ and any invariant set $Y\subseteq X$ use matrices with columns indexed by $Y$,

```math
 (F_t)_{j,x}=\mathbf{1}_{|x_j|>t},\qquad
 (S_t)_{j,x}=\mathop{\mathrm{sgn}}(x_j)\mathbf{1}_{|x_j|>t}.
```

They intertwine the permutation action on $Y$ with $P$ and $W$, respectively. For every vector $z$ on $Y$ with coordinate sum zero,

```math
 \int_0^\infty \big(\|F_t z\|_2^2+\|S_t z\|_2^2\big)\,dt=\|z\|_2^2 .
 \tag{1}
```

Indeed, half the integral of the sum of squared differences of the two columns equals the Manhattan distance, by checking like and opposite signs separately. Sum against $z_xz_y$ over ordered pairs and use the unit distances. All integrals of squared norms here are finite sums of interval lengths times squared norms. The threshold method comes from the [cut description](chain.md) of [Koolen, Laurent and Schrijver](https://ir.cwi.nl/pub/1171/1171D.pdf).

When acting by ordinary permutations we can instead use $`(T_t)_{j,x}=\mathbf{1}_{x_j>t}`$ for $t\in\mathbb R$, with

```math
 2\int_{\mathbb R}\|T_t z\|_2^2\,dt=\|z\|_2^2.
 \tag{2}
```

For two disjoint point orbits $Y,Z$ the corresponding maps in (2) on their respective zero-sum spaces have integrated cross product zero,

```math
 \int_{\mathbb R}(T_t^Y)^{\mathsf T} T_t^Z\,dt=0 .
 \tag{3}
```

Here and below the adjoint is taken after restricting the source as indicated. This follows by polarizing (2) on the union, and the same observation applies to the sum in (1).

We use the following elementary facts.

- A finite real orthogonal representation decomposes as an orthogonal sum of irreducibles, by taking invariant complements. A nonzero intertwiner between irreducibles is an isomorphism by its kernel and image. It can be rescaled to an isometry since its squared norm operator is invariant and symmetric, so has only one eigenspace. Thus (1) or (2) ensures every irreducible in the zero-sum space occurs in the corresponding targets.
- For a transitive point orbit $Y$, an equivariant map out of $`\mathbb R^Y`$ is determined by one column, and this column can be any vector fixed by the stabilizer of the chosen point. Indeed, transport it by the group to define the other columns. For target $P$ the dimension of this space of maps equals the number of stabilizer orbits on coordinates. For target $W$ it is at most that number, since at most one value per orbit can be prescribed.
- The space of invariant matrices in a permutation representation has dimension the number of orbits on ordered pairs, by inspecting the entries. Its symmetric part uses unordered pairs and the diagonal. In particular $`P=\mathbf{1}\oplus V`$, with $V$ the irreducible zero-sum space. Otherwise an invariant projection within $V$ would give a third independent symmetric matrix besides the identity and the all-ones matrix. If the action on ordered pairs of distinct indices is transitive, all invariant operators on $V$ are scalars.
- Every transitive permutation group of degree greater than one has a derangement. Its average number of fixed points is one by counting stabilizers, and the identity fixes more than one. On $V$ a coordinate derangement has trace $-1$.

For later use consider a transitive point orbit under any group transitive on coordinates and acting by ordinary permutations. Restrict $T_t$ to the zero-sum space on that orbit. Its range has coordinate sum zero, since each column has the same sum. Each proper threshold between the minimum and maximum gives a nonzero matrix. For two such thresholds the Frobenius inner product is **strictly positive**. In each coordinate row the two indicators have nested nonempty proper supports in the point orbit. After subtracting their row means their inner product is $`u(1-v/|Y|)>0`$ where $u\le v$ are the two support sizes. The same argument works for $F_t$ when the group acts with signs and the thresholds are proper for the magnitudes.

## Ordinary permutations

First suppose $G$ acts by ordinary permutations. The representation on each point orbit $Y$ is a trivial line plus $k$ copies of $V$, by (2). At a coordinate derangement its trace $1-k$ counts fixed points. Thus each nonconstant orbit has size $d$ and its zero-sum space can be identified isometrically with $V$. A fixed point has all coordinates equal.

We claim that two size-$`d`$ orbits must have disjoint **open** coordinate ranges. On identifying their zero-sum spaces with $V$, their threshold maps are operators commuting with $G$. Such operators are either all scalars or form a copy of the complex numbers with adjoint equal to conjugation. Indeed the dimension is at most two, since there are at most three ordered-pair orbits on coordinates including the diagonal. The symmetric operators are scalars on $V$. Any nonzero skew part can be normalized to an orthogonal skew operator $J$ with $J^2=-I$, using that $`J^{\mathsf T}J`$ is scalar before normalization.

In this real line or complex plane, the nonzero operators for any one point orbit have pairwise positive real inner products by the Frobenius calculation. They lie in an angular interval of length less than $`\pi/2`$. To see this, measure all their arguments within $`(-\pi/2,\pi/2)`$ of one chosen argument, then compare the extreme ones. Rotate the identifications separately to place each interval strictly inside $`(-\pi/4,\pi/4)`$. Therefore the integrand in (3) has positive real trace wherever both maps are nonzero, proving the claim.

Here is a consequence used again below. Suppose two size-$`d`$ orbits under ordinary coordinate permutations have disjoint open ranges, say the first ends at $b$ and the second starts at $c\ge b$. Distances of the first orbit to the constant vector $b\mathbf{1}$ have a common value $u$, and those of the second to $c\mathbf{1}$ have a common value $v$. Each is at least $1/2$ by the triangle inequality inside that orbit. Cross distances give $`1=u+d(c-b)+v`$. Hence $b=c$ and $u=v=1/2$. The deviations within either orbit have disjoint coordinate supports, since they have a common sign and each pair attains equality through the constant vector. The $d$ nonzero deviations therefore occupy one coordinate apiece, giving exactly the claimed translated set. No further point can be added. Equal distances to opposite vertices force every coordinate of the additional point to be that of the center, whose distance is $1/2$.

With at most one size-$`d`$ orbit we have at most $d+2\lt 2d$ points, since the constant vectors lie on one line. This proves the ordinary case.

## Reductions for signs

If $W$ has an invariant nonzero vector, all its entries have the same nonzero absolute value by coordinate transitivity. Reorienting coordinates makes this vector constant and the group ordinary. Henceforth assume $W$ has no fixed vector. The stabilizer of any coordinate then contains an element reversing its sign. Otherwise its oriented unit vector could be transported consistently to every coordinate, giving a fixed sum.

The origin cannot occur together with a nonzero point. Indeed, a nonzero orbit $Y$ has common norm $R$. For independent uniform $x,y\in Y$, each marginal in a given coordinate is symmetric by the sign reversal just established. Thus

```math
 1-\frac1{|Y|}=\mathbb E\|x-y\|_1
 =\sum_j\mathbb E\max(|x_j|,|y_j|)\ge R.
 \tag{4}
```

We can also dispose of the kernel $K$ of the action on the coordinate indices. If it is nontrivial it consists of diagonal signs with a nontrivial character $\chi_j$ at every index $j$, by transitivity. Because equality of two such characters is preserved under the whole group, either all are equal or all are distinct.

If they are equal then $-I\in G$. Every nonzero point has norm $1/2$ by its distance to its negative, so distinct points have disjoint supports on the $2d$ oriented axes. This proves the bound and the equality case. If they are distinct, two different $K$-orbits have disjoint **coordinate** supports. Indeed for representatives $x,y$ the expression

```math
 \|x-\kappa y\|_1
 =\sum_j\left(\max(|x_j|,|y_j|)
 -\chi_j(\kappa)\mathop{\mathrm{sgn}}(x_j y_j)\min(|x_j|,|y_j|)\right)
```

is constant on $K$. Multiply by each character and average. The distinct characters are orthogonal, because averaging a nontrivial sign character gives zero. Hence each minimum vanishes. A $K$-orbit supported on $s$ coordinates has size at most $s+1$, since (1) on its zero-sum space uses only the $s$ signed coordinate rows, each constant until its one magnitude threshold and then zero. Summing $`s+1\le2s`$ proves the bound, with equality requiring $d$ disjoint antipodal pairs on single coordinates.

Now assume the kernel is trivial. The coordinate permutation group acts transitively on **ordered** distinct pairs. Otherwise it has no element swapping the two indices of any pair. This excludes involutions and makes its order odd by pairing elements with their inverses. The faithful group $G$ would then have odd order, inconsistent with a nontrivial sign character on a coordinate stabilizer.

## When the signed representation does not contain $V$

The space of invariant operators on $W$ has dimension at most two. Its diagonal has only one free value, and the value of one off-diagonal entry determines all others up to prescribed signs by ordered-pair transitivity. Thus if $W$ is reducible, it has just two inequivalent irreducible summands, each with scalar invariant operators. Indeed three summands give three independent projections, and equivalent summands would also give an off-diagonal intertwiner.

Let $Y$ be a point orbit. By (1) its permutation representation decomposes as

```math
 \mathbf{1}\oplus V^{\oplus k}\oplus U
```

where all constituents of $U$ occur in $W$. In this case $F_t$ on the zero-sum space acts only on the $V$ copies, and $S_t$ acts only on $U$ and kills the constants too.

The stabilizer of a point of $Y$ has $1+k$ orbits on the coordinates, by the column description of maps to $P$ and the scalar endomorphisms of $V$. Thus a point has at most $1+k$ distinct magnitudes. There are at most $k$ nonzero proper threshold maps $F_t$ on the zero-sum space, counting successive intervals of constant matrix. Stacking them, each multiplied by the square root of its interval length, gives an isometry from $`V^{\oplus k}`$ into at most $k$ copies of $V$ by (1). For $k\ge1$ this must be a square isometry with exactly $k$ target copies. Two different blocks of rows would have zero cross product, contrary to the strict Frobenius inner product of nested proper thresholds. Hence $k\le1$.

Suppose $k=1$. We show $`\dim U\le d`$. There are at most two signed threshold matrices at positive lengths with nonzero entries, one per positive magnitude. If $W$ is irreducible, $U$ consists only of copies of $W$. If it is reducible, there are at most two constituents in $U$ counting multiplicities, since each contributes at least one to the dimension of the space of maps to $W$, at most $1+k=2$. Thus in either case the only way to exceed $d$ is to use two copies of a single constituent $W'$ of $W$. More copies in the irreducible case are ruled out already by the two threshold matrices. In the two-copy case both matrices map into $W'$ and their weighted stack is again a square isometry. Their Frobenius inner product would vanish. But their signed entries agree on the entire nonzero support of the higher threshold, so this is impossible.

Taking traces in the signed part of (1) now gives

```math
 |Y|R=\int_0^\infty\|S_t\|_{\mathrm F}^2\,dt=\dim U,
 \qquad |Y|=d+\dim U .
```

Since $R\ge1/2$, equality is necessary throughout. Thus $|Y|=2d$ and the oriented supports are disjoint, giving the claimed set with no further point possible.

If instead every orbit has $k=0$, all magnitudes within any point are equal. On each orbit the single signed matrix is constant on one interval starting at zero and has rank $`|Y|-1`$ by (1). Its image in $W$ is orthogonal to the images of all the other orbits, by the polarized identity since the intervals overlap and the even maps kill the zero-sum spaces. We obtain $`\sum_Y(|Y|-1)\le d`$. All orbits have size at least two since the origin is excluded in a nontrivial configuration. Equality in $m\le2d$ would require every orbit to be a pair. Each pair would be antipodal since its mean is fixed, so the earlier oriented-support argument applies.

## A global sign

It remains to handle $`V\subset W`$. The orthogonal complement of this copy of $V$ in $W$ is a line with a nontrivial sign character $\chi$. A unit vector on it has entries of equal magnitude by coordinate transitivity. Reorient the coordinates to make them positive. We now have $`W(g)=\chi(g)P(g)`$ for every $g$. On the orthogonal complement of the constant line this says that twisting $V$ by $\chi$ yields a representation isomorphic to $V$. Thus each $g$ outside $`L=\ker\chi`$ has trace zero on $V$, so fixes exactly one coordinate. The average fixed count on $L$ is also one, since that on $G$ is one. Counting stabilizers gives transitivity of $L$ on coordinates.

This subgroup acts by ordinary permutations. If it is transitive on unordered coordinate pairs we are done. Otherwise it has precisely two orbits on ordered pairs of distinct coordinates, since it has index two in a doubly transitive group. Both orbits are symmetric under reversal, since interchanging the orbits by reversal would yield transitivity on unordered pairs. Thus the invariant matrices on $V$ for $L$ form a two-dimensional space of symmetric operators. A nonscalar one splits $V$ into its eigenspaces. The dimension count by projections and intertwiners now gives

```math
 V=V_1\oplus V_2
```

with inequivalent irreducible summands having only scalar endomorphisms. Any $g$ outside $L$ interchanges these summands, since it normalizes $L$ and neither summand is $G$-invariant. In particular each has dimension $`e=(d-1)/2`$.

For an $L$-orbit $Y$ on points the permutation representation is $`\mathbf{1}\oplus V_1^{\oplus k_1}\oplus V_2^{\oplus k_2}`$ by (2). Take a coordinate derangement $h\in L$ and $g\notin L$. The sum of the traces on $`\mathbb R^Y`$ at $h$ and $`ghg^{-1}`$ is $`2-(k_1+k_2)`$, since conjugation swaps the two traces on the summands of $V$. Both permutation traces are nonnegative. The case $`k_1+k_2=1`$ is impossible. Indeed $`|Y|=(d+1)/2`$ would be coprime to $d$. Every threshold matrix on the orbit has constant row sums and constant column sums. Its total number of ones is divisible by both sizes, excluding any proper threshold.

In the nonconstant case we therefore have $`|Y|=d`$. The stabilizer of a point has three orbits on coordinates by the column description, so there are at most three coordinate values and two proper thresholds. If both copies were of the same $V_i$, the threshold maps on the zero-sum space would land in $V_i$. Stacking with weights from (2) would force two proper thresholds with a square isometry, impossible by strict positivity of their Frobenius inner product. Hence $`k_1=k_2=1`$.

Identify the zero-sum space of each such orbit isometrically and equivariantly with $`V_1\oplus V_2`$. A proper threshold now gives a pair of real scalars. For each orbit one can select an index $i$ for which the scalar is always nonzero with constant sign through the open range, ignoring the finitely many endpoints. For one threshold this is immediate. For two, the sum of the products of the corresponding scalars is positive by the Frobenius calculation. If two orbits select the same index, they have disjoint open ranges, since otherwise (3) on that summand integrates a product of strict constant sign over a set of positive length. By the disjoint-range argument this leaves no room for any further point. In particular three size-$`d`$ orbits are impossible.

It remains to account for $L$-fixed points. These are constant vectors and must occur in opposite pairs since $G$ contains an element acting by global negation times a permutation. We have already excluded zero in a nontrivial configuration. A pair is therefore $`\pm c\mathbf{1}`$ with $`c=1/(2d)`$. If a further $G$-orbit exists, each of its points $x$ has

```math
 \sum_j\max(|x_j|,c)=1
```

by averaging distances to the two constants. For independent uniform $x,y$ in that orbit put $`U=|x_1|`$, $`U'=|y_1|`$ and $`p=\Pr(U>c)`$. Then $`\mathbb E(U-c)_+=c`$, so that

```math
 \mathbb E\max(U,U')\ge (2-p)\mathbb E[U\mathbf{1}_{U>c}]
 =(2-p)(1+p)c\ge 2c .
```

For the first inequality use $U$ when it exceeds $c$, and otherwise use $U'$ if it exceeds $c$. Multiplying by $d$ contradicts (4). This proves $`m\le2d`$ in all cases without any group classification.

## Uniqueness in the global-sign case

We finish the additional equality assertion. In the last case we need to handle two size-$`d`$ orbits that may have selected different indices. We will identify each orbit with the coordinates by an actual equivariant bijection. Merely knowing that the permutation representations are isomorphic would not in general imply this.

Choose either of the two off-diagonal $L$-orbits as the arcs of a graph on the coordinates. The graph is undirected, arc-transitive and isomorphic to its complement by any element of $G$ outside $L$. Its degree is $e$. We use the following consequence of [Peisert, *All self-complementary symmetric graphs*, J. Algebra 240 (2001), 209–229](https://doi.org/10.1006/jabr.2000.8714), as detailed in [Natalie Mullin, Section 4.2, cases 1–4](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/3938310d-b830-4e75-a091-0d426e662bd7/content#page=46). The order is $`d=p^r`$ for an odd prime $p$, and the automorphism group acts by affine transformations of $`\mathbb F_p^r`$ in a suitable labeling. Outside $`d\in\{9,49,81,529\}`$ it acts by maps $`u\mapsto a u^{p^i}+b`$ on $`\mathbb F_d`$. Only this step of the uniqueness argument uses the classification.

Fix $`y\in Y`$ and let $H$ be its stabilizer in $L$. Its order equals that of a coordinate stabilizer, in particular at least $e$. Each element of $H$ fixes at least one coordinate since the permutation characters on $Y$ and the coordinates agree.

In the field case the kernel of the map from $H$ to field automorphisms has order at least $`e/r>1`$ (here $`d\equiv1\pmod 4`$, $`d\ge5`$). This kernel consists of maps $`u\mapsto au+b`$ and has no nonidentity translation. It therefore injects into the multiplicative group via $a$ and is abelian. A nonidentity element has a unique fixed point, fixed by the whole kernel by commutation. Normality then makes this unique common fixed point fixed by $H$.

For the four exceptional degrees, take any one of the three $H$-orbits on coordinates, of size $s$. Its indicator can be transported from $y$ to each point of $Y$ to give a matrix of zeros and ones with row and column sums $s$. Its product with its transpose has row sums $s^2$, diagonal $s$, and two integer off-diagonal values each taken $e$ times per row. Thus $`e\mid s(s-1)`$. In each of the four cases this implies $`p\nmid s`$ for $`1\le s\lt d`$. Indeed $e$ is respectively $4,24,40,264$. Taking residues zero or one independently modulo the maximal prime powers dividing $e$ gives the following possibilities in $[1,e]$, to which one may also add $e$.

| $d$ | Representatives |
| --- | --- |
| $9$ | $1,4$ |
| $49$ | $1,9,16,24$ |
| $81$ | $1,16,25,40$ |
| $529$ | $1,33,88,121,144,177,232,264$ |

The affine average of this orbit in $`\mathbb F_p^r`$ is consequently defined and fixed by $H$.

In either case transporting the fixed coordinate gives an equivariant map from $Y$ onto the coordinates. It is a bijection by the equal sizes. Use such a labeling for each of the two orbits. Their threshold matrices are now sums of some of $`I,A,B`$, where $A$ and $B$ are adjacency matrices of the graph and its complement. On $V$, $`A+B=-I`$ and the two scalars of $A$ are those of $B$ in reverse order by conjugation. They are

```math
 \lambda=\frac{-1+\sqrt d}{2},\qquad
 \mu=\frac{-1-\sqrt d}{2}.
```

Indeed their sum is $-1$ and $`e^2+e(\lambda^2+\mu^2)=de`$ by the trace of $A^2$.

Each proper threshold on $V$ is one of $`\pm I,\pm A,\pm B`$, with nonzero scalars on **both** summands. For two proper thresholds in an orbit these are the negative of the lowest-level matrix and the highest-level matrix. If one of them uses $I$, the other has two different squared scalars, making (2) impossible. Thus they must be $-A,B$ or $-B,A$. In both cases the two scalars on each given summand have the same sign since $`\lambda\mu\lt0`$. We can therefore select the first index for both orbits. This forces disjoint open ranges, proving uniqueness as above.

## Scope and checks

The [source audit](README.md) gives the original target and related results. On 12 December I repeated a bounded search for the Manhattan case and the symmetry hypotheses, including the two catalogue branches, issues and pull requests, the sources in the audit and public mathematical and formalization indexes. I found the earlier [commuting case](symmetry.md), the small-dimensional results and rank bounds, and no general resolution or earlier statement of this coordinate-pair result. An unindexed argument or a different formulation could have been missed. For the classification dependency I checked Mullin's account and the bibliographic record of Peisert's paper. I have not checked the original classification proof. The exceptional divisibilities above can be checked directly from the table. The argument has had an author's check only, with no independent review or formal verification.
