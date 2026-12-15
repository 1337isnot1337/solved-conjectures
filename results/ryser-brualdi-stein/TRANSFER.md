# Partitioning affine blocks into connected 2-plexes

Use the [notation and hypotheses of the results](README.md). Fix a connected 2-plex $D$ in order $m$ with cubic graph $G$. Thus $G$ has $2m$ vertices and $3m$ edges. Every edge lies on a cycle obtained by using its color and one other color, so $G$ has no bridges. Deleting any vertex leaves it connected, since otherwise one of the resulting components would meet the deleted vertex by just one edge.

We prove that for $q\ge3$ the $2m$ blocks over $D$ partition into $q$ connected 2-plexes of the extended square. We also give a Hamiltonian version including $q=2$.

## Transversals inside the blocks

Write $V$ as a $d$-dimensional space over the prime field of order $p$, so $q=p^d$. At each vertex the block equation is

```math
A_v x+B_v y-z=-t_v.
```

Each of its three coordinates corresponds to one incident edge. Normalize them locally by invertible affine maps to $X,Y,Z$ with $X+Y+Z=0$. For $q\ge3$ we use a full transversal in this block of the form

```math
Y=T_v X+b_v,\qquad Z=-(I+T_v)X-b_v,
\qquad T_v,\ I+T_v\in\mathrm{GL}(V).
```

Any choice of two coordinates can play the roles of $X,Y$. Take one such transversal in each block. This gives a 2-plex since over each base edge every fiber index occurs once at each end.

Its graph covers $G$ with $q$ sheets. Across an edge we keep the **original** index equal at the two ends. At a vertex, entering on one edge determines the indices on the other two by the transversal. Thus traversing a cycle induces an affine permutation of the $q$ indices of its initial edge. If this permutation is transitive, the entire covering graph is connected. Indeed each component projects onto $G$ by path lifting.

For fixed $T_v$, choosing $q$ offsets so that at every vertex $b_v$ runs through $V$ partitions the selected blocks. We will make all $q$ resulting graphs connected.

## Choosing one cycle

If $p$ is odd and $q>3$, or $p=2$ and $d\ge3$, take a row-column cycle of length at least four. By the [matrix argument](#products-of-allowed-matrices) below we can prescribe its linear return map. Indeed each local passage ranges over matrices $T$ with $T,I+T$ invertible, up to fixed invertible factors on either side. These factors commute past the **set** of allowed matrices because it is invariant under conjugation. For the return map choose multiplication by a generator of the multiplicative group of the field with $q$ elements, identifying its additive space with $V$. Regardless of the offsets the affine return has one fixed point and one orbit on the remaining $q-1$ points, by translation to its unique fixed point.

Two small spaces require a choice of cycle. When $q=3$, all three normalized coordinates have the same linear dependence on the parameter $X$, since $T=1$. When $q=4$, the two allowed $T$ are the two 3-cycles on the nonzero vectors. In this case $-(I+T)=T^2$. In both cases every normalized passage has positive sign on the nonzero vectors, counting only its linear part.

Give each incident half-edge the sign of its normalizing linear map on nonzero vectors, and each edge the product of its two signs. Some simple cycle has positive product. In fact there are three internally disjoint paths between two vertices. To see this, start with any cycle. A chord supplies the third path, and in the absence of a chord a component outside the cycle attaches to at least two distinct vertices by the vertex deletion property. The three cycles formed by pairs of paths have sign products multiplying to $+1$.

On a positive cycle, when $q=4$ the return has even linear part. Varying $T$ at one cycle vertex gives two different linear parts, so we may choose a 3-cycle. This gives the same two orbits as above. When $q=3$ the linear part is the identity and we arrange a nonzero translation as explained next.

## Keeping one linear condition false

Here is a partition device. Given an affine functional of the offsets $b_v$ with nonzero linear coefficients at two or more vertices, we can keep it nonzero on a whole family

```math
b_v=b_v^0+U_v h,\qquad h\in V,\qquad U_v\in\mathrm{GL}(V).
```

Choose the initial offsets to avoid zero. For every nonzero linear coefficient $f_v$ choose $U_v$ so that the resulting nonzero covectors $f_v U_v$ sum to zero. This is possible since invertible maps act transitively on nonzero covectors. Use opposite pairs and, if the number is odd, one triple $u,v,-u-v$ with $v\ne 0,-u$. Such a triple exists since $q\ge3$. Take identity maps elsewhere. Thus every vertex uses every offset once.

For $q=3$ apply this to the translation on the chosen cycle. Its constant term depends with nonzero coefficient on each cycle offset, because each passage can use the incoming and outgoing coordinates as $X,Y$ and all intervening slopes are nonzero. A nonzero translation is transitive, proving this case.

For every other $q\ge3$ we have a fixed point and a single other orbit. A disconnected graph would have a component of one sheet, because each component must meet the initial edge in a union of orbits. Such a component is exactly a **section** assigning one original index to every edge consistently with the transversals at both ends. We will exclude sections for the whole partition.

First impose only the block equations on the $3m$ edge indices, before imposing the transversals. The $2m$ vector equations have rank at least $(2m-1)d$ over the prime field. In a row dependence the dual vector at one vertex determines the one at each neighbor because both coefficients of an edge index are invertible. Thus the dependence space has dimension at most $d$.

If inconsistent, all offsets work. Otherwise each solution determines offsets $b_v=Y-T_vX$. These bad offsets form an affine subspace of dimension at most $(m+1)d$ in dimension $2md$. Its annihilating linear forms, meaning the forms constant on it, have dimension at least $(m-1)d$. We need one supported on at least two vertices.

If none exists, all those forms must be supported on the same single vertex $w$, by addition. This forces $m=2$, dimension exactly $d$ for the forms, and equality in the block rank bound. It would also force $b_w$ constant. In the equality case **every** triple satisfying the local equation at $w$ extends to a solution on the graph. Indeed prescribe its three incident indices. On $G-w$ the remaining dependence space has dimension at most $d$ by connectivity. The original $d$-dimensional dependence space restricts injectively into this space, hence exhausts it. Each restricted dependence is compatible with the prescribed indices by the equation at $w$ and consistency of the original system. This proves extendibility by linear algebra. As $X,Y$ at $w$ can be prescribed freely, $b_w$ cannot be constant.

Subtract the constant value from a form with at least two supporting vertices. The partition device keeps it nonzero and rules out sections in every member. This completes the connectivity proof.

## Preserving a Hamiltonian cycle

Suppose $G$ has a Hamiltonian cycle $C$. For a prime block size $p\ge5$ prescribe the linear return on $C$ to be one. For $p=3$ and blocks $z=x+y+t_v$ the same holds automatically, since the normalizing signs at both ends of each edge agree. Use the partition device to keep the return translation nonzero. The lift of $C$ is now a single cycle containing all vertices, since any nonzero translation has order $p$.

For $q=2$, the edges outside $C$ form a perfect matching. Choose opposite bits at the ends of each matching edge. At each vertex select the two entries with that bit on the matching coordinate. They use both indices on each of the other coordinates. These choices give a 2-plex. Complementing all chosen bits gives another one partitioning the same blocks.

In either plex the two entries at each vertex are adjacent by the matching coordinate. The two cycle edges at a vertex each give a bijection of the two entries there with the entries at the next vertex along that edge. Thus the edges above $C$ give either one spanning cycle or two cycles each projecting bijectively onto $C$. In the second case remove the two edges above one base cycle edge and join the two paths by the within-block edges at its ends. This gives a Hamiltonian cycle.

The [prime-power extension](CYCLES.md) also lifts a prescribed Hamiltonian cycle for arbitrary odd block sizes that are prime powers at least five and binary vector spaces of dimension at least four.

Connectivity alone would not justify that binary construction. With the same choice of a perfect matching but several cycles in its complement, the construction would give separate components above the cycles.

## Products of allowed matrices

Let $H=\mathrm{GL}(V)$ and $S$ be the set of $T$ with $T,I+T$ invertible. It is closed under conjugation and inversion. For odd $p$, a uniform member of $H$ fixes one nonzero vector on average by transitivity. When it fixes any, it fixes at least $p-1$. Applying this to $-T$ gives $|S|>|H|/2$ for $q>3$, with strictness at $p=3$ because the identity fixes more than two nonzero vectors. Thus $S^2=H$ by intersection of two sets of size greater than half.

Suppose $p=2$ and $d\ge3$. For a uniform $T$ let $F$ count nonzero fixed vectors. Then $F$ is of the form $2^j-1$. The expected values of $F$, $F(F-1)$ and $F(F-1)(F-3)$ are each one, by transitivity on ordered independent tuples of lengths one, two and three. Therefore

```math
\frac{|S|}{|H|}
\ge \mathbb E\left[1-F+\frac{F(F-1)}3-\frac{F(F-1)(F-3)}{21}\right]
=\frac27.
```

The polynomial factors as $`(1-F)(1-F/3)(1-F/7)`$ and is nonpositive at every positive possible $F$.

For completeness, if $S^2\ne H$ we have $`|S^2|\ge 2|S|-1`$. The group $H=\mathrm{PSL}(d,2)$ is [simple](https://kconrad.math.uconn.edu/blurbs/grouptheory/PSLnsimple.pdf). Minimize $`|AS|-|A|=\kappa`$ over nonempty sets with $AS\ne H$, and choose a minimizer of smallest size containing the identity by left translation. The complement of $AS$ is also a minimizer because $S$ is inverse closed and the product of that complement with $S$ misses $A$. Thus $2|A|+\kappa\le |H|$.

Two smallest minimizers $A,B$ meeting in $I\ne\varnothing$ have

```math
|(A\cup B)S|
\le 2(|A|+\kappa)-|IS|
\le 2|A|+\kappa-|I|
\lt |H|.
```

The defining lower bound for the union now forces equality for the intersection, so $A=B$ by minimality. Left translates of $A$ meeting it coincide, making it a subgroup. Conjugates containing the identity are also minimizers, so it is normal. Simplicity forces $A$ trivial. Hence $`\kappa=|S|-1`$, as claimed by applying the lower bound to $S$.

Now $`2|S|-1>|H|/2`$ since $|H|\ge168$. Thus $S^4=H$. Once a power equals $H$, all larger powers do too. This proves the required freedom on every cycle of length at least four.
