# A superlinear deficiency in odd order

**Theorem.** There is an absolute $`c\gt0`$ such that, for all sufficiently large odd prime powers $`q`$, every partial ovoid of $`W(3,q)`$ has at most

```math
 q^2+1-cq^{5/4}
```

points.

Call a line meeting the set in exactly two points an ordinary secant. We use the two projection lists of the strictness proof at every ordinary secant. This allows lines of arbitrary multiplicity elsewhere. A low global count of collinear triples, weighted as below, forces almost every polar section to contain a large arc. Two of these arcs would be incompatible on an isotropic line.

## Deficits and multiplicities

Suppose to the contrary there is a sequence of odd orders tending to infinity with partial ovoids $`O`$ of size $`n=q^2+1-b`$, with $`b=o(q^{5/4})`$. All lines and planes in this proof are projective. For a point $`z`$ outside $`O`$ put

```math
 m_z=|O\cap z^\perp|,\qquad D_z=q+1-m_z .
```

The $`q+1`$ lines through $`z`$ in this plane are totally isotropic, each with at most one point of $`O`$. Thus $`D_z\ge0`$. All sums over $`z`$ are over outside points. The polar counts in the strictness proof give

```math
 \sum_z m_z=nq(q+1),\qquad
 \sum_z m_z(m_z-1)=n(n-1)(q+1).
```

Using the $`(q+1)(q^2+1)`$ points of the space, we obtain

```math
 \sum_z D_z=(q+1)^2 b,\qquad
 S=\sum_z D_z^2=(q+1)b(2q+b)=o(q^{7/2}).
```

For a line $`L`$ write $`k_L=|O\cap L|`$. Define $`w(0)=0`$ and $`w(k)=\binom{k-1}{2}`$ for $`k\ge1`$. Set

```math
 h_z=\sum_{L\subset z^\perp} w(k_L),\qquad
 g_z=\sum_{L\ni z}\max(k_L-2,0),\qquad H=\sum_z h_z .
```

A line meeting $`O`$ in at least two points is nondegenerate and its polar line is disjoint from $`O`$. It contributes $`(q+1)w(k_L)`$ to $`H`$ and $`(q+1-k_L)\max(k_L-2,0)`$ to $`\sum_z g_z`$. Consequently $`\sum_z g_z\le H`$.

## The cost of an ordinary secant

Fix an ordinary secant $`U`$ with $`T=O\cap U`$ and put $`W=U^\perp`$. Use the row and column array of the strictness proof on $`X=U\setminus T`$ and $`Y=W`$, of sizes $`r=q-1`$ and $`s=q+1`$. We use the same letters for lines and their underlying spaces when taking vectors.

Every chosen point outside $`T`$ occupies a cell $`(x,y)`$, and each cell contains at most one, since the joining line is totally isotropic. A row consists of $`s-D_x`$ points in $`x^\perp`$. A column consists of $`r-D_y`$ affine points in $`y^\perp`$, with $`T`$ at infinity. The number of holes $`d`$ is the sum of the row deficits and also the sum of the column deficits.

For each cell take the nonzero projections $`B(v,y)`$ of its row representatives $`x+v`$ and $`-B(x,u)`$ of its column representatives $`u+y`$. The supports are disjoint by nonorthogonality, and each list loses exactly the cell entry if present. Their total length over all cells is $`(r+s-2)(rs-d)`$.

A nonempty fibre of size $`j`$ contributes exactly $`j-1+w(j)`$ equal pairs. There are at most $`q-1`$ nonempty fibres in each cell. Over the whole array let $`P`$ count equal pairs and $`J`$ sum the weights $`w(j)`$ of these fibres. Thus

```math
 P\ge rs(q-1)-(r+s-2)d+J .
```

In a row all affine directions occur. In a column let $`e_y`$ count affine pairs in the two omitted directions $`T`$. No zero fibre ever contains a pair. Counting by the direction of each pair gives

```math
 P=r\binom{s}{2}+s\binom{r}{2}-(r+s-2)d
 +\sum_{z\in X\cup Y}\binom{D_z}{2}-\sum_{y\in Y} e_y .
```

All row weights occur in $`J`$. A column line with $`j`$ affine points in an omitted direction has weight $`w(j+1)=\binom j2`$ including its point at infinity. The line at infinity itself has weight zero. Hence $`J+\sum_y e_y=\sum_{z\in X\cup Y}h_z`$. Since $`r+s=2q`$, the two leading pair counts cancel, leaving

```math
 \sum_{z\in X\cup Y}h_z\le
 \sum_{z\in X\cup Y}\binom{D_z}{2}.
```

Let $`B_z`$ count ordinary secants contained in $`z^\perp`$. Summing over all ordinary secants counts $`z`$ once for each of these and once for each ordinary secant through $`z`$. There are $`q^2`$ nonisotropic lines through $`z`$, paired by polarity with the $`q^2`$ lines in $`z^\perp`$ avoiding $`z`$. In each pair at most one line meets $`O`$. It follows that

```math
 \sum_z B_z h_z\le q^2 S .
```

## Sections with many collinear points

Write $`m=m_z`$. Counting pairs in $`z^\perp`$ and using $`\binom{k}{2}\le3w(k)`$ for $`k\ge3`$ yields

```math
 B_z\ge \binom{m}{2}-3h_z.
```

The number of lines in this plane avoiding both $`z`$ and $`O`$ is

```math
 L_z=q^2-qm+\binom{m}{2}-h_z .
```

Indeed each of the $`m`$ points lies on $`q`$ lines avoiding $`z`$, every pair determines one such line, and the correction for a line of positive multiplicity $`k`$ uses $`k-\binom{k}{2}+w(k)=1`$. At most $`L_z`$ nonisotropic lines through $`z`$ can meet $`O`$ by polarity. Together they contain $`n-m`$ chosen points. Thus

```math
 g_z\ge n-m-2L_z=2h_z-b-D_z^2+2D_z .
```

We now show $`H=O(S)`$. Points with $`D_z\ge q/4`$ contribute at most $`16S`$ to $`H`$, since $`h_z\le\binom m2\le q^2`$. At points with $`D_z\lt q/4`$ and $`h_z\le q^2/16`$, we have $`B_z\ge 3q^2/32`$, so their contribution is at most $`32S/3`$ by the summed ordinary secant inequality.

At most $`16H/q^2`$ points have $`h_z\gt q^2/16`$. Their total weight is at least $`H-27S`$ by the preceding bounds. Summing the lower bound for $`g_z`$ on just these points gives

```math
 H\ge 2(H-27S)-16bH/q^2-S .
```

As $`b=o(q^2)`$, this implies $`H=O(S)=o(q^{7/2})`$.

## Two conics on a common line

All but $`o(q^3)`$ outside points satisfy $`D_z+h_z\le\sqrt q/8`$, by the bounds on $`S`$ and $`H`$ and integrality of the deficits. Call these points good. For each good point, adjoin $`z`$ to $`O\cap z^\perp`$. To get an arc, a set with no three collinear, delete at most $`h_z`$ chosen points. Indeed no line through $`z`$ needs a deletion, and $`k-2\le w(k)`$ points suffice on each line with $`k\ge3`$, even if we take the union of the prescribed deletions.

This arc contains $`z`$ and has size at least $`q+2-\sqrt q/8`$. Segre's large arc theorem puts it on a nonsingular conic $`C_z`$. We use the odd-order threshold $`q-\sqrt q/4+7/4`$ in Theorem 1.2 of https://www.researchgate.net/publication/228792174_On_q-analogues_and_stability_theorems together with Segre's oval theorem at https://aeb.win.tue.nl/2WF02/ovals.pdf#page=2 . At most $`\sqrt q/8`$ points of $`C_z`$ are absent from this arc.

For each retained point $`p\in O`$ of the arc record the line $`zp`$. There are $`(1+o(1))q^4`$ records but only $`n(q+1)`$ totally isotropic lines meeting $`O`$. A repeated line $`\ell`$ therefore has two distinct good centres $`z,w`$ and a common retained point $`p`$. It is a secant of both conics. In particular $`w\notin C_z`$ and $`z\notin C_w`$.

The form $`B`$ induces a perfect pairing between the two-dimensional quotients $`z^\perp/\langle w\rangle`$ and $`w^\perp/\langle z\rangle`$, since the two kernels before taking quotients are precisely the indicated one-spaces. Matching perpendicular directions is a projectivity from the pencil through $`w`$ in $`z^\perp`$ to the pencil through $`z`$ in $`w^\perp`$. Indeed taking the kernel of a functional in dimension two is projectively linear. It sends $`\ell`$ to itself. All points on a matched pair of lines are mutually perpendicular across the two lines.

Use the same projective coordinate on both pencils, with $`\ell`$ at infinity. In the first plane take $`w=(1,0,0)`$ and write the conic equation as

```math
 aT^2+L(X,Y)T+Q(X,Y)=0,
```

with $`a\ne0`$ since $`w`$ is off the conic. Here $`(X:Y)`$ is the pencil parameter. A secant corresponds to the binary quadratic $`L^2-4aQ`$ taking a nonzero square value. This quadratic is nondegenerate by completing the square and using nonsingularity of the conic. Its value at infinity is a nonzero square since $`\ell`$ is a secant. Thus at finite parameters the test is a squarefree monic quadratic $`f`$ taking a nonzero square value, after scaling by a square. The second conic gives the same test with another squarefree monic quadratic $`g`$.

At least $`q/4-O(\sqrt q)`$ finite parameters pass both tests. Indeed for the quadratic character $`\chi`$, extended by zero, sum

```math
 \frac{(1+\chi(f(t)))(1+\chi(g(t)))}{4}
```

over the field and discard at most four roots. Each individual character sum is $`O(\sqrt q)`$. The same holds for the product unless $`f=g`$, since distinct monic squarefree quadratics have a root of odd multiplicity in their product. In the equal case the product sum is nonnegative. Here we use the multiplicative character bound in Section 2.3 of https://www.math.toronto.edu/swastik/courses/rutgers/finitefields-F13/weil.pdf#page=5 .

Each conic point omitted from its arc can spoil at most one parameter. This excludes at most $`\sqrt q/4`$ more parameters. Choose a remaining pair of secants. The centres $`z,w`$ are on $`\ell`$ and cannot be the conic points on these finite secants. We therefore get points of $`O`$ on both lines. They are distinct, since the two planes meet in $`\ell`$ and the selected lines meet $`\ell`$ at different centres. Their perpendicularity is impossible. This rules out the assumed sequence and proves the theorem.
