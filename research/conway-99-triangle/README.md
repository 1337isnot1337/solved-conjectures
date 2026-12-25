# Recovering missing grids in Conway's 99-graph problem

[Tracking issue #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Sources and scope](SOURCES.md) · [Integer verifier](check_prisms.py)

[Minimum size of a subgraph with nine prism partners per triangle](PRISM-CORE.md) gives a separate necessary condition on selected triangles.

**Partial result, 11 December 2026.** This is a reconstruction theorem for a putative strongly regular graph with parameters $`(99,14,1,2)`$. Existence remains open. The finite support test is computer-assisted. This note has no independent review or Lean verification.

Fix a triangle $`T`$. Its three vertices have disjoint sets of twelve neighbors off the triangle, called fibers. Their union $`U`$ induces a cubic graph. Each vertex has one neighbor in each fiber, including its own. The other 60 vertices form the exterior $`W`$. Each sees two points of each fiber, and each point of $`U`$ sees ten exterior vertices. These assertions follow by counting common neighbors with the vertices of $`T`$. Write $`E`$ for the adjacency matrix on $`W`$ and $`B`$ for the incidence matrix with rows in $`W`$ and columns in $`U`$.

A grid means an induced three-by-three rook graph through $`T`$. Its six points in $`U`$ form a triangular prism component, with one matching edge in each fiber. Label the two triangles of that prism by signs. Every exterior point sees exactly one of the six points. Indeed pairs in the grid already have all their common neighbors inside it, and the nine grid vertices send 90 edges to the 90 other points.

The [connected-shell theorem](CONNECTED.md) gives a different recovery criterion using only the exterior.

## Theorem

Designate any $`d`$ of these prism components, $`1\le d\le5`$. Supply the labeled exterior graph and the columns $`B_0`$ of all **other** points in $`U`$, with their fibers. Then there is **at most one** way to fill the missing $`6d`$ columns in a Conway graph, up to permuting the designated prisms and exchanging the two signs in any one of them.

The recovery uses only the spectrum of known matrices, followed by binary searches with at most $`2^{2d-2}`$ trials per sign and fiber. The proof of uniqueness uses a separate, small integer enumeration below.

In particular, in the [earlier four-grid reduction](https://github.com/1337isnot1337/conway-99/blob/142736721631af16126eda0ad5b97322f12685f9/research/grids-and-triangles/four-grid-triangle.md), the residual graph already determines $`B_0`$ up to labeling the exterior. **For each of those fourteen cores, the only graph still to specify is the exterior on those labels.** Each proposed exterior determines all four prism maps, if they exist. The bound is 64 trials per sign and fiber. We have not excluded every exterior.

## Recover the spaces

Let $`J`$ denote an all-ones matrix of the indicated size. The full adjacency matrix satisfies $`A^2+A=12I+2J`$. Form the known matrix

```math
K=12I+2J-E^2-E-B_0B_0^\mathsf T .
```

For prism $`j`$, let $`s_j`$ be the sign of the neighbor and $`c_j`$ its fiber, both functions on $`W`$. Write $`X_{jb}`$ for the indicator of $`c_j=b`$ and $`Y_{jb}=s_j X_{jb}`$ for its signed version, with products of vectors taken pointwise. Collect these columns into $`X,Y`$. The actual incidence columns are $`(X_{jb}\pm Y_{jb})/2`$. Thus

```math
2K=XX^\mathsf T+YY^\mathsf T,\qquad
C_b=\sum_j X_{jb}=2\mathbf1-\sum_{u\text{ in fiber } b}(B_0)_u ,
```

where the latter sum uses only supplied points. For distinct prisms the two signed labels $`(b,\epsilon)`$ and $`(c,\eta)`$ occur together once if $`b=c`$, twice otherwise. Indeed their points are nonadjacent, have no common neighbor in $`U`$, and share a triangle vertex precisely in the first case. Consequently

```math
\begin{aligned}
Y^\mathsf T Y&=20I, & X^\mathsf T Y&=0,
\\ X_i^\mathsf T X_i&=20I, & X_i^\mathsf T X_j&=8J-4I\quad(i\ne j).
\end{aligned}
```

Here $`X_i`$ denotes a three-column block. Each sign is balanced, and different signs are orthogonal.

For a prism point, the common-neighbor equation with an exterior row subtracts its own column and the three neighboring prism columns from $`2\mathbf1`$. Adding and subtracting the two sign equations gives

```math
E X_{jb}=3\mathbf1-X_{jb},\qquad
E Y_{jb}=Y_{jb}-s_j,\qquad E s_j=-2s_j .
```

Thus the image of $`K`$ splits orthogonally. The $`8,-1`$ eigenspaces of $`E`$ in that image give the column space of $`X`$, and the $`-2,1`$ eigenspaces give that of $`Y`$. Restricting $`2K`$ to the first summand and extending by zero gives $`XX^\mathsf T`$, and the second gives $`YY^\mathsf T`$. This recovers both Gram matrices without knowing the columns. The $`-2`$ space in the image of $`K`$ is exactly the span of the $`d`$ signs, since the two contrasts within each $`Y_j`$ have eigenvalue one.

## Recover the signs

Every sign-valued vector in that last space is balanced. Its coefficients in the orthogonal sign basis are integer multiples of $`1/15`$, since the inner product of two balanced signs of length 60 is divisible by four. After reversing and ordering axes, its nonzero coefficients are $`k_i/15`$ with

```math
1\le k_1\le\cdots\le k_r\le15,\qquad
r\le d,\qquad \sum_i k_i^2=225.
```

Multiply the row of old signs by the proposed sign at that point. The normalized row satisfies $`\sum k_i s_i=15`$. Every pair of signs must realize both relative signs among these rows, by orthogonality. The function `check_signs` tests all these integer partitions and rows. Only $`(15)`$ survives for $`r\le5`$. Hence the sign lines are intrinsic. To extract them from a rational basis, choose $`d`$ independent evaluation rows and try the $`2^d`$ sign assignments on those rows. Check all 60 entries and identify opposite vectors.

## Recover one fiber indicator

After permuting axes and signs, seek $`z=X_{10}`$. For any proposed binary column require weight 20 and the following tests, all with known data.

```math
\begin{aligned}
\langle C_b,z\rangle&=
\begin{cases}16+4d & b=0,\\8(d-1)& b=1,2,\end{cases}
\\ \langle s_1s_j,z\rangle&=0 && (j\ne1),
\\ XX^\mathsf T z&=24z+8(d-1)\mathbf1-4C_0,
\\ YY^\mathsf T (s_1z)&=20s_1z .
\end{aligned}
```

All hold for the true column by the pair counts. The displayed matrix equations put $`z`$ in the space of $`X`$ and $`s_1z`$ in the space of $`Y`$. In particular, each is perpendicular to the other space.

The affine equation for $`z`$ has homogeneous space of dimension $`2d-2`$. Indeed on the within-block contrasts, $`X^\mathsf T X`$ acts as $`24I_d-4J_d`$ on each of the two color directions. On block constants it acts as $`20J_d`$. Thus only the differences between blocks on the contrast part have eigenvalue 24. Choose independent evaluation rows of the homogeneous space and try the binary assignments there. A zero-dimensional space needs just one trial.

To prove uniqueness fix one actual completion as reference. For any column passing the tests put

```math
n_{jb}=\tfrac12\langle X_{jb},z\rangle,\qquad
m_{jb}=\tfrac12\langle Y_{jb},s_1z\rangle .
```

The first row has $`m_1=n_1`$, a nonnegative integer triple of sum ten. Indeed $`z`$ is orthogonal to every signed column. For $`j\ne1`$ restrict to rows with $`z=1`$ and $`c_j=b`$. Each of $`s_1,s_j`$ sums to zero there by the two perpendicularities. The counts of $`++`$ and $`--`$ are equal, as are those of $`+-`$ and $`-+`$. Call the two counts per sign choice $`p_{jb},q_{jb}`$. Then

```math
n_j=p_j+q_j,\qquad m_j=p_j-q_j,\qquad
\sum_b p_{jb}=\sum_b q_{jb}=5 .
```

The last equalities use the test on $`s_1s_j`$. Taking inner products of the two matrix equations with their arguments gives

```math
\begin{aligned}
\sum_j n_j&=(8+2d,4d-4,4d-4),
\\ \sum_{j,b} n_{jb}^2&=64+36d,\qquad
\sum_{j,b} m_{jb}^2=100 .
\end{aligned}
```

The first line is the test on $`C_b`$ divided by two. A single exterior point with colors $`c`$ and relative signs $`t_j=s_1s_j`$ must satisfy both identities

```math
\begin{aligned}
\sum_j n_{j,c_j}+2\,\#\{j:c_j=0\}-4(d-1)&=12z,
\\ \sum_j t_j m_{j,c_j}&=10z .
\end{aligned}
```

Here $`t_1=1`$, $`z\in\{0,1\}`$ at that point and no color occurs more than twice, since each point sees just two neighbors per fiber.

## Exhaustive support check

[Run the verifier](check_prisms.py) with `python3 research/conway-99-triangle/check_prisms.py` from the repository root. It uses integers and the Python standard library. The enumeration keeps necessary conditions only.

1. Enumerate the last $`d-1`$ triples of $`n`$ in sorted order. Subtract their sum from the prescribed totals for the first row. Exchange colors 1 and 2 if needed, then sort the other rows, so $`n_{11}\ge n_{12}`$. Check the squared norm.
2. Keep color words passing the first pointwise identity. Every pair of prisms must support all nine color pairs.
3. For each remaining profile enumerate every split into $`p,q`$, keeping the indicated squared norm of $`m`$. Test the second identity. Every color pair must support both relative signs.
4. If $`d\ge4`$, each word has a repeated color. On two equal-color positions a given relative sign allows just two actual sign pairs, each occurring once. A normalized word therefore represents at most two points. For each $`j,b`$ there must be at least $`n_{jb}`$ surviving normalized words with $`z=1`$ and $`c_j=b`$, to supply $`2n_{jb}`$ points.

| Designated prisms | Unsigned profiles | After color coverage | Signed profiles | After signed coverage | After capacity |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 1 | 1 |
| 2 | 2 | 2 | 1 | 1 | 1 |
| 3 | 23 | 2 | 1 | 1 | 1 |
| 4 | 342 | 13 | 195 | 1 | 1 |
| 5 | 2909 | 22 | 4629 | 17 | 1 |

The verifier requires the surviving profile to have $`n_1=m_1=(10,0,0)`$ and every other row $`n_j=(2,4,4)`$, $`m_j=(0,0,0)`$. Thus $`z`$ overlaps the original $`X_{10}`$ in all 20 points. Repeating for each prism and fiber gives every missing column. This proves the theorem.

A candidate exterior can still fail. After reconstruction, assemble the full adjacency matrix and check that it is simple, symmetric, has degree 14 and satisfies the common-neighbor equations. The theorem removes an incidence search conditional on the exterior. It does not supply that exterior.
