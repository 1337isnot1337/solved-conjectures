# One local row list suffices at 74

[Completion problem](BRIDGE.md) · [Minimum degree](NEXT.md) · [Exact arithmetic](spectral.py) · [Source notes](SOURCES.md#row-recovery)

**Research claim, 12 December 2026.** For any input of 74 or more compatible full adjacency rows, the existence test below needs local row choices at **at most one vertex**. Its list takes at most 32 binary trials. The remaining test uses linear algebra, forced signs and at most two checks of the full adjacency equation. Starting at 79 rows even the one row list is unnecessary. These are tests of specified data. They leave open whether the tests can ever reject compatible data and whether such data exist.

## Both eigenspaces on one support

Assume a graph exists. Let $S$ have size $n$, let $L$ be its induced adjacency and put $`K=\ker B\cap\mathbf1^\perp`$ for the incidence $B$ from the complement into $S$. Eigenvectors of the whole graph supported on $S$ have eigenvalues 3 or $-4$. Conversely extending by zero on the complement identifies $K$ with the direct sum of these spaces. Indeed $`BL=2J-(I+H)B`$ and $`L\mathbf1=14\mathbf1-B^{\mathsf T}\mathbf1`$ show invariance, and $`L^2+L=12I`$ there.

Write $r,s$ for the dimensions on $S$ at 3 and $-4$, respectively.

| Size bound | Excluded simultaneous lower bounds for $`(r,s)`$ |
| --- | --- |
| $`n\le14`$ | $`(1,1)`$ |
| $`n\le20`$ | $`(2,2)`$ |
| $`n\le25`$ | $`(3,3)`$, $`(5,2)`$, $`(2,5)`$ |

In particular when both dimensions reach two at $`n\le25`$, the smaller one equals two and their sum is at most six.

### Fourth moment with a linear term

Let $`\rho`$ be the largest eigenvalue of $L$. For any of the forbidden pairs above $`\rho\ge4`$ since $L$ is nonnegative with eigenvalue $-4$. One can separate a copy of $`\rho`$ from all the indicated eigenvectors. Write $`m=\mathrm{tr}(L^2)`$ for the sum of degrees in $S$, and $`D=\lVert L\mathbf1\rVert^2`$. Interlacing gives $`L\succeq-4I`$, so evaluation of $`(\rho I-L)(L+4I)`$ on the constant vector yields

```math
D\le(\rho-4)m+4\rho n .
```

For $`i\ne j`$ the common-neighbor count $`c=(L^2)_{ij}`$ satisfies $`c^2\le (2-L_{ij})c`$. Consequently

```math
\begin{aligned}
\mathrm{tr}(L^4)&\le D+2(D-m)-\mathrm{tr}(L^3),
\\ \mathrm{tr}\big((L^2+L/2)^2\big)&\le3D-7m/4\le am+12\rho n ,
\qquad a=3\rho-55/4 .
\end{aligned}
```

Fix the indicated lower bounds $`(u,v)`$ on $`(r,s)`$. Separate $`\rho`$ and these $u+v$ copies in the last trace. The sum of $`\theta^2+\theta/2`$ over the remaining eigenvalues is $`m-b`$, where

```math
b=\rho^2+\rho/2+21u/2+14v.
```

Indeed $L$ has trace zero. Bound each remaining square below by $`az-a^2/4`$ at $`z=\theta^2+\theta/2`$. Cancelling $am$ requires

```math
0\le F(n,u,v)=ab+\tfrac{n-u-v-1}4a^2+12\rho n
-(\rho^2+\rho/2)^2-441u/4-196v .
```

The right side increases with $n$. For each size bound the table gives the coefficients of $`64F`$ in descending powers of $`x=\rho-c`$.

| $n$ | $u$ | $v$ | $c$ | $x^4$ | $x^3$ | $x^2$ | $x$ | constant |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 14 | 1 | 1 | 4 | −64 | −896 | −3824 | −3472 | −1549 |
| 20 | 2 | 2 | 5 | −64 | −1152 | −6320 | −4272 | −4305 |
| 25 | 3 | 3 | 6 | −64 | −1408 | −9728 | −10856 | −5142 |
| 25 | 5 | 2 | 6 | −64 | −1408 | −9872 | −9920 | −5095 |
| 25 | 2 | 5 | 6 | −64 | −1408 | −9872 | −7904 | −18703 |

The first polynomial is negative since $`x\ge0`$. In each other row discard the quartic term and bound $`-x^3\le(c-4)x^2`$. The resulting quadratic has negative leading coefficient and negative discriminant. This proves the table of exclusions.

## Reading the correction from a rational completion

For supplied compatible rows form the [rational completion](BRIDGE.md#compatible-rows-and-the-rational-completion) with missing block $C_+$, or the variant $C_-$ using $-4$ on $K$. They agree on $`K^\perp`$ since the mixed equations determine that part. In a genuine completion with missing block $L$,

```math
C_+-L=7P_{-4},\qquad C_--L=-7P_3
```

for the orthogonal projectors on $K$ at the indicated eigenvalues, extended by zero on $`K^\perp`$. Their ranks are therefore $`\mathrm{tr}(C_+)/7=s`$ and $`-\mathrm{tr}(C_-)/7=r`$. We can reject an impossible rank pair without finding $L$.

Select $C$ with smaller correction rank $q$ and sign $`\epsilon`$ equal to 1 for $C_+$ and $-1$ for $C_-$. Thus $`C=L+7\epsilon P`$. The nonnegative quantities $`d_i=\epsilon C_{ii}=7P_{ii}`$ are known. At any zero, the entire row is forced equal to its row in $C$. Append these forced rows, checking consistency. This preserves the selected correction dimension, since the corresponding eigenvectors vanish there. One can recompute the smaller rank on the remaining sites. A zero correction rank simply requires checking the resulting block as a graph.

### Rank two

Suppose $q=2$ and all diagonals $d_i$ are positive. Choose any vertex $j$ with least residual degree. The [minimum-degree theorem](NEXT.md) says its local row must have exactly one candidate. The part $x$ within the remaining sites satisfies

```math
Bx=BCe_j,\qquad \mathbf1^{\mathsf T}x=\mathbf1^{\mathsf T}Ce_j,\qquad x_j=0 .
```

The real homogeneous space here is $`K\cap e_j^\perp`$, of dimension at most five. Indeed $`\dim K=r+s\le6`$ and $`d_j>0`$ forces the coordinate to be nonzero on $K$. Row reduction therefore takes at most $`2^5`$ trials of binary free coordinates. Reject on zero or multiple candidates. Appending the unique row lowers the selected dimension by one, since we are restricting the supported eigenvectors to vanish at a coordinate nonzero on their space. This step occurs at most once.

### Rank one

On the remaining active sites we now have $`C=L+\epsilon zz^{\mathsf T}`$ with $`\lVert z\rVert^2=7`$ and $`z_i^2=d_i>0`$. We may suppose there are at least 15 sites, since in smaller order recomputing the ranks gives a zero by the first bound above.

For each pair test the two possible binary values $`a=L_{ij}`$ using

```math
(C_{ij}-a)^2=d_i d_j .
```

If neither works reject. If just one works, the sign of $`\epsilon(C_{ij}-a)`$ gives the relative sign of $z_i,z_j$. Join the pair by an edge with this sign. A sign contradiction on a cycle rejects the input. Two choices are possible only when $`C_{ij}=1/2`$ and $`d_i d_j=1/4`$.

There are at most two connected components in this sign graph. With three or more, comparing any three sites in different components gives $`d_i=1/2`$ there and hence everywhere. This would give exactly fourteen active sites since $`\sum d_i=7`$. Thus, up to global negation, at most two relative sign patterns remain. Fill the uniquely specified binary values for each pattern and check the full adjacency matrix. No square root has to be approximated.

In every step a genuine solution survives. Conversely only a binary loopless symmetric matrix of degree 14 with $`A^2+A=12I+2J`$ is accepted. The [comparison proof](ROWS.md) ensures at most one output. This gives an alternative to successive minimum-degree tests and uses neither the thirteen-position computation nor a choice of lattice minimum.

## Reproducibility and limits

Run `python3 spectral.py < input.json` with the [same binary strings and nulls](ROWS.md#recovering-the-missing-block), here with at most 25 nulls. Output is a fully checked graph, or no graph for rejection. The program resolves the rational blocks by augmenting the mixed equations and column sums with the prescribed action on a basis of $K$. It recomputes them after appending forced rows.

`python3 test_spectral.py` checks the five polynomial expansions by exact interpolation, the quadratic signs, the two correction directions and sign consistency. Its 14-site controls model the negative and positive norm-fourteen eigenfields studied by [Cinna Davis](SOURCES.md#simultaneous-supports). These test local arithmetic. No full positive 99-site input is available. The proof and tests have only author checks.
