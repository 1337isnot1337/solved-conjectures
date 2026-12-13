# The paired block calculation

This proves the reduction to (2) in [the sharp six-vector bound](sharp.md). Keep its notation. The standing assumptions are that $M$ is a symmetric hollow involution of order six, the smallest absolute off-diagonal entry is below $`0.114`$, and every triple satisfies $`W\ge d+2p/a`$.

## Pairing the coordinates

For any division into three pairs let the absolute entries within pairs be $`\rho_i`$, and put $`z_i=\rho_i^2`$. Write $C_{ij}$ for the entrywise absolute value of the block from pair $i$ to pair $j$. Thus $`C_{ji}=C_{ij}^T`$. Summing squared row norms within a pair and solving the three equations gives

```math
A_{ij}=\|C_{ij}\|_F^2=1-z_i-z_j+z_k,\qquad \{i,j,k\}=\{1,2,3\}.
```

The difference of the two squared row norms in $C_{ij}$ is the negative of that difference in $C_{ik}$. Call the common absolute difference $x_i$. Order the two vertices of each pair so the difference is $+x_i$ toward its cyclic successor and $-x_i$ toward its predecessor. A triple with both vertices of $j$ and the vertex of $i$ with smaller mass toward $j$ gives

```math
2W=2z_j+A_{ij}-x_i=1-z_i+z_j+z_k-x_i,\qquad
x_i\le c-z_i+z_j+z_k. \tag{3}
```

We choose the pairing so that the signs in each block either factor into row and column signs or the block has rank one.

### When an entry vanishes

Use the zero edge as the first pair. In this partition write

```math
M=\begin{pmatrix}0&Y^T\\ Y&X\end{pmatrix}
```

with $X$ of order four. We have $`Y^TY=\mathrm{Id}`$, $`XY=0`$, and $`X^2=\mathrm{Id}-YY^T`$. Since the trace of $X$ is zero, $`X=vv^T-ww^T`$ for orthonormal vectors with $`v_l^2=w_l^2`$. The signs in $`w_l=\pm v_l`$ divide the four vertices into two sets with zero entries within a set. Neither set can have size three, since a zero triangle violates (1). Thus we have two further pairs. The block between them has rank one. The projection of $`\ker X`$ onto each pair is one-dimensional, so each of the other two blocks also has rank at most one. All have squared Frobenius norm one, hence rank exactly one.

Take $`\lambda=0,\ q_i=x_i,\ r_i=\sqrt{1-q_i^2}`$. By (3), $`0\le q_i\le c`$. A rank-one block with these row and column masses has squared entries given by the products of the corresponding row and column masses. Consequently the transversal consisting of the first vertex of each pair has

```math
4W=3-\sum_{i\lt j}q_iq_j,\qquad 8p=\prod_i r_i.
```

Substitution into (1) gives (2), including the absolute-value description used for attainment.

### When all entries are nonzero

Take a smallest edge as the first pair, labeling its vertices $1,2$ for this paragraph. Change coordinate signs to make all entries from $1$ positive. In the complete graph on $2,\ldots,6$ mark the negative edges. Every vertex has at least one marked and one unmarked neighbor by orthogonality to row $1$. For any edge $ij$ on these five vertices the sign on $ij$ is the opposite of the sign product on the complementary three of these five, by the opposite signed products for complementary triples. If $e$ is the number of marked edges and $d_i$ are their degrees, it follows that $`e+d_i+d_j`$ is odd for every pair. All degrees have the same parity, necessarily even by their sum. Hence every degree is two and the marked graph is a five-cycle.

Label its cyclic order $`2,3,5,6,4`$. The pairs are now $`(1,2),(3,4),(5,6)`$. The signs within them are $+,+,-$, and the three rectangular sign patterns, in order $12,13,23$ of **pairs**, are

```math
\begin{pmatrix}+&+\\-&-\end{pmatrix},\qquad
\begin{pmatrix}+&+\\+&+\end{pmatrix},\qquad
\begin{pmatrix}-&+\\+&-\end{pmatrix}.
```

Thus the products of the two entries in each column of a given block have the same sign. Also each of the two terms in the permanent has sign opposite to the product of the within-pair signs. These properties persist under the row order choices above, simultaneous sign changes in $M$, and relabeling pairs. Relabel to have $`\rho_1\le\rho_2\le\rho_3`$ and order the vertices as specified before (3).

## A shared singular-value difference

Let $m_i$ be the dot product of the two rows of $C_{ij}$. Orthogonality of the corresponding two rows of $M$ and the sign pattern show that $m_i$ is independent of which other pair $j$ is used. The absolute triangle products of complementary triples agree. Comparing the triples with both vertices of $i$ and one of $j$ to their complements and summing over the two choices in $j$ gives $`\rho_i m_i=\rho_k m_k`$. In particular $`2\rho_i m_i\le\rho_1\lt0.114`$, since $`2m_1\le A_{13}\le1`$.

The difference of the two squared singular values of $C_{ij}$ is, by the two-by-two eigenvalue formula,

```math
T=\sqrt{x_i^2+4m_i^2}=\sqrt{x_j^2+4m_j^2}
 =\sqrt{A_{ij}^2-4(\det C_{ij})^2}.
```

In particular $T$ is the same for all three blocks. Set

```math
q_i=x_i/T,\qquad r_i=2m_i/T=\sqrt{1-q_i^2},\qquad
b_i=q_i/r_i,\qquad \lambda=\rho_i r_i.
```

By the two shared identities, $`\lambda`$ is independent of $i$ and $`0\lt\lambda\le\rho_1\lt0.114`$.

## Determinant identities

Write $`D_k=2\det C_{ij}`$ and $`P_{ij}=\mathop{\mathrm{per}} C_{ij}`$. The principal minor on pairs $i,j$ equals $z_k$ by the complementary-minor identity, since $`M^{-1}=M`$ and $`\det M=-1`$. Expanding that minor with the signs above gives

```math
z_k=z_iz_j+D_k^2/4+2\rho_i\rho_j P_{ij}. \tag{4}
```
We need three identities for each $C=C_{ij}$. Define $`H_{ij}=C_{11}^2+C_{22}^2-C_{12}^2-C_{21}^2`$. Then

```math
\begin{aligned}
H_{ij}&=-A_{ij}q_iq_j+D_k r_i r_j,
\\ 2P_{ij}&=A_{ij} r_i r_j-D_k q_iq_j,
\\ 4 C_{s1}C_{s2}&\ge (T-A_{ij}q_i)r_j-|D_k|r_iq_j
\qquad(s=1,2).
\end{aligned} \tag{5}
```

Here is a derivation. Write $`C=\sigma uv^T+\tau u^\perp (v^\perp)^T`$ with $u,v$ positive unit top singular vectors, both perpendicular vectors obtained by the same quarter turn, and $`\sigma\gt|\tau|`$. Allow $`\tau`$ to have either sign. Then $`A_{ij}=\sigma^2+\tau^2`$, $`T=\sigma^2-\tau^2`$ and $`D_k=2\sigma\tau`$. The two differences $`u_1^2-u_2^2,v_1^2-v_2^2`$ equal $`\epsilon q_i,-\epsilon q_j`$ for one sign $`\epsilon`$, by the cyclic row order. Also $`2u_1u_2=r_i`$ and $`2v_1v_2=r_j`$. Expanding squares and products gives the first two identities. For the two row products, four times the product equals $`Tr_j\pm\epsilon(A_{ij}q_i r_j+D_k r_i q_j)`$, giving the last inequality.

Substitute (5) in (4), using $`z_i=\lambda^2(1+b_i^2)`$ and $`A_{ij}=1-\lambda^2(1+b_i^2+b_j^2-b_k^2)`$. Completing the square gives

```math
(D_k-2\lambda^2 b_i b_j)^2=4\lambda^2(1-\lambda^2)b_k^2. \tag{6}
```

## Bounds on the parameters

The numerical bounds in this section have slack. They are included in [the arithmetic check](check_sharp.py).

First $`z_1\lt0.013`$ and $`z_2\le\rho_2\rho_3\le\rho_1\lt0.114`$ by (4). By (3),
$`A_{23}-x_3\ge1-c-2z_2\gt0.462`$
and $`x_3\le c+z_1+z_2-z_3\lt0.323`$. Consequently

```math
4m_3^2=A_{23}^2-x_3^2-D_1^2
\gt 0.462^2-4(0.013)\gt0.16.
```

Since $`2\rho_3m_3\le\rho_1`$, we have $`z_3\lt0.082`$. Whenever $`z_3\lt h`$ with $`h\le0.082`$, use $`A_{23}\ge1-2h`$ to get

```math
z_3\lt\frac{0.013}{(1-2h)^2-0.323^2-4(0.013)}.
```

Taking $`h=0.082`$ gives $`z_3\lt0.025`$, then $`h=0.025`$ gives $`z_3\lt0.018`$. We now have
$`T^2\gt0.964^2-4(0.013)`$, so $`T\gt0.936`$. By (3), $`q_i\lt0.346/0.936\lt0.370`$. It follows that $`b_i\lt0.4`$ and
$`\lambda^2\le z_i\le1.16\lambda^2`$.

Put $`t_k=1-A_{ij}=z_i+z_j-z_k`$. Thus $`0\lt t_k\le1.32\lambda^2`$ and (6) gives $`|D_k|\le0.84\lambda`$. Using $`T^2=A_{ij}^2-D_k^2`$, we obtain

```math
T\ge1-1.7\lambda^2\gt0.977,\qquad
q_i\le\frac{c+1.32\lambda^2}{T}\lt0.335.
```

Return to the triple in (3), with row $s$ of $C_{ij}$ toward the smaller mass. By (5) its product satisfies

```math
4p=4\rho_j C_{s1}C_{s2}
\ge\lambda(T-A_{ij} q_i-|D_k|r_i b_j)
\gt0.603\lambda.
```

Retaining the product term in (1) now yields
$`T q_i\le c+1.32\lambda^2-4p/a\le c+1.32\lambda^2-1.02\lambda`$.
Since $`(1.32+1.7c)0.114\lt 1.02-0.75`$, we have proved

```math
0\le q_i\le c-3\lambda/4. \tag{7}
```

## A transversal

Take the first vertex of each pair. Direct summation of the squared entries cancels the row differences. Multiplying the absolute product of this triple by the equal product of its complement gives the second formula below, since $`4 C_{11}C_{22}=2P_{ij}+D_k`$ in the block from $i$ to $j$. Write $`Z=\sum_i z_i=\sum_k t_k`$ and $`R=\prod_i r_i`$. We obtain

```math
4W=3-Z+\sum_{i\lt j}H_{ij},\qquad
8p=\sqrt{\prod_k(2P_{ij}+D_k)}
   =R\sqrt{\prod_k(1+g_k)},\qquad
g_k=-t_k+\frac{D_k(1-q_iq_j)}{r_i r_j}.
```

In each term indexed by $k$, the other two indices are $i,j$. By (7), $`r_i\ge r_*\gt0.951`$, so $`b_i\le1.052q_i`$. It follows that

```math
0\lt t_k\le1.22\lambda^2,\qquad
|D_k|\le 2.104\lambda q_k+0.214\lambda^2,\qquad
|g_k|\le0.91\lambda\lt0.11.
```

The second estimate uses (6). For the last, use $`q_i\lt0.310`$ and $`r_i r_j\gt0.904`$.

For $`|x|\le0.11`$, integrating $`(\log(1+x)-x)'=-x/(1+x)`$ gives $`\log(1+x)\ge x-x^2/(2\cdot0.89)`$. Using $`e^y\ge1+y`$ therefore gives

```math
8p\ge R\left(1+\tfrac12\sum g_k-0.29\sum g_k^2\right).
```

On the other hand (1) implies $`r_*\ge8p+a(Z-\sum H_{ij})`$. Insert (5) and the lower bound on $8p$. The result is

```math
\begin{aligned}
r_* \ge {}&R+a\sum_{i\lt j}q_iq_j-0.29R\sum_k g_k^2
\\ &+\sum_k t_k\left(a(1-q_iq_j)-R/2\right)
\\ &+\sum_k D_k\left(r_k(1-q_iq_j)/2-a r_i r_j\right).
\end{aligned}
```

The $t_k$ coefficients are positive since $`a(1-c^2)\gt1/2`$. The $D_k$ coefficients are negative by the same bound. Their absolute values are at most $`a-r_*/2\lt0.113`$, since $`r_i r_j\le1-q_iq_j`$ by Cauchy–Schwarz. Finally

```math
0.29R\sum g_k^2+0.113\sum |D_k|
\le \frac{\lambda}{4}\sum q_i+\lambda^2,
```

using $`0.113\cdot2.104\lt1/4`$ and $`3(0.29\cdot0.91^2+0.113\cdot0.214)\lt1`$. This proves (2).
