# From a partition to a lower bound for the permanent

Use a real nonnegative doubly stochastic matrix $A$ of order $n$. Put

```math
 G=AA^T,\quad s_i=G_{ii},\quad S=\sum_i s_i,\quad
 D=\mathop{\mathrm{diag}}(s_i),\quad K=I-G,\quad
 H=K+\eta D,\quad \Lambda=-\log(n\det H).
```

Here $0\lt\eta\le1/4$ is fixed. Write $M=\mathop{\mathrm{per}}A/d_n$ with $d_n=n!/n^n$. We prove

```math
 2\log M\ge\Lambda-O_\eta(S).
 \tag{1}
```

For sequences with $S\to\infty$, $\max_i s_i\to0$ and $\Lambda=O(S)$ we improve this to

```math
 2\log M\ge \Lambda-S-o(S).
 \tag{2}
```

The [Gram estimate](upper.md) uses the same partition. Compared with the [bounded-norm proof](README.md), we must control the dependence on the number of classes.

## A bound for any partition

Partition the rows into $h$ nonempty classes with sizes $r_a$. Let $U$ have the normalized class indicators as columns, $F=I-UU^T$, and $R=\mathop{\mathrm{diag}}(r_a)$. Set

```math
 L=R^{1/2}U^TKUR^{1/2},\qquad
 W=R^{1/2}U^THUR^{1/2}=L+\eta\mathop{\mathrm{diag}}\Big(\sum_{i\in a}s_i\Big).
```

For the array $a_{bj}=\sum_{i\in b} A_{ij}$ of label probabilities the count covariance is exactly $L$. By [Sra, Theorem 2.1](https://suvrit.github.io/papers/gurvits-lower/gurvits-lower-v1.pdf), the minimum total correlation of a permutation with prescribed marginals can only increase when rows are averaged within each class. This follows from successive pair averages and continuity, as in the [earlier cut bound](../gyires-entropy/cut.md#entropy-derivation-of-4). By the log-sum inequality $\log\mathop{\mathrm{per}} A$ is at least the negative of that minimum at $A$.

For the averaged matrix use the maximum-entropy assignment of labels to columns with marginals $a$ and exact counts $r$. Assign each set of columns of one label to its rows by an independent uniform bijection. This has the required averaged marginals. Its entropy is the assignment entropy plus $\sum_b\log(r_b!)$. The sum of the individual column entropies is that for the label marginals plus $\sum_b r_b\log r_b$. Hence

```math
 \log\mathop{\mathrm{per}} A\ge \sum_b\log d_{r_b}-I(a).
```

By [the entropy estimate (1)](counts.md) and $d_r\ge e^{-r}\sqrt{2\pi r}$, for any $\delta\ge\delta_0$,

```math
 2\log\mathop{\mathrm{per}} A
 \ge -2n+\log\det R-\log\det(L+\delta I)-Ch/\delta .
 \tag{3}
```

## Choosing a partition

Use the positive part in spectral calculus and embed row $i$ as the $`i`$th row $z_i$ of

```math
 Z=(H^{-1}-I)_+^{1/2}.
```

This is well-defined since $s_i\gt0$. The energy $E$ obeys

```math
 E=\mathop{\mathrm{tr}}(K Z^2)
 =\tfrac12\sum_{i,j}G_{ij}\|z_i-z_j\|^2
 \le\mathop{\mathrm{tr}}(I-H)_+\le S .
 \tag{4}
```

The inequalities follow from $K\preceq H$ and $I-H\preceq G$. The column barycenters $b_j=\sum_i A_{ij}z_i$ satisfy $`\sum_{ij} A_{ij}\|z_i-b_j\|^2=E`$ by expansion.

We need, for every $\epsilon\gt0$, a partition with

```math
 h\le C_\epsilon S,\qquad
 \mathop{\mathrm{tr}}(FZ^2)=\sum_i\|z_i-c(i)\|^2\le(1+\epsilon)S,
 \tag{5}
```

where $c(i)$ is the mean of the class of $i$. Here is a direct proof using squared distances and a charge for opening a center.

First there is a partition with both quantities $O(S)$. Define $u_i\gt0$ by

```math
 \sum_j (u_i-\|z_i-z_j\|)_+^2=1 .
```

We have $`u_i^2\le16s_i+8\sum_j G_{ij}\|z_i-z_j\|^2`$. Indeed if the ball of radius $u_i/2$ carries at least half the mass of row $i$ of $G$, it has at least $1/(4s_i)$ members by $\sum_jG_{ij}^2\le s_i$, since $G^2\preceq G$. Otherwise the energy outside the ball gives the bound. Thus $\sum_i u_i^2=O(S)$.

Visit rows in order of increasing $u_i$. Choose $i$ as a center if its distance to all previously chosen centers exceeds $2u_i$. The open balls of radii $u_i$ about the chosen centers are disjoint. Every $j$ in such a ball satisfies $u_j\ge u_i/2$. If smaller, it would already have a center within $2u_j$, preventing the choice of $i$. The defining identity gives at least $1/u_i^2$ members of the ball, so each ball accounts for at least $1/4$ in $\sum_j u_j^2$. The number of centers is $O(S)$ and assigning to nearest centers costs at most $4\sum_i u_i^2$. Replacing centers by means can only improve the cost.

Now minimize the sum of squared distances plus $\lambda$ times the number of centers, with $0\lt\lambda\le1$ fixed. A minimum exists by considering all partitions and their means. The chosen centers are distinct, each row is assigned to a nearest center, and $h\le C S/\lambda$ by the preceding coarse construction. Put $\rho(x)$ equal to the distance from $x$ to the nearest center and $\rho_i=\rho(z_i)$. Let $T=\sum_i\rho_i^2$. Optimality under adding a center at $x$ implies

```math
 \sum_i (\rho_i^2-\|z_i-x\|^2)_+\le \lambda .
 \tag{6}
```

For $0\lt\beta\lt1$ set $`f_{ij}=(\rho_i^2-\|z_i-b_j\|^2/(1-\beta)^2)_+`$. Each column sums to at most $\lambda$ by (6). Whenever $f_{ij}\gt0$, the distance inequality gives $\beta\rho_i\le \rho(b_j)$. Consequently

```math
 \sum_{ij}f_{ij}^2\le\lambda\beta^{-2}\sum_j\rho(b_j)^2
 \le 2\lambda\beta^{-2}(T+E),
```

by averaging $`\rho(b_j)\le\rho_i+\|z_i-b_j\|`$ with weights $A_{ij}$. Finally

```math
 T\le E/(1-\beta)^2+\sum_{ij}A_{ij}f_{ij}
 \le S/(1-\beta)^2+\sqrt{2S\lambda(T+S)}/\beta .
```

We already have $T=O(S)$ uniformly for $\lambda\le1$. Choose $\beta$ sufficiently small and then $\lambda$ sufficiently small, both depending only on $\epsilon$. This proves (5) for an optimum with a fixed charge.

## Comparing determinants

The block inverse identity gives

```math
 \log\det W-\log\det R
 =\log\det H+\log\det(FH^{-1}F\mid_{\mathop{\mathrm{ran}} F})
 \le\log\det H+\mathop{\mathrm{tr}}(FZ^2).
 \tag{7}
```

Indeed $H^{-1}\preceq I+Z^2$ and $\log(1+t)\le t$. Empty compressions have determinant one.

Every diagonal entry of $H^{-1}$ is bounded by $8/\eta$. To see it, fix a vector $x$ with $x_i=1$ and write $e=x^T H x$. The set $B$ where $x_j\gt1/2$ satisfies $\sum_{j\in B}s_j\le4e/\eta$. For $`y=(x-1/2)_+`$, applied coordinatewise, the energy decreases under this Lipschitz truncation. Therefore

```math
 e\ge y^T K y\ge(1-4e/\eta)\|y\|^2 .
```

The last step uses the trace of the positive semidefinite principal submatrix of $G$ on $B$. If $e\lt\eta/8$ the right side exceeds $1/8$, a contradiction. Minimize over $x$. The same bound holds for the diagonal entries of $W^{-1}$ since restricting $x$ to class constants can only increase this minimum. In particular

```math
 \log\det(L+\delta I)-\log\det W
 \le\log\det(I+\delta W^{-1})\le 8\delta h/\eta .
 \tag{8}
```

Use (3), (5), (7), (8) and $\log d_n=-n+\tfrac12\log n+O(1)$, with fixed $\epsilon,\delta$, to obtain (1).

## Sharpening the comparison under an aggregate bound

Assume now that $S\to\infty$, $\sum_i s_i^2=o(S)$ and $\Lambda=O(S)$. Keep $\lambda$ and $\delta$ fixed for the moment. We show that the first right side in (8) is $o(S)$.

Let $k_\tau$ count the eigenvalues of $H$ below $\tau$, for $0\lt\tau\lt1$. The smallest eigenvalue is at most $\eta S/n$ by the constant vector. The sum of logs over eigenvalues above one is at most $\eta S$ by $H\preceq I+\eta D$. Thus

```math
 (k_\tau-1)\log(1/\tau)\le \Lambda+\log(\eta S)+\eta S
```

when $k_\tau\ge1$. In particular $\lim_{\tau\downarrow0}\limsup k_\tau/S=0$.

**Few small classes.** Fix any positive integer $m$. The set $B_m$ of rows in classes of size at most $m$ has size $O_{m,\lambda}(S)$. We first show

```math
 \sum_{i\in B_m,j}G_{ij}\|z_i-z_j\|^2=o(S).
 \tag{9}
```

In the eigenspaces of $H$ below $\tau$, the total energy in (4) is at most $k_\tau$. In the remaining eigenspaces, the squared norm of embedded row $i$ is at most $(1+\eta)\sqrt{s_i}/\tau$. Indeed this part of $Z^2$ is bounded by $`(I-H)_+/\tau`$. Its numerator has $`i`$th diagonal entry at most $`\|(I-H)e_i\|\le\sqrt{s_i}+\eta s_i`$ by Cauchy–Schwarz and $G^2\preceq G$. The bound sums to $o(S)$ over $B_m$ for fixed $\tau$. The same holds with weights $w_j=\sum_{i\in B_m}G_{ij}$ in place of the indicator of $B_m$, since for both choices of weights, $0\le w_j\le1$ and Hölder gives
$`\sum_j w_j\sqrt{s_j}\le |B_m|^{3/4}(\sum_j s_j^2)^{1/4}=o(S)`$.
The two parts of the embedding are orthogonal. Take the limit first in the sequence and then as $\tau\downarrow0$ to get (9).

Exclude the small classes containing a row with $s_i\gt1/(4m^2)$. There are $o(S)$ such classes since $\sum_i s_i^2=o(S)$. For each remaining small class consider removing its center alone. For $i$ in that class, row $i$ of $G$ has total weight at least $1/2$ outside the class, since $G_{ij}\le\sqrt{s_i s_j}\le\sqrt{s_i}$. For any outside $j$, assigning $i$ to the center of $j$ costs at most $`(\rho_i+2\|z_i-z_j\|)^2`$, by the distance inequality for $\rho$. Average the excess above $\rho_i^2$ over those outside $j$, using the normalized row weights. Summed over all the separate center removals, the excess is $o(S)$ by (9), Cauchy–Schwarz and $T=O(S)$. Each removal must cost at least $\lambda$ by optimality. Hence there are $o(S)$ small classes for every fixed $m$.

**Eigenvalue count for the compressed matrix.** On class vectors zero on the small classes and such that $UR^{1/2}x$ is perpendicular to the low eigenspaces of $H$, we have $`x^T W x\ge\tau m\|x\|^2`$. The codimension is at most $k_\tau+o(S)$. By first choosing $\tau$ small and then $m$ large, we find that the number of eigenvalues of $W$ below any fixed positive bound is $o(S)$.

Since $\mathop{\mathrm{tr}} W^{-1}\le8h/\eta=O(S)$, any $q=o(S)$ eigenvalues of $W^{-1}$ contribute at most $q\log(1+O(\delta S/q))=o(S)$ to $\log\det(I+\delta W^{-1})$ by concavity, with zero contribution for $q=0$. All eigenvalues at most $1/B$ contribute at most $\delta h/B$. Taking $B$ arbitrarily large proves the desired $o(S)$ bound in (8).

Now (3), (5) and (7) yield

```math
 2\log M\ge \Lambda-(1+\epsilon)S-C C_\epsilon S/\delta-o(S).
```

For any $\epsilon\gt0$, choose the charge as in (5), then take $\delta$ sufficiently large compared with $C_\epsilon/\epsilon$, and finally take the sequence limit. Since $\epsilon$ is arbitrary, this proves (2).
