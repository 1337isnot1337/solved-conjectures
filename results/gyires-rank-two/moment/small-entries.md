# Gyires's permanent inequality under a moment condition

**12 December 2026. Partial theorem for [Gyires's conjecture, Minc 20](https://github.com/1337isnot1337/solved-conjectures/issues/56).** There is an absolute $a\gt0$ such that, for **every order** $n$, every real nonnegative doubly stochastic $A$ satisfying

```math
 \sum_{ij} A_{ij}^3\le a \sum_{ij} A_{ij}^2
```

obeys

```math
 \boxed{\quad
 d_n\max\{\mathop{\mathrm{per}}(AA^T),\mathop{\mathrm{per}}(A^TA)\}
 \le (\mathop{\mathrm{per}}A)^2,\qquad d_n=n!/n^n.
 \quad}
 \tag{1}
```

Equality holds precisely for the matrix $J$ with all entries $1/n$ among the allowed inputs. Thus [Cheon and Wanless, Conjecture 20, equation (18)](https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf#page=14) holds on this class, including its equality assertion, by permanent Cauchy–Schwarz as in the [common reduction](../).

**In particular, it suffices that every entry is at most $a$.** The moment condition also permits isolated entries equal to one. There is no restriction on the rank, spectral gap, Frobenius norm, zero pattern or ratio of the largest entry to $1/n$. For example this proves the inequality for the normalized biadjacency matrix of every simple regular bipartite graph of sufficiently large degree, including disconnected graphs and graphs with arbitrarily many common neighbors. It also allows the direct sum of an identity matrix of any fixed size with the normalized biadjacency matrix of a regular bipartite graph of degree $d$ on two parts of size $d^2$, for sufficiently large $d$. The latter block contributes $d$ to the sum of squares and one to the sum of cubes. The threshold here is nonexplicit. The unrestricted conjecture remains open.

In fact let $G=AA^T$, $S=\mathop{\mathrm{tr}}G$, $M=\mathop{\mathrm{per}}A/d_n$ and $N=\mathop{\mathrm{per}}G/d_n$. Along every sequence with $\sum_{ij} A_{ij}^3=o(S)$ and $S\to\infty$ we prove

```math
 \liminf \frac{2\log M-\log N}{S}\ge \tfrac12\log 2 .
 \tag{2}
```

The result applies also to the transposes, with the same $M,S$.

## Proof

Fix $0\lt\eta\le1/4$. Write $s_i=G_{ii}$, $D=\mathop{\mathrm{diag}}(s_i)$ and put

```math
 H=I-G+\eta D,\qquad \Lambda=-\log(n\det H).
```

The [lower bound](lower.md) and [upper bound](upper.md) show, for arbitrary doubly stochastic inputs,

```math
 2\log M\ge\Lambda-O_\eta(S),\qquad
 \log N\le \tfrac12\Lambda+O(S).
 \tag{3}
```

In particular these imply that the ratio in (2) tends to infinity if $\Lambda/S\to\infty$. Also $\Lambda\ge-\eta S-\log(\eta S)$ by the constant vector test for the smallest eigenvalue of $H$ and the bound $H\preceq I+\eta D$ for the other eigenvalues.

It suffices to check (2) along subsequences with $\Lambda=O(S)$, since a subsequence with the ratio bounded above must have this property by (3). Here $\sum_i s_i^2\le\sum_{ij}A_{ij}^3=o(S)$ by Cauchy–Schwarz in each row, using its sum one. The sharpened forms of the same two estimates give

```math
 2\log M\ge\Lambda-S-o(S),\qquad
 \log N\le \tfrac12\Lambda-\tfrac12\log\det(I+G)+5\eta S+o(S).
 \tag{4}
```

The first bound comes from entropy on a partition with a charge per class and the [conditional covariance estimate](counts.md). The second uses a Gaussian integral, treating the large covariance eigenvalues separately.

We also have $2\log M\ge S-o(S)$. For clarity, use the [multicolumn bound, Lemma 1](https://github.com/1337isnot1337/solved-conjectures/blob/77a65eac45b60691347df96148f9b9fdf7040afe/research/minc/nov20-independent/inequalities/explicit_eventual_zero_diagonal.md), from [Lelarge's matching estimate](https://arxiv.org/abs/1507.04739) and the [stable polynomial capacity bound](https://arxiv.org/abs/0711.3496). It gives

```math
 \log\mathop{\mathrm{per}}A
 \ge \log d_m+\sum_{i=1}^n\sum_{j\in \mathcal C}
     (1-A_{ij})\log(1-A_{ij})
```

where the sum runs over **all rows** $i$ and the columns $j$ of any set $\mathcal C$ of size $n-m$, $1\le m\lt n$. Average over $\mathcal C$. Since $(1-x)\log(1-x)\ge-x+x^2/2$ on $[0,1]$,

```math
 2\log M\ge (1-m/n)S-\log(n/m)-O(1).
```

Here we used Stirling for both factorials. Choose $m=\lfloor n/S\rfloor$. Since $S/n\le\sum_i s_i^2/S\to0$, this choice gives the claim.

Consequently $2\log M$ is bounded below, up to $o(S)$, by the larger of $S$ and $\Lambda-S$. Their average is $\Lambda/2$. Subtract the upper bound in (4). Every eigenvalue $\lambda$ of $G$ lies in $[0,1]$, so $\log(1+\lambda)\ge\lambda\log 2$. Therefore

```math
 2\log M-\log N\ge (\tfrac12\log 2-5\eta)S-o(S).
```

The liminf bound holds for each fixed $\eta$, proving (2) by letting $\eta$ decrease to zero.

If no $a$ works in (1), take nonuniform failures of strictness with $\sum_{ij} A_{ij}^3/S\to0$, transposing as necessary so that $M^2\le N$. A subsequence has $S$ bounded or $S\to\infty$. In the first case $\max_{ij}A_{ij}\to0$ since the sum of cubes tends to zero. That case is impossible by the [bounded-norm theorem](bounded.md#strictness-for-sufficiently-small-entries). The second is impossible by (2). This proves (1). For $J$ the equality follows directly.

[Source and check record](AUDIT.md) · [Exact tests of the new identities](check_counts.py)
