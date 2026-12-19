# Positive curvature through order six

Let $`P(t)=\mathop{\mathrm{per}}((1-t)J+tA)/d_n`$ for a doubly stochastic $A$, with $J_{ij}=1/n$ and $d_n=n!/n^n$. Put $`v=\|A-J\|_F^2`$. We prove

| Order | Lower bound for $P''(t)$ throughout $[0,1/2]$ |
| --- | --- |
| Four | $7v/108$ by the [hand certificate](four.md) |
| Five | $v/10$ by [29 squares](order5.json) |
| Six | $v/400$ by [56 squares](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/minc/hwang-curvature/order6.json) |

Order two follows by expanding the quadratic, and [Hwang's original paper](https://doi.org/10.1080/03081089108818095) gives strict convexity in order three. At that order the second derivative can vanish at the midpoint. These finite cases and the [eventual theorem](README.md) leave a gap in the orders.

## Polynomial identity for the last two rows

Set $X=nA-\mathbf1\mathbf1^T$. Its row and column sums vanish. Write $\mathcal A$ for averaging over independent row and column permutations and also averaging with the transposed matrix. The permanent expansion is

```math
 P(t)=\sum_{k=0}^n\binom nk t^k
   \mathcal A\left[\prod_{i=1}^k X_{ii}\right].
```

Indeed expand the expected value of $\prod_i(1+t X_{i,\pi(i)})$ for uniform $\pi$. Thus the normalized derivative is

```math
 \frac{P''(1/2)}{n(n-1)}
 =\sum_{k=2}^n\binom{n-2}{k-2}2^{2-k}
   \mathcal A\left[\prod_{i=1}^k X_{ii}\right]
 =\frac1D\sum_j m_j\mathcal A\left[f_j(X)^2
   \prod_{c\in L_j}(1+X_c)\right].
 \tag{1}
```

The second equality is the finite certificate. It is an identity on **all real matrices with zero line sums**, verified below by integer coefficient comparison. Each data file gives an order, a common positive denominator $D$ and a list of triples. Each triple gives a positive integer $m_j$, a list $L_j$ of cells with repetitions allowed, and the polynomial $f_j$. A cell is numbered $n(i-1)+k-1$ for row $i$ and column $k$. A polynomial is a list of terms `[a,c]` for $a X_c$ or `[a,c,b]` for $a X_c X_b$.

Since $1+X_c\ge0$, every term is nonnegative. The first square is $X_{11}^2$ without factors, with average $v$. In order five $m_1/D\gt1/200$, and in order six $m_1/D\gt 1/12000$. Multiplying by $n(n-1)$ gives the table at the midpoint. Replacing $A$ by $J+2t(A-J)$ gives the whole interval by scaling and continuity.

## How to verify the second equality

Run `python3 squares.py` in this directory. No optimization software, external package or floating-point test is required. Here is the proof of the coefficient reduction used in [the verifier](squares.py).

A monomial is a bipartite multigraph $G$, with the used row and column labels as its vertices and one edge per factor $X_{ij}$. Let $I(G)$ be its sum over injections of the two vertex classes separately into $[n]$, averaged also with its transpose. For $p,q$ used labels, the $\mathcal A$ average of this monomial equals

```math
 \frac{(n-p)!(n-q)!}{(n!)^2}I(G).
```

The verifier first expands the two sides after clearing $2^{n-2}D$, then multiplies the averages by $(n!)^2$. To evaluate a linear combination of injection sums, take a row vertex of degree one with neighbor $j$. For any fixed images of the remaining vertices, the sum over its available row indices is the negative sum over the already used row indices, since column $j$ sums to zero. Thus $I(G)$ equals the negative sum of the injection sums where this vertex is merged with one of the other row vertices. If none exist the sum is zero. Use the transpose operation for a leaf on the other side. Every rule decreases the vertex count.

When no leaf remains the verifier groups graphs by permuting row labels and sorting the column lists of neighbors, keeping repetitions, also allowing transposition. Two graphs grouped this way give equal sums. All final integer coefficients vanish. Linear independence of these terminal sums is unnecessary.

The search used symmetry of small bipartite multigraphs, linear programming to select squares, and rational elimination on the selected support. Only the displayed identity and exact integer verification are used in the proof. There is no independent mathematical review or Lean verification.
