# A matching formulation and the sharp bound for nonpositive weights

**Partial theorem for [issue 141](https://github.com/1337isnot1337/solved-conjectures/issues/141), 12 December 2026.** We use [Lavi's Theorem 6.1 and Conjecture 1.3](https://hexagonmath.org/pdf/2612.00614v1). See the [source audit](audit.md) and [other partial theorem](README.md).

Let $B$ be a finite real rectangular matrix. Regard its entries $b_e$ as edge weights of a complete bipartite graph. Give each vertex $i$ a weight $x_i=1-\sum_{e\ni i} b_e$. Define

```math
 Z(B)=\sum_{M}\prod_{e\in M} b_e\prod_{i\notin V(M)}x_i,\qquad
 F(B)=\exp\left(\sum_e b_e\right)Z(B),
```

with the sum over matchings including the empty matching.

1. Lavi's limit conjecture is equivalent to $F(B)\ge1$ for every such $B$ with Frobenius norm at most one. There are no line sum constraints in this test.
2. If $C$ is entrywise nonnegative and $`\|C\|_{\rm op}\le1`$, put $`r=\min(1,\|C\|_F)`$. Then

```math
 F(-C)\ge e^{-r}(1+r+r^2).
 \tag{1}
```

For each $0\le r\le1$ a single edge of weight $-r$ attains the bound. In particular $F(-C)>1$ whenever $C\ne0$. The operator norm hypothesis permits arbitrarily large Frobenius norm.

The second statement handles a class in the equivalent formulation. For an already centered matrix the only entrywise nonpositive possibility is zero. General signed matrices still have to be treated.

## Removing the line sum constraints

Write $R(X)$ for the sum over matchings using only the edge weights, so $R(X)=F(X)$ on centered matrices. Lavi's criterion asks that $R(X)\ge1$ on the centered open unit Frobenius ball. This proves one implication directly.

Conversely, let $B$ have Frobenius norm strictly less than one, with row sums $u_i$, column sums $v_j$ and total $h$. Adjoin $m$ rows and $m$ columns. Put $-u_i/m$ to the right of row $i$, $-v_j/m$ below column $j$, and $h/m^2$ in the new corner. Pad the result with zeros to a square $X_m$ if necessary. It is centered and

```math
 \|X_m\|_F^2=\|B\|_F^2+(\|u\|^2+\|v\|^2)/m+h^2/m^2.
```

Fix the matching $M$ inside $B$. Choose subsets $S,T$ of the remaining original rows and columns to match to new vertices. Put $`s=\#S`$, $`t=\#T`$. With $k$ further edges in the corner the multiplier on $\prod_{e\in M}b_e$ in $R(X_m)$ is

```math
 \prod_{i\in S}(-u_i)\prod_{j\in T}(-v_j)
 \frac{h^k}{k!}
 \frac{(m)_{s+k}(m)_{t+k}}{m^{s+t+2k}}.
 \tag{2}
```

Here $(m)_a$ counts injections of $a$ labels into $m$ places, zero if $a>m$. Indeed the two injections select ordered endpoints and dividing by $k!$ forgets the order of the corner edges. The last fraction is at most one and tends to one for fixed indices. Sum first over $k$ using absolute domination by the exponential series, then over the finitely many choices of $S,T,M$. This gives $R(X_m)\to F(B)$. The centered criterion gives the desired inequality for $B$, extended to the closed ball by continuity.

## Proof of (1)

For $B=-C$, write $H$ for the symmetric weighted adjacency matrix with off-diagonal blocks $C,C^T$ and zero diagonal blocks. For a set $D$ of vertices, let $Z_D$ be the matching sum after deleting $D$, **retaining the original vertex weights** $x_i=1+\sum_j H_{ij}$. Use concatenation for adjoining vertices to $D$. The vertex recurrence for $i\notin D$ gives

```math
 \frac{Z_D}{Z_{Di}}
 =1+\sum_j H_{ij}-
 \sum_{j\notin D\cup\{i\}} H_{ij}\frac{Z_{Dij}}{Z_{Di}}
 \ \ge\ 1+\sum_{j\in D}H_{ij}.
```

This proves positivity of all the sums and the inequality simultaneously, by induction from the empty remaining graph. In the induction step all ratios in the sum belong to $(0,1]$ by the smaller cases.

Put $Z=Z_\emptyset$, $w_i=1-Z_i/Z$ and $s_i=\sum_j H_{ij}^2$. Write $`\rho=\|H\|_{\rm op}=\|C\|_{\rm op}`$. Applying the recurrence first to $Z/Z_i$, then to $Z_i/Z_{ij}$ gives

```math
 \frac{Z}{Z_i}\ge1+\sum_j\frac{H_{ij}^2}{1+H_{ij}}
 \ge1+\frac{s_i}{1+\rho},
 \qquad
 w_i\ge\frac{s_i}{1+\rho+\rho^2}.
 \tag{3}
```

Here $H_{ij}\le\rho$ and $s_i\le\rho^2$. Denote the derivative of $\log F(-C)$ in the single edge variable $c_{ij}$ by $L_{ij}=L_{ji}$, using the two endpoint labels in either order. Differentiating both vertex weights and the matching edge gives

```math
 L_{ij}=-1+(Z_i+Z_j-Z_{ij})/Z,\qquad
 \sum_j H_{ij}L_{ij}=w_i-\sum_j H_{ij}w_j .
 \tag{4}
```

The last identity follows from the vertex recurrence without deletion.

Fix now $C_0\ge0$ of operator norm strictly less than one. Minimize on the entrywise box $0\le C\le C_0$ the continuous function

```math
 \log F(-C)-(1-\delta)g(\|C\|_F),\qquad
 g(t)=\log(1+r_t+r_t^2)-r_t,\quad r_t=\min(t,1)
```

for $0\lt\delta\lt1$. The function $g$ is continuously differentiable, with

```math
 g'(t)/t=\frac{1-r_t}{1+r_t+r_t^2}\quad(t>0).
```

Suppose a minimizer is nonzero. Evaluate the preceding quantities there, putting $`t=\|C\|_F`$. We have $\rho\le r_t$ and $\rho\lt1$ by monotonicity of the operator norm under entrywise domination of nonnegative matrices (take absolute values of both test vectors). At any positive edge we can decrease $c_{ij}$, so

```math
 L_{ij}\le (1-\delta) \frac{1-\rho}{1+\rho+\rho^2}c_{ij}.
```

Multiply by $H_{ij}$ and sum at each vertex. By (4) and entrywise nonnegativity of $(I-H)^{-1}=\sum_{k\ge0}H^k$ we obtain

```math
 w\le (1-\delta)\frac{1-\rho}{1+\rho+\rho^2}(I-H)^{-1}s.
```

Take the scalar product with $s$. By (3) and the operator norm bound $1/(1-\rho)$ on the inverse,

```math
 \frac{\|s\|^2}{1+\rho+\rho^2}
 \le s^Tw
 \le (1-\delta)\frac{\|s\|^2}{1+\rho+\rho^2}.
```

This is impossible. Thus the minimum is zero at the zero matrix. Evaluate at $C_0$ and let $\delta$ decrease to zero. Continuity along scalar multiples handles operator norm one.

## Why radial monotonicity needs care

Even inside the ball $F$ can decrease along a ray. For

```math
 B=\frac1{20}\begin{pmatrix}-8&10\\10&11\end{pmatrix}
```

the squared norm is $77/80$. Direct expansion gives

```math
 Z(tB)=1-\frac{23}{20}t+\frac{457}{400}t^2
       -\frac{143}{250}t^3+\frac{441}{40000}t^4,\qquad
 e^{-23/20}\left.\frac{d}{dt}F(tB)\right|_{t=1}
 =-\frac{32517}{800000}.
```

The same phenomenon occurs on the centered space. Construct $X_m$ as above for this $B$ with $m=80$. The squared norm is less than one and the derivative of $R(z X_m)$ at one lies between $-26/1000$ and $-25/1000$, by (2) with each term multiplied by $`\#M+s+t+k`$. This is an obstruction to a stronger proof strategy. It gives no violation of the conjectured lower bound.

The [exact checker](matching.py) verifies this example, tests (2) against direct rook sums and checks the deletion and derivative identities on small matrices. The proof of (1) is analytic. This is written research by OpenAI Codex in Cinna Davis's project, without independent review or Lean verification.
