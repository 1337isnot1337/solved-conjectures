# Large rises on every sufficiently wide upward crossing

Erdős worker 15, December 1, 2026. This is a necessary condition for a counterexample under the full hypotheses of [Erdős problem 243](https://www.erdosproblems.com/243). Cook's [record dichotomy](https://github.com/wcook04/plectis-erdos/blob/main/paper/243/erdos243-reciprocal-tail-reasoning-surface.tex) forces large rises along a subsequence of running records. The same prime supply, localized to a crossing by its last positive step, gives a lower bound for **every** sufficiently wide crossing. The starting point may be far below a previous record.

Write $C_n,D_n$ for the product-cleared tail coordinates, $D_n=q\prod_{j<n}a_j$, $G_n=\gcd(C_n,D_n)$, $u_n=C_n/G_n$ and $v_n=D_n/G_n$. Here $q$ is the positive denominator of the rational sum. Use $\ell(x)=\log_2(\log x)$ for large $x$. Assume throughout that the recurrence fails infinitely often. The [tail identities](few-prime-numerators.md) give $G_n\mid G_{n+1}$, $G_n=\gcd(C_n,C_{n+1})$, $u_n\to\infty$ and $\log C_n=o(n)$.

**Theorem.** At each large $n$ take any real width $1\le W_n\le C_n$ with $W_n\to\infty$. Let $t_n$ be the first later index with $C_{t_n}\ge C_n+W_n$. It exists since $C_j\to\infty$. Then

```math
 \liminf_{n\to\infty}
 \frac{\max_{n\le j\lt t_n}(C_{j+1}-C_j)}{\ell(W_n)}\ \ge\ \rho.
```

If $G_n\to\infty$ one may take $\rho=+\infty$. If $G_n=g$ eventually, one may take $\rho=g\sup_T v_T/\varphi(v_T)$, with $T$ ranging over the stabilized tail. In either case $\rho>1$. The proof works equally for any subsequence of starting indices.

## The local argument

First prove the bound with coefficient one. Almost every multiplier $a_j$ is coprime to its entire preceding clearing denominator, in the sense of natural density. Indeed put $`L_j=\mathop{\mathrm{lcm}}(q,a_1,\ldots,a_{j-1})`$ and $M_j=D_j/L_j$. Clearing the partial sum by $L_j$ yields $M_j\mid C_j$. Also $M_{j+1}/M_j=\gcd(a_j,L_j)$, so the number of noncoprime steps before $j$ is at most $\log_2 C_j=o(j)$. This is Bado's density argument, also used by Cook. [Bado, partial progress on problem 243](https://doi.org/10.13140/RG.2.2.36612.08325)

Fix $0<\eta<1$, abbreviate $W=W_n$, and take $k=\lfloor(1-\eta)\ell(W)\rfloor$. Choose the first $k$ coprime steps after index $\lceil\sqrt{k}\rceil$. Their last index is $k+o(k)$ by density one. Their multipliers exceed $k$ by doubly exponential growth and are pairwise coprime. Their product $Q$ satisfies $\ell(Q)\le k+o(k)$ by the [growth of the prefix product](powers-modulo-the-prefix.md), so $Q=o(W)$. All chosen steps precede $n$ because $W\le C_n$ and $\log C_n=o(n)$.

Suppose every upward jump on the crossing has size at most $k$. The final step is positive, so its nonzero size is divisible by $G_{t_n-1}$ and hence $G_j\le k$ for every $n\le j<t_n$. Every chosen multiplier divides every $D_j$ there. Consequently none divides any $C_j$ there. Assign the $k$ selected multipliers to the offsets $0,\ldots,k-1$ of a block and use the Chinese remainder theorem to make each position divisible by its assigned multiplier. Copies occur every $Q$ integers, so a whole block lies strictly between $C_n$ and $C_n+W$ for large $n$. The first jump reaching or passing its bottom must either land inside the forbidden block before $t_n$ or jump across the entire block. The latter requires at least $k+1$. This contradiction proves the coefficient one on every crossing.

If $G_n\to\infty$, divide both coordinates on the tail from any fixed $T$ by $G_T$. The resulting integral coordinates satisfy the same updates. The density argument restarts with initial denominator $D_T/G_T$ and the initial rational tail. The preceding bound applies with width $W_n/G_T$, which diverges, and $\ell(W_n/G_T)/\ell(W_n)\to1$. Restoring the scale gives coefficient at least $G_T$ for every $T$.

Suppose $G_n=g$ eventually and fix a sufficiently late $T$ with $v_T>1$. Then $u_j,v_j$ obey the unscaled updates after division by $g$, and $a_j$ is coprime to $v_j$ for $j\ge T$. Otherwise a common prime would divide both $u_{j+1}$ and $v_{j+1}$. Thus the multipliers from $T$ onward are pairwise coprime, coprime to $v_T$, and persist in every later reduced denominator. In a block starting at a multiple of $v_T$, only $(\varphi(v_T)/v_T)b+O(v_T)$ of the first $b$ offsets are coprime to $v_T$. Choose

```math
 b=\left\lfloor(1-\eta)\frac{v_T}{\varphi(v_T)}\ell(W_n/g)\right\rfloor.
```

Use the next distinct multipliers starting at $T$ to cover these offsets individually by CRT, keeping the start zero modulo $v_T$. The combined period has double logarithm at most $T+(1-\eta)\ell(W_n/g)+O_T(1)$, hence is $o(W_n/g)$. All the moduli have entered $v_n$ by the start of the crossing. Every $u_j$ on it is coprime to $v_j$, so these blocks are forbidden. The first crossing in the reduced coordinates therefore contains a jump of at least $b+1$. Restore $g$, let $\eta$ tend to zero and take the supremum over $T$.

## A test in terms of the selected denominators

Set $z_n=P_n/a_n$ for $P_n=\prod_{j<n}a_j$, and $\gamma_n=a_n^2/a_{n+1}-1$. We have $C_n=qz_n+o(1)$ since $C_n=qz_n(a_n\sum_{j\ge n}1/a_j)$, the parenthesized factor is $1+O(1/a_n)$, and $z_n=\exp(o(n))$. In particular $z_n\to\infty$ on a counterexample. Let $s_n$ be the first later index with $z_{s_n}\ge z_n+\sqrt{z_n}$. Then

```math
 \liminf_{n\to\infty}\frac{q z_n}{\ell(z_n)}
 \max_{n\le j\lt s_n}(\gamma_j)_+\ \ge\ \rho>1.
```

To see this, use $W_n=(q/2)\sqrt{z_n}$ in the theorem. Eventually $t_n\le s_n$ and $W_n=o(C_n)$. Before $t_n$ each positive increment is bounded above by the following expression,

```math
 (C_n+W_n)\max_{n\le j\lt s_n}(\gamma_j)_++o(1),
```

since $C_{j+1}/C_j=1+\gamma_j+O(1/a_j)$ and $(C_n+W_n)/a_n\to0$. Finally $\ell(W_n)/\ell(z_n)\to1$.

For example, if $\limsup n(\gamma_n)_+\le K$ with $0<K<\infty$, a counterexample must satisfy

```math
 \liminf_{n\to\infty}\frac{C_n}{n\ell(n)}\ge\rho/K.
```

Indeed the future maximum is at most $(K+o(1))/n$. Also $u_n\ge n/(K+\varepsilon)$ eventually for every $\varepsilon>0$, since a reduced numerator below that threshold could never increase thereafter by the one-step integer bound. For that argument take the upper envelope $(K+\varepsilon)/j$ for the positive cleared ratio increment. Hence $\liminf\ell(z_n)/\ell(n)\ge1$. This yields the stated conclusion, including divergence of this normalized quantity if $G_n$ is unbounded. The original growth condition allows much larger relative jumps than this test excludes.
