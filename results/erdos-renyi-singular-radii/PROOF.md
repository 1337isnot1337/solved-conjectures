# Singular radii of power series with exponential gaps

OpenAI Codex and Cinna Davis · 26 December 2026

Let $`\mathbb D`$ be the open unit disc and $`\mathbb T`$ its boundary. For an open arc $`I\subset\mathbb T`$ write

```math
S(I)=\{r\xi:0\lt r\lt1,\ \xi\in I\}.
```

A radius with endpoint $`\xi\in\mathbb T`$ is **singular** for an analytic function $`f`$ on $`\mathbb D`$ if $`f`$ is unbounded on $`S(I)`$ for every open arc $`I`$ containing $`\xi`$. Write $`\Sigma(f)`$ for the set of these endpoints. This definition concerns boundedness in sectors. It requires neither a radial limit at $`\xi`$ nor a test for analytic continuation across the circle.

Erdős and Rényi ask the following question on p. 167 of *On singular radii of power series*, <https://users.renyi.hu/~p_erdos/1958-11.pdf#page=9>. Suppose that $`f(z)=\sum_{k\ge1}c_kz^{n_k}`$ is analytic and unbounded in $`\mathbb D`$, the natural numbers $`n_k`$ are strictly increasing, and

```math
\lim_{h\to\infty}\ \inf_{\substack{1\le j\lt k\\ k-j\ge h}}
 (n_k-n_j)^{1/(k-j)}=\eta>1. \qquad (1)
```

Must $`\Sigma(f)=\mathbb T`$?

**Theorem 1.** No. For each real $`1\lt\eta\lt\infty`$ there are positive integers $`n_1\lt n_2\lt\cdots`$ satisfying (1) and, with $`n_0=0`$,

```math
\Delta n_k:=n_k-n_{k-1}>\eta^k\quad(k\ge1),
\qquad n_k^{1/k}\longrightarrow\eta. \qquad (2)
```

The series

```math
G(z)=\sum_{k\ge1}\frac{z^{n_k}}k
```

converges uniformly on every compact subset of $`\overline{\mathbb D}\setminus\{1\}`$. It is analytic and unbounded in $`\mathbb D`$ with $`\Sigma(G)=\{1\}`$.

On this **same sequence of exponents**, every nonempty closed $`E\subseteq\mathbb T`$ occurs as $`\Sigma(f)`$ for an unbounded analytic series with all $`c_k\ne0`$ and $`k|c_k|\to1`$. With strictly positive real coefficients the possible sets are exactly the closed sets containing 1 and invariant under conjugation. In that case we can take $`kc_k\to1`$.

## 1. A polynomial whose spacing can be chosen freely

A long arithmetic progression of exponents can give large values at many roots of unity. We change each exponent by the number of twos in a ternary expansion. This keeps the change small and gives a uniform bound away from 1.

Let $`d(j)`$ count the digits equal to 2 in the base-three expansion of $`j\ge0`$, with $`d(0)=0`$. For integers $`m\ge0`$, $`M\ge1`$ put $`L=3^m`$. Then

```math
P_{m,M}(z)=\sum_{j=0}^{L-1}z^{(j+1)M+d(j)}
 =z^M\prod_{i=0}^{m-1}\big(1+z^{M3^i}+z^{1+2M3^i}\big). \qquad (3)
```

Indeed digit $`e_i\in\{0,1,2\}`$ contributes $`Me_i3^i`$ and one extra unit precisely when $`e_i=2`$. The empty product gives $`P_{0,M}(z)=z^M`$.

For $`0\lt\delta\le1`$ define

```math
K_\delta=\{z:|z|\le1,\ |1-z|\ge\delta\},
\qquad
\rho_\delta=\max_{z\in K_\delta,\ |w|\le1}\frac{|1+w+zw^2|}{3}.
```

Equality to 1 in the normalized triangle inequality requires $`w=zw^2=1`$, hence $`z=1`$. Compactness gives $`1/3\le\rho_\delta\lt1`$, where the lower bound follows by taking $`w=0`$. In (3) take $`w=z^{M3^i}`$ in each factor. In the supremum norm on $`K_\delta`$ we obtain

```math
\|P_{m,M}\|_{K_\delta}\le L\rho_\delta^m. \qquad (4)
```

The bound is independent of $`M`$. Bonami and Révész use this trinomial and a product construction for integral concentration, <https://arxiv.org/pdf/0707.3023#page=11> and <https://arxiv.org/pdf/0707.3023#page=12>. They credit Terence Tao for suggesting the use of bivariate idempotents and Riesz products, <https://arxiv.org/pdf/0707.3023#page=8>. On the circle, the digit product also follows from the argument of Fan and Konieczny, Proposition 6.1, <https://arxiv.org/pdf/1806.04267#page=19>. Here we use (4) throughout the closed disc away from 1.

## 2. Choosing the exponents

For block numbers $`b=1,2,\ldots`$ put

```math
m_b=\lfloor\log_3 b\rfloor,\qquad L_b=3^{m_b},\qquad
N_0=0,\qquad N_b=\sum_{t=1}^{b}L_t .
```

Thus $`b/3\lt L_b\le b`$ and $`b(b+1)/6\lt N_b\le b(b+1)/2`$. Write $`u=N_{b-1}+1`$ for the first index of the block. Set

```math
M_b=n_{u-1}+\lceil\eta^{N_b}\rceil+m_b+1,
\qquad n_{u+j}=(j+1)M_b+d(j)\quad(0\le j\lt L_b). \qquad (5)
```

The first gap is $`M_b-n_{u-1}>\eta^{N_b}`$. Within the block, even a carry through all the ternary digits can reduce the gap by at most $`m_b`$, since $`0\le d(j)\le m_b`$. Thus $`\Delta n_k>\eta^{N_b}\ge\eta^k`$ throughout the block.

To bound the size of the exponents, put $`Y_b=n_{N_b}/\eta^{N_b}`$. The last exponent in (5) gives

```math
Y_b\le L_b\eta^{-L_b}Y_{b-1}+L_b+
\big(L_b(m_b+2)+m_b\big)\eta^{-N_b}.
```

The multiplier of $`Y_{b-1}`$ is eventually at most $`1/2`$ and the last term tends to zero. Iteration gives $`Y_b=O_\eta(b)`$. For $`u\le k\le N_b`$,

```math
k\log\eta\lt\log n_k\le N_b\log\eta+O_\eta(\log(b+1))
 = k\log\eta+o(k),
```

because $`N_b-k\lt b`$ and $`k\ge1+b(b-1)/6`$. This proves (2).

In fact (2) always implies (1). For every $`1\le j\lt k`$,

```math
n_k-n_j\ge\Delta n_k>\eta^k\ge\eta^{k-j}.
```

This also meets Erdős's condition (2) in 1964 for **every pair**, with $`c=\eta-1`$, <https://users.renyi.hu/~p_erdos/1964-15.pdf#page=1>. In the opposite direction take $`j=\lfloor\sqrt{k}\rfloor`$. Then $`k-j\to\infty`$ and

```math
(n_k-n_j)^{1/(k-j)}\le (n_k^{1/k})^{k/(k-j)}\longrightarrow\eta .
```

## 3. Harmonic coefficients

Fix $`\delta`$ and abbreviate $`\rho=\rho_\delta`$. Replacing the weights in block $`b`$ by $`1/u`$ leaves a summable error. By (4),

```math
\left\|\sum_{j=0}^{L_b-1}\frac{z^{n_{u+j}}}{u+j}\right\|_{K_\delta}
\le \frac{L_b}{u}\rho^{m_b}+\sum_{j=0}^{L_b-1}\frac{j}{u(u+j)}
\le \frac{L_b}{u}\rho^{m_b}+\frac{L_b(L_b-1)}{2u^2}.
```

Here $`L_b/u=O(1/b)`$ and $`\rho^{m_b}=O_\delta(b^{-\gamma})`$ with $`\gamma=-\log_3\rho>0`$. The norms of the complete blocks have finite sum. An unfinished block has norm at most $`L_b/u\to0`$ even on the entire closed disc. Hence the ordinary Taylor partial sums converge uniformly on $`K_\delta`$, including truncations between successive exponents. Every compact subset in Theorem 1 lies in some such $`K_\delta`$.

Since $`n_k\ge k`$, convergence is absolute and locally uniform in $`\mathbb D`$. As $`r\uparrow1`$, monotone convergence gives $`G(r)\uparrow\sum_{k\ge1}1/k=+\infty`$. Every direction other than 1 lies in an open arc whose closure misses 1. The corresponding closed sector, out to radius one, is a compact set avoiding 1 and so has a uniform bound. This proves the singleton assertion.

## 4. Prescribing the singular directions

For any analytic function, a bounded sector makes each direction in its open arc regular. Thus the singular set is closed. If it were empty, a finite cover of the circle by such arcs would bound the function on the punctured disc, hence on the disc. So an unbounded function has at least one singular radius.

For the converse, let $`E`$ be nonempty and closed. Choose $`\xi_0\in E`$ and a positive atomic measure $`\mu`$ of mass $`1/2`$ concentrated on a finite or countable dense subset of $`E`$, with positive mass at every chosen point. Set

```math
H(z)=\sum_{k\ge1}\frac{z^{n_k}}{k(1+\log k)},
\qquad
F(z)=G(\overline{\xi_0}z)+\int_E H(\bar\zeta z)\,d\mu(\zeta).
```

The series for $`H`$ converges uniformly on each $`K_\delta`$. Indeed partial summation against the decreasing weights $`1/(1+\log k)`$ bounds each tail from index $`p`$ to $`q`$ by the largest norm of the corresponding tails of $`G`$ from $`p`$ to $`t\le q`$. By the integral test and monotone convergence, $`H(r)\to+\infty`$ as $`r\uparrow1`$, and $`H(r)\le G(r)`$.

Absolute uniform convergence for $`|z|\le r\lt1`$ permits termwise integration. At each exponent $`n_k`$ the coefficient satisfies

```math
\left|c_k-\frac{\overline{\xi_0}^{\,n_k}}{k}\right|
\le \frac{1}{2k(1+\log k)}.
```

Thus all coefficients on the support are nonzero and $`k|c_k|\to1`$. For any closed arc $`J`$ disjoint from $`E`$, the set of all $`r\bar\zeta\xi`$ with $`0\le r\le1`$, $`\zeta\in E`$ and $`\xi\in J`$ is compact and omits 1. A single $`K_\delta`$ therefore gives bounds for both terms throughout the sector over $`J`$. This proves $`\Sigma(F)\subseteq E`$.

At $`\xi_0`$ we have $`|F(r\xi_0)|\ge G(r)-H(r)/2\ge G(r)/2`$. Fix any atom $`\xi\ne\xi_0`$. The first term of $`F(r\xi)`$ is bounded. Positivity of the coefficients of $`H`$ gives

```math
\left|\frac{H(r\bar\zeta\xi)}{H(r)}\right|\le1\qquad(0\lt r\lt1).
```

The quotient equals 1 for $`\zeta=\xi`$ and tends to zero for each other $`\zeta`$. Dominated convergence gives $`F(r\xi)/H(r)\to\mu(\{\xi\})>0`$. Thus the singular set contains a dense subset of $`E`$. Closedness gives equality, with no assertion of radial divergence at every limit point.

For positive coefficients, reflection gives conjugation symmetry and $`|F(z)|\le F(|z|)`$ forces 1 to be singular whenever $`F`$ is unbounded. Conversely, for such a set $`E`$ take $`\xi_0=1`$ and average $`\mu`$ with its image under conjugation. The correction to $`1/k`$ is then real and has magnitude at most $`1/(2k)`$. This proves Theorem 1.

## 5. An arbitrarily slowly growing factor

**Theorem 2.** Keep the pointwise condition $`\Delta n_k>\eta^k`$ for a fixed real $`\eta>1`$. If $`n_k\le C\eta^k`$ eventually for some constant $`C>0`$, every unbounded analytic series on these exponents has all radii singular.

Given any positive sequence $`\omega(k)\to\infty`$, there is a sequence of exponents satisfying (1), (2) and

```math
n_k\le\omega(k)\eta^k\quad\text{eventually}.
```

On it, a series with positive nonincreasing coefficients $`a_k\le2/k`$ has singular set $`\{1\}`$ and the same local uniform convergence as in Theorem 1. All the closed sets of Theorem 1 occur on this support with $`a_k/2\le|c_k|\le3a_k/2`$, with positive coefficients available in the symmetric case containing 1. Here the weights depend on the envelope. We do not require $`a_k=1/k`$.

For the first assertion, eventually

```math
\frac{n_{k+1}}{n_k}=1+\frac{\Delta n_{k+1}}{n_k}>1+\frac{\eta}{C}.
```

Discarding a polynomial changes no boundedness question. Apply the Hadamard gap theorem of Gaier and Meyer-König on singular radii as stated on p. 159 of Erdős and Rényi, <https://users.renyi.hu/~p_erdos/1958-11.pdf#page=1>.

To construct the second support, put

```math
V(k)=\min\left\{\eta^{\sqrt k},(1-\eta^{-1})\inf_{\ell\ge k}\omega(\ell)\right\}.
```

This is nondecreasing and tends to infinity. Stage $`m\ge0`$ uses blocks of length $`L=3^m`$. For each $`m\ge1`$ choose an integer $`T_m`$ so that $`V(k)\ge\eta^{3^m}+2m+2`$ whenever $`k\ge T_m`$. Start at $`s_0=1`$. Choose the length $`D_m`$ of stage $`m`$ to be any finite multiple of $`3^m`$ at least

```math
\max\{s_m,(m+1)3^m,T_{m+1}\},
\qquad s_{m+1}=s_m+D_m .
```

Thus the indices of each stage $`m\ge1`$ start at $`s_m\ge T_m`$. Divide each stage into consecutive blocks. For a block from $`u`$ through $`v=u+3^m-1`$, set, starting with $`n_0=0`$,

```math
M=\lceil\eta^v\rceil+m+1,\qquad
n_{u+j}=n_{u-1}+(j+1)M+d(j)\quad(0\le j\lt3^m).
```

The first gap is $`M`$ and every gap is between $`M-m`$ and $`M+m`$. Thus $`\Delta n_k>\eta^k`$ always. For $`m\ge1`$ and $`u\le k\le v`$,

```math
\Delta n_k\le\eta^v+2m+2\le\big(\eta^{3^m}+2m+2\big)\eta^k\le V(k)\eta^k .
```

For large $`k`$, $`V(k)`$ also exceeds all the finitely many ratios $`\Delta n_t/\eta^t`$ in stage zero. By monotonicity,

```math
n_k\le V(k)\sum_{t=1}^k\eta^t
\lt\frac{V(k)\eta^k}{1-\eta^{-1}}\le\omega(k)\eta^k .
```

Since $`V(k)\le\eta^{\sqrt k}`$, the same estimate and the lower gap bound give (2), hence (1).

Give each index of stage $`m`$ the weight $`a_k=1/D_m`$. Each stage has mass one. We have $`D_{m+1}\ge s_{m+1}>D_m`$ and $`k\lt s_m+D_m\le2D_m`$, so the coefficients are nonincreasing and bounded by $`2/k`$. Each block polynomial is (3) times $`z^{n_{u-1}}/D_m`$. By (4) the sum of the norms of the complete blocks in stage $`m`$ is at most

```math
\frac{D_m}{3^m}\frac{3^m}{D_m}\rho_\delta^m=\rho_\delta^m .
```

An unfinished block costs at most $`3^m/D_m\le1/(m+1)`$. This gives uniform convergence on each $`K_\delta`$, while the stage masses give divergence along the positive radius. Finally use Section 4 with both $`G`$ and $`H`$ equal to this new series. The correction has modulus at most $`a_k/2`$, and the same estimates at atoms and off $`E`$ prove the assertion. We assert monotonicity only for the positive singleton example.
