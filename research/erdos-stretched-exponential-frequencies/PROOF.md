# A Gaussian limit for stretched exponential frequencies

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The two trigonometric sums

Write $`F(x)=c^{x^\alpha}=\exp(a x^\alpha)`$, where $`a=\log c>0`$ and $`\alpha>0`$. All parameters are fixed as $`N\to\infty`$.

**Theorem.** Suppose $`m_k`$ are integers and $`|m_k-F(k)|\le Ck^A`$ for $`k\ge1`$, with $`A,C\ge0`$. Let $`(\theta_k)_{k\ge1}`$ be any fixed sequence of real phases. If $`B\subset[0,1)`$ is Borel with positive Lebesgue measure and $`x`$ has law $`\mathbf 1_B(x)\,dx/|B|`$, then

```math
\sqrt{\frac{2}{N}}\sum_{k=1}^N\cos(2\pi m_k x+\theta_k)
\ \Longrightarrow\ \mathcal N(0,1).
```

Take $`m_k=\lfloor c^{k^\alpha}\rfloor`$. Zero phases give the cosine sum divided by $`\sqrt{N/2}`$. Taking every phase equal to $`-\pi/4`$ gives

```math
\frac{1}{\sqrt N}\sum_{k=1}^N
\big(\cos(2\pi m_kx)+\sin(2\pi m_kx)\big)
\ \Longrightarrow\ \mathcal N(0,1).
```

These are the variance normalizations for the questions of P. Erdős. In 1962 he proposed the base $`e`$ on p. 42, <https://static.renyi.hu/~p_erdos/1962-16.pdf#page=6>. For a unit cosine, (4) on p. 37 prints $`\sqrt N`$, whereas (4′) in the proof on p. 38 uses $`\sqrt{N/2}`$. With the former divisor the theorem above gives variance $`1/2`$ in the limiting normal law. See <https://static.renyi.hu/~p_erdos/1962-16.pdf#page=1> and <https://static.renyi.hu/~p_erdos/1962-16.pdf#page=2>.

In 1964 Erdős discussed $`c^{k^\alpha}`$ with both coefficients equal to one, pp. 694–695, <https://static.renyi.hu/~p_erdos/1964-15.pdf#page=3> and <https://static.renyi.hu/~p_erdos/1964-15.pdf#page=4>. We use the square root of half the sum of squared coefficients, as in (2) of the 1962 paper. Read literally, (6) in the 1964 scan takes the square root inside the sum, giving $`N/\sqrt2`$. With this divisor the second sum tends to zero in $`L^2`$. Indeed the unscaled sum has squared norm $`N+O(1)`$ on the full period by orthogonality and eventual strict increase, and restriction to $`B`$ increases the squared norm by at most a factor $`1/|B|`$.

We prove the distributional assertion. The uniform representation estimates for every order proposed on p. 42 in connection with (12) on p. 39, <https://static.renyi.hu/~p_erdos/1962-16.pdf#page=3>, are a separate question.

## 2. From pairs to Murai's criterion

Put $`b=\min(\alpha,1)`$. The increment of $`a x^\alpha`$ from $`k`$ to $`k+1`$ is at least a positive constant times $`k^{b-1}`$. Also $`\log m_k-\log F(k)=O(k^A/F(k))`$ for large $`k`$. Thus we can fix $`k_0`$ so that the tail is positive, strictly increasing and satisfies

```math
\log(m_{k+1}/m_k)\ge c_0 k^{b-1}
\qquad(k\ge k_0)
```

for some $`c_0>0`$. These constants may depend on $`a,\alpha,A,C`$ alone.

**Pair estimate.** For every $`\varepsilon>0`$, uniformly in $`D>0`$ and $`\sigma\in\{1,-1\}`$,

```math
\#\{(\ell,k): k_0\le\ell\lt k\le N,\ m_k=D+\sigma m_\ell\}
\ll_{a,\alpha,A,C,\varepsilon} N^\varepsilon .
\tag{1}
```

Here $`\sigma=1`$ prescribes a difference and $`\sigma=-1`$ a sum. We first show why this estimate suffices.

Let $`E=\{m_k:k\ge k_0\}`$ and $`E(R)=E\cap[1,R)`$. We use T. Murai, *The central limit theorem for trigonometric series*, Nagoya Math. J. **87** (1982), 79–94, <https://doi.org/10.1017/S0027763000019954>. For his notation and theorem see pp. 79–80, <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/ECE85FBE35061D9EB3831472E364966D/S0027763000019954a.pdf/central_limit_theorem_for_trigonometric_series.pdf#page=1> and <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/ECE85FBE35061D9EB3831472E364966D/S0027763000019954a.pdf/central_limit_theorem_for_trigonometric_series.pdf#page=2>. His hypotheses (3)–(5) require a growth bound and a count of signed relations.

**Growth.** Through index $`N`$, any interval $`[T,3T]`$ with $`T>0`$ contains at most $`1+c_0^{-1}N^{1-b}\log 3`$ tail frequencies, by adding the logarithmic gaps. Taking $`N`$ to be the last index below $`2^j`$ gives

```math
|E\cap[2^{j-1},2^j)|\ll |E(2^j)|^{1-b}
\qquad(j\to\infty),
```

since $`N=|E(2^j)|+k_0-1`$. This is Murai's (3) with $`q=2`$ and exponent $`1-b\in[0,1)`$.

**Signed relations.** Murai counts ordered quadruples from $`E(R)\cup(-E(R))`$ with sum zero and pairwise distinct absolute values. Write these magnitudes as $`q_1>q_2>q_3>q_4`$ and take $`N`$ to be the last index in the cutoff. Since $`q_1\le3q_2`$, the interval bound gives $`O(N^{2-b})`$ choices for the largest two. For each choice of their signs the absolute value $`D`$ of their signed sum is positive. The last two magnitudes satisfy either $`q_3-q_4=D`$ or $`q_3+q_4=D`$. By (1), including the bounded number of orderings and signs, the count is

```math
O_\varepsilon(N^{2-b+\varepsilon})=o(|E(R)|^2)
\qquad(0\lt\varepsilon\lt b).
```

This proves Murai's (5) for all cutoffs as $`R\to\infty`$.

Murai's (6) now gives a standard normal limit for $`\sqrt{2/|E(R)|}\sum_{m\in E(R)}\cos(mt+\gamma_m)`$ on every positive-measure Borel subset of $`[0,2\pi)`$ with normalized Lebesgue measure. Set $`\gamma_{m_k}=\theta_k\bmod 2\pi`$ on the tail and zero elsewhere. Take $`t=2\pi x`$ on $`2\pi B`$ and $`R=m_N+1`$. Multiplication by $`\sqrt{(N-k_0+1)/N}\to1`$ and restoration of a prefix of size $`O(N^{-1/2})`$ after normalization give the theorem, even if the initial frequencies repeat.

## 3. Locating the pairs

Fix $`D`$ and $`\sigma`$. On the tail either index of a solution determines the other uniquely. If $`\alpha\ge1`$, the gap bound gives $`m_\ell\le\rho m_k`$ for $`\ell\lt k`$ with some $`\rho\lt1`$. Then $`D/2\le m_k\le D/(1-\rho)`$, an interval containing only boundedly many tail frequencies. This proves (1) in that case.

Suppose $`0\lt\alpha\lt1`$. It suffices to take $`0\lt\varepsilon\lt1`$. Set $`\delta=\varepsilon/4`$ and $`\eta=\varepsilon/2`$. Pairs with $`\ell\lt N^\delta`$ cost $`O(N^\delta)`$. For the others we have

```math
F(k)=D+\sigma F(\ell)+O(N^A),\qquad
F(k)\ge F(\ell)\ge\exp(aN^{\delta\alpha}).
\tag{2}
```

Call an error negligible if it is $`O_L(N^{-L})`$ for every fixed $`L>0`$, uniformly in the remaining pairs, $`D`$ and the permitted errors in the frequencies. The error in (2) divided by $`F(k)`$ is negligible. The model logarithmic gap is at least $`a\alpha N^{\alpha-1}`$, so $`F(k)-F(\ell)\gg F(k)/N`$. Consequently

```math
F(k)/N\ll D\le3F(k),\qquad F(\ell)/D\ll N .
\tag{3}
```

For sums, $`F(\ell)/D\le1/2+o(1)`$. If $`F(\ell)/D\lt N^{-2}`$, then $`F(k)=D(1+O(N^{-2}))`$ by (2) and (3). This allows at most one $`k`$ by the logarithmic gap, hence at most one actual pair.

Partition the remaining range of $`\log(F(\ell)/D)`$, from $`-2\log N`$ to $`\log(C_1 N)`$ for a fixed sufficiently large $`C_1`$, into $`O(\log N)`$ intervals of length at most $`1/40`$. In a nonempty interval let $`u`$ be the least occurring $`\ell`$. Put

```math
\lambda=a\alpha u^{\alpha-1},\quad
z=\frac1{a u^\alpha},\quad t=\lambda(\ell-u),\quad
r=\frac{F(u)}D,\quad d=-\log r.
```

Uniformly, $`z=O(N^{-\delta\alpha})`$, $`|d|=O(\log N)`$ and $`zd=o(1)`$. Since $`\lambda u=\alpha/z`$, logarithmic increments and their inverse are given by

```math
E_z(t)=\frac{(1+zt/\alpha)^\alpha-1}{z},\qquad
H_z(v)=\frac{\alpha}{z}\big((1+zv)^{1/\alpha}-1\big).
```

In particular $`E_z(t)=\log(F(\ell)/F(u))\in[0,1/40]`$ and $`H_z(E_z(t))=t`$. Both functions extend analytically at $`z=0`$ on bounded argument intervals, with the identity as limit. Thus for large $`N`$ all parameters lie in $`I=[0,1/10]`$. Distinct pairs have distinct $`\ell`$, so their parameters differ by at least $`\lambda\ge a\alpha/N`$.

## 4. Rescaling the graph

In each interval we choose an ordinate $`y`$ affine in $`(\ell,k)`$ such that every pair has $`y=G(t)`$ up to negligible error. The choice depends on which term in $`D+\sigma F(\ell)`$ sets the scale. For all occurring pairs,

```math
\lambda(k-u)=H_z\big(\log(F(k)/F(u))\big).
```

By (2), replacing $`F(k)`$ inside this logarithm by $`D+\sigma F(\ell)`$ causes negligible error. The derivative $`H_z'(v)=(1+zv)^{1/\alpha-1}`$ stays bounded for $`|v|=O(\log N)`$.

**When $`r\le1`$.** By (3), $`D\to\infty`$ and $`v_D=(\log D/a)^{1/\alpha}=O(N)`$. We have $`H_z(d)=\lambda(v_D-u)`$. Set

```math
y=\frac{\lambda(k-v_D)}r,\qquad
h(t)=\log(1+\sigma r\exp(E_z(t))).
```

For sums, $`r\le0.51`$ eventually, so the logarithm's argument stays bounded away from zero on all of $`I`$ since $`E_z(t)\to t`$ uniformly there. The replacement above gives the logarithm $`d+h(t)`$. Subtracting $`H_z(d)`$ and dividing by $`r`$ costs a factor at most $`N^2`$ in the error. Thus the desired graph is

```math
G(t)=\frac{H_z(d+h(t))-H_z(d)}r
=\frac{h(t)}r\int_0^1(1+zd+zv h(t))^{1/\alpha-1}\,dv .
\tag{4}
```

**When $`r>1`$.** Only differences occur, so $`\sigma=1`$. Put $`p=1/r`$ and subtract the diagonal before rescaling, taking

```math
y=\frac{\lambda(k-\ell)}p,\qquad
h(t)=\log(1+p\exp(-E_z(t))).
```

Now the replacement gives the logarithm $`E_z(t)+h(t)`$. Since $`H_z(E_z(t))=t`$ and $`1/p\le C_1N`$, the corresponding graph is

```math
\begin{aligned}
G(t)&=\frac{H_z(E_z(t)+h(t))-H_z(E_z(t))}{p}
\\ &=\frac{h(t)}p\int_0^1(1+zE_z(t)+zv h(t))^{1/\alpha-1}\,dv .
\end{aligned}
\tag{5}
```

**Limiting graphs.** Given any sequence of nonempty intervals with $`N\to\infty`$, pass to a subsequence with fixed case and sign and with $`r`$ in (4) or $`p`$ in (5) tending to $`s\in[0,1]`$. Put $`\kappa=1`$ in (4) and $`\kappa=-1`$ in (5). Then $`G`$ converges on $`I`$ with every fixed number of derivatives to

```math
g(t)=
\begin{cases}
s^{-1}\log(1+\sigma s e^{\kappa t}) & s>0,
\\ \sigma e^{\kappa t} & s=0 .
\end{cases}
\tag{6}
```

Indeed, for either ratio $`w=r`$ or $`w=p`$, we have

```math
\frac{h(t)}w=\sigma e^{\kappa E_z(t)}
\int_0^1\frac{dv}{1+v\sigma w e^{\kappa E_z(t)}}.
```

This formula is smooth through $`w=0`$. In the other integrals $`z`$ and $`zd`$ tend to zero, and the bases of the powers stay bounded away from zero. All the integrands and their fixed-order derivatives in $`t`$ therefore converge uniformly on $`I\times[0,1]`$. In particular the graphs have uniform bounds for each fixed derivative order.

No nonzero real polynomial $`P`$ satisfies $`P(t,g(t))=0`$ on any subinterval of positive length in $`I`$. Each function in (6) is analytic and nonzero on an open interval containing $`I`$ and extending to the end $`\kappa t\to-\infty`$. At that end it decays exponentially. A polynomial identity would extend there by analyticity. Divide $`P`$ by its largest common power of the second variable. Its constant coefficient in that variable is now a nonzero polynomial in $`t`$, yet the identity forces it to tend to zero because every other term contains a factor $`g(t)`$. This is impossible.

## 5. Counting near the graph

We use the determinant method of E. Bombieri and J. Pila, *The Number of Integral Points on Arcs and Ovals*, <https://people.maths.ox.ac.uk/pila/Ovals.pdf#page=3> and <https://people.maths.ox.ac.uk/pila/Ovals.pdf#page=4>. Here the graph varies with the interval and the points lie only approximately on it. We give both steps of the count.

Choose a fixed positive integer $`H`$ large enough that $`\eta T>S`$, where

```math
M=\frac{(H+1)(H+2)}2,\qquad T=\frac{M(M-1)}2,\qquad
S=\sum_{i+j\le H}(i+j)=\frac{H(H+1)(H+2)}3
```

with $`i,j\ge0`$. This is possible since $`T`$ has degree four in $`H`$ and $`S`$ has degree three. Partition $`I`$ into $`O(N^\eta)`$ cells of length at most $`N^{-\eta}`$.

**A polynomial through the pairs in a cell.** At any $`M`$ pairs in one cell evaluate the $`M`$ monomials $`X^iY^j`$ of total degree at most $`H`$, taking one row per pair and using $`(X,Y)=(\ell/N,k/N)`$. The determinant $`\Delta`$ satisfies $`N^S\Delta\in\mathbb Z`$ by clearing each column separately. The exact coordinates are

```math
X=\frac uN+\frac{t}{\lambda N},\qquad
Y=\begin{cases}
v_D/N+r y/(\lambda N) & \text{in (4)},
\\ X+p y/(\lambda N) & \text{in (5)} .
\end{cases}
```

The affine map from $`(t,y)`$ to $`(X,Y)`$ is invertible, and its coefficients are bounded since $`1/(\lambda N)=O(1)`$ and $`v_D=O(N)`$ in (4). Replacing $`y`$ by $`G(t)`$ changes $`\Delta`$ negligibly, by boundedness of the entries and the fixed size of the matrix.

The resulting columns are values of functions with uniformly bounded derivatives through order $`M-1`$. Replacing successive rows by divided differences on the first one, two, up to $`M`$ nodes divides this determinant by $`\prod_{i\lt j}(t_j-t_i)`$. Indeed the change is triangular with diagonal entry $`1/\prod_{i=1}^{j-1}(t_j-t_i)`$ in row $`j`$. Each divided difference of order $`q`$ is a derivative of that order at an intermediate point divided by $`q!`$, so the transformed determinant is bounded. The product has $`T`$ factors of size at most $`N^{-\eta}`$. Hence $`\Delta=O(N^{-\eta T})+O_L(N^{-L})`$. Choosing $`L>S`$ shows $`N^S\Delta=o(1)`$, so $`\Delta=0`$ for all sufficiently large $`N`$.

All maximal minors with $`M`$ rows thus vanish. The columns are dependent, also if there are fewer than $`M`$ rows. This gives a nonzero polynomial of degree at most $`H`$ vanishing at every exact $`(X,Y)`$ in the cell. Substitute the affine map above, **then** divide by the largest absolute coefficient. The resulting polynomial $`P_N(t,y)`$ is nonzero, has coefficient norm one in the maximum norm, and vanishes at every actual pair in these coordinates. Since $`y`$ and $`G(t)`$ are bounded, we obtain at all the nodes

```math
|P_N(t,G(t))|\ll_L N^{-L}\qquad\text{for every fixed }L>0 .
\tag{7}
```

**Uniform bound per cell.** If the numbers of pairs in cells were unbounded, we could take $`N_j\to\infty`$ and cells with occupancies tending to infinity. Pass to a subsequence on which the cells shrink to $`t_*\in I`$, the polynomials converge coefficientwise to $`P`$ of norm one, and the graphs $`G_j`$ converge as in (6). Then $`f_j(t)=P_{N_j}(t,G_j(t))`$ converges to $`f(t)=P(t,g(t))`$ in every fixed $`C^q(I)`$ norm.

For each fixed $`q\ge0`$ choose $`q+1`$ distinct nodes $`t_0,\ldots,t_q`$ in each sufficiently late cell. By (7) and separation by at least $`a\alpha/N_j`$, their divided difference satisfies

```math
\frac{f_j^{(q)}(\xi_j)}{q!}
=\sum_{i=0}^q\frac{f_j(t_i)}{\prod_{h\ne i}(t_i-t_h)}
=O_{q,L}(N_j^{q-L})=o(1)
```

for $`L>q`$, with $`\xi_j`$ in the cell. It follows that $`f^{(q)}(t_*)=0`$. The same subsequence works for every fixed order. Analyticity in a neighborhood of $`t_*`$, including when it is an endpoint, forces $`P(t,g(t))`$ to vanish on an interval. This contradicts the conclusion of Section 4.

Thus each cell contributes $`O(1)`$ pairs, uniformly over all intervals and targets. Including the early indices and the single possible pair with $`F(\ell)/D\lt N^{-2}`$, the total is

```math
O(N^\delta+1+N^\eta\log N)=O(N^\varepsilon).
```

This proves (1) and completes the proof of the Gaussian limit.
