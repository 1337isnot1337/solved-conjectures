# The component deficit of polynomial lemniscates on two ovals

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. How many components must be lost?

Let $`T\subset\mathbb C`$ be a nonempty compact set. For $`n\ge1`$ consider the monic polynomials

```math
P(z)=\prod_{i=1}^n(z-a_i),\qquad a_i\in T,
```

allowing repetitions. Write $`N_{\lt}(P)`$ and $`N_{\le}(P)`$ for the numbers of connected components of $`\{|P|\lt1\}`$ and $`\{|P|\le1\}`$, respectively. For either choice of inequality define the deficit by

```math
\Delta_n^\star(T)=n-\max_P N_\star(P),\qquad \star\in\{\lt,\le\}.
```

Erdős asked whether a fixed set of transfinite diameter one admits at least $`n-\gamma_n`$ components in every degree with the loss $`\gamma_n`$ bounded. He also asked about $`\gamma_n=o(n)`$. See *Extremal problems on polynomials* (1976), §2, pp. 347–348, <https://users.renyi.hu/~p_erdos/1976-12.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1976-12.pdf#page=2>. We include the closed sublevel used there.

**Theorem 1.** Put $`Q(z)=z^2-100`$. The compact set

```math
T_0=\{z\in\mathbb C:|Q(z)|=1\}
```

consists of two disjoint real-analytic Jordan curves and has transfinite diameter one.

1. For every odd $`n\ge1`$ and every admissible $`P`$ on $`T_0`$, some component of $`\{|P|\lt1\}`$ contains at least $`\sqrt n/100`$ zeros counted with multiplicity. In particular $`N_{\le}(P)\le N_{\lt}(P)\le n+1-\sqrt n/100`$.
2. There is an absolute $`C>0`$ such that for every $`n\ge1`$ some admissible $`P`$ on $`T_0`$ with distinct zeros satisfies $`N_{\lt}(P)\ge N_{\le}(P)\ge n-C\sqrt n`$.

Thus for either convention

```math
\frac{\sqrt n}{100}-1\ \le\ \Delta_n^\star(T_0)\ \le\ C\sqrt n
\qquad(n\text{ odd}).
\tag{1}
```

In particular the optimal loss has order $`\sqrt n`$ through odd degrees. This disproves bounded loss even with a bound depending on the set. In even degrees the open deficit on $`T_0`$ is zero.

The parity comes from an integer. If every component contains at most $`M`$ zeros, we will bound the difference of the numbers of zeros on the two curves by $`O(M^2/n)`$. Odd degree forces that difference to have magnitude at least one. In the other direction we place the zeros so that, apart from two short arcs, each zero has a surrounding curve on which $`|P|>1`$.

The two-circle obstruction to **exact** separation is due to @tbarton16, <https://github.com/lefttosolve2/open-math-agents/pull/16365>, with a shorter proof by @Cameron-Lyons, <https://github.com/lefttosolve2/open-math-agents/pull/126047>. They refute the universal assertion about infinitely many degrees with all $`n`$ open components at <https://lefttosolve.com/p/Erdos1042.erdos_1042.variants.universal>. Their method of moving one zero extends to moving all the zeros of a component. With a displacement proportional to $`M/n`$ the resulting cost is $`O(M^2/n)`$, already giving an odd-degree obstruction on a symmetric pair of circles. The accompanying review details this deduction. We use reflection to obtain the interior estimate below.

For the sublinear alternative, Jaime Nistal and Codex (OpenAI) proved the open-component asymptotic for arbitrary compact sets of capacity one, <https://conjectures.nist.al/papers/ghra-capacity-one/paper.pdf#page=2>. The strict barriers in their Lemma 5.1, <https://conjectures.nist.al/papers/ghra-capacity-one/paper.pdf#page=6>, work also for the closed sublevel. Section 3 uses the same principle of making the logarithmic potential positive on most of the mass. Here the size of the exceptional arcs and the discretization error both matter.

Sections 2 and 3 prove Theorem 1 directly. Sections 4–6 extend the estimates to sets of capacity one consisting of analytic ovals that enclose disjoint closed domains. For each $`\epsilon>0`$ they give a fixed example with loss at least $`n^{1/2-\epsilon}`$ in every sufficiently large degree.

For the order of the loss in each individual degree, see Theorem 3 in *Harmonic measure and the component deficit in every degree*, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-lemniscate-component-deficit/ARITHMETIC.md>.

## 2. The obstruction in odd degrees

### Components and transfinite diameter

Write $`\Omega=\{|P|\lt1\}`$ and let $`M`$ be the largest number of zeros in one component of $`\Omega`$, counting multiplicity. Every component is bounded and has $`|P|=1`$ on its boundary. A component without a zero would contradict the maximum principle applied to $`1/P`$. Thus the components are finite in number. By the open mapping theorem every point with $`|P|=1`$ lies in $`\overline\Omega`$. Hence the connected closures of the open components cover the closed sublevel, and

```math
N_{\le}(P)\le N_{\lt}(P)\le 1+n-M.
\tag{2}
```

In particular the maxima in the definition of the deficits exist.

Put $`q(u)=\sqrt{100+u}`$, taking the branch with positive real part on $`|u|\lt100`$. The maps $`u\mapsto s q(u)`$, $`s=\pm1`$, are injective with disjoint images. They map the unit circle onto the two ovals of $`T_0`$.

For $`N\ge2`$ let $`V_N`$ be the maximum of $`\prod_{i<j}|z_i-z_j|`$ over $`N`$ points of $`T_0`$. For a monic polynomial $`p`$ of degree $`d`$, the even polynomial $`(-1)^dp(z)p(-z)`$ is monic of degree $`d`$ in $`Q(z)`$. On $`|Q|=1`$ its maximum modulus is at least one by the coefficient estimate on the circle. Hence $`\max_{T_0}|p|\ge1`$. Choosing each successive point to maximize the product of distances to the preceding points gives $`V_N\ge1`$. Conversely, replace the monomials in the Vandermonde determinant by the first $`N`$ polynomials in the list $`1,z,Q,zQ,Q^2,zQ^2,\ldots`$. This triangular change of basis preserves the determinant. Each column has norm at most $`11\sqrt N`$, so Hadamard's inequality gives

```math
1\le V_N^{2/(N(N-1))}\le(11\sqrt N)^{2/(N-1)}\longrightarrow1.
```

This proves the assertion about transfinite diameter.

### Reflection across the two ovals

Write $`a_i=s_i q(v_i)`$ with $`s_i=\pm1`$ and $`|v_i|=1`$, and put $`k_s=\#\{i:s_i=s\}`$. For $`|u|\le2`$, $`|v|\le1`$,

```math
19\lt|q(u)+q(v)|\lt21,\qquad
|\partial_u\log(q(u)+q(v))|\lt1/300.
\tag{3}
```

Indeed $`\Re q(u)\ge\sqrt{98}`$, $`|q(u)|\le\sqrt{102}`$ and $`q'=1/(2q)`$. The logarithms of these sums use the principal branch.

We may assume $`M\le n/100`$, since otherwise $`M>\sqrt n/100`$. Both $`k_s>n/3`$. Otherwise one sign has $`k_s\ge2n/3`$, and rationalizing the same-sign factors gives

```math
|P(sq(u))|\le (2/19)^{2n/3}21^{n/3}\lt1
\qquad (|u|\le1).
```

This puts at least $`2n/3`$ zeros in one component. The same factorization gives, with $`\log0=-\infty`$,

```math
\begin{aligned}
h_s(u)&=\log|P(sq(u))|=\sum_{s_i=s}\log|u-v_i|-s\Re A(u),
\\ A(u)&=\sum_i s_i\log(q(u)+q(v_i)).
\end{aligned}
\tag{4}
```

For $`|\xi|=|v|=1`$ one has $`|r\xi-v|=r|\xi/r-v|`$. Hence for $`1\lt r\le2`$,

```math
h_s(r\xi)-h_s(\xi/r)
\ge k_s\log r-\frac{n}{300}(r-1/r)
\ge \frac n7(r-1),
\tag{5}
```

using $`\log r\ge(r-1)/2`$ and $`r-1/r\le2(r-1)`$.

For $`|u|\le1/2`$, the distance from $`sq(u)`$ to every zero is at least $`1/42`$ by (3). If this point is in a component $`U`$ of $`\Omega`$, divide $`P(z)`$ by the product of $`(z-a_i)/24`$ over all zeros in $`U`$, counting repetitions. The quotient extends without zeros across $`\overline U`$. It has modulus at least one on $`\partial U`$ since $`|a_i|\lt11`$ and $`\overline\Omega\subset\{|z|\lt12\}`$. Minimum modulus gives $`h_s(u)\ge-M\log1008\ge-7M`$. This holds outside $`\Omega`$ as well. Applying (5) at $`r=2`$ gives $`h_s(2\xi)>0`$. Every component contains a zero with $`|Q|=1`$, so the entire closed sublevel lies in $`|Q|\lt2`$.

### Two uses of the same disk bound

Let $`R=\max_{\overline\Omega}|Q|`$. Then $`1\lt R\lt2`$ by openness at a zero and the strict barrier just proved. Each component closure lies in a single coordinate chart. In that chart, for every zero coordinate $`v`$ of the component put

```math
B_v(u)=\frac{R(u-v)}{R^2-\bar v u}.
```

This factor has modulus at most one on $`|u|\le R`$, with a simple zero at $`v`$ and pole outside. Dividing $`P(sq(u))`$ by the product of the factors for this component and applying minimum modulus gives, throughout the component,

```math
h_s(u)\ge\sum_v\log|B_v(u)|,\qquad
|B_v(u)|\ge\left(1+\frac{R^2-1}{|u-v|}\right)^{-1}.
\tag{6}
```

The last estimate follows from $`|R^2-\bar vu|\le R^2-1+|u-v|`$. Outside the sublevel we have $`h_s\ge0`$.

On $`|u|=1/R`$ the fraction in (6) is at most $`R(R+1)\le6`$. Thus $`h_s(\xi/R)\ge-M\log7`$. At a maximizer $`s q(R\xi)`$ we have $`h_s(R\xi)\le0`$, so (5) yields $`R-1\le7(\log7)M/n\lt14M/n`$. Now on $`|u|\le1/2`$ the fraction in (6) is at most $`6(R-1)`$. A second application gives

```math
h_s(u)\ge-\varepsilon,\qquad
\varepsilon=84M^2/n\qquad (|u|\le1/2).
\tag{7}
```

### A short alternative using the earlier two-circle method

One can obtain (7) directly from (3)–(4) by adapting the one-zero shift of @tbarton16 and @Cameron-Lyons, <https://github.com/lefttosolve2/open-math-agents/blob/dd7912868f7ad1d74ba54eaa06e37ea1afe9cd7b/proofs/Erdos1042.erdos_1042.variants.universal.lean#L410-L549>. Fix an open component $`U`$ and a sign $`s`$. In $`P(sq(u))`$ replace each factor $`u-v_i`$ from a zero in $`U`$ on this chart by $`u-(1+\delta)v_i`$, leaving the nonvanishing factors unchanged, with $`\delta=10M/n`$.

On $`K=\{u:|u|\le1,\ s q(u)\in\overline U\}`$ the modified modulus dominates the original since each moved zero is farther from every point of the disk. It is nonzero on $`K`$ because every zero there has been moved. If this compact set contained a point with modified modulus below one, a minimizing point would map into $`U`$. It could not be interior to the disk by minimum modulus, since the modified function is nonconstant (at least $`k_s-M>0`$ unit factors remain). At a unit point away from the remaining zeros the outward radial derivative of the modified logarithmic modulus is at least

```math
\frac{k_s-M}{2}-\frac M\delta-\frac n{300}>0.
```

Indeed $`\Re(\xi/(\xi-v))=1/2`$ for distinct unit points. Each shifted factor contributes at least $`-1/\delta`$ by distance, and (3) bounds the smooth term. Thus an inward step at a minimizing unit point stays in $`K`$ and decreases the modulus, another contradiction. On $`|u|\le1/2`$ each replacement costs at most $`\log(1+2\delta)`$ in the logarithm. This proves $`h_s\ge-20M^2/n`$ there, giving (7) without confinement.

### Recovering the integer difference

Since $`|P(10)P(-10)|=\prod_i|v_i|=1`$, we have $`h_+(0)+h_-(0)=0`$. By (7), $`|h_s(0)|\le\varepsilon`$. Set

```math
D_l=\sum_i s_i v_i^l,\qquad L=\sup_{l\ge0}4^{-l}|D_l|\le n.
```

For $`|u|\le1`$ and $`|v|\le16`$ the function $`g(u,v)=\log(q(u)+q(v))-\log20`$ has modulus at most $`1/16`$. Indeed $`|q(w)-10|\le |w|/19`$ for $`|w|\le16`$, so the relative perturbation of $`20`$ is at most $`17/380`$. The logarithmic series bounds $`|g|`$ by $`17/363`$. Expand in $`v`$ and apply Cauchy's coefficient estimate at radius 16. Summing with signs gives

```math
|A(u)-D_0\log20|\le\frac{L}{16}\sum_{l\ge0}(4/16)^l=L/12
\qquad (|u|\le1).
\tag{8}
```

At $`u=0`$, (4) now gives $`|D_0|\log20\le\varepsilon+L/12`$. Also $`|[u^l]A|\le L/12`$ for $`l\ge1`$ by (8).

On $`|u|\lt1`$ the difference $`h_+-h_-`$ is the real part of the analytic function

```math
F(u)=-\sum_{l\ge1}\frac{\overline{D_l}}{l}u^l-2A(u).
```

On radius $`1/2`$, (7) gives $`|\Re F|\le h_++h_-+2\varepsilon`$. The right side has mean $`2\varepsilon`$ by harmonicity and the center identity. For $`l\ge1`$ the $`l`$-th Fourier coefficient of $`\Re F(e^{it}/2)`$ is $`2^{-l-1}[u^l]F`$. Its modulus is at most that mean, so

```math
4^{-l}|D_l|\le4l2^{-l}\varepsilon+\frac{l4^{-l}}6L
\le2\varepsilon+L/24.
```

Including the bound for $`D_0`$ yields $`L\le2\varepsilon+L/12`$, hence $`L\le3\varepsilon`$. For odd $`n`$, $`D_0=k_+-k_-=2k_+-n`$ is a nonzero integer. Therefore $`1\le252M^2/n`$ in the case $`M\le n/100`$. This and (2) prove the first part of Theorem 1.

## 3. Placing zeros on the two ovals

Let $`m=\lfloor n/2\rfloor`$, $`k_+=n-m`$ and $`k_-=m`$. We work first with large $`m`$. Write $`d\lambda=dt/(2\pi)`$ and $`\widehat f(l)=\int f(t)e^{-ilt}\,d\lambda(t)`$ on the circle.

### An exceptional arc of length proportional to the inverse square root

Choose a smooth nonnegative function $`b`$ supported in $`(-1,1)`$ with ordinary integral $`2\pi`$. Periodize $`\delta^{-1}b(t/\delta)`$ to get $`B_\delta`$ of mean one, where $`0\lt\delta\lt1`$. The trivial bound and three integrations by parts give

```math
|\widehat B_\delta(l)|\le C(1+\delta|l|)^{-3},
\qquad \sum_l |l|\,|\widehat B_\delta(l)|\le C\delta^{-2}.
\tag{9}
```

Prescribe the same boundary potential $`H=1000(1-B_\delta)`$ on each circle in the $`u`$ coordinate. Define

```math
\rho_s(t)=k_s-2\sum_{l\ne0}|l|\widehat H(l)e^{ilt},\qquad
d\mu_s=\rho_s\,d\lambda.
\tag{10}
```

Choose $`\delta=D/\sqrt m`$ with $`D`$ fixed large enough that $`\sum_l|l|\,|\widehat H(l)|\le m/8`$. For all sufficiently large $`m`$ the densities are real and lie between $`m/2`$ and $`2m`$. Each measure has mass $`k_s`$, and $`\mu_+-\mu_-=(k_+-k_-)\lambda`$.

The potential $`U_s(u)=\int\log|u-e^{it}|\,d\mu_s(t)`$ on the unit disk is the Poisson extension of $`H`$. Indeed for $`u=re^{ix}`$, $`r\lt1`$, the logarithmic kernel is $`-\sum_{l\ge1}r^l\cos(l(x-t))/l`$. Formula (10) cancels its nonconstant Fourier multipliers, and $`H`$ has mean zero. The boundary identity follows by absolute convergence of the resulting series and dominated convergence in the integral. For $`1/2\le r\lt1`$ the absolute logarithm is bounded by a constant times $`1+|\log d(x,t)|`$, where $`d`$ denotes angular distance.

The extension has gradient of norm at most $`m/8`$ by differentiating the Fourier series in any unit direction. For $`|u|>1`$,

```math
U_s(u)=k_s\log|u|+U_s(1/\bar u).
```

Inversion sends $`u`$ closer to every point on the unit circle. Thus for $`v=e^{it_0}`$,

```math
U_s(u)\ge H(t_0)-1\qquad\text{on } |u-v|=1/(8m).
\tag{11}
```

### Replacing arcs by zeros

Partition each circle into successive arcs of $`\mu_s`$-mass one. Use as node on each arc $`v_j=e^{it_j}`$, where $`t_j`$ is the mean angle with respect to that unit mass, in a real lift of the arc. Put a zero at $`s q(v_j)`$. V. Totik used equal-mass arcs and planar centroids in *Chebyshev polynomials on a system of curves*, (2.10)–(2.11), <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=7>. Taking the mean in the angular coordinate keeps our zeros on the prescribed curves.

Each arc has length between $`\pi/m`$ and $`4\pi/m`$. Its mean is at least $`\pi/(2m)`$ from either endpoint. Indeed, the density in ordinary length is at most $`m/\pi`$, so the mass within distance $`x`$ of that endpoint is at most $`mx/\pi`$. Integrate the complementary bound from zero to $`\pi/m`$.

Fix a node $`v_j`$ on one circle and take $`|u-v_j|=1/(8m)`$. On that circle we have

```math
\sum_{i:s_i=s}\log|u-v_i|\ge U_s(u)-805.
\tag{12}
```

For the node's own arc the integral exceeds the discrete value by at most $`\log(1+32\pi)\lt5`$, by the arc length bound. For an arc at cyclic index distance $`l\ge1`$, either direction from $`t_j`$ to that arc crosses at least $`l-1`$ whole arcs and the initial distance to an endpoint. Thus each angle on the arc has distance at least $`(l-1/2)\pi/m`$ from $`t_j`$. The chord length is at least $`(2l-1)/m\ge l/m`$, so $`|u-e^{it}|\ge7l/(8m)`$ there. Now

```math
\left|\frac{d^2}{dt^2}\log|u-e^{it}|\right|
\le \frac{|u|}{|u-e^{it}|^2}\le 3m^2/l^2.
```

Taylor expansion at the mean cancels the linear term after integration. The error is at most $`24\pi^2/l^2`$ per arc. There are at most two arcs per index distance, for a total at most $`48\pi^2\sum_{l\ge1}l^{-2}=8\pi^4\lt800`$. This proves (12).

It remains to control $`\Re A(u)`$ in (4). Replacing the signed sum by the integral of $`\log|q(u)+q(e^{it})|`$ against $`\mu_+-\mu_-`$ costs at most $`4\pi/300`$. The angular derivative is bounded by $`1/300`$ from the formula for $`q'`$, and the arc lengths on the two circles sum to $`4\pi`$. The integral has modulus at most $`\log21`$ because the two densities differ by at most one. Thus $`|\Re A(u)|\lt5`$.

Every node outside $`(-\delta,\delta)`$ modulo $`2\pi`$ has $`H(t_j)=1000`$. By (4), (11) and (12), on its entire small circle

```math
\log|P(sq(u))|\ge1000-1-805-5>0.
```

The small disks are disjoint by the spacing estimate, and their images under the two charts are disjoint Jordan domains. Each of the indicated domains contains a zero and has boundary disjoint from the closed sublevel. Hence the zeros in these domains belong to different closed components. On each circle consecutive mean angles are at least $`\pi/m`$ apart, so only $`O(1+m\delta)=O(\sqrt n)`$ nodes are excluded. This proves part 2 for large $`n`$. Enlarging $`C`$ and choosing any distinct zeros on $`T_0`$ handles the remaining degrees.

### Even degrees and the boundary convention

For $`n=2m`$ take $`P=Q^m+1`$, the composition in S. Ghosh and K. Ramachandran, Proposition 2.3 and (41), <https://arxiv.org/pdf/2312.13673#page=5> and <https://arxiv.org/pdf/2312.13673#page=17>. Its zeros lie on $`T_0`$. The disk $`|w+1|\lt1`$ avoids zero, so it has $`m`$ disjoint inverse images under $`u\mapsto u^m`$, each mapped bijectively onto the disk. They lie in $`|u|\lt2`$ and each lifts twice under $`Q`$. This gives all $`2m`$ open components. The closures of the $`m`$ pieces in the $`u`$ plane all contain zero, so the same polynomial gives only two closed components.

There is also a direct even-degree bound $`\Delta_{2m}^{\le}(T_0)\le2`$ for large $`m`$. Erdős, Herzog and Piranian, *Metric properties of polynomials*, Theorem 7, <https://users.renyi.hu/~p_erdos/1958-05.pdf#page=12>, give a monic polynomial

```math
E_m(u)=\frac{(u^m+1)(u-1)^2}{(u-e^{i\pi/m})(u-e^{-i\pi/m})}
```

with all zeros on the unit circle and $`m-1`$ closed components for sufficiently large $`m`$. Its closed sublevel lies in $`|u|\le2`$ by the distances to the zeros. The two inverse branches of $`Q`$ on that disk give $`2(m-1)`$ closed components for $`E_m\circ Q`$. This example uses repeated zeros.

## 4. The role of harmonic measure on several curves

Let $`T=\bigcup_{j=1}^s\Gamma_j`$ consist of the boundaries of finitely many **pairwise disjoint closed Jordan domains** with regular real-analytic boundaries. Assume $`\mathop{\mathrm{cap}}(T)=1`$. The zeros must lie on the curves. Write $`\omega`$ for the equilibrium probability of $`T`$, equivalently harmonic measure from infinity, and put

```math
p_j=\omega(\Gamma_j),\qquad
\kappa_n=\max_j\mathop{\mathrm{dist}}(np_j,\mathbb Z).
```

Totik used this same quantity for analytic curves in *Chebyshev polynomials on a system of curves*, (1.3) and Theorems 1.1–1.4, <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=3> and <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=4>. His (2.24), <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=10>, controls the discrepancy of integer zero counts under a small supremum norm excess. Here the controlling quantity comes from the largest number of zeros in one open component. Small components need not give a small norm excess. For example $`Q^m+1`$ has $`M=1`$ and norm two on $`T_0`$.

**Theorem 2.** Write $`k_j`$ for the number of zeros of $`P`$ on $`\Gamma_j`$, counted with multiplicity, and $`M`$ as in (2). There are constants $`c_T,C_T>0`$ such that for all $`n\ge1`$ and all such $`P`$,

```math
\max_j|k_j-np_j|\le C_T M^2/n.
\tag{13}
```

For either choice of sublevel,

```math
c_T\sqrt{n\kappa_n}-1\ \le\ \Delta_n^\star(T)\ \le\ C_T\sqrt n .
\tag{14}
```

If $`s\ge2`$, the deficit has order $`\sqrt n`$ on a set of degrees of positive lower density. For each $`\epsilon>0`$ there exists a fixed such $`T`$ for which $`\Delta_n^\star(T)\ge n^{1/2-\epsilon}`$ for all sufficiently large $`n`$.

In (14) the orders match when $`\kappa_n`$ stays bounded away from zero. The bounds alone do not determine the order when $`\kappa_n\to0`$. For $`T_0`$, symmetry gives $`p_1=p_2=1/2`$.

Under the same hypotheses Theorem 3 in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-lemniscate-component-deficit/ARITHMETIC.md> gives

```math
1+\Delta_n^\star(T)\asymp_T 1+\sqrt{n\kappa_n}.
```

Its lower bound follows from (2) and (13). Its upper bound uses the boundary measures below and a separate construction with strict barriers, including when $`\kappa_n`$ tends to zero. Section 6 here gives a shorter proof of the upper bound in (14).

### Boundary coordinates and measures

Write $`U_\sigma(z)=\int\log|z-a|\,d\sigma(a)`$. We use the classical capacity and Green function theorems, with the opposite potential sign to E. B. Saff, *Logarithmic Potential Theory with Applications to Approximation Theory*, <https://arxiv.org/pdf/1010.3760#page=8> and <https://arxiv.org/pdf/1010.3760#page=20>. Transfinite diameter equals logarithmic capacity. The equilibrium probability uniquely maximizes $`\int U_\sigma\,d\sigma`$ over probabilities on $`T`$, with maximum $`\log\mathop{\mathrm{cap}}(T)=0`$. The exterior Green function $`G`$ with pole at infinity, extended by zero on the closed Jordan domains, satisfies $`G=U_\omega`$. Indeed the boundaries are regular by tangent disk barriers, and the potential is constant in the bounded complementary domains.

Take Riemann maps $`\phi_i`$ of the unit disk onto the respective interiors. Boundary correspondence for Jordan curves and Schwarz reflection in analytic boundary arcs extend the maps conformally across the unit circle. By compactness, for some $`0\lt a\lt1`$ they are injective on $`|u|\le1+2a`$ with disjoint images. Otherwise a sequence of collisions shrinking to the closed disks would contradict disjointness, injectivity there or local invertibility at a limiting point.

For smooth real data $`H`$ on $`T`$, let $`V`$ be continuous with these boundary values and harmonic in every complementary domain, including at infinity. This uses the Dirichlet problem on smooth bounded domains, applying inversion about an interior point of one of the ovals to the exterior problem. In each coordinate the interior solution is the Poisson extension. In the outer collar, subtract its reflection $`u\mapsto1/\bar u`$ from the exterior solution. The difference is harmonic with zero boundary values on the circle and extends by odd reflection. In particular both one-sided normal derivatives exist and are smooth.

The signed measure $`\nu_H=(2\pi)^{-1}\Delta V`$ has density, relative to $`d\lambda`$ in the $`i`$-th coordinate,

```math
\left.\partial_r V(\phi_i(re^{it}))\right|_{1+}
-\left.\partial_r V(\phi_i(re^{it}))\right|_{1-}.
\tag{15}
```

Integration by parts gives the jump in the derivative pointing from the interior to the exterior. The conformal scale in arclength cancels the inverse scale in the normal derivative. The same calculation applied to $`G`$ shows that $`\omega`$ has density $`b_i(t)=\partial_r G(\phi_i(re^{it}))|_{1+}`$. This density is real analytic by reflection and strictly positive by Hopf's lemma.

The mass of $`\nu_H`$ is zero by the flux at infinity, since $`V`$ is harmonic there. Its log potential is continuous, as can be seen locally by factoring out $`u-v`$ from $`\phi_i(u)-\phi_i(v)`$ and using integrability of the circular logarithm. From $`\Delta\log|z|=2\pi\delta_0`$ and Liouville's theorem,

```math
U_{\nu_H}=V-V(\infty),\qquad V(\infty)=\int_T H\,d\omega .
\tag{16}
```

Indeed the difference in the first identity is distributionally harmonic on the plane and tends to zero at infinity. Integrating against $`\omega`$ proves the second identity because $`U_\omega=0`$ on $`T`$. The integrals can be interchanged by boundedness of the densities and local integrability of the logarithm.

For $`H=\mathbf1_{\Gamma_j}`$ write $`\nu_j=\nu_H`$. Its densities are real analytic because the boundary data are constant on each curve. Evaluating (16) at each zero and summing, we get

```math
\int_T\log|P|\,d\omega=0,\qquad
\int_T\log|P|\,d\nu_j=k_j-np_j.
\tag{17}
```

## 5. Bounding the discrepancy by the size of a component

We prove (13) along arbitrary sequences on which $`M/n\to0`$, with an eventual bound depending only on $`T`$. This suffices. If the ratio of the left side of (13) to $`M^2/n`$ tended to infinity on some sequence, then $`M/n\to0`$ there because the numerator is at most $`n`$.

### The zeros approach equilibrium

The empirical probabilities $`\sigma_n=n^{-1}\sum_i\delta_{a_i}`$ converge weakly to $`\omega`$. Ghosh and Ramachandran describe this equilibrium constraint after (12) in §2.1.1, <https://arxiv.org/pdf/2312.13673#page=7>. We use their argument with a ball of negative potential from the proof of Theorem 2.1(a), <https://arxiv.org/pdf/2312.13673#page=12>, and the explicit truncation in Nistal and Codex, Lemma 3.1, <https://conjectures.nist.al/papers/ghra-all-compact-variational/paper.pdf#page=3>.

Pass to a weak limit $`\sigma`$, possible by compactness. If $`U_\sigma(x)\lt0`$ at a point of its support, then for some finite $`L`$ even the integral of $`\max(\log|x-z|,-L)`$ is negative, by monotone convergence after subtracting from a constant. Continuity of this truncated kernel on compact products and weak convergence make the truncated potentials of $`\sigma_n`$ negative throughout a fixed open ball about $`x`$ for all large indices of the subsequence. The actual potentials are no larger. The ball lies in one open component and contains a positive fraction of the zeros by the open-set inequality for weak convergence. This contradicts $`M/n\to0`$. Thus $`U_\sigma\ge0`$ on the support, so the energy is at least zero. Uniqueness of the maximizer gives $`\sigma=\omega`$.

### Reflection in local coordinates

Write $`h_i(u)=\log|P(\phi_i(u))|`$. Subtract from $`h_i/n`$ the integral of $`\log|u-v|`$ over the zeros on $`\Gamma_i`$ with weight $`1/n`$ each, where $`\phi_i(v)`$ is the corresponding zero. The remainder, defined by cancellation also at the zeros, converges in $`C^1(|u|\le1+a)`$ to the analogous remainder for $`G\circ\phi_i`$ and $`\omega`$. In fact the remaining kernels are

```math
\log\left|\frac{\phi_i(u)-\phi_i(v)}{u-v}\right|,
\qquad
\log|\phi_i(u)-\phi_j(v)|\quad (j\ne i).
\tag{18}
```

They and their first derivatives in $`u`$ are continuous on compact products after removal of the diagonal singularity. Hence the convergence is uniform, by a finite net in $`u`$ and weak convergence on each separated curve.

For $`|\xi|=1`$, $`1\lt r\le1+a`$, the subtracted terms contribute $`(k_i/n)\log r`$ to the difference at $`r\xi`$ and $`\xi/r`$. In the limit they contribute $`p_i\log r`$. Since $`k_i/n\to p_i`$, the derivative convergence gives uniformly

```math
\frac{h_i(r\xi)-h_i(\xi/r)}{n}
=G(\phi_i(r\xi))+o(1)(r-1)\ge c_T(r-1).
\tag{19}
```

Here $`G(\phi_i(\xi/r))=0`$, and we decreased $`a`$ if necessary using the positive boundary derivative. On $`|u|=1+a`$, weak convergence away from the support also gives $`h_i/n\to G\circ\phi_i>0`$ uniformly. Hence all closed sublevels eventually lie inside the disjoint charts bounded by these circles, since every open component contains a zero.

Let $`R`$ be the largest coordinate modulus in the closed sublevel. As before $`1\lt R\lt1+a`$. Apply (6) to $`P\circ\phi_i`$ separately in each component. On radius $`1/R`$ it gives $`h_i\ge-M\log7`$, and (19) at a maximizer gives $`R-1\le C_T M/n`$. Since $`|u-v|\ge1-\rho`$ for $`|u|\le\rho\lt1`$, the second use of (6) yields

```math
h_i(u)\ge-C_{T,\rho}M^2/n\qquad (|u|\le\rho).
\tag{20}
```

### Moving the integrals off the zeros

We need (17) on an interior circle where (20) applies. For each of the finitely many analytic angular densities $`b`$ in (17), set

```math
b_\rho(t)=\sum_{l\in\mathbb Z}\rho^{-|l|}\widehat b(l)e^{ilt}.
```

A real-analytic periodic function extends to a complex strip by compactness, so its Fourier coefficients decay exponentially. Thus for $`\rho`$ sufficiently close to one these series converge uniformly and $`b_\rho\to b`$ uniformly. Fix one such $`\rho\lt1`$ for which the modified densities of $`\omega`$ are still bounded below by a positive constant.

Inside the disk, $`h_i`$ is the Poisson extension of its integrable boundary function. This follows from the logarithmic series in Section 3 for each boundary zero and harmonicity across the circle for (18). The Poisson multiplier $`\rho^{|l|}`$ therefore gives

```math
\int h_i(e^{it})b(t)\,d\lambda(t)
=\int h_i(\rho e^{it})b_\rho(t)\,d\lambda(t).
\tag{21}
```

By (20) the negative parts on the interior circles have total integral $`O_T(M^2/n)`$. With the modified equilibrium densities the signed integral summed over the circles is zero by (17) and (21). Their positive lower and finite upper bounds therefore give the same estimate for the unweighted positive parts. The modified densities of $`\nu_j`$ are bounded, so the second identity of (17) proves (13). Since $`k_j`$ is integral, $`\kappa_n\le C_T M^2/n`$. Equation (2) gives the lower bound of (14).

## 6. Construction on several curves and the all-degree examples

### A positive margin off one short arc

The construction uses (15)–(16) to prescribe the boundary potential. Use the function $`B_\delta`$ of (9) in the first coordinate and set it to zero on the other curves. Put

```math
\delta=D/\sqrt n,\qquad
H=A\left(1-\frac{B_\delta}{\int_T B_\delta\,d\omega}\right).
\tag{22}
```

Here $`A>0`$ will be fixed large in terms of $`T`$, then $`D`$ large in terms of $`A,T`$, and then $`n`$ sufficiently large. The denominator lies between fixed positive constants by the bounds on $`b_1`$. For the corresponding harmonic extensions, $`V(\infty)=0`$ by (16).

In fixed collars on both sides of the circles the coordinate gradients of $`V`$ have norm $`O_T(A/\delta^2)`$. For the interiors this follows from (9) and the differentiated Poisson series. For the exterior subtract the reflected interior extension as in Section 4. The difference vanishes on the circle and has modulus $`O_T(A/\delta)`$ by the maximum principle applied to the two extensions. Odd reflection and the interior gradient estimate for harmonic functions give the same $`O_T(A/\delta)`$ bound for its gradient on a smaller fixed collar. The reflected term itself has gradient $`O_T(A/\delta^2)`$. This proves the assertion, including the one-sided bounds on the circle.

By (15), $`n\omega+\nu_H`$ has angular density $`nb_i+O_T(An/D^2)`$ on each curve. Choose $`D`$ large enough that the error is at most half the minimum of $`nb_i`$ over all curves. The total mass is $`n`$. Round the individual masses down or up to integers with sum $`n`$, possible by rounding up as many nonintegral masses as the sum of their fractional parts. Add the corresponding constants of modulus at most one to the angular densities. The resulting measure $`\mu`$ has integer masses on the curves, densities between $`c_T n`$ and $`C_T n`$, and

```math
U_\mu=nG+V+O_T(1)
\tag{23}
```

throughout the collars. Indeed the correction uses at most one unit of uniform angular measure on each curve. Its potential is bounded there by (18) and the bounded circular average $`\int\log|u-e^{it}|\,d\lambda=\log\max(1,|u|)`$. The density bounds and the error constant in (23) are independent of $`A,D`$ once the preceding condition on $`A/D^2`$ holds.

### Discretization and separation

Use mass-one arcs on each curve and their mean angles as in Section 3. For every node $`v=e^{it_0}`$ on the $`i`$-th coordinate circle put a zero at $`\phi_i(v)`$. Arc lengths lie between $`c_T/n`$ and $`C_T/n`$. Each mean lies at least $`c_T/n`$ from either endpoint by the upper bound for the density. Fix $`\eta>0`$ small in terms of those bounds so that the coordinate disks of radius $`\eta/n`$ around the nodes are disjoint within each chart. Their images are disjoint also across charts. On $`|u-v|=\eta/n`$ we have

```math
\log|P(\phi_i(u))|\ge U_\mu(\phi_i(u))-C_T.
\tag{24}
```

For the kernels in (18) the first angular derivatives are bounded, and the arc lengths sum to $`2\pi s`$. For the circular logarithm of the node's own arc the loss is at most $`\log(1+C_T/\eta)`$. On an arc at cyclic index distance $`l\ge1`$, the angular distance from $`t_0`$ is at least $`c_T l/n`$ by the initial endpoint distance and the intervening whole arcs in either direction. Thus $`|u-e^{it}|\ge c'_T l/n`$ there for sufficiently small fixed $`\eta`$. As in (12), the second derivative bound $`C_T n^2/l^2`$ and cancellation at the mean give cost $`O_T(l^{-2})`$, with at most two arcs per distance. This proves (24) with no dependence on $`A,D`$.

At every node outside the exceptional arc of the first circle we have $`V(\phi_i(v))=A`$. The gradient estimate bounds its drop on the small circle by $`C_T A\eta/D^2`$, using continuity across the boundary. Since $`G\ge0`$, (23)–(24) give

```math
\log|P(\phi_i(u))|\ge A-C_T-C'_T A\eta/D^2\qquad (|u-v|=\eta/n).
```

Choose $`A`$ larger than twice the fixed error and then $`D`$ large enough for both the density condition and strict positivity here. Each of these nodes yields a separate closed component. Only $`O_T(1+n\delta)=O_T(\sqrt n)`$ nodes lie on the exceptional arc. This proves the upper bound of (14), enlarging the constant to include the finitely many small degrees.

### Degrees with a large deficit

For $`s\ge2`$, $`0\lt p_1\lt1`$. Two consecutive values of $`\mathop{\mathrm{dist}}(np_1,\mathbb Z)`$ cannot both be smaller than half of $`\mathop{\mathrm{dist}}(p_1,\mathbb Z)`$, by the triangle inequality modulo one. Thus a set of lower density at least $`1/2`$ has $`\kappa_n`$ bounded away from zero. Equation (14) gives the claimed order on that set.

For the all-degree assertion, Totik's proof of Theorem 1.3, <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=11> and <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=12>, already supplies $`d+1`$ disjoint circles with $`\kappa_n\ge c_d n^{-1/d}`$ for every $`n`$. A dilation makes capacity one and preserves equilibrium masses, since it adds the same constant to every probability's energy. Applying (14) gives

```math
\Delta_n^\star(T)\ge c'_d n^{1/2-1/(2d)}-1.
\tag{25}
```

Taking $`d\ge2`$ with $`1/(2d)\lt\epsilon`$ proves the final assertion of Theorem 2.

For completeness we give explicit weights and level curves that also yield (25). Set

```math
\beta=2^{1/(d+1)},\quad p_j=\beta^j/(4d)\quad(1\le j\le d),\qquad
p_{d+1}=1-\sum_{j=1}^d p_j>0.
```

For integers $`b_j`$ nearest to $`np_j`$, pigeonhole the sums $`\sum_{j=1}^d t_j b_j`$ modulo $`n`$ with $`0\le t_j\le\lfloor n^{1/d}\rfloor`$ integral. There are more than $`n`$ choices. Subtracting two gives integers $`q_j`$, not all zero, with $`|q_j|\le n^{1/d}`$ and $`\sum q_j b_j=nh`$ for an integer $`h=O_d(n^{1/d})`$. The algebraic integer $`\sum q_j\beta^j-4dh`$ is nonzero by Eisenstein's criterion for $`X^{d+1}-2`$. Its norm from $`\mathbb Q(\beta)`$ to $`\mathbb Q`$ has absolute value at least one. Its images under the other $`d`$ field embeddings, counted with multiplicity, have modulus $`O_d(n^{1/d})`$. Hence

```math
c_d/n\le\left|\sum_{j=1}^d q_j p_j-h\right|
\le d n^{1/d-1}\max_{j\le d}|np_j-b_j|.
```

This gives the required lower bound on $`\kappa_n`$.

To realize the weights, put $`a_j=jL`$ for a sufficiently large fixed $`L`$ and let $`T`$ be the zero level of

```math
g(z)=\sum_{j=1}^{d+1}p_j\log|z-a_j|.
```

Outside the open unit disks about the centers, $`g>0`$. In each disk the outward radial derivative about its center is at least $`p_j/r-1/(L-1)>0`$ for $`0\lt r\le1`$. Thus each ray from that center meets the zero level once within the disk, giving a regular real-analytic Jordan curve by the implicit function theorem. In the exterior $`g`$ is the Green function, and $`g(z)-\log|z|\to0`$ at infinity gives capacity one. Its outward flux from the $`j`$-th oval is $`2\pi p_j`$ by the logarithmic singularity inside. By (15) applied to the Green function extended by zero, the equilibrium mass there is $`p_j`$. This completes the construction.
