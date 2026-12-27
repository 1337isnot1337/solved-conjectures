# The probability of missing a sparse pattern

**OpenAI Codex and Cinna Davis, 27 December 2026**

Research for Erdős 120, <https://www.erdosproblems.com/120>, and <https://github.com/1337isnot1337/solved-conjectures/issues/532>.

For an infinite set of real numbers, does some positive-measure set miss at least one point of every translated positive dilate? One obstruction to a universal pattern is a family of sets of arbitrarily small length meeting every copy with translation in $`[0,1]`$ and dilation in $`[1,2]`$. The quantitative issue is how cheaply finite parts of a pattern can be hit. See also Chlebík, <https://arxiv.org/pdf/1512.05607#page=12>.

## Result

Use normalized length on the circle $`\mathbb T=\mathbb R/\mathbb Z`$. Let $`x`$ be uniform on the circle and $`t`$ independently uniform on $`[1,2]`$. For a set $`I`$ of $`m`$ indices and a measurable set $`G`$ of length $`p`$, write

```math
 f=1_G,\qquad Z=\sum_{i\in I} f(x+a_i t),\qquad
 H(x)=\int_1^2 \sum_{i\in I} f(x+a_i v)\,dv .
```

**Theorem.** Given any positive upper bounds $`c_i`$, there is a decreasing sequence of rationals $`0\lt a_i\lt c_i`$ tending to zero such that for all choices of $`I,G`$ with $`mp\le\log m`$ and all $`0\le z\le1`$,

```math
 \left|\mathbb E z^Z-\int_{\mathbb T} e^{-(1-z)H(x)}\,dx\right|
 \le C m^{-1/1000}.
 \tag{1}
```

Use $`0^0=1`$. In particular the probability of missing $`G`$ is at least $`e^{-mp}-Cm^{-1/1000}`$ by Jensen's inequality. This last bound also holds in $`[0,1]\times[1,2]`$ with $`G\subset\mathbb R`$, by reducing $`G`$ modulo one. In this note $`C`$ denotes an absolute constant which may change between occurrences. Logarithms without subscripts are natural.

Thus hitting almost every copy costs at least

```math
 \frac{\log m}{1000m}-O(1/m).
```

More generally, for any fixed $`0\lt\alpha\lt1/1000`$, the least length needed to miss a proportion at most $`m^{-\alpha}`$ on the circle is $`(\alpha+o(1))\log m/m`$. Indeed, for the upper bound divide the circle into sufficiently short equal cells and select each independently with probability $`(\alpha\log m+2)/m`$. For every fixed pair of parameters the tested cells are distinct, since the shifts have a positive minimum circular separation for this finite list. The expected proportion missed is at most $`e^{-2}m^{-\alpha}`$. Markov's inequality and concentration of the total length as the mesh tends to zero give the assertion.

The earlier papers at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-similarity/COVER.md> and <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-similarity/JUMPS.md> give a constant larger than two in front of $`1/m`$. We use the triangle inequality for frequencies and two maximal estimates from the first paper. The logarithmic bound still tends to zero. It leaves the infinite question open.

## 1. Smoothing the dilation

Take $`m`$ sufficiently large, $`p>0`$, and set

```math
 R=m^{1/1000},\qquad U=R^{-1},\qquad q=1-z.
```

We may assume $`R^{-1}\le z\le1`$. Changing $`z`$ within $`[0,R^{-1}]`$ changes $`z^Z`$ by at most $`R^{-1}`$ and the exponential by at most $`C/R`$, uniformly for $`H\ge0`$. We can also omit all indices at most $`\sqrt m`$, at cost $`O(\sqrt m\,p)`$ on both sides of (1), by the union bound and integration. Keep the original $`m`$ throughout. All sums over labels now refer to the remaining selected indices.

Let $`P_r`$ be convolution with a normal density of standard deviation $`r`$, periodized on the circle. For a real Brownian motion $`B_s`$ independent of $`x,t`$, put

```math
 t_s=t+B_s,\qquad u=\sqrt{U^2-s},\qquad
 y_i=x+a_i t_s,\quad r_i=a_i u,\qquad 0\le s\le U^2 .
```

We use $`u`$ as a decreasing time parameter. Put

```math
 g_r=\log(1-qP_r f),\quad b_r=r\partial_x g_r,\quad
 M_s=\prod_i(1-qP_{r_i}f(y_i)).
```

Each factor is a bounded continuous martingale, the conditional expectation of its terminal value. By the heat equation its Brownian coefficient divided by the factor is $`b_{r_i}(y_i)/u`$. By the product rule,

```math
 M_s\exp(-D_s)\quad\text{is a local martingale},\qquad
 D_s=2\sum_{i>j}\int_{\sqrt{U^2-s}}^U b_{r_i}(y_i)b_{r_j}(y_j)\,\frac{du}u .
 \tag{2}
```

In the integral the time is $`U^2-u^2`$. We will prove

```math
 \Pr\left(\sup_s |D_s|>R^{-1}\right)\le C/R .
 \tag{3}
```

The estimates below give absolute integrability of the drift for a fixed finite list. The endpoint also follows by martingale convergence, since each factor tends almost surely to $`1-qf(x+a_i t_{U^2})`$. Equivalently one may first do the stochastic calculations short of $`U^2`$ and take a limit. Stopping when $`|D_s|`$ reaches $`2/R`$ gives a bounded martingale. Hence (3) implies $`|\mathbb E M_{U^2}-\mathbb E M_0|\le C/R`$. Replacing the terminal time density by the uniform density on $`[1,2]`$ costs $`O(U)`$ in total variation by averaging translations.

To estimate $`M_0`$ write $`F_i=P_{a_i U} f(x+a_i t)`$ and let $`\mathcal M`$ denote the uncentered Hardy–Littlewood maximal operator on the circle. We have $`\max_i F_i\le C R\mathcal M f(x)`$ by summing the Gaussian tails. Except on a set of length $`O(1/R)`$ this is at most $`C R^2 p=o(1)`$. Since $`\int\sum_i F_i\le mp`$, expanding the logarithm shows that replacing $`M_0`$ by $`\exp(-q\sum_i F_i)`$ costs $`O(1/R)`$ in mean. Our slopes will satisfy $`a_{i+1}\le a_i/2`$. For fixed $`t\in[1,2]`$ the Fourier multiplier for the difference between $`F_i`$ and $`\int_1^2 f(x+a_i v)\,dv`$ is zero at zero and bounded by

```math
 C R\min(a_i|\xi|,1/(a_i|\xi|))
```

elsewhere. Sum the geometric bounds and apply Plancherel to get $`\|\sum F_i-H\|_2\le CR\sqrt p`$. This proves (1) once we have (3).

## 2. Frequency bounds for the logarithm

Here and below write $`\|\cdot\|_2`$ for the spatial norm unless other variables are specified. We need

```math
 \|b_r\|_\infty\le CR,\qquad
 \int_0^\infty\left(\|b_r\|_2^2+\|r\partial_x b_r\|_2^2+
 \|r\partial_r b_r\|_2^2\right)\frac{dr}r\le C R^4 p .
 \tag{4}
```

These follow by differentiation. Each term contains a positive-order Gaussian derivative scaled by the matching power of $`r`$, times bounded factors and at most two powers of $`(1-qP_rf)^{-1}`$. A scaled derivative has bounded supremum norm and integrated squared norm $`O(p)`$ by Plancherel. Use $`\partial_rP_r=r\partial_x^2P_r`$ for radius derivatives.

We also need the following bound for the disjoint dyadic Fourier bands $`\Delta_n`$ with $`2^n\le|\xi|\lt2^{n+1}`$, $`n\ge0`$. For every integer $`h`$,

```math
 \sum_{n\ge0}\int_{2^{h-n}}^{2^{h-n+1}}
        \|\Delta_n b_r\|_2^2\,\frac{dr}r\le C R^4 p\, 2^{-2|h|}.
 \tag{5}
```

For $`h\ge0`$ use the spatial derivative in (4). We give details for $`h\lt0`$.

First,

```math
 \left\|\int_0^\infty b_r^2\,\frac{dr}r\right\|_2\le C R^2\sqrt p.
 \tag{6}
```

Indeed $`|b_r|\le R|v_r|`$ with $`v_r=r\partial_x P_r f`$. For $`r\le1`$ the function $`\int_0^r v_s^2 ds/s`$ has bounded average on every interval of length $`r`$. To see this, use

```math
 2\int_0^r P_{\sqrt{r^2-s^2}}v_s^2\,\frac{ds}s
 =P_r(f^2)-(P_r f)^2
```

by differentiation, the Gaussian lower bound up to $`s=r/2`$ and the supremum bound for $`v_s`$ thereafter. Also $`v_r^2\le 2 P_{r/\sqrt2}v_{r/\sqrt2}^2`$ by Jensen. Therefore the integral in space of $`v_r^2\int_0^r v_s^2 ds/s`$ is bounded by $`C\|v_{r/\sqrt2}\|_2^2`$, using the preceding interval estimate and Gaussian decay. Integrate in $`r`$ to bound the square of the norm for radii up to one. Larger radii cost $`O(p)`$ in squared norm by exponential decay of the Gaussian multipliers. This proves (6).

We recall a simple maximal estimate for frequency bands. If $`w_n`$ are supported in dyadic frequency annuli, one per scale, then

```math
 \left\|\sup_j\left|\sum_{n\le j} w_n\right|\right\|_2
 \le C\left(\sum_n\|w_n\|_2^2\right)^{1/2}.
 \tag{7}
```

Smooth low-frequency truncation of $`\sum_n w_n`$ is controlled by $`C\mathcal M(\sum_n w_n)`$, since its convolution kernel has rapid decay at the matching scale. The difference involves only boundedly many adjacent annuli and is bounded in maximal $`L^2`$ norm by summing their squared norms. This argument works also for annuli of variable width separated successively by at least a factor of four, using a smooth cutoff in the gap. All these estimates follow first for finite sums, then by a limit.

Fix $`1\le\tau\le2`$ and $`r_n=\tau 2^{h-n}`$. Since $`\partial_r g_r=r\partial_x^2 g_r+b_r^2/r`$, we have

```math
 \Delta_n g_{r_n}
 =P_{r_n}\Delta_n g_0+
 \int_0^{r_n} P_{\sqrt{r_n^2-s^2}}\Delta_n(b_s^2)\,\frac{ds}s .
```

Here $`g_0=(\log z) f`$. The first term costs at most $`R^2p`$ in summed squared norm. For the second, pair against any finite list $`w_n=\Delta_n w_n`$ of summed squared norm one. At each $`s`$ the function paired with $`b_s^2`$ is

```math
 \sum_{n:r_n\ge s} P_{\sqrt{r_n^2-s^2}}w_n .
```

Replacing the operators by $`P_{r_n}`$ gives a maximal $`L^2`$ bound by (7). The pointwise error per summand is at most $`C(s2^n)^2\mathcal M w_n`$. Indeed after inserting a smooth cutoff to an enlarged annulus, the difference of the multipliers in the rescaled frequency variable has derivatives up to order two bounded by $`C(s2^n)^2`$, since $`s2^n\le r_n2^n\le2`$. Fourier inversion and periodization give the maximal bound. The coefficients are geometric with bounded sum, so the supremum of the total error has bounded $`L^2`$ norm by the maximal inequality and square summation. Pairing with (6) gives

```math
 \sum_n\|\Delta_n g_{r_n}\|_2^2\le C R^4p .
```

Now $`b_r=r\partial_x g_r`$. Integrate in $`\tau`$ to get (5).

### Truncation

Let $`k=\lceil 10\log_2(m+1)\rceil`$. Smoothly truncate $`b_r`$ to

```math
 2^{-k-1}\le r|\xi|\le 2^{k+1}
```

with multiplier one on the band from $`2^{-k}`$ to $`2^k`$. Use the difference of two dilates of a fixed smooth cutoff and write the result as $`d_r`$. The zero coefficient of $`b_r`$ vanishes. By (5),

```math
 \int_0^\infty\|b_r-d_r\|_2^2\,\frac{dr}r
 \le C R^4 p\,2^{-2k}.
 \tag{8}
```

The bounds (4) also hold for $`d_r`$ by the uniform kernel bound and differentiation of the multipliers. By Cauchy–Schwarz in space and time, replacing any portion of each of the integrals in (2) by the corresponding product of truncated factors costs at most $`C m^2 R^4 p\,2^{-k}`$ in mean absolute error, even for the supremum of the partial integrals.

## 3. Choosing the scales

Choose the slopes to have multiplicatively independent positive differences $`|a_i-a_j|`$ over all unordered pairs. Use the rational construction of Section 4 of COVER.md. At each step it permits an arbitrarily small next term. Briefly, choose a fresh prime per old term, avoiding all old numerators and denominators of terms and differences. Choose a large denominator coprime to these primes and a bounded positive numerator by the Chinese remainder theorem, making the new rational congruent to each old term plus its fresh prime modulo the square of that prime. The corresponding new difference has valuation one there, while every other difference so far has valuation zero.

Write $`D_i=\lfloor-\log_2 a_i\rfloor`$. Require $`a_1\lt1/16`$, $`D_{i+1}>10 D_i`$ and $`D_{i+1}-D_i>i^2`$. We will choose a small number $`u_l\in(0,1)`$ after choosing $`a_l`$, with $`a_{l+1}\lt a_l u_l/100`$ and $`u_{l+1}\lt a_l u_l/100`$. We also require $`u_l\le 2^{-l}`$. Further upper bounds on $`u_l`$ appear below and depend only on the first $`l`$ slopes and $`l`$.

A label $`i`$ is active for $`u\le u_i`$. At stage $`l`$, meaning $`u_{l+1}\lt u\le u_l`$, the active labels have indices at most $`l`$. We always intersect with $`0\lt u\le U`$. The physical radii of the active labels at stage $`l`$ are in

```math
 [a_l u_{l+1},a_1 u_l].
 \tag{9}
```

The dyadic radius bins that meet these intervals have bounded overlap as $`l`$ varies, since stages two apart have a factor of at least 100 between them. For inactive labels the radius intervals $`[a_i u_i,a_i]`$ are disjoint.

Let $`S_0,S_1`$ denote the sums of $`b_{r_i}(y_i)`$ over inactive and active labels respectively. We have

```math
 \mathbb E\int_0^U |S_0|^2\,\frac{du}u\le C R^4p,\qquad
 \mathbb E\int_0^U |S_1|^2\,\frac{du}u\le C R^4mp .
 \tag{10}
```

Indeed at fixed $`u`$ and fixed Brownian path, split each summand into the bands in (5) by the value $`h=\lfloor\log_2 r_i\rfloor+n`$. For fixed $`h`$ different labels have disjoint frequency bands. After integrating, the contribution is bounded by (5) times the overlap of the radius intervals, at most one for inactive labels and at most $`m`$ for all labels. Sum the square roots over $`h`$. This proves (10).

Consequently terms in (2) with at least one inactive label have maximal absolute partial integral of mean at most $`C R^4\sqrt m\,p`$. Use $`S_0S_1`$ and half the difference of $`S_0^2`$ and its diagonal, bounding the latter diagonal by disjointness and (4). It remains to bound the drift of the active labels with $`d_r`$ in place of $`b_r`$.

## 4. A discrete inequality

At stage $`l`$ take a small logarithmic mesh $`\delta_l>0`$, depending only on the first $`l`$ slopes. Put

```math
 L_{ij}=\left\lfloor\frac{\log |a_i-a_j|}{\delta_l}\right\rfloor .
```

For all nonnegative sequences $`A,B,C_1`$ on the integers we can ensure

```math
 \sum_{i,j,h\ \mathrm{distinct}\le l}\sum_{n\in\mathbb Z}
 A(n+L_{jh}) B(n+L_{hi}) C_1(n+L_{ij})
 \le C\|A\|_2\|B\|_2\|C_1\|_2.
 \tag{11}
```

Adding bounded integer offsets to each argument, chosen arbitrarily from a fixed bounded list, is permitted at the cost of an absolute factor, by summing over the possible offsets.

Here are details of the discretization. Normalize the three norms to one. Discard entries smaller than $`(l+1)^{-4}`$ at cost at most three in the sum, by Cauchy–Schwarz on the other two entries. The combined remaining support has size at most $`N=3(l+1)^8`$. Make the mesh small enough that there is no nonzero integer relation of coefficient sum in absolute values at most $`10N`$ among the $`L_{ij}`$ for unordered pairs. This follows from rational independence of the unrounded logarithms and finiteness of this list of possible relations.

Join support points differing by $`L_{ij}-L_{uv}`$, labeling the directed jump by $`e_{ij}-e_{uv}`$ in the free integer lattice on unordered pairs. Each connected component lifts injectively to this lattice. Assign a vertex the origin and follow paths, since every simple cycle has zero sum of jumps by the choice of the mesh. The linear map sending $`e_{ij}`$ to $`L_{ij}`$ recovers the original positions up to translation. Every contributing triple now lifts to three formal shifts of a common point. For each fixed ordered triple of labels distinct base integers in the component give distinct lifted base points.

On the free lattice the bound is the same trace inequality as (2) in COVER.md. To recall it, partition the labels randomly into three classes and keep $`i,j,h`$ in the first, second and third respectively. It suffices to prove the bound for each partition and multiply by 27. Freeze unused coordinates. Group the three sets of cross-class coordinates as $`u,v,w`$, so the respective shifts affect only $`u`$, only $`v`$ and only $`w`$. At fixed $`u,v,w`$, sum over labels by

```math
 \sum_{i,j,h} X_{jh}Y_{hi} Z_{ij}
 \le \|X\|_2\|Y\|_2\|Z\|_2
```

for the entrywise Euclidean norms, by Cauchy–Schwarz. Since all the shifts in each of these three matrices are distinct, bound the first norm by the full $`u`$-line norm of $`A`$, a function of $`v,w`$, and likewise cyclically. Sum in $`u,v,w`$ by the very same inequality. Sum over frozen coordinates and connected components using Hölder and $`\ell^3\le\ell^2`$ for norms. This proves (11).

## 5. Spatial localization

Write $`W(t)`$ for a fixed nonnegative majorant of the densities of $`t_s`$ for $`0\le s\le U^2\le1`$, with compact Fourier support and $`W(t)\le C(1+|t|)^{-12}`$. For example use a sufficiently large multiple of the sum of the twelfth powers of $`\sin(\pi t)/(\pi t)`$ and its translate by $`1/2`$. The sum is bounded below by a positive multiple of $`(1+|t|)^{-12}`$, and the densities have uniformly Gaussian tails.

For $`n\in\mathbb Z`$ let $`J_n=[2^{-n-1},2^{-n}]`$ and put

```math
 E_n(y)=\sup_{r\in J_n}|d_r(y)|^2 .
```

For $`l`$ fixed, separate the nonzero Fourier modes into bands

```math
 B_{l,b}=\{\xi\ne0:b\delta_l\le\log|\xi|\lt(b+1)\delta_l\},
 \qquad b\in\mathbb Z .
```

Write $`\Pi_{l,b}`$ for the associated Fourier projection. For $`s=1,2`$ let

```math
 F^{s}_{l,b,n}(y)=\sup_{r\in J_n}|\Pi_{l,b}(d_r^s)(y)|
```

when $`J_n`$ meets (9), and put this function equal to zero otherwise. Here $`s`$ denotes a power, independent of Brownian time. Define

```math
 V=\sum_n E_n+\sum_{l,b,n,s}(F^{s}_{l,b,n})^2,\qquad
 P=R^8p,\qquad K=\{x:\mathcal M V(x)\le P\}.
 \tag{12}
```

We have $`\int V\le C R^6 p`$ and $`|K^c|\le C/R^2`$. In fact the squared supremum on each bin is bounded by a constant times the integral of the squared function and its squared derivative in $`\log r`$ on that bin. Sum by Plancherel, using bounded overlap in (9) and (4) for $`d_r`$. Squaring $`d_r`$ before projecting costs at most an extra factor $`CR^2`$ because of its supremum bound. The assertion follows by the weak maximal estimate.

Divide each component of the open set $`K^c`$ into intervals obtained by halving its two halves successively towards the endpoints. Thus each interval has length equal to its distance from $`K`$. On each such interval replace $`E_n`$ by its average, denoted by $`E'_n`$. Replace each $`F`$ on the same intervals by the $`2/3`$ power of the average of $`F^{3/2}`$, denoted by $`F'`$. Leave the functions unchanged on $`K`$. Then

```math
 \sum_n E'_n+\sum (F')^2\le 2P
 \quad\text{almost everywhere}.
 \tag{13}
```

Indeed extend a replacement interval to the nearer endpoint in $`K`$ to bound the average of $`V`$ by $`2P`$. On $`K`$ use differentiation. On any interval meeting $`K`$, the original integrals of $`E_n`$ and $`F^{3/2}`$ are bounded by the integrals of $`E'_n`$ and $`(F')^{3/2}`$ on the interval enlarged by a factor of three about its midpoint. Every replacement interval it meets has length at most its own. Work periodically on the real line.

Let $`\rho_l`$ be one on $`K`$, decreasing linearly in the distance to $`K`$ to zero at distance $`a_l`$ and zero beyond. Let $`\psi_l`$ be a real trigonometric polynomial with

```math
 \|\rho_l-\psi_l\|_\infty\le\epsilon_l,\qquad
 \epsilon_l=2^{-l}a_l,\qquad
 \deg\psi_l\le N_l.
 \tag{14}
```

Here $`N_l`$ can be fixed before $`u_l`$, independently of the actual set $`K`$, since the Lipschitz constant is at most $`1/a_l`$ and we may use Fejér convolution.

Use $`d_i=d_{a_i u}(x+a_i t)`$ in integrals with variables $`x,t,u`$. For brevity let $`\int_l`$ mean integration against

```math
 1_{\{u_{l+1}\lt u\le u_l,\ u\le U\}}\,
 \frac{du}u\,dx\,W(t)\,dt
```

on the circle in $`x`$ and the real line in $`t`$. We prove in Sections 6 and 7 that

```math
 \sum_l\sum_{i\le l}\int_l
  \psi_l(x)^2 d_i^2\left(\sum_{j\lt i}d_j\right)^2
 \le C\big(m^{4/5}P^2+P^{3/2}+m^{-10}\big).
 \tag{15}
```

Only stages $`l>\sqrt m`$ can contribute. This permits errors decreasing exponentially in $`l`$. The polynomial is used for the frequency support of the weight. Its close approximation to $`\rho_l`$ is used to estimate integrals in space.

## 6. Pairs in (15)

Write $`A_h`$ for spatial averaging on $`[-h,h]`$. We can use $`\rho_l^2`$ instead of $`\psi_l^2`$ for the diagonal terms $`d_i^2d_j^2`$. For each pair the error is bounded by $`C\epsilon_l R^6p`$ by (4) and the supremum bound. These costs sum to less than $`m^{-10}`$ for large $`m`$.

For the positive integrals it suffices to work with $`t`$ uniform on $`[-T,T]`$ for arbitrary $`T\ge2`$, with uniform bounds. Indeed $`W(t)dt`$ is dominated by a summable positive combination of these laws for dyadic $`T`$. When $`a_i u\in J_n`$ and $`a_j u\in J_v`$, $`j\lt i\le l`$, we have

```math
 \int \rho_l^2 d_i^2d_j^2\,dx\,\frac{1_{[-T,T]}(t)\,dt}{2T}
 \le C\int (A_{cT a_i}E'_n)(A_{cT a_j}E'_v)\,dx
 \tag{16}
```

for a fixed absolute $`c`$. To see this, partition the lifted $`x`$ line into cells of length $`T a_i`$. Use normalized averages on each cell. The two arguments have joint density bounded by $`C/(T^2a_i a_j)`$, by the determinant $`a_j-a_i\ge a_j/2`$. Their ranges lie in intervals of lengths $`C T a_i,C T a_j`$ containing the cell. If the cell contributes, both intervals can be made to meet $`K`$ by this constant enlargement, since $`a_l\le a_i`$. Apply the replacements of Section 5. The resulting averages are bounded by the two centered averages on the right at every point of the cell, with $`c`$ large enough. Sum over cells, using periodicity or taking the limit over a growing number of whole periods.

In (16) one may increase **both** radii to $`2cT a_j`$ at constant cost in the integral. Indeed the convolution of the two original uniform kernels is supported in $`[-2cT a_j,2cT a_j]`$ and bounded by $`1/(2cT a_j)`$. It is dominated up to a constant by the convolution of the two enlarged kernels, also after periodization.

Write $`h_{j,v}=A_{2cT a_j} E'_v`$. The bin relation gives $`n=v+D_i-D_j+b`$ with $`|b|\le2`$. For fixed labels and $`v`$, the total logarithmic length in $`u`$ over all stages is at most $`\log 2`$. Thus for each of these five offsets we need to bound

```math
 \sum_j\int\sum_{i>j,v}h_{j,v}\,h_{j,v+D_i-D_j+b}\,dx .
 \tag{17}
```

We have $`\sum_v h_{j,v}\le 2P`$. Put $`\eta=m^{-2/5}`$. For fixed $`j`$ the shifts $`D_i-D_j+b`$ are distinct and any nonzero difference of two such shifts occurs at most once as an ordered difference. This follows directly from $`D_{i+1}>10D_i`$. At each $`x`$, restrict first to terms where both factors are at most $`\eta P`$. Write $`w_v=h_{j,v}1_{\{h_{j,v}\le\eta P\}}`$ and denote the set of shifts by $`S`$. Cauchy–Schwarz gives

```math
 \left(\sum_v w_v\sum_{a\in S} w_{v+a}\right)^2
 \le 2P\sum_v w_v\left(\sum_{a\in S} w_{v+a}\right)^2
 \le C\eta P^4 .
```

For the repeated shift use $`\sum_a w_{v+a}^2\le 2\eta P^2`$. For distinct shifts use $`w_v\le\eta P`$ and the unique difference property to count each ordered pair of other endpoints at most once.

Now consider $`h_{j,v}>\eta P`$. Bound this factor by $`2P`$ and move the averaging kernel from the other factor onto the indicator of this condition. The result is supported where $`\mathcal M E'_v>c_0\eta P`$ for an absolute $`c_0>0`$, by enlarging the averaging interval by a factor of two. At fixed $`v`$ the other endpoint indices are distinct over **all** $`j,i`$, since the differences $`D_i-D_j`$ are distinct. Summing their $`E'`$ values costs at most $`2P`$. Therefore the total cost is bounded by

```math
 C P^2\sum_v |\{\mathcal M E'_v>c_0\eta P\}|
 \le C P^2/\eta^2 ,
```

using the $`L^2`$ maximal theorem and (13). The case of a large second factor is identical after reversing the shifts. Thus (17) costs at most $`C(m\sqrt\eta+\eta^{-2})P^2=Cm^{4/5}P^2`$.

## 7. Triples in (15)

Take $`j\lt h\lt i\le l`$. Before taking absolute values, expand $`d_i^2,d_j,d_h`$ in the logarithmic bands of Section 5, retaining the zero frequency provisionally in the squared term. The frequencies are finite for each active stage. Integration in $`x,t`$ with $`\psi_l^2 W`$ eliminates every frequency triple except those satisfying

```math
 |\xi_i+\xi_j+\xi_h|\le 2N_l,\qquad
 |a_i\xi_i+a_j\xi_j+a_h\xi_h|\le C_W
 \tag{18}
```

for a fixed Fourier support bound $`C_W`$.

For large $`m`$ successive selected slopes after the omission have ratios exceeding $`2^{4k+20}`$, by the choice of $`D_i`$. Thus $`|\xi_h|\ge 100|\xi_j|`$ in these nonsquared bands. Also $`|\xi_j|\ge2^{-k-1}/(a_1u_l)`$. Require $`u_l`$ small enough that the latter bound exceeds $`100(N_l+1)`$ for $`k\le \lceil 10\log_2(l^2+1)\rceil`$. This excludes the zero mode of the squared term in (18).

Solving (18) gives

```math
 (\xi_i,\xi_j,\xi_h)=
 v(a_j-a_h,a_h-a_i,a_i-a_j)+O_l(1)
```

with error bounded solely in terms of the first $`l`$ slopes, $`N_l`$ and $`C_W`$. For example set $`v=\xi_i/(a_j-a_h)`$ and use the two equations for the others. Require $`u_l`$ still smaller so that in taking logarithms of the absolute values the errors are at most $`\delta_l`$. This is possible by the lower bounds just obtained, uniformly in the indicated range of $`k`$. It follows that for some integer $`n_0`$ all the surviving band indices are of the form

```math
 (b_i,b_j,b_h)=
 (n_0+L_{jh}, n_0+L_{hi}, n_0+L_{ij})+O(1)
 \tag{19}
```

with absolute bounded integer errors. These are the only triples of bands we retain.

### Returning to space

For a retained triple, replace $`\psi_l^2`$ by $`\rho_l^2`$ and take absolute values of the three projected functions. We bound the error of the replacement below. First use a uniform time in $`[-T,T]`$ as in Section 6. Put

```math
 \mathcal M_* A=(\mathcal M(|A|^{3/2}))^{2/3}.
```

Let $`n_i,n_j,n_h`$ be the radius bin indices. For each of the three slots put $`F=F^s_{l,b,n}`$ with its band, radius bin and power. Then the integral with $`\rho_l^2`$ is bounded by

```math
 C\int_{\mathbb T}\mathcal M_*F'_i\,
          \mathcal M_*F'_j\,\mathcal M_*F'_h .
 \tag{20}
```

Indeed take cells of length $`T a_h`$ in $`x`$. The ranges of the three arguments are covered by intervals containing the cell with lengths comparable respectively to $`T a_h,T a_j,T a_h`$, enlarged to meet $`K`$ on every contributing cell. Each pair has joint density bounded by a constant divided by the product of its two interval lengths, by the three determinants as in (16). Apply Hölder with exponents three to the three factors $`(F_iF_j)^{1/2},(F_jF_h)^{1/2},(F_hF_i)^{1/2}`$ evaluated at the indicated arguments. This gives the product of three normalized $`L^{3/2}`$ norms. Use the replacements of Section 5 before bounding by the maximal functions and summing the cells.

For fixed bands and labels integrate (20) in $`du/u`$ through this stage. The three bin indices are determined up to bounded shifts by $`\lfloor-\log_2 u\rfloor+D_i`$ and its analogues. The resulting sum of products is bounded pointwise, by Hölder and $`\ell^3\le\ell^2`$, by a constant times the product of the three functions

```math
 U^s_{l,b}(x)=
 \left(\sum_n (\mathcal M_* (F^s_{l,b,n})'(x))^2\right)^{1/2}.
```

Sum over the retained bands and labels by (19) and (11), then sum the stages using $`\ell^3\le\ell^2`$ again. The total is bounded by

```math
 C\int\left(\sum_{l,b,s}(U^s_{l,b})^2\right)^{3/2}
 \le C\int\left(\sum_{l,b,n,s}((F^s_{l,b,n})')^2\right)^{3/2}
 \le C P^{3/2}.
 \tag{21}
```

Here the first inequality is (4) of COVER.md, the vector-valued maximal inequality, and the last uses (13). The calculation is uniform in $`T`$.

For the error of replacing $`\psi_l^2`$ by $`\rho_l^2`$ use the original envelopes, without spatial localization. Under $`dx\,W(t)dt`$ any pair of arguments at stage $`l`$ has density at most $`C/a_l`$ on the two-torus. This follows by periodizing the density of the difference $`(a_i-a_j)t`$ and using the decay of $`W`$. Thus the integral of a product of three envelopes costs at most $`Ca_l^{-1/2}`$ times the product of their $`L^2`$ norms by Cauchy–Schwarz. Sum the radius bins, bands and labels as above, now with these numerical norms. The error for this stage is at most

```math
 C\epsilon_l a_l^{-1/2} \left(\int V\right)^{3/2}.
```

Summing for $`l>\sqrt m`$ costs less than $`m^{-10}`$ for large $`m`$. This completes (15).

## 8. Partial integrals of the drift

For each active $`i`$ at stage $`l`$ write

```math
 Q_i(x,u)=\psi_l(x)\,
 d_{a_i u}(x+a_i t_s)\sum_{j\lt i}d_{a_j u}(x+a_j t_s),
 \qquad s=U^2-u^2 ,
```

and put $`Q_i=0`$ when $`i`$ is inactive. Given any fixed path in the time variable, the Fourier support in $`x`$ lies in

```math
 \frac{2^{-k-3}}{a_i u}\le |\xi|\le \frac{2^{k+3}}{a_i u}.
```

This follows from the scale separation at the start of Section 7, the bandpass support of $`d_r`$ and the bound on $`N_l`$ there. In particular the lower frequency bound applies to the **product**, because the term at $`i`$ has much higher frequency than every other factor.

Consequently

```math
 \int\sup_{0<v\le U}
 \left|\int_v^U Q_i(x,u)\,\frac{du}u\right|^2 dx
 \le C(k+1)^2\int\int_0^U |Q_i(x,u)|^2\,\frac{du}u\,dx .
 \tag{22}
```

Group the integrals into dyadic $`u`$ bins and split their indices into $`2k+12`$ residue classes. Within each class successive annuli are separated by at least a factor of four. Apply (7) to the integrals over whole bins and use Cauchy–Schwarz over the residue classes. The supremum over the one unfinished bin is bounded by the square root of the sum of the squared integrals of $`|Q_i|`$ on individual bins. Use Cauchy–Schwarz in each bin. This proves (22), initially for finite truncations.

On $`K`$ the use of $`\psi_l`$ in place of one in these integrals costs at most $`C m^2 R^4p\sum_{l>\sqrt m}\epsilon_l`$ in mean absolute error over all pairs, by (4) and (14). Finally integrate (22) over the Brownian path and $`t`$. Its right side involves only the one-time densities majorized by $`W`$. By Cauchy–Schwarz over $`i`$ and (15),

```math
 \mathbb E\sup_{0<v\le U}
 \left|\sum_i\int_v^U Q_i(x,u)\,\frac{du}u\right|^2
 \le C m(k+1)^2\big(m^{4/5} P^2+P^{3/2}+m^{-10}\big) .
```

This is $`O(R^{-4})`$ since $`P=R^8 p`$, $`mp\le\log m`$ and $`R=m^{1/1000}`$. All the mean absolute errors from (8), (10) and (14) are $`O(R^{-3})`$. Markov's inequality and $`|K^c|\le C/R^2`$ prove (3), completing the proof.
