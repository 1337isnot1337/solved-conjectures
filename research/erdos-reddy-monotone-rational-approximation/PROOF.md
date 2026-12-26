# Rational approximation of reciprocals of monotone entire functions

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The question and two rates of approximation

Suppose that an entire function $`f`$ has a finite limit as $`x\to+\infty`$. Problem 9 of Erdős and Reddy asks whether there exist rational functions $`r_n`$ of degree at most $`n`$ such that for each $`\varepsilon>0`$ one has

```math
\left\|\frac1f-r_n\right\|_{[0,\infty)}
 \le \exp\left(-\frac{n}{(\log n)^{1+\varepsilon}}\right)
\tag{1}
```

for infinitely many $`n`$. See *Problems and results in rational approximation* (1976), p. 34, <https://static.renyi.hu/~p_erdos/1976-37.pdf#page=8>, and *Rational Approximation* (1976), p. 106, <https://static.renyi.hu/~p_erdos/1976-41.pdf#page=29>. Both displays concern the reciprocal. Problem 9 imposes no sign condition on the Taylor coefficients.

The answer is **no**, even when $`f`$ increases strictly from $`1`$ to $`2`$ on the positive ray and has the smallest possible order. Without a rate for the convergence to $`2`$, the errors can tend to zero arbitrarily slowly. In this increasing class, if $`2-f(x)=O(x^{-\alpha})`$ for $`\alpha>0`$ and $`\log M_f(r)=O(\sqrt r)`$, the error is at most of order $`n^{-1-2\alpha}`$. One such function attains this order at every large degree.

Write $`I=[0,\infty)`$, use the supremum norm on $`I`$ and put

```math
R_n(h)=\inf_{P,Q}\|h-P/Q\|_I,\qquad
\max(\deg P,\deg Q)\le n,\qquad Q(x)\ne0\quad(x\in I).
```

We allow complex coefficients and cancel common factors. For a bounded target a genuine pole on $`I`$ gives infinite error. For an entire function $`f`$ write $`M_f(r)=\max_{|z|=r}|f(z)|`$. Order $`\rho>0`$ and type $`\tau\in(0,\infty)`$ mean here that $`\limsup_{r\to\infty}r^{-\rho}\log M_f(r)=\tau`$, which in particular gives order $`\rho`$ in the usual sense. All logarithms without a base are natural.

**Theorem 1.** For every $`\tau>0`$ and every positive sequence $`\eta_n\to0`$ there is a real entire function $`f`$ of order $`1/2`$ and type $`\tau`$ with

```math
 f(0)=1,\qquad f'(x)>0\quad(x\in I),\qquad \lim_{x\to+\infty}f(x)=2,
```

such that for all sufficiently large $`n`$,

```math
 \min\{R_n(1/f),R_n(f),R_n(1/(3-f)),R_n(3-f)\}\ge\eta_n .
\tag{2}
```

All four errors tend to zero. Every entire function bounded on $`I`$ with $`\log^+ M_f(r)=o(\sqrt r)`$ is constant.

Taking $`\eta_n=1/(n+1)`$ gives a single counterexample to (1). For every fixed $`\varepsilon>0`$,

```math
\frac{n}{(\log n)^{1+\varepsilon}\log(n+1)}\longrightarrow\infty.
```

Thus (1) fails for all sufficiently large $`n`$, even if the approximants may depend on $`\varepsilon`$. The threshold may depend on $`\varepsilon`$.

**Theorem 2.** Fix $`\rho\ge1/2`$, $`\alpha>0`$ and an integer $`k\ge0`$. Suppose $`f`$ is real entire and

```math
 \log^+ M_f(r)=O(1+r^\rho),\qquad f(x)-L=O(x^{-\alpha})\quad(x\to+\infty).
\tag{3}
```

For $`k\ge1`$, assume that $`f^{(k)}`$ is everywhere nonnegative or everywhere nonpositive on some $`[x_0,\infty)`$. For $`k=0`$ there is no sign assumption. Then

```math
 R_n(f)=O(n^{-k-\alpha/\rho}),\qquad
 R_n(1/f)=O(n^{-k-\alpha/\rho})\quad\text{if }\inf_I|f|>0 .
\tag{4}
```

For each triple $`(\rho,\alpha,k)`$ and each $`\tau>0`$ there is a single example of order $`\rho`$ and type $`\tau`$ satisfying (3), with $`1\le f\le2`$ on $`I`$, for which

```math
 R_n(1/f)\asymp R_n(f)\asymp n^{-k-\alpha/\rho}.
\tag{5}
```

For $`k\ge1`$ we can take $`f(0)=1`$, $`2-f(x)\sim C_*x^{-\alpha}`$ with $`C_*>0`$, and

```math
 (-1)^{j-1} f^{(j)}(x)>0\quad (1\le j\le k,\ x\in I).
```

For the same $`k\ge1`$, the decreasing function $`3-f`$ also satisfies (5), with $`(-1)^j(3-f)^{(j)}>0`$ for $`0\le j\le k`$. For $`k=0`$ we can take $`f(x)-1\asymp x^{-\alpha}`$. Constants in the estimates may depend on the function and the fixed parameters. The symbol $`\asymp`$ means bounds in both directions by positive constant multiples for all sufficiently large arguments.

**Earlier examples.** Without monotonicity the negative answer follows by elementary alternation. For instance, $`f(x)=2+\sin(x)/x`$, continued at zero, gives alternating deviations of $`1/f`$ from $`1/2`$ of size at least $`c/n`$ at $`2n+2`$ consecutive points $`(j+1/2)\pi`$ starting with $`j=n`$. The real part of a degree $`n`$ rational function on the ray is rational of degree at most $`2n`$, by multiplication by the conjugate denominator. It cannot cross $`1/2`$ between every successive pair.

Even arbitrary slowness without monotonicity follows from J. M. Almira's construction in the proof of Theorem 2.4, <https://arxiv.org/pdf/1006.0413#page=3>. Substitution of $`t=1/(1+x)`$ in his $`e(1/t)\cos(2\pi/t)`$ gives an entire function of $`x`$ tending to zero. Adding a constant and taking reciprocals transfers the obstruction, as detailed in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-reddy-monotone-rational-approximation/REVIEW.md>.

E. P. Dolženko obtained arbitrarily slow rational approximation for nondecreasing absolutely continuous functions on a compact interval. See P. P. Petrushev and V. A. Popov, *Rational Approximation of Real Functions*, Theorem 11.3, <https://people.math.ethz.ch/~hiptmair/Seminars/RAP_22/PEP87.pdf#page=323>, and the attribution on <https://people.math.ethz.ch/~hiptmair/Seminars/RAP_22/PEP87.pdf#page=340>. A fractional linear change of variable gives a bounded monotone example on the ray. The additional requirements in Theorem 1 are that the function be entire with the stated order and type and have positive derivative throughout the ray.

P. Borwein constructed arbitrarily slow examples using smooth increasing functions with steep transitions, and explained how to obtain strict increase. See <https://www.cecm.sfu.ca/~pborwein/PAPERS/P1.pdf#page=2> and <https://www.cecm.sfu.ca/~pborwein/PAPERS/P1.pdf#page=3>. His functions grow without bound. In Theorem 1 we place summable increases at widely separated locations in the square-root variable. This gives an entire function with a finite limit and controls its growth in the plane. In Theorem 2 the sign condition instead bounds the variation of a derivative on each interval $`[T,2T]`$. We make no priority claim.

**Two reductions.** If $`h`$ is continuous on $`I`$ with a finite limit at infinity, then $`R_n(h)\to0`$. Use polynomial approximation on $`[0,1]`$ after the change $`t=x/(1+x)`$, filling in the endpoint by continuity. If $`0\lt m\le|h|\le M`$ and $`\|h-r\|_I\lt m/2`$, then $`r`$ has no zeros on $`I`$ and

```math
 \|1/h-1/r\|_I\le 2m^{-2}\|h-r\|_I .
\tag{6}
```

Apply this also to $`1/h`$ with lower bound $`1/M`$. Taking infima gives $`R_n(1/h)\asymp R_n(h)`$ for large $`n`$, with no need for best approximants to exist. Also $`R_n(3-h)=R_n(h)`$ and $`R_n(h(a\,\cdot))=R_n(h)`$ for $`a>0`$, by applying the transformations and their inverses. Dilation by $`a`$ multiplies type at order $`\rho`$ by $`a^\rho`$.

## 2. The degree needed to follow an increase

We use the logarithmic integral argument of D. J. Newman, Lemma 3, <https://doi.org/10.1307/MMJ/1028999029>, and A. A. Gonchar, direct proof of Corollary 2, p. 451, <https://www.mathnet.ru/eng/sm4100>. Summing the bounds for individual factors gives the following version with an absolute value inside the integral. For a nonzero rational function $`r`$ of degree at most $`n`$ and any real $`c`$,

```math
 \int_0^\infty
 \left|\log|r(c+t)|-\log|r(c-t)|\right|\,\frac{dt}{t}
 \le \pi^2 n .
\tag{7}
```

Indeed a zero or pole at distance $`s>0`$ from $`c`$ has distances from $`c\pm t`$ between $`|s-t|`$ and $`s+t`$. Its contribution is bounded in integral by

```math
 \int_0^\infty \log\frac{s+t}{|s-t|}\,\frac{dt}{t}
 =2\int_0^1\log\frac{1+v}{1-v}\,\frac{dv}{v}
 =4\sum_{\ell=0}^{\infty}\frac1{(2\ell+1)^2}
 =\frac{\pi^2}{2}.
```

The first equality uses scaling and inversion, the second the positive power series. The singularity at $`s`$ is integrable. A factor at $`c`$ contributes zero. There are at most $`2n`$ factors with multiplicity and the constant multiplier cancels. This proves (7), ignoring the finitely many exceptional values of $`t`$.

Let $`h:I\to[1/2,2]`$ be monotone in either direction. Suppose that for $`a>2`$ and $`0\lt d\le1`$,

```math
 |h((a+1)^2)-h((a-1)^2)|\ge d/4.
```

The interval in this display has center $`c=a^2+1`$ and radius $`2a`$. For $`2a\le t\le c`$, the points $`c-t,c+t`$ lie in $`I`$ and bracket that interval. If $`\|h-r\|_I\lt d/16`$, then $`0\lt |r|\lt3`$ there. Since $`\big||r|-h\big|\le|r-h|`$, the two moduli differ by at least $`d/8`$. Their logarithms therefore differ by at least $`d/24`$. Integration gives

```math
 \frac d{24}\log(a/2)
 \lt\frac d{24}\log\frac{a^2+1}{2a}\le\pi^2 n.
\tag{8}
```

Moving an increase of fixed size farther out on this scale forces the approximating degree to grow.

## 3. Entire functions at the least possible order

**A single increase.** Put $`S(z)=\sin(z)/z`$ with $`S(0)=1`$, and set

```math
 K(z)=[S(z+i)S(z-i)]^2 .
```

This even entire function is strictly positive on the real line, since the two factors there are nonzero conjugates. The sine bound outside a fixed disk and continuity inside give

```math
 |K(z)|\le C e^{4|\mathop{\mathrm{Im}} z|}(1+|z|)^{-4}.
```

For $`a>2`$ define the entire primitive $`G_a`$ by

```math
 G_a(0)=0,\qquad
 G_a'(z)=\frac{K(\sqrt z-a)+K(\sqrt z+a)}{2a}.
```

The numerator is even in $`\sqrt z`$, so its power series defines an entire function of $`z`$. The derivative is positive throughout $`I`$. Substituting $`x=u^2`$ gives the total increase

```math
 M_a=G_a(+\infty)
 =\int_0^\infty \frac{u}{a}\big(K(u-a)+K(u+a)\big)\,du .
```

The portion $`a\le u\le a+1`$ contributes at least $`m_0=\int_0^1 K(v)\,dv>0`$. Translating each summand gives $`M_a\le M_0=2\int_{\mathbb R}(1+|v|)K(v)\,dv\lt\infty`$. Thus $`H_a=G_a/M_a`$ increases from zero to one and rises by at least $`\kappa=m_0/M_0`$ between $`(a-1)^2`$ and $`(a+1)^2`$. Integrating on radii gives, uniformly in $`a`$,

```math
 |H_a(z)|\le C |z|e^{4\sqrt{|z|}}.
\tag{9}
```

**A single function for all degrees.** Set $`d_j=\kappa 2^{-j}`$ for $`j\ge1`$. First choose strictly increasing positive integers $`N_j`$ so that $`\eta_n\le d_j/16`$ for every $`n\ge N_j`$. Then choose increasing $`a_j>2`$ so large that

```math
 \log(a_j/2)>24\pi^2 N_{j+1}/d_j.
```

Define

```math
 f(z)=1+\sum_{j\ge1}2^{-j}H_{a_j}(z).
```

By (9) the series converges locally uniformly and $`\log M_f(r)\le4\sqrt r+O(\log r)`$. Termwise differentiation gives $`f'(x)>0`$ on $`I`$. The sum at zero is $`1`$ and the limit is $`2`$ by dominated convergence.

On the interval belonging to $`a_j`$, the increase of $`f`$ is at least $`d_j`$ because every summand increases. The absolute change of $`3-f`$ is the same. Both take values in $`[1,2]`$, so each reciprocal changes by at least $`d_j/4`$. For $`N_j\le n\lt N_{j+1}`$ the choice of $`a_j`$ contradicts (8) if any of the four errors is less than $`d_j/16`$. This proves (2) for all $`n\ge N_1`$.

**The growth threshold.** We include the critical Phragmén–Lindelöf argument. Let $`F`$ be entire and bounded on $`I`$, with $`\log^+ M_F(r)=o(\sqrt r)`$. Then $`B(w)=F(w^2)`$ is bounded by some $`A\ge1`$ on the real line and $`\log^+ M_B(R)=o(R)`$. In the upper half disk $`|w|\lt R`$ the positive harmonic function

```math
 v_R(w)=\frac2\pi\arg\frac{R+w}{R-w}
```

is zero on the open diameter and one on the open semicircle. The subharmonic maximum principle gives

```math
 \log|B(w)|\le \log A+v_R(w)\log^+ M_B(R).
```

At the two corners the boundary upper limit of the difference is nonpositive by continuity of $`B`$ and nonnegativity of $`v_R`$. For fixed $`w`$ we have $`v_R(w)=O_w(R^{-1})`$. Letting $`R\to\infty`$ gives $`|B(w)|\le A`$ in the upper half-plane. Reflection of the domain gives the same bound below. Liouville's theorem makes $`B`$ and hence $`F`$ constant.

In particular every nonconstant entire function bounded on $`I`$ has order at least $`1/2`$ and cannot have zero type at that order. For our $`f`$ we obtain $`0\lt\sigma=\limsup r^{-1/2}\log M_f(r)\le4`$. Replacing $`f(z)`$ by $`f((\tau/\sigma)^2z)`$ proves Theorem 1.

## 4. A local rational approximation estimate

For Theorem 2 we need approximants on successive intervals whose errors remain small outside those intervals. For $`k\ge2`$ a theorem of V. A. Popov already gives a short route to the upper bound after localization, as explained at the end of Section 5. The following estimate also handles $`k=1`$. It uses local polynomial interpolation and Newman's rational approximation of the absolute value. For related results on bounded variation and shape restrictions on finite intervals see P. P. Petrushev, <https://doi.org/10.1070/SM1980v036n03ABEH001831>, and V. N. Konovalov, <https://www.mathnet.ru/eng/sm1355>.

**Lemma 3.** Let $`k\ge1`$ and $`1/(k+1)\lt p\lt1/k`$. Let $`g\in C^{k+1}(\mathbb R)`$ be supported in $`[-2,2]`$, with

```math
 \|g\|_\infty+\|g^{(k)}\|_1\le V,\qquad
 \|g^{(k+1)}\|_1\le WV,\qquad W\ge1.
```

For every $`e>0`$ there is a rational function without real poles, of uniform error at most $`e`$ on $`\mathbb R`$ and degree at most

```math
 C_{k,p} W^{1-kp}(V/e)^p.
\tag{10}
```

The construction charges at least one unit of the bound for each retained summand, and returns zero if there are none.

### A weighted estimate for one basis function

For a fixed continuous, compactly supported piecewise polynomial $`\phi`$ with finitely many pieces and any $`0\lt d\le1`$, we first construct a rational function without real poles satisfying

```math
 |\phi(u)-r(u)|\le d(1+|u|)^{-2},\qquad
 \deg r\le C_\phi(1+\log(1/d))^2 .
\tag{11}
```

Use Newman's product, <https://people.math.ethz.ch/~hiptmair/Seminars/RAP_22/NEW64.pdf#page=1>. For even $`m\ge16`$, put

```math
 P_m(u)=\prod_{j=0}^{m-1}(u+\exp(-j/\sqrt m)),\qquad
 D_m(u)=u\frac{P_m(u)-P_m(-u)}{P_m(u)+P_m(-u)}.
```

For $`u>0`$, each factor of $`P_m(u)`$ strictly dominates in modulus the corresponding factor of $`P_m(-u)`$. The denominator is positive everywhere on the real line by evenness and its value at zero.

For $`0\lt u\lt\exp(-(m-1)/\sqrt m)`$ both products are positive and $`0\le D_m(u)\le u`$. Between that endpoint and $`1`$ at least $`\lfloor\sqrt m\rfloor`$ of the grid points $`j/\sqrt m`$ are within one of $`-\log u`$. The corresponding factors of $`|P_m(-u)/P_m(u)|`$ are at most $`\tanh(1/2)\lt1`$ and every other factor is at most one. It follows by evenness that

```math
 \max_{|u|\le1}\big|D_m(u)-|u|\big|\le C\exp(-c\sqrt m).
```

For $`|u|\ge1`$ the even choice of $`m`$ ensures $`0\le D_m(u)\le|u|`$.

Take $`A>1`$ containing the support in $`[-A,A]`$. Starting from the zero polynomial on the left, add the changes of polynomial at successive breaks $`b`$. Continuity makes their constant terms at $`b`$ zero. Thus $`\phi`$ is a linear combination of

```math
 (u-b)_+^j=(u-b)^{j-1}(u-b+|u-b|)/2,\qquad 1\le j\le q,
```

with fixed $`q`$. Replace $`|u-b|`$ by $`5A D_m((u-b)/(5A))`$. The resulting rational function $`U`$ has degree $`O_\phi(m)`$, error $`O_\phi(\exp(-c\sqrt m))`$ on $`[-4A,4A]`$ and global bound $`C_\phi(1+|u|)^q`$. Multiply it by

```math
 \frac1{1+(u/(2A))^{2m}} .
```

This changes $`U`$ by $`O_\phi(2^{-2m})`$ on the support and only decreases its modulus elsewhere. Beyond $`4A`$ in absolute value, the weighted error is bounded by $`C_\phi(1+|u|)^{q+2}(2A/|u|)^{2m}\le C'_\phi 2^{-2m}`$ when $`2m\ge q+2`$. Choosing an even $`m`$ of size $`C_\phi(1+\log(1/d))^2`$ proves (11).

### Interpolation and summation

On $`[-2,2]`$ use cells of length $`h=2^{-\ell}`$ at level $`\ell\ge0`$. Let $`I_\ell g`$ interpolate on each cell at $`k+1`$ equally spaced nodes including both endpoints, with degree at most $`k`$. Extend by zero. The interpolants are continuous and converge uniformly to $`g`$, by reproduction of constants, the modulus of continuity of $`g`$ and the bounded norm of interpolation on the reference cell.

Expand $`g`$ in $`I_0 g`$ and the differences $`I_\ell g-I_{\ell-1}g`$. The coarser polynomial restricts to a polynomial of degree at most $`k`$ on each fine cell, so each difference has a representation in the fine nodal basis. Its basis functions have the form $`\phi_i((x-x_i)/h)`$ from a fixed finite list for each $`k`$. Each is supported on one cell or on two adjacent cells at a vertex. The two outer endpoints have zero coefficients.

At level $`\ell`$ there are $`O_k(2^\ell)`$ coefficients $`b_i`$, with

```math
 \sum_i |b_i|\le C_k V2^{-\ell(k-1)}\min(1,W2^{-\ell}).
\tag{12}
```

At level zero use the supremum bound. Otherwise a coefficient is the error of the parent interpolant at a fine node. On the parent interval $`J`$ subtract the Taylor polynomial of degree $`r-1`$ at the left endpoint, with $`r=k`$ or $`k+1`$. Interpolation reproduces that polynomial. Its integral remainder and boundedness of interpolation give an error at most $`C_k|J|^{r-1}\int_J|g^{(r)}|`$. Each parent has a bounded number of fine nodes depending only on $`k`$. Sum and take the smaller of the two bounds to get (12).

Let $`L_W=\log_2 W`$, choose $`\delta>0`$ small and set

```math
 e_\ell=c_0 e\,2^{-\delta|\ell-L_W|}.
```

Drop terms with $`|b_i|\le e_\ell`$. For the rest use (11) with $`d=e_\ell/|b_i|`$ in the coordinate $`(x-x_i)/h`$. Each error, including dropped terms by compact support, is bounded by

```math
 C_k e_\ell(1+|x-x_i|/h)^{-2}.
```

The nodes have spacing $`h/k`$, so the weights sum to a constant bound independent of $`x`$ and $`\ell`$. The sum of all errors is at most $`e`$ when $`c_0`$ is small enough.

For $`v\ge1`$ we have $`(1+\log v)^2\le C_p v^p`$. Counting at least one unit per retained term, (11), concavity and (12) bound the degree used at level $`\ell`$ by

```math
 C_{k,p}\sum_i |b_i/e_\ell|^p
 \le C'_{k,p}(V/e_\ell)^p 2^{\ell(1-kp)}
       \min(1,W2^{-\ell})^p.
```

After factoring out $`W^{1-kp}(V/e)^p`$, the two sides of $`L_W`$ give geometric sums with decay exponents $`1-kp-\delta p`$ and $`(k+1)p-1-\delta p`$. Both are positive for sufficiently small $`\delta`$. Hence only finitely many terms remain. Addition via a common denominator costs at most the sum of their degrees and introduces no real poles. This proves Lemma 3.

## 5. The upper estimate on the ray

Let $`B=f-L`$, let $`N`$ be a large integer and put $`R=cN^{1/\rho}`$. By (3) we can fix $`c>0`$ so small that $`\max_{|z|\le4R}|B(z)|\le2^{N/2}`$. Write $`P_N`$ for the Taylor polynomial of $`B`$ at zero through degree $`N`$, and set

```math
 U_N(x)=\frac1{1+(x/R)^{2N}}.
```

We have

```math
 \|(B-P_N)U_N\|_I=O(2^{-N/2}).
\tag{13}
```

On $`[0,2R]`$ sum the geometric tail from the Cauchy bounds at $`4R`$. For $`y=x/R\ge2`$, use boundedness of $`B`$ and

```math
 |P_N(x)U_N(x)|\le (N+1)2^{N/2}y^{-2N}\max(1,(y/4)^N).
```

For $`k=0`$ we may discard $`B(1-U_N)`$. On $`[0,R/2]`$ it is exponentially small, and on $`[R/2,\infty)`$ it is $`O(R^{-\alpha})`$. This gives (4) at degree $`2N`$, by (6) for the reciprocal.

### Localization for positive derivative order

Let $`k\ge1`$. Choose a smooth nondecreasing function $`\chi`$ equal to zero on $`(-\infty,1/2]`$ and to one on $`[3/4,\infty)`$. Then

```math
 \|B(1-U_N)(1-\chi(\cdot/R))\|_I
 \le \|B\|_I(3/4)^{2N}.
\tag{14}
```

Indeed wherever the last factor is nonzero, $`1-U_N(x)\le(x/R)^{2N}\le(3/4)^{2N}`$. Put

```math
 \psi(s)=\chi(s)-\chi(s/2),\qquad T_j=2^jR,\qquad
 g_T(s)=\psi(s)B(Ts).
```

The support of $`\psi`$ is contained in $`[1/2,3/2]`$. By telescoping,

```math
 B(x)\chi(x/R)=\sum_{j\ge0} g_{T_j}(x/T_j).
\tag{15}
```

The series converges uniformly by (3). We will apply Lemma 3 with

```math
 V=C T^{-\alpha},\qquad W=T^\rho .
\tag{16}
```

### Derivative bounds on one interval

Write $`b(s)=B(Ts)`$ and $`J=[1/4,3]`$. On $`[1/8,4]`$ the supremum of $`|b|`$ is $`O(T^{-\alpha})`$, and for large $`T`$ its $`k`$th derivative has one weak sign there. Choose a smooth nonnegative $`\omega`$ supported in $`(1/8,4)`$ and equal to one on $`J`$. The sign gives

```math
 \int_J |b^{(k)}|\le\left|\int \omega b^{(k)}\right|
 =\left|\int \omega^{(k)} b\right|\le C T^{-\alpha}.
\tag{17}
```

Subtract the Taylor polynomial of $`b`$ of degree $`k-1`$ at $`1/4`$. The integral remainder and its derivatives of orders below $`k`$ are bounded on $`J`$ by $`C_k\int_J |b^{(k)}|`$. The polynomial itself is therefore $`O(T^{-\alpha})`$ on $`J`$, and so are its derivatives by equivalence of norms in fixed dimension. Thus $`\|b^{(i)}\|_{\infty,J}\le C T^{-\alpha}`$ for $`0\le i\lt k`$.

For the next derivative we use the interior polynomial estimate

```math
 \int_{1/2}^2 |Q'(s)|\,ds\le C(m+1)\int_J |Q(s)|\,ds,
 \qquad \deg Q\le m .
\tag{18}
```

Write $`s=a+b_0\cos\theta`$, $`0\le\theta\le\pi`$, for the parametrization of $`J`$ with $`b_0>0`$. Put $`D(\theta)=\sin\theta\,Q(s)`$. Then

```math
 \int_0^{2\pi}|D(\theta)|\,d\theta=\frac2{b_0}\int_J|Q(s)|\,ds.
```

On the part of $`[0,\pi]`$ corresponding to $`[1/2,2]`$ the sine is bounded below. Differentiating $`D/\sin\theta`$ shows that the left side of (18) is bounded by $`C\int_0^{2\pi}(|D'|+|D|)\,d\theta`$.

For convolution use normalized circle measure $`d\theta/(2\pi)`$. With $`l=m+1`$, let

```math
 F_l(\theta)=\frac1l\left|\sum_{j=0}^{l-1}e^{ij\theta}\right|^2 .
```

The Fourier coefficients of $`F_l`$ are $`(1-|j|/l)_+`$. Thus $`2F_{2l}-F_l`$ has multiplier one for $`|j|\le l`$ and reproduces $`D`$. By Cauchy–Schwarz and Parseval,

```math
 \|F_l'\|_1\le \frac2l\sqrt{l\sum_{j=0}^{l-1}j^2}=O(l).
```

Differentiating the convolution bounds $`\|D'\|_1`$ by $`Cl\|D\|_1`$. This proves (18).

By (3), $`\max_{|s|=8}|b(s)|\le\exp(C T^\rho)`$. A Taylor polynomial $`P`$ of degree $`m=\lceil C_1 T^\rho\rceil`$ with $`C_1`$ sufficiently large therefore approximates $`b`$ on $`|s|\le4`$ within $`O(\exp(-c_1T^\rho))`$. Cauchy's estimates give the same order of error on $`J`$ for derivatives through order $`k+1`$. Applying (18) to $`P^{(k)}`$ and using (17) gives

```math
 \int_{1/2}^2 |b^{(k+1)}(s)|\,ds\le C T^{\rho-\alpha}.
```

The product rule applied to $`g_T=\psi b`$ now gives all the bounds of Lemma 3 with (16).

### Assigning errors and degrees

Choose

```math
 \max\left(\frac1{k+1},\frac{\rho}{k\rho+\alpha/2}\right)
 \lt p\lt\frac1k,\qquad
 e_j=R^{-\alpha-k\rho}2^{-j\alpha/2}.
```

Such $`p`$ exists since $`\alpha>0`$. Approximate $`g_{T_j}`$ within $`e_j`$ on the line and rescale the argument by $`1/T_j`$. By (10) and (16) the total degree, including the unit charge for each retained term, is at most

```math
 C\sum_{j\ge0}T_j^{\rho(1-kp)}(T_j^{-\alpha}/e_j)^p
 = C R^\rho \sum_{j\ge0}2^{j(\rho(1-kp)-p\alpha/2)}
 = O(N).
\tag{19}
```

In particular only finitely many nonzero summands occur. Their sum $`S_N`$ approximates (15) within $`O(R^{-\alpha-k\rho})`$. The function

```math
 L+P_N U_N+(1-U_N)S_N
```

has no poles on $`I`$ and has degree at most $`C_2 N`$. By (13)–(15) and $`0\le1-U_N\le1`$, its error is $`O(N^{-k-\alpha/\rho})`$. Take $`N=\lfloor n/C_2\rfloor`$, enlarging $`C_2`$ if necessary. This proves (4) for every large degree, using (6) for the reciprocal.

**A shorter deduction for $`k\ge2`$.** V. A. Popov's bounded variation theorem is quoted as Theorem A in V. A. Popov and P. P. Petrushev, p. 250, <https://doi.org/10.1070/SM1977v032n02ABEH002381>. Put $`s=y/(1-y)`$ in $`g_T(s)`$ for $`0\le y\lt1`$, extending by zero at one. The support stays in a fixed compact subinterval of $`(0,1)`$. By (17), the bounds for lower derivatives and the chain rule, the $`(k-1)`$st derivative in $`y`$ has total variation $`O(T^{-\alpha})`$. Theorem A with $`r=k-1\ge1`$ gives uniform error $`O(T^{-\alpha}m^{-k})`$ at degree $`m`$. Returning by $`y=s/(1+s)`$ preserves the degree on the ray. Use zero whenever $`e_j\ge\|g_{T_j}\|_\infty`$. Otherwise the required degree, including rounding, is $`O((T_j^{-\alpha}/e_j)^{1/k})`$. These bounds sum to $`O(R^\rho\sum_{j\ge0}2^{-j\alpha/(2k)})=O(N)`$. This deduction uses only (17) and the lower derivative bounds for the localized functions.

## 6. Examples with a prescribed power of decay

The idea is to make the $`k`$th derivative oscillate about a positive function of size $`x^{-\alpha-k}`$. Integration preserves the derivative signs we need. Section 7 detects the oscillation by finite differences, which can be taken on both the target and its rational approximant.

### An entire oscillating factor

We need a real entire $`D`$ with

```math
 \log^+ M_D(r)=O(1+r^\rho),\qquad
 D(x)=\cos(x^\rho)+O(x^{-1})\quad(x\to+\infty).
\tag{20}
```

For $`\rho=1/2`$ take $`D(z)=\cos\sqrt z`$. For $`\rho>1/2`$ put $`\gamma=1/\rho\in(0,2)`$ and use the Mittag-Leffler function

```math
 E_\gamma(z)=\sum_{j\ge0}\frac{z^j}{\Gamma(1+\gamma j)},\qquad
 D(z)=\frac{\gamma}{2}
 \left(E_\gamma(ze^{i\gamma\pi/2})+E_\gamma(ze^{-i\gamma\pi/2})\right).
```

For $`j\ge1`$, Stirling's formula bounds the modulus of the $`j`$th term of $`E_\gamma`$ on $`|z|\le r`$ by $`C(\exp(1)r^\rho/(\gamma j))^{\gamma j}`$. This is at most $`C\exp(r^\rho)`$ by maximization in $`\gamma j`$ and decays geometrically for $`j`$ greater than a sufficiently large multiple of $`1+r^\rho`$. This proves entireness and the growth bound.

The asymptotic needed here is the boundary case of (A.3) in E. G. Bazhlekova, <https://pure.tue.nl/ws/portalfiles/portal/1334730/534813.pdf#page=14>. We verify the two directions explicitly. Use principal powers and choose $`\pi/2\lt\theta\lt\min(\pi,\pi/\gamma)`$. In Hankel's reciprocal gamma integral, <https://dlmf.nist.gov/5.9#E2>, take the contour $`H_R`$ coming in on $`\arg s=-\theta`$, following the arc of radius $`R`$ through the positive axis, then going out on $`\arg s=\theta`$. Rotation of the rays is allowed by exponential decay on the intervening large arcs. For $`R>|z|^{1/\gamma}`$ the geometric series in $`z/s^\gamma`$ converges uniformly on the contour and the rays have an integrable exponential majorant. Termwise summation gives

```math
 E_\gamma(z)=\frac1{2\pi i}\int_{H_R}\frac{e^s s^{\gamma-1}}{s^\gamma-z}\,ds .
```

For $`z=xe^{\pm i\gamma\pi/2}`$ and $`x>2`$, shrinking the arc to radius one crosses just $`s=\pm i x^\rho`$ with the corresponding sign, since $`\gamma\theta\lt\pi`$. The difference of contours is positively oriented around this pole. Its residue is $`e^s/\gamma`$. On the two rays the denominator has modulus at least $`c_\theta(|s|^\gamma+x)`$ by angular separation, and on the unit arc at least $`x-1`$. The remaining integral is $`O(x^{-1})`$. Combining the residues proves (20). In particular $`D`$ is bounded on $`I`$.

### A positive factor and its primitives

Put $`b=\alpha+k`$, choose an integer $`m>b`$ and use $`S`$ from Section 3 to define

```math
 A(z)=\int_0^1 t^{b-1} S(\sqrt{tz})^{2m}\,dt .
```

The integrand apart from $`t^{b-1}`$ is entire in $`z`$ by evenness. The identity $`S(w)=\int_0^1\cos(uw)\,du`$ gives compact domination and $`M_A(r)\le b^{-1}\exp(2m\sqrt r)`$. On $`I`$ the integrand is nonnegative and is positive near $`t=0`$ for each fixed $`x`$. Substituting $`u=tx`$ gives

```math
 x^b A(x)\longrightarrow B_0
 =\int_0^\infty u^{b-1}S(\sqrt u)^{2m}\,du\in(0,\infty),
```

since the powers bounding the integrand at zero and infinity are $`b-1`$ and $`b-1-m`$, respectively. Choose $`\lambda>0`$ with $`\lambda\|D\|_I\lt1/2`$ and set $`q=A(1+\lambda D)`$. Then $`q>0`$ on $`I`$, $`\log^+ M_q(r)=O(1+r^\rho)`$ and

```math
 q(x)=B_0 x^{-b}\big(1+\lambda\cos(x^\rho)+o(1)\big).
\tag{21}
```

For $`k=0`$ put $`F=1+cq`$, with $`c>0`$ small enough that $`1\le F\le2`$ on $`I`$. Then $`F(x)-1\asymp x^{-\alpha}`$. For $`k\ge1`$ first construct the decreasing function

```math
 F(x)=1+\frac{c}{(k-1)!}\int_x^\infty(t-x)^{k-1}q(t)\,dt .
\tag{22}
```

The moments through order $`k-1`$ converge since the largest power at infinity is $`-1-\alpha`$. Choose $`c>0`$ so that $`F(0)=2`$. Differentiation gives positive integrals for $`(-1)^j(F-1)^{(j)}`$ when $`0\le j\lt k`$, and $`(-1)^k F^{(k)}=cq`$. The entire $`k`$-fold primitive of $`(-1)^k cq`$ with the same initial derivatives through order $`k-1`$ agrees with (22) on $`I`$. Radial integration bounds its maximum modulus by $`C(1+r^k)(1+M_q(r))`$.

For $`k\ge1`$, substitute $`t=xu`$ in (22) and multiply by $`x^\alpha`$. By (21) the amplitude, apart from constants, is $`(u-1)^{k-1}u^{-b}`$, integrable on $`[1,\infty)`$. The $`o(1)`$ term tends to zero uniformly for $`t\ge x`$. In the cosine term the substitution $`v=u^\rho`$ gives an integrable amplitude against $`\cos(x^\rho v)`$, so that integral tends to zero by the Riemann–Lebesgue lemma. The remaining beta integral gives

```math
 F(x)-1\sim c B_0\frac{\Gamma(\alpha)}{\Gamma(\alpha+k)}x^{-\alpha}.
\tag{23}
```

In particular $`1\le F\le2`$ on $`I`$. We will take $`f=3-F`$ for $`k\ge1`$ and $`f=F`$ for $`k=0`$, up to dilation.

### Order and type

For $`\rho=1/2`$ the threshold in Section 3 and the growth bound already give positive finite type. For $`\rho>1/2`$, the function $`q-A=\lambda A D`$ is nonzero at zero. It has at least $`c_1 r^\rho`$ distinct positive zeros up to $`r`$ for all large $`r`$, by (20) at consecutive points $`(j\pi)^{1/\rho}`$ and positivity of $`A`$. Jensen's formula at radius $`2r`$ gives each such zero weight at least $`\log 2`$, hence $`\log M_{q-A}(2r)\ge c_2 r^\rho`$ for large $`r`$. Since $`\log^+ M_A(2r)=O(\sqrt r)`$, the triangle inequality gives the same bound for $`q`$ with a smaller positive constant.

For $`k\ge1`$, Cauchy's estimate on circles of radius one gives $`c M_q(r)\le k! M_F(r+1)`$. For $`k=0`$ use $`F=1+cq`$ directly. Thus $`F`$ and $`3-F`$ have order $`\rho`$ and the same positive finite type $`\sigma`$. Dilation by $`(\tau/\sigma)^{1/\rho}`$ gives the specified type. It changes the positive constant in (23) by a positive factor and leaves every approximation error unchanged.

## 7. A lower bound at every large degree

We work with $`F`$ before dilation. Choose $`\nu>0`$ so small that

```math
 \big(1-(1+\nu)^{-b}\big)(1+\lambda)\lt\lambda/8.
```

For large $`T`$, take all consecutive indices $`j`$ with

```math
 x_j=(j\pi)^{1/\rho}\in[T,(1+\nu/2)T],\qquad h=dT^{1-\rho},
```

where $`d>0`$ is fixed and small. Since $`kh/T\to0`$, all intervals $`[x_j,x_j+kh]`$ lie in $`[T,(1+\nu)T]`$ for large $`T`$. The variation of $`x^\rho`$ on each is at most

```math
 k d\rho\max(1,(1+\nu)^{\rho-1})\le1/4
```

by the choice of $`d`$. For $`k=0`$ use the single point $`x_j`$. On the larger interval (21) gives, uniformly,

```math
 \frac{T^b q(x)}{B_0}=(T/x)^b(1+\lambda\cos(x^\rho)+o(1)).
```

Take the remainder smaller than $`\lambda/8`$ in modulus. The choice of $`\nu`$ and $`\cos(1/4)>3/4`$ show that throughout each small interval the left hand side is at least $`1+\lambda/2`$ for even $`j`$ and at most $`1-\lambda/2`$ for odd $`j`$.

Let $`\Delta_h H(x)=H(x+h)-H(x)`$ and $`\Delta_h^0 H=H`$. For a function $`H`$ on $`I`$ define

```math
 \mathcal D_T H(x)=\frac{(-1)^k T^b}{c B_0 h^k}\Delta_h^k(H-1)(x).
```

For $`k=0`$ we have $`\mathcal D_T F=T^b q/B_0`$. For $`k\ge1`$, using $`(-1)^k F^{(k)}=cq`$ and integrating the first difference $`k`$ times gives

```math
 \mathcal D_T F(x_j)
 =\int_{[0,1]^k}
 \frac{T^b q(x_j+h(u_1+\cdots+u_k))}{B_0}\,du_1\cdots du_k.
\tag{24}
```

In either case the values alternate above and below one by at least $`\lambda/2`$.

Suppose a degree $`n`$ rational function $`r=P/Q`$ approximates $`F`$ with error less than $`c_3 T^{-\alpha-k\rho}`$. Its real part $`u`$ on $`I`$ does at least as well and equals

```math
 u=\frac{P\overline Q+\overline P Q}{2Q\overline Q},
```

where bars conjugate the coefficients. It has degree at most $`2n`$ and no poles on $`I`$. Since $`\|\Delta_h^k\|\le2^k`$ in supremum norm and $`h^k T^{-b}=d^kT^{-\alpha-k\rho}`$,

```math
 \|\mathcal D_T F-\mathcal D_T u\|_I
 \le\frac{2^k c_3}{c B_0 d^k}\lt\lambda/4
```

for a sufficiently small fixed $`c_3>0`$. Hence $`\mathcal D_T u-1`$ alternates strictly in sign at the $`x_j`$. It is real rational without poles on $`I`$, of degree at most $`2n(k+1)`$ by putting the $`k+1`$ translates over a common denominator. The numerator is nonzero and has at least one distinct zero between each consecutive pair. Their number is

```math
 \frac{(1+\nu/2)^\rho-1}{\pi}\,T^\rho+O(1).
```

Set $`T=C n^{1/\rho}`$ with $`C`$ large enough that this exceeds $`2n(k+1)`$ for every sufficiently large $`n`$. The contradiction gives $`R_n(F)\ge c_4 n^{-k-\alpha/\rho}`$. The upper estimate (4), reciprocal comparison (6), reflection $`F\mapsto3-F`$ and dilation now give (5) with all the stated signs and limits. This proves Theorem 2.
