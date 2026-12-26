# Contracted zeros of orthogonal polynomials with rapidly decaying weights

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The conjecture and the two main results

How fast must a weight on the real line decay for the zeros of its orthogonal polynomials to have the arcsine distribution after rescaling? Erdős conjectured that decay faster than every $`e^{-|x|^k}`$ suffices. We construct a weight with this decay for which the contracted zeros approach the semicircle law along a subsequence. We then characterize the weights with the arcsine limit among those that are eventually monotone on each tail.

Let $`w`$ be a bounded, strictly positive measurable function on $`\mathbb R`$ with

```math
 d\mu(x)=w(x)\,dx,\qquad
 \int_{\mathbb R}|x|^r\,d\mu(x)<\infty\quad(r=0,1,2,\ldots).
```

Write $`P_n`$ for the monic polynomial of degree $`n`$ orthogonal in $`L^2(\mu)`$ to all polynomials of smaller degree, including constants when $`n\ge1`$. The positive definite inner product gives these polynomials by Gram–Schmidt. Put

```math
 u_n=x_{1,n}<\cdots\lt x_{n,n}=v_n,\qquad K_n=[u_n,v_n],\qquad D_n=v_n-u_n
```

for the zeros and their span when $`n\ge2`$. We recall the proof of reality and simplicity in §2. For $`n\ge2`$ define

```math
 t_{i,n}=\frac{2x_{i,n}-u_n-v_n}{D_n},\qquad
 \theta_{i,n}=\arccos t_{i,n},\qquad
 \nu_n=\frac1n\sum_{i=1}^n\delta_{t_{i,n}} .
```

Thus the extreme zeros go to $`-1`$ and $`1`$. All $`n`$ zeros count equally. Erdős asks for

```math
 \frac1n\#\{i:a<\theta_{i,n}\lt b\}\longrightarrow\frac{b-a}{\pi}
 \qquad (0\le a\lt b\le\pi).
 \tag{1}
```

This is equivalent to weak convergence of $`\nu_n`$ to the arcsine law

```math
 d\rho(t)=\frac{dt}{\pi\sqrt{1-t^2}},\qquad -1\lt t<1 .
```

Indeed, cosine sends the uniform law on $`[0,\pi]`$ to $`\rho`$. Interval counts imply convergence against continuous functions by a partition into short arcs, since each division point carries at most $`1/n`$ of the mass. Conversely the limiting law gives the boundary of every arc mass zero.

In *On the distribution of the roots of orthogonal polynomials* (1972), Erdős gives (1) on p. 145, <https://users.renyi.hu/~p_erdos/1972-15.pdf#page=1>, and the whole-line normalization and conjecture on p. 146, <https://users.renyi.hu/~p_erdos/1972-15.pdf#page=2>. He returns to the question on p. 150, <https://users.renyi.hu/~p_erdos/1972-15.pdf#page=6>. His pairwise orthogonality display starts at degree one. His minimum property (4) fixes the convention above, since adding any lower-degree polynomial $`S`$ to $`P_n`$ increases the squared norm by $`\|S\|_{L^2(\mu)}^2`$.

The sufficient condition in the preceding theorem of Erdős is that for each $`\varepsilon>0`$ there is an $`x_0`$ such that

```math
 |x|>x_0,\quad xy>0,\quad |y|>(1+\varepsilon)|x|
 \quad\Longrightarrow\quad w(y)\lt w(x)^2 .
 \tag{2}
```

The theorem prints $`\varepsilon<0`$. With $`\varepsilon=-1/2`$ one could take $`y=x`$, forcing $`w(x)>1`$ throughout both tails. We use the positive sign, as in the proof on p. 147, <https://users.renyi.hu/~p_erdos/1972-15.pdf#page=3>, and in V. Totik, *Erdős on polynomials*, §7, (26), <https://publicatio.bibl.u-szeged.hu/3299/1/Erdos.pdf#page=19>. Totik uses a non-strict distance threshold, equivalent by reducing $`\varepsilon`$. He records the conjecture separately and credits D. S. Lubinsky with reservations about it in the absence of further regularity.

The conjecture asks whether (1) follows from

```math
 w(x)=o\big(\exp(-|x|^k)\big)\quad (|x|\to\infty)
 \qquad\text{for each fixed } k>0 .
 \tag{3}
```

The sign issue does not affect (3). To see that (2) is stronger, fix $`k>0`$ and choose $`\lambda>1`$ with $`\lambda^k<2`$. On either ray put $`q(r)=-\log w(\pm r)`$. Apply (2) with $`0<\varepsilon<\lambda-1`$. By integrability there is a radius $`r_0`$ beyond its threshold with $`q(r_0)>0`$. Then $`q(r)>2q(r_0)`$ for every $`r\ge\lambda r_0`$, and $`q(\lambda r)>2q(r)`$ there. Iterating on the intervals $`[\lambda^j r_0,\lambda^{j+1}r_0)`$ gives $`q(r)/r^k\to\infty`$. In the conjecture only (3) is assumed beyond the standing hypotheses. The same weight must work at every degree.

**Theorem 1.** There is an even entire function $`Q`$, real on $`\mathbb R`$, for which $`Q''\ge2`$ on $`\mathbb R`$ and $`Q'(x)/x`$ is nondecreasing on $`x>0`$, such that $`w=e^{-Q}`$ satisfies (3) and $`0<w(x)\le e^{-x^2}`$ on $`\mathbb R`$. For $`R_1=4`$, $`R_{j+1}=R_j^3`$ and $`n_j=2^{R_j}R_j^4`$,

```math
 \nu_{n_j}\ \Longrightarrow\ \sigma,\qquad d\sigma(t)=\frac2\pi\sqrt{1-t^2}\,dt
 \qquad(-1\lt t<1).
```

In particular the conjecture is false even for a weight strictly decreasing on the positive ray. For the fixed open arc $`(\pi/3,2\pi/3)`$ the limiting fraction along these degrees is

```math
 \sigma((-1/2,1/2))=\frac13+\frac{\sqrt3}{2\pi},
```

where (1) requires $`1/3`$. The arc endpoints have zero limiting mass.

To state the criterion assume only the standing hypotheses on $`w`$ and that $`x\mapsto w(x)`$ and $`x\mapsto w(-x)`$ are nonincreasing for $`x\ge X`$ for some $`X>0`$. For sufficiently large real $`s`$ put

```math
 b_\pm(s)=\sup\{x\ge X:w(\pm x)\ge e^{-s}\},\qquad
 I(s)=[-b_-(s),b_+(s)],\qquad W(s)=b_-(s)+b_+(s).
```

The two suprema are finite by integrability and tend to infinity by positivity. Monotonicity ensures that each tail satisfies the lower bound up to its supremum, with the possible exception of that endpoint. The definition fills in $`[-X,X]`$ regardless of how small the weight gets there.

**Theorem 2.** Under these tail hypotheses the following are equivalent.

1. The contracted zeros satisfy (1).
2. The span varies slowly, $`D_{\lfloor cn\rfloor}/D_n\to1`$ for every fixed $`c>0`$.
3. The width varies slowly, $`W(cs)/W(s)\to1`$ as $`s\to\infty`$ for every fixed $`c>0`$.

When these hold, $`D_n\sim W(n)`$ and, for each fixed $`s>0`$,

```math
 |u_n+b_-(sn)|+|v_n-b_+(sn)|=o(W(n)).
```

Monotonicity here is pointwise for the representative used to define the radii. Neither tail needs to be continuous or strictly decreasing. For even weights with these tails the criterion is equivalent to (2). In general it is the **sum** of the two radii that matters.

## 2. Zeros and multiplication by the variable

Write $`M=\mu(\mathbb R)`$, $`\|P\|_\mu^2=\int |P|^2\,d\mu`$ and $`p_m=\kappa_m P_m`$ with $`\kappa_m=\|P_m\|_\mu^{-1}`$. In the orthonormal polynomial basis multiplication by $`x`$ has the recurrence

```math
 xp_m=a_{m+1}p_{m+1}+\beta_m p_m+a_m p_{m-1},\qquad
 a_m=\kappa_{m-1}/\kappa_m\quad(m\ge1),\qquad a_0=0,\quad p_{-1}=0.
```

Moving $`x`$ to the other factor in the inner product eliminates degrees below $`m-1`$. The leading terms give $`a_{m+1}`$ and symmetry gives $`a_m`$. The diagonal is $`\beta_m=\int xp_m^2\,d\mu`$.

Let $`J_n`$ be the compression of this operator to polynomials of degree less than $`n`$. It is the real symmetric tridiagonal matrix with diagonal $`\beta_0,\ldots,\beta_{n-1}`$ and adjacent entries $`a_1,\ldots,a_{n-1}`$. Expanding $`\det(xI-J_n)`$ along the last row gives the monic recurrence

```math
 P_{m+1}=(x-\beta_m)P_m-a_m^2P_{m-1},\qquad P_0=1,\quad P_1=x-\beta_0 .
```

Thus $`\det(xI-J_n)=P_n(x)`$. Each eigenvector is determined by its first coordinate since the adjacent entries are positive. Symmetry of the matrix now gives simple real eigenvalues. The Rayleigh quotient is $`\int xP^2\,d\mu`$ for a real polynomial of degree less than $`n`$ with $`\|P\|_\mu=1`$. Taking its minimum and maximum shows $`K_n\subset K_{n+1}`$, with $`K_1=\{\beta_0\}`$.

For later use, multiplication of the constant $`1`$ by $`x`$ is exact through $`n-1`$ successive steps in this compression. Hence, with $`e_1`$ the first coordinate vector,

```math
 \|P\|_\mu=\|P(J_n)\sqrt M e_1\|_2
 \le \sqrt M\,\|P\|_{\infty,K_n}\qquad(\deg P\lt n),
 \tag{4}
```

where $`\|P\|_{\infty,K}=\max_{x\in K}|P(x)|`$. In particular $`D_n\to\infty`$. Otherwise all the nested intervals would lie in some $`[-H,H]`$ with $`H>0`$. Taking $`P(x)=x^{n-1}`$ would contradict the positive mass of $`[2H,3H]`$ as $`n\to\infty`$.

For an even weight, uniqueness gives $`p_m(-x)=(-1)^m p_m(x)`$, so $`\beta_m=0`$. Conjugating $`J_n`$ by alternating signs sends it to $`-J_n`$. Its spectrum is symmetric and the contraction is division by $`v_n>0`$ for $`n\ge2`$.

## 3. A fixed weight with a semicircle subsequence

We make $`Q'(x)/(2x)`$ nearly constant on a succession of long intervals. The heights grow fast enough for (3) to hold even at the far ends of the intervals. To control the extreme zeros we will estimate every entry of the rescaled Jacobi matrix, including entries near its last row.

### 3.1. The entire potential

Use the integers $`R_j`$ from Theorem 1. Let $`B_0=1`$, $`B_j=2^{R_j}`$ and $`q_j=2R_j^2`$. Set

```math
 \begin{aligned}
 A(z)&=1+\sum_{j\ge1}(B_j-B_{j-1})
              \left(1-\exp\big(-(z/R_j)^{q_j}\big)\right),
 \\ Q(z)&=\int_0^z 2u A(u)\,du,\qquad w(z)=\exp(-Q(z)).
 \end{aligned}
```

On any fixed disk, eventually $`|z/R_j|\le1/2`$, so the summands are bounded by $`2B_j 2^{-q_j}`$ in modulus, by the exponential series. The majorants are summable. Thus $`A`$ is entire and even, $`2zA(z)`$ has a path-independent integral, and $`Q`$ and $`w`$ are entire and even. On the real positive axis every summand is increasing. Hence $`A\ge1`$ there, $`Q'(x)/x=2A(x)`$, and on the entire real axis

```math
 Q''(x)=2A(x)+2xA'(x)\ge2,\qquad Q(x)\ge x^2 .
```

This proves the real bound on the weight and finiteness of all its moments.

Write $`R=R_j`$ and $`B=B_j`$. For $`2R\le |x|\le R^3/2`$,

```math
 |A(x)-B|\le C_0,\qquad
 C_0=\sum_{\ell\ge1}B_\ell
 \left(\exp(-2^{q_\ell})+2^{-q_\ell}\right)<\infty .
 \tag{5}
```

Indeed, through index $`j`$ we have $`|x|/R_\ell\ge2`$, so the omitted part of each increment is at most $`B_\ell\exp(-2^{q_\ell})`$. At the later indices $`|x|/R_\ell\le1/2`$ and $`1-e^{-u}\le u`$ for $`u\ge0`$.

Since $`3R\le R^3/2`$, integrating just from $`2R`$ to $`3R`$ gives

```math
 Q(x)\ge5R^2(B-C_0)\qquad (3R\le |x|\le3R^3).
```

These intervals cover both tails, including every transition between levels. For each fixed $`k>0`$, the lower bound minus $`(3R^3)^k`$ tends to infinity. This proves (3).

We can see directly why (2) fails. For fixed $`c>0`$, integrate first up to $`2R`$ using $`A\le B+C_0`$ there by monotonicity. Use (5) from $`2R`$ to $`cR^2`$ for large $`j`$. This gives $`Q(cR^2)/(BR^4)\to c^2`$. With $`x=R^2`$ and $`y=5x/4`$, the ratio $`Q(y)/Q(x)`$ tends to $`25/16<2`$, violating (2) for $`\varepsilon=1/8`$.

### 3.2. All the recurrence coefficients up to the selected degree

We first justify integration by parts with the rapidly changing derivative $`Q'`$. On $`[0,\infty)`$ we have $`Q'w=-w'\ge0`$. Integrating first on finite intervals and using $`w(x)\le e^{-x^2}`$ for the boundary term gives

```math
 \int_0^\infty Q'w\,dx=w(0),\qquad
 \int_0^\infty x^r Q'w\,dx=r\int_0^\infty x^{r-1}w\,dx\quad(r=1,2,\ldots).
```

By reflection $`|Q'|w`$ is integrable against the absolute value of every polynomial. Applying $`\int Q'f\,d\mu=\int f'\,d\mu`$ to $`xp_m^2`$ and $`p_mp_{m-1}`$ gives

```math
 \int xQ'p_m^2\,d\mu=2m+1\quad(m\ge0),\qquad
 \int Q'p_mp_{m-1}\,d\mu=\frac{m}{a_m}\quad(m\ge1).
 \tag{6}
```

For the first identity $`xp'_m-mp_m`$ has smaller degree than $`p_m`$. For the second, $`p'_{m-1}`$ is orthogonal to $`p_m`$ and the coefficient of $`p_{m-1}`$ in $`p'_m`$ is $`m\kappa_m/\kappa_{m-1}`$.

Fix $`n=n_j=BR^4`$. For $`1\le m\le n`$, subtract $`2B\int xp_mp_{m-1}\,d\mu=2Ba_m`$ from the second identity. Put $`E(x)=Q'(x)-2Bx`$. We bound the integral of $`|Ep_mp_{m-1}|`$ in three regions, using $`\int |p_mp_{m-1}|\,d\mu\le1`$.

* For $`|x|\le2R`$, monotonicity and (5) give $`1\le A(x)\le B+C_0`$. For all large $`j`$ this gives $`|E(x)|\le4BR`$.
* For $`2R\le |x|\le R^3/2`$, (5) gives $`|E(x)|\le C_0 R^3=o(BR)`$.
* For $`|x|\ge R^3/2`$, we have $`A(x)\ge B-C_0\ge B/2`$, hence $`|A(x)-B|\le A(x)`$. Thus $`|E|\le |Q'|\le 2xQ'/R^3`$. Since $`2|p_mp_{m-1}|\le p_m^2+p_{m-1}^2`$, the first identity of (6) bounds the contribution by $`4m/R^3`$.

Consequently

```math
 \left|\frac m{a_m}-2Ba_m\right|
 \le4BR+C_0R^3+\frac{4n}{R^3}=(8+o(1))BR .
```

On $`(0,\infty)`$ the derivative of $`2Bu-m/u`$ is at least $`2B`$ and its root is $`\sqrt{m/(2B)}`$. We obtain the uniform absolute estimate

```math
 \eta_j=\max_{1\le m\le n}
 \left|\frac{a_m}{\sqrt2 R^2}-\frac12\sqrt{\frac mn}\right|
 \le\frac{4+o(1)}{\sqrt2 R}\longrightarrow0 .
 \tag{7}
```

A relative estimate down to $`m=1`$ would fail, since $`a_1`$ is fixed.

### 3.3. Extreme zeros and the limiting distribution

For the general relation between recurrence profiles, zero distributions and extreme zeros, see A. B. J. Kuijlaars and W. Van Assche, Theorems 1.4 and 1.10, <https://wis.kuleuven.be/analyse/members/walter/varrec.pdf>. We give the argument for (7).

Put $`H=J_n/(\sqrt2 R^2)`$ and $`h=\lambda_{\max}(H)`$. The largest absolute row sum is at most $`1+2\eta_j`$. For the lower bound take the unit vector equal to $`1/\sqrt L`$ on the last $`L=\lfloor\sqrt n\rfloor`$ coordinates and zero elsewhere. Its quadratic form gives

```math
 h\ge\frac2L\sum_{m=n-L+1}^{n-1}\frac{a_m}{\sqrt2 R^2}
 \ge\frac{L-1}{L}\left(\sqrt{1-L/n}-2\eta_j\right).
```

Thus $`h\to1`$. The eigenvalues of $`H/h`$ are exactly the contracted zeros. Already

```math
 \int t^2\,d\nu_n(t)
 =\frac{2}{nh^2}\sum_{m=1}^{n-1}\left(\frac{m}{4n}+O(\eta_j)\right)
 \longrightarrow\frac14
```

differs from the arcsine second moment $`1/2`$.

For the full subsequential law fix an integer $`d\ge1`$. The diagonal entry $`(H^{2d})_{ii}`$ sums the products of edge weights along walks of $`2d`$ steps of size one from $`i`$ back to $`i`$ on the index path. Except at most $`4d`$ starting positions near the ends, every ordering of $`d`$ steps each way is available. Each edge index $`m`$ differs from $`i`$ by at most $`2d`$. By (7) and $`|\sqrt u-\sqrt v|\le\sqrt{|u-v|}`$, every factor equals

```math
 \frac12\sqrt{i/n}+O_d(\eta_j+n^{-1/2}).
```

The factors are uniformly bounded, so telescoping the product gives an error tending uniformly to zero for fixed $`d`$. The exceptional positions contribute $`O_d(1/n)`$ to the normalized trace. A Riemann sum yields

```math
 \int t^{2d}\,d\nu_n(t)=\frac{\mathop{\mathrm{tr}}(H^{2d})}{nh^{2d}}
 \longrightarrow \binom{2d}{d}4^{-d}\int_0^1 s^d\,ds
 =\frac{\binom{2d}{d}}{4^d(d+1)} .
```

These are the semicircle moments, as seen by substituting $`u=t^2`$ in the integral against $`\sigma`$ and evaluating $`(2/\pi)\mathrm B(d+1/2,3/2)`$. All odd moments vanish by symmetry. Polynomial approximation on $`[-1,1]`$ gives weak convergence and proves Theorem 1.

### 3.4. An alternative smooth construction

One can make the constant intervals exact if only smoothness is required. Replace the parenthesis in the series for $`A(x)`$ by $`\psi(|x|/R_j)`$, where $`\psi`$ is the integral from zero of a smooth nonnegative density of total mass one supported in $`(1,2)`$. The series is locally finite and constant near zero. Now $`A=B`$ on $`2R\le |x|\le R^3`$, so the preceding proof applies with $`C_0=0`$. The bounds on $`Q''`$ and $`Q'/x`$ still follow from monotonicity of $`A`$ on the positive ray.

## 4. Polynomial bounds on an interval

Here are the estimates needed for Theorem 2. Let $`I`$ have length $`L>0`$ and let $`t`$ be its increasing affine coordinate in $`[-1,1]`$. For a real polynomial $`P`$ of degree at most $`d`$,

```math
 \|P\|_{\infty,I}\le\frac{d+1}{\sqrt L}
           \left(\int_I |P(x)|^2\,dx\right)^{1/2}.
 \tag{8}
```

To see this, on $`[-1,1]`$ put $`L_k(t)=(2^k k!)^{-1}(d/dt)^k(t^2-1)^k`$. Integration by parts $`k`$ times proves orthogonality to the lower powers, since the boundary terms vanish. The leading coefficient is $`2^{-k}\binom{2k}{k}`$, so the same integration gives

```math
 \int_{-1}^1 L_k^2\,dt
 =4^{-k}\binom{2k}{k}\int_{-1}^1(1-t^2)^k\,dt=\frac2{2k+1},
```

using $`t=2u-1`$ and the elementary beta integral. We have $`L_k(\pm1)=(\pm1)^k`$. For $`k\ge1`$, differentiating $`(t^2-1)f'=2ktf`$ for $`f=(t^2-1)^k`$ a total of $`k+1`$ times gives

```math
 (1-t^2)L_k''-2tL_k'+k(k+1)L_k=0 .
```

The derivative of $`L_k^2+(1-t^2)(L_k')^2/(k(k+1))`$ is $`2t(L_k')^2/(k(k+1))`$. Its maximum is therefore at an endpoint. This proves $`|L_k|\le1`$, also true for $`k=0`$. On $`I`$ the squared suprema of the orthonormal basis obtained by rescaling sum to $`\sum_{k=0}^d(2k+1)/L=(d+1)^2/L`$. Cauchy–Schwarz gives (8).

Let $`T_d(\cos\theta)=\cos(d\theta)`$. Outside $`I`$,

```math
 |P(x)|\le \|P\|_{\infty,I}\,|T_d(t(x))|
 \le \|P\|_{\infty,I}
 \left(|t(x)|+\sqrt{t(x)^2-1}\right)^d .
 \tag{9}
```

Indeed, if the first inequality failed, one could scale $`P`$ to agree with $`T_d(t(x))`$ at that point while having norm less than one on $`I`$. The difference would have a zero between each successive pair of alternating extrema of $`T_d`$, as well as the exterior zero. The second inequality follows from $`T_d(\cosh u)=\cosh(du)`$ and parity, by the cosine recurrence. The constant case is immediate. For $`d\ge1`$, $`T_d`$ has leading coefficient $`2^{d-1}`$ by the same recurrence. The rescaled monic Chebyshev polynomial on $`I`$ thus has norm $`2(L/4)^d`$. No monic polynomial of that degree has smaller norm, since the difference would have degree below $`d`$ and at least $`d`$ sign changes.

## 5. Necessity in Theorem 2

### 5.1. The arcsine limit forces slow variation of the span

Fix $`0<c<1`$ and let $`m=\lfloor cn\rfloor`$. Delete row and column $`m+1`$ of $`J_n`$. The remaining principal submatrix has $`J_m`$ as a block by tridiagonality. Below any threshold its eigenvalue count differs from that for $`J_n`$ by zero or one, by interlacing. Indeed, restricting a subspace where the Rayleigh quotient is below the threshold to a coordinate hyperplane costs at most one dimension, and every such restricted subspace is also admissible for the full matrix. The same argument works for a weak inequality. Subtracting counts at two thresholds gives, for every interval $`U`$,

```math
 \#\{i:x_{i,n}\in U\}\ \ge\ \#\{i:x_{i,m}\in U\}-1 .
 \tag{10}
```

Map $`K_n`$ onto $`[0,1]`$. From any subsequence extract a further one on which the two endpoints of the image of $`K_m`$ converge to $`a,b`$, with $`0\le a\le b\le1`$. Assume (1). On this common scale the degree-$`n`$ probabilities tend to the arcsine law $`\rho_{0,1}`$ on $`[0,1]`$, with density $`1/(\pi\sqrt{t(1-t)})`$. The degree-$`m`$ probabilities tend to its image $`\rho_{a,b}`$ under $`t\mapsto a+(b-a)t`$, since (1) holds also at degrees $`m`$ and the affine maps converge uniformly.

Apply (10) to the inverse image of an interval $`V`$ on the common scale and divide by $`n`$. If neither limit charges its boundary, we get

```math
 \rho_{0,1}(V)\ge c\,\rho_{a,b}(V).
```

If $`a=b`$, shrink a neighborhood of $`a`$ in the real line. The right side stays $`c`$ while the left tends to zero. If $`a<b`$ and $`[a,b]`$ is proper, one endpoint lies in $`(0,1)`$. On an interval of length $`h`$ adjoining it from inside, the left side is $`O(h)`$ and the right side is $`2c\arcsin\sqrt{h/(b-a)}/\pi`$. Again this is impossible for small $`h`$.

Thus every such limit interval is $`[0,1]`$ and $`D_m/D_n\to1`$. For $`c>1`$, put $`k=\lfloor cn\rfloor`$ and choose $`0<r<1/c`$. Then $`D_{\lfloor rk\rfloor}\le D_n\le D_k`$ eventually, and the extreme ratio tends to one. This proves slow variation of $`D_n`$ without any tail assumption.

### 5.2. Locating the weight levels from the extreme zeros

Assume now that $`D_n`$ varies slowly and the tails are monotone as in Theorem 2. Nesting gives $`D_{n+1}/D_n\to1`$ by comparison with $`D_{2n}`$. For any indices $`m,n`$, each endpoint displacement is bounded by $`|D_m-D_n|`$.

Fix $`0<\delta<1/4`$ and put

```math
 E_n=[u_n+\delta D_n,v_n-\delta D_n],\qquad
 G_n=\sup\big(\{0\}\cup\{-\log w(x):x\in E_n,\ |x|\ge X\}\big).
```

Each $`G_n`$ is finite by positivity and monotonicity on bounded portions of the tails. We show $`G_n=O_\delta(n)`$.

Let $`P`$ be the real polynomial of norm one representing an eigenvector at $`v_n`$. The probability $`P^2\,d\mu`$ has mean $`v_n`$. If $`p`$ is its coordinate vector padded by a last zero, $`J_{n+1}p`$ represents $`xP`$ exactly, because $`\deg(xP)\le n`$. Hence

```math
 \begin{aligned}
 \int(x-v_n)^2 P^2\,d\mu
 &=\|(J_{n+1}-v_n I)p\|_2^2
 \\ &\le(v_{n+1}-v_n)(v_n-u_{n+1})
 \\ &\le D_{n+1}(D_{n+1}-D_n)=o(D_n^2).
 \end{aligned}
```

For the first inequality average $`(v_{n+1}-t)(t-u_{n+1})\ge0`$ over the eigenvalues of $`J_{n+1}`$ with weights the squared coordinates of $`p`$ in its eigenbasis. This finite law has mean $`v_n`$ and gives the displayed variance. The same bound holds for the polynomial at $`u_n`$, with the two factors $`(v_{n+1}-u_n)(u_n-u_{n+1})`$. Consequently for large $`n`$ each polynomial puts at least half of its squared mass within $`\delta D_n/2`$ of its own endpoint.

Set $`m=\lfloor n/2\rfloor`$. Removing $`(-X,X)`$ from $`E_m`$ leaves a component of length at least $`((1-2\delta)D_m-2X)/2`$, which exceeds $`D_n/10`$ eventually since $`D_m\sim D_n\to\infty`$. On a subinterval $`B`$ of length $`D_n/10`$ we have $`w\ge e^{-G_m}`$. For either eigenvector polynomial, (8) on $`B`$ and (9) give

```math
 \max_{[u_n-D_n,v_n+D_n]} |P|^2
 \le \frac{10n^2}{D_n}\,e^{G_m}120^{2n}
 \le D_n^{-1}\exp(G_m+Cn)
```

with an absolute constant $`C`$. Indeed $`B\subset K_n`$, so the absolute value of the coordinate based on $`B`$ is at most $`60`$ on the displayed interval.

For $`x\in E_n`$ with $`x\ge X`$, the interval of concentration at $`v_n`$ lies entirely to the right of $`x`$, so $`w\le w(x)`$ throughout it. For $`x\le-X`$ in $`E_n`$, use the interval at $`u_n`$ to the left. Integrating the last bound over the appropriate interval of length $`\delta D_n`$ shows

```math
 \tfrac12\le \delta w(x)\exp(G_m+Cn).
```

Thus $`G_n\le G_{\lfloor n/2\rfloor}+C_\delta n`$ for large $`n`$. Iterating down to a fixed finite range proves the asserted linear bound.

Fix $`s>0`$. Choose $`0<c<1`$ so small that $`G_{\lfloor cn\rfloor}\le sn`$ eventually. Then $`E_{\lfloor cn\rfloor}\subset I(sn)`$, since the central gap is included by definition. This gives $`\liminf W(sn)/D_n\ge1-2\delta`$.

For the reverse bound choose $`C'>1`$ with $`2C'\log(1+\delta)>s`$, and put $`N=\lceil C'n\rceil`$, $`z_N=(u_N+v_N)/2`$. If $`b_+(sn)>v_N+\delta D_N`$, the interval

```math
 [v_N+\delta D_N/2,v_N+\delta D_N]
```

lies above $`X`$ for large $`n`$, since $`v_N\ge v_1`$, and has weight at least $`e^{-sn}`$. On the left an overshoot $`-b_-(sn)<u_N-\delta D_N`$ gives the same bound on $`[u_N-\delta D_N,u_N-\delta D_N/2]`$ since $`u_N\le u_1`$. Either interval has $`|x-z_N|\ge(1+\delta)D_N/2`$. Squaring (4) for $`(x-z_N)^{N-1}`$ and dividing by $`(D_N/2)^{2N-2}`$ would give

```math
 M\ge \frac{\delta D_N}{2}\,e^{-sn}(1+\delta)^{2N-2},
```

whose right side tends to infinity. Neither overshoot is possible eventually. Since $`D_N\sim D_n`$ by squeezing between fixed multiples, $`\limsup W(sn)/D_n\le1+2\delta`$.

Letting $`\delta\downarrow0`$ yields $`W(sn)\sim D_n`$ for each fixed $`s>0`$. For $`n\le t\le n+1`$ the bounds $`W(sn)\le W(st)\le W(s(n+1))`$ are both asymptotic to $`D_n`$. Applying this also with $`s=1`$ proves slow variation of $`W`$ on real arguments.

## 6. Sufficiency in Theorem 2

Assume $`W(cs)/W(s)\to1`$ for every $`c>0`$. We locate $`K_n`$ by controlling all the Rayleigh quotients from above and below, then compare monic norms on $`K_n`$ and $`I(sn)`$.

### 6.1. A uniform bound on the level interval

For fixed $`s>0`$ and $`\deg P\le n`$,

```math
 \|P\|_{\infty,I(sn)}\le \exp(sn/2+o(n))\|P\|_\mu .
 \tag{11}
```

Indeed put $`\ell_\pm=b_\pm(sn)-X`$. Both lengths tend to infinity. On each of $`[-b_-(sn),-X]`$ and $`[X,b_+(sn)]`$, we have $`w\ge e^{-sn}`$ almost everywhere. By (8) the corresponding suprema are at most $`(n+1)e^{sn/2}\|P\|_\mu/\sqrt{\ell_\pm}`$. To cover $`[-X,X]`$, extrapolate from the right-hand interval. Its affine coordinate has modulus at most $`1+4X/\ell_+=1+o(1)`$ there. By (9) this costs a factor $`\exp(o(n))`$. All errors in (11) are uniform in $`P`$ for fixed $`s`$.

### 6.2. The extreme zeros cannot lie far outside

For all sufficiently large $`t`$ we have $`W(2t)\le2W(t)`$, so iteration and monotonicity give $`W(n)=O(n)`$. Also $`W(32n)\le2W(n)`$ eventually by slow variation. For integer $`j\ge0`$ consider

```math
 S_j=I(2^{j+1}32n)\setminus I(2^j32n).
```

The length of $`S_j`$ and $`|x|`$ on $`S_j`$ are at most $`2^{j+2}W(n)`$ by the two bounds on widths. There $`w(x)\le e^{-32\cdot2^j n}`$. Take $`\deg P<n`$ and $`\|P\|_\mu=1`$. In coordinates based on $`I(n)`$ the modulus of the argument on $`S_j`$ is at most $`2^{j+3}+1`$ since $`0\in I(n)`$. By (11) at $`s=1`$ and (9),

```math
 |P(x)|\le e^{n/2+o(n)}(2^{j+5})^n\quad (x\in S_j).
```

The error in the exponent is independent of $`j`$. The intervals exhaust both tails, so

```math
 \begin{aligned}
 \int_{\mathbb R\setminus I(32n)} |x|P^2\,d\mu
 &\le W(n)^2e^{o(n)}
 \sum_{j\ge0} 2^{2j+4}
 \exp\!\left(n\left[1+2(j+5)\log 2-32\cdot2^j\right]\right)
 \\ &=o(1).
 \end{aligned}
 \tag{12}
```

In fact the bracket is at most $`-16\cdot 2^j`$, and $`2^j\ge j+1`$ gives a geometric bound on the sum. The integral over $`I(32n)`$ of $`xP^2\,d\mu`$ belongs to $`I(32n)`$ since the mass there is at most one and the interval contains zero. Taking the extreme Rayleigh quotients gives numbers $`\epsilon_n\ge0`$ tending to zero with

```math
 K_n\subset [-b_-(32n)-\epsilon_n,b_+(32n)+\epsilon_n].
 \tag{13}
```

In particular $`\limsup D_n/W(n)\le1`$.

### 6.3. The span and the two endpoints

For fixed $`s>0`$, use the minimum monic sup norm of §4 on $`I(sn)`$ and then (11) for $`P_{n-1}`$. In the opposite direction, the monic Chebyshev polynomial of degree $`n-1`$ on $`K_n`$ is a competitor for the minimum $`\mu`$-norm. Apply (4) to that competitor. We get

```math
 2e^{-sn/2-o(n)}\left(\frac{W(sn)}4\right)^{n-1}
 \le\|P_{n-1}\|_\mu
 \le 2\sqrt M\left(\frac{D_n}4\right)^{n-1}.
 \tag{14}
```

Taking $`(n-1)`$st roots and then the lower limit gives $`\liminf D_n/W(n)\ge e^{-s/2}`$. Now let $`s\downarrow0`$. Thus $`D_n\sim W(n)`$.

The sum of the two nonnegative gaps in (13) is $`W(32n)+2\epsilon_n-D_n=o(W(n))`$. Each gap is therefore $`o(W(n))`$. The intervals $`I(t)`$ are nested, so for any fixed $`s>0`$ the sum of absolute endpoint differences between $`I(sn)`$ and $`I(32n)`$ equals $`|W(sn)-W(32n)|=o(W(n))`$. This proves the endpoint assertion even if one radius is negligible compared with the other.

### 6.4. From the monic norms to the arcsine law

Together with $`D_n\sim W(n)`$, (14) gives $`D_n/\|P_{n-1}\|_\mu^{1/(n-1)}\to4`$ by letting $`s\downarrow0`$ after taking limits. This is the sufficient coefficient criterion of P. Erdős and G. Freud, Theorem 1.1(a), <https://users.renyi.hu/~p_erdos/1974-13.pdf#page=2>. We take the positive span, following the normalization of the extreme zeros on p. 522. We include a direct proof of the zero distribution.

We have $`D_{n+1}/D_n\to1`$, since $`W(n)\le W(n+1)\le W(2n)`$. In the coordinate of $`I(sn)`$ the points of $`K_n`$ have modulus at most $`1+o(1)`$ by the endpoint assertion. Apply (9) and (11) to $`P_n`$, then the upper bound of (14) at index $`n+1`$. This yields

```math
 \|P_n\|_{\infty,K_n}\le e^{sn/2+o(n)}\,2\sqrt M
 \left(\frac{D_{n+1}}4\right)^n,\qquad
 \limsup_{n\to\infty}\frac4{D_n}\|P_n\|_{\infty,K_n}^{1/n}\le1 ,
```

where the last inequality follows by sending $`s\downarrow0`$.

Introduce the polynomial

```math
 F_n(z)=\prod_{j=1}^n(z^2-2t_{j,n}z+1)
       =\prod_{j=1}^n(1-e^{i\theta_{j,n}}z)(1-e^{-i\theta_{j,n}}z),
```

whose roots are on the unit circle. We have $`F_n(0)=1`$. For $`z=e^{i\theta}`$ the quadratic factor is $`2z(\cos\theta-t_{j,n})`$, so

```math
 |F_n(e^{i\theta})|=\left(\frac4{D_n}\right)^n
 \left|P_n\left(\frac{u_n+v_n}2+\frac{D_n}2\cos\theta\right)\right| .
```

The logarithm of the maximum modulus on that circle is nonnegative and $`o(n)`$. Fix $`0<r<1`$. By the maximum modulus principle $`\log |F_n(re^{i\theta})|`$ is bounded above by the same $`o(n)`$. Its mean is zero by harmonicity, so its integral in absolute value is twice the integral of its positive part and hence $`o(n)`$. The absolutely convergent series for $`\log(1-z)`$ in the open disk gives the cosine coefficient at each integer $`k\ge1`$ as

```math
 -\frac{2r^k}{k}\sum_{j=1}^n\cos(k\theta_{j,n})
 =-\frac{2r^k}{k}\sum_{j=1}^n T_k(t_{j,n}) .
```

Thus $`\int T_k\,d\nu_n\to0=\int T_k\,d\rho`$ for each $`k\ge1`$. The constant moments agree. The Chebyshev polynomials span all polynomials, so uniform approximation of continuous functions proves (1). This completes the equivalence.

## 7. Dilation on a ray and the role of symmetry

On either monotone tail write $`Q_\pm(x)=-\log w(\pm x)`$ for $`x\ge X`$. These functions are nondecreasing and tend to infinity. Consider one tail, and write $`q`$ for its function and $`b`$ for the corresponding radius. We claim that slow variation of $`b`$ is equivalent to

```math
 \frac{q(\lambda x)}{q(x)}\longrightarrow\infty
 \quad\text{for every fixed }\lambda>1 .
 \tag{15}
```

If (15) fails, there are $`\lambda>1`$, $`C>1`$ and arbitrarily large $`x`$ with $`q(\lambda x)\le Cq(x)`$. Put $`s=q(x)/2`$. Then $`b(s)\le x`$ and $`b(2Cs)\ge\lambda x`$, contradicting slow variation. Conversely, failure of slow variation for the nondecreasing $`b`$ gives $`c,\lambda>1`$ with $`b(cs)\ge\lambda b(s)`$ for arbitrarily large $`s`$, by inverting the comparison if necessary. Choose $`1<\alpha<\beta<\lambda`$. Then $`q(\alpha b(s))>s`$ and $`q(\beta b(s))\le cs`$, contradicting (15) at $`\beta/\alpha`$. Neither direction substitutes an endpoint into an inverse identity at a jump.

Condition (2) on this ray implies (15). For each integer $`j\ge1`$, apply (2) successively at dilation $`\lambda^{1/j}`$, choosing $`0<\varepsilon<\lambda^{1/j}-1`$. Eventually $`q(\lambda x)>2^j q(x)`$. Conversely (15) at $`1+\varepsilon`$ and monotonicity give (2). Thus (2) forces both radii to vary slowly, and then their sum varies slowly. For even weights $`W=2b_+`$, proving equivalence with (2) in that case.

In fact the arcsine limit under the tail hypotheses forces (3). Slow variation gives $`W(t)=O(t^\alpha)`$ for each $`\alpha>0`$ by iterating $`W(2t)\le2^\alpha W(t)`$ from a sufficiently large threshold. Since $`x\le b(q(x))\le W(q(x))`$ on either tail for large $`x`$, taking $`0<\alpha<1/k`$ gives $`q(x)-x^k\to\infty`$.

Here is why (2) need not be necessary without symmetry. On $`x\ge1`$ take $`Q_+(x)=e^x`$ and take $`Q_-(x)=\exp(4^j)`$ on $`2^j\le x<2^{j+1}`$ for integers $`j\ge0`$. Set $`w(\pm x)=e^{-Q_\pm(x)}`$ there and $`w=1`$ on $`(-1,1)`$. Both tails satisfy (3), since $`Q_-(x)\ge\exp(x^2/4)`$. For large $`s`$ we have $`b_+(s)=\log s`$ and $`b_-(s)\le2\sqrt{\log s}`$. Hence $`W(s)\sim\log s`$, giving (1) by Theorem 2. But $`Q_-(3\cdot 2^j/2)=Q_-(2^j)`$ at every level. The negative tail fails (2).

## Appendix. A different entire weight with a point-mass limit

Without monotonicity, (3) permits the contracted zeros to converge to $`\delta_0`$ through **all** degrees. We give a separate even weight. Narrow peaks far from zero force large extreme zeros, yet a subspace of polynomials of small codimension can suppress the contribution of those peaks.

### A.1. The weight and its extreme scale

Put $`\mathcal B=\{\pm2^j:j=1,2,\ldots\}`$, $`F(z)=\exp(-\exp(z^2))`$, and set

```math
 w(z)=F(z)+\sum_{b\in\mathcal B}
 \exp(-e^{|b|})F(z-b)\exp\big(-e^{4b^2}(z-b)^2\big).
 \tag{A1}
```

For $`|z|\le L`$ and sufficiently large $`|b|`$, we have $`\mathop{\mathrm{Re}}((z-b)^2)\ge b^2/2`$ and $`|F(z-b)|\le\exp(e^{(|b|+L)^2})`$. The summands are then bounded by $`e^{-b^2}`$ on this disk, proving local uniform convergence. Thus $`w`$ is entire and even. On the real line it is strictly positive and bounded. For $`|x|\ge4`$,

```math
 w(x)\le C\exp\big(-\tfrac12 e^{|x|/2}\big).
 \tag{A2}
```

For $`|b|\ge |x|/2`$, bound half the exponent in the coefficient by $`-\tfrac12 e^{|x|/2}`$ and sum the remaining factors $`\exp(-e^{|b|}/2)`$. For $`|b|<|x|/2`$, use $`F(x-b)\le\exp(-e^{x^2/4})`$ and sum the coefficients. The initial term satisfies the same bound. This proves (3) and finiteness of all moments. Each peak needs its factor $`F(z-b)`$, since a single positive Gaussian term alone would preclude (3).

Use §2 for this new weight and write $`H_n=v_n=-u_n`$. For each sufficiently large degree $`n`$, choose the unique positive $`R\in\mathcal B`$ with $`e^R\le n<e^{2R}`$. On $`[R,R+e^{-2R^2}]`$ the term centered at $`R`$ is at least $`\exp(-e^R-e-1)`$. Applying (4) to $`x^{n-1}`$ yields

```math
 M H_n^{2n-2}\ge \int |x|^{2n-2}\,d\mu
 \ge R^{2n-2}\exp(-2R^2-e^R-e-1).
```

Taking roots gives $`H_n\ge R/3`$ eventually, since $`(2R^2+e^R+e+1+\log M)/(2n-2)\le1/2+o(1)`$.

### A.2. Suppressing the peaks

Fix $`0<\delta<1`$ and put

```math
 \mathcal B_R=\{b\in\mathcal B:\delta R/2\le |b|\le16R\},\qquad
 m=\left\lceil\frac{8n\log(16R)}{\delta^2R^2}\right\rceil .
```

The set $`\mathcal B_R`$ has $`O_\delta(1)`$ elements by geometric spacing. In the real polynomials of degree less than $`n`$, let $`V_n`$ consist of those vanishing to order at least $`m`$ at each such center. The codimension is at most $`m|\mathcal B_R|=o_\delta(n)`$, since each center imposes at most $`m`$ linear conditions.

For $`P\in V_n`$ with $`\|P\|_\mu=1`$, we have $`w\ge e^{-e}`$ on $`[-1,1]`$, so (8) and (9) imply

```math
 \|P\|_{\infty,[-1,1]}\le Cn,\qquad |P(x)|\le Cn(2|x|)^n\quad (|x|\ge1).
 \tag{A3}
```

We show uniformly in these polynomials that

```math
 \int_{|x|\ge\delta R} |x|P(x)^2\,d\mu(x)=o_\delta(1).
 \tag{A4}
```

For $`t=|x|\ge8R`$ and large $`R`$, we have $`2n\log(2t)\le e^{t/2}/4`$ and $`2\log n\le e^{t/2}/8`$, since $`n<e^{2R}`$ and $`e^{t/2}/\log(2t)`$ increases eventually. By (A2) and (A3) the integrand with respect to $`dx`$ is at most $`Ct\exp(-e^{t/2}/8)`$, whose tail integral tends to zero.

Next let $`\delta R\le|x|\le8R`$. If $`|x-b|\le e^{-b^2}`$ for some $`b\in\mathcal B_R`$, write $`P(x)=(x-b)^m S(x)`$. Since $`|b|\ge2`$, (A3) gives $`\|S\|_{\infty,[-1,1]}\le Cn`$. Extrapolation by (9) yields

```math
 |P(x)|\le Cn(16R)^n e^{-m b^2}\le Cn(16R)^{-n},
```

since $`m b^2\ge2n\log(16R)`$. Boundedness of $`w`$ and total length at most $`16R`$ show this part contributes $`o(1)`$.

Elsewhere in the same region, $`e^{4b^2}(x-b)^2\ge e^{2b^2}\ge e^{\delta^2 R^2/2}`$ for $`b\in\mathcal B_R`$. For all other centers $`|x-b|\ge\delta R/2`$. Thus (A1), including its initial term, gives $`w(x)\le C\exp(-e^{\delta^2R^2/4})`$. By (A3) the contribution is bounded by

```math
 CR^2 n^2(16R)^{2n}\exp(-e^{\delta^2 R^2/4})=o_\delta(1),
```

since $`n<e^{2R}`$. This proves (A4).

Every unit vector in $`V_n`$ therefore has Rayleigh quotient of absolute value at most $`\delta R+o_\delta(1)`$. If more than $`\mathop{\mathrm{codim}}V_n`$ eigenvalues exceeded this bound, their spectral subspace would meet $`V_n`$ nontrivially. Apply the same argument to $`-J_n`$. At most $`2\mathop{\mathrm{codim}}V_n=o_\delta(n)`$ eigenvalues lie outside the resulting interval. After division by $`H_n\ge R/3`$, all but $`o_\delta(n)`$ zeros lie within $`3\delta+o_\delta(1)`$ of zero. Taking $`n\to\infty`$ and then $`\delta\downarrow0`$ proves $`\nu_n\Rightarrow\delta_0`$. The fraction in the open arc $`(\pi/3,2\pi/3)`$ tends to one.

The weight here fails eventual monotonicity. For positive dyadic $`R`$ every center is at distance at least $`R/4`$ from $`3R/4`$, so $`w(3R/4)\le C\exp(-e^{R^2/16})`$ whereas $`w(R)\ge\exp(-e^R-1)`$. In particular this example also fails (2).
