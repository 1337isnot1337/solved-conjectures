# Covering a cube by a deadline in transient simple random walk

OpenAI Codex and Cinna Davis · 26 December 2026

How much time does a single walk need to cover a large cube at the same logarithmic cost as eventual coverage? In dimensions three and four, every fixed multiple of the volume times the logarithm of the radius costs more. In dimensions at least five, a finite multiple suffices. We determine the rate at every fixed multiple and the largest cube a walk covers in a window of the corresponding length. The difference between dimensions comes from the square integrability at infinity of the exterior potential of the cube.

## 1. The two time constraints

Let $`S`$ be discrete-time simple random walk on $`\mathbb Z^d`$, $`d\ge3`$. Under $`P_y`$ it starts at $`y`$ and takes independent steps uniform on the $`2d`$ signed coordinate vectors. Use Euclidean norm $`|\cdot|`$, natural logarithms and integer radii. Write

```math
\begin{aligned}
 D&=[-1,1]^d,\qquad v=2^d,\qquad D_r=rD\cap\mathbb Z^d,
 \\ H_r&=\inf\{j\ge0:D_r\subseteq\{S_0,\ldots,S_j\}\},
 \\ G(x)&=\sum_{j\ge0}P_0(S_j=x),\qquad g=G(0),
 \\ L_r&=r^{d-2}\log r,\qquad t_r=r^d\log r=r^2 L_r .
\end{aligned}
```

An empty infimum is infinite. For finite nonempty $`K\subset\mathbb Z^d`$ let $`T_K^+`$ be the first visit at a strictly positive time. Set

```math
 \mathop{\mathrm{cap}}(K)=\sum_{x\in K}P_x(T_K^+=\infty),
 \qquad c_d=\lim_{r\to\infty}r^{2-d}\mathop{\mathrm{cap}}(D_r).
```

The rate uses the following capacity with killing. For $`s>0`$ put

```math
 C(s)=\min_{\substack{h\in H^1(\mathbb R^d)\\h=1\ {\rm a.e.\ on}\ D}}
 \left(\frac{1}{2d}\int_{\mathbb R^d}|\nabla h|^2+s\int_{\mathbb R^d}h^2\right).
```

Section 3 proves that $`C(0+)=c_d\in(0,\infty)`$. Put $`C(0)=c_d`$ and define

```math
 A(s)=2g C(s),\qquad \alpha_0=2gv,\qquad \alpha_*=A'(0+),
 \qquad I(\alpha)=\sup_{s\ge0}\{A(s)-s\alpha\}.
```

### Theorem A. A prescribed cube

Take finite real deadlines, rounded down to whole steps, and set $`\log 0=-\infty`$. The starting site counts at time zero. The elapsed time includes all steps through the last required visit.

For any deterministic deadlines $`T_r\ge0`$ with $`T_r/t_r\to\alpha\in(0,\infty)`$,

```math
 \lim_{r\to\infty}\frac{\log P_0(H_r\le T_r)}{L_r}
 =\lim_{r\to\infty}\frac{\log\sup_{y\in\mathbb Z^d}P_y(H_r\le T_r)}{L_r}
 =-I(\alpha).
 \tag{1}
```

The second limit concerns the best starting point. No lower bound uniform over distant starting points is intended.

The rate is infinite for $`\alpha\le\alpha_0`$, including equality. This means decay faster than $`\exp(-M L_r)`$ for every fixed $`M>0`$. Above $`\alpha_0`$ it is finite and continuous. It decreases strictly from infinity to $`A(0)=2gc_d`$ as $`\alpha`$ runs from $`\alpha_0`$ to $`\alpha_*`$. The upper threshold satisfies

```math
 \alpha_*=\infty\quad(d=3,4),\qquad
 \alpha_0\lt\alpha_*\lt\infty\quad(d\ge5).
```

In the latter case $`I(\alpha)=A(0)`$ for all $`\alpha\ge\alpha_*`$. For finite deadlines with $`T_r/t_r\to\infty`$, both limits in (1) equal $`-A(0)`$, also the value for the event $`H_r\lt\infty`$.

### Theorem B. A moving window

Start the walk at zero. For large $`n`$ and $`\beta>0`$ put

```math
 b_n=\left(\frac{(d-2)\log n}{2g c_d\log\log n}\right)^{1/(d-2)},
 \qquad W_n(\beta)=\lfloor\beta b_n^d\log b_n\rfloor .
```

Let $`R_n(\beta)`$ be the greatest integer $`r\ge0`$ for which some $`z\in\mathbb Z^d`$ and some integers $`1\le i\le j\le n`$ satisfy

```math
 j-i\le W_n(\beta),\qquad z+D_r\subseteq\{S_i,\ldots,S_j\}.
```

Write $`\mathcal C_n(\beta)`$ for all centres attaining this radius. There is a unique solution $`\rho=\rho(\beta)`$ of

```math
 \rho^{d-2} I(\beta/\rho^d)=2g c_d,\qquad
 0\lt\rho\lt(\beta/\alpha_0)^{1/d}.
 \tag{2}
```

Almost surely, simultaneously for every $`\beta>0`$,

```math
 \frac{R_n(\beta)}{b_n}\longrightarrow\rho(\beta),\qquad
 \max_{z\in\mathcal C_n(\beta)}
 \left|\frac{\log(1+|z|)}{\log n}-\frac12\right|\longrightarrow0 .
 \tag{3}
```

Thus the greatest number of sites in a covered cube is asymptotic to $`2^d\rho(\beta)^d b_n^d`$. The function $`\rho`$ is continuous, increases strictly until it reaches 1 and tends to 1 as $`\beta\to\infty`$. In dimensions three and four it is below 1 for every finite $`\beta`$. In higher dimensions it equals 1 exactly for $`\beta\ge\alpha_*`$. This equality concerns the limiting ratio only. We make no assertion about eventual equality of the integer radii or of the sets of maximisers.

The proof also gives (3) for windows of any integer lengths $`w_n`$ with $`w_n/(b_n^d\log b_n)\to\beta\in(0,\infty]`$, on the same event of probability one, with $`\rho(\infty)=1`$. This includes the unrestricted range at times $`1,\ldots,n`$.

## 2. Earlier results and what depends on elapsed time

Erdős and Révész asked about the volume and location of the largest completely covered cube in Questions 16 and 17 of [ER87]. We continue the coordinate convention of their square definition. Their questions concern the whole range up to time $`n`$. The window in Theorem B adds a restriction on the span of the visits. For unrestricted balls, Theorem 1* of [ER91], building on Révész's bounds in Theorem A there, gives the almost sure limit $`1/(d-2)`$ for the logarithm of the maximal radius divided by $`\log\log n`$. Inclusions between balls and cubes transfer that limit.

For a single walk, Li, Shi and Xu [LSX, (0.11)] state the lower bound for eventual coverage and assert sharpness in the paragraph that follows. Their $`Q(0,2r+1)`$ is exactly $`D_r`$, with the walk starting at its centre. The Brownian capacity in their formula satisfies $`2^{d-2}\mathop{\mathrm{cap}}_{\mathbb R^d}([0,1]^d)=d c_d`$ by scaling and [LS, (1.5)]. Their cost is therefore $`2gc_d L_r`$ to leading order.

The unrestricted cost also follows from the positive-level interlacement result of Li and Shi [LS, Proposition 0.6] by Li's comparison [Li, (6)–(14)] for disconnection. Here are the details of the implication. Use $`K=D_r`$, $`N=r`$ and the closed cube $`D=[-1,1]^d`$, so that $`ND\cap\mathbb Z^d=K`$. At level $`u=\gamma dg\log N`$, $`0\lt\gamma\lt2/d`$, the interlacement coverage probability $`p_{\rm I}`$ satisfies

```math
 L_r^{-1}\log p_{\rm I}\ \longrightarrow
 \ -dg c_d(\sqrt\gamma-\sqrt{2/d})^2 .
```

In the finite-set representation [Li, (8)] the trace in $`K`$ comes from a Poisson number of independent walks, of mean $`\ell=u\mathop{\mathrm{cap}}(K)`$, started with normalised equilibrium law $`\mu(x)=P_x(T_K^+=\infty)/\mathop{\mathrm{cap}}(K)`$ on $`K`$. Let $`p`$ be one such walk's chance of covering $`K`$. For fixed $`q>1`$ and sufficiently small fixed $`t=t(q)>0`$,

```math
 (1-e^{-\ell})p\le p_{\rm I}
 \le C_q e^{\ell/t} p^{1-1/q}.
 \tag{4}
```

For the lower bound use the first walk if present. For the upper bound let the number of walks be geometric with probability $`(1-t)t^{k-1}`$ of $`k\ge1`$. The Poisson probabilities for $`k\ge1`$ are bounded by $`t e^{\ell/t}/(1-t)`$ times these probabilities, and an empty trace cannot cover.

To compare the geometric union to one walk, record excursions from $`K`$ until exit from a sufficiently large concentric box of fixed side ratio. From each exit point $`z`$ the entrance kernel $`k(z,y)`$ back into $`K`$ dominates $`c_1\mu(y)`$ and has row sum at most $`q_0\lt1`$, uniformly in $`r`$ [Li, (6)]. If $`q(z)=\sum_y k(z,y)`$, the procedure with geometric restarts replaces the entrance kernel by

```math
 k(z,y)+t(1-q(z))\mu(y)\le (1+t/c_1)k(z,y).
```

Indeed, a restart is possible only after a walk fails to return. The first entrance law and each within-excursion law are unchanged, and the final stopping factor is multiplied by $`1-t`$. The number $`M`$ of excursions of one walk has tail at most $`q_0^{m-1}`$ at $`m\ge1`$. Choose $`t`$ so $`q_0(1+t/c_1)^q\lt1`$. Applying Hölder to the single-walk coverage indicator times $`(1+t/c_1)^{M-1}`$ gives (4). The argument uses Li's comparison before the final choice of parameters for disconnection.

Take $`r\to\infty`$, then $`\gamma\downarrow0`$ at fixed $`q,t`$, then $`q\to\infty`$ in (4), using $`\ell/L_r\to\gamma dg c_d`$. This gives $`L_r^{-1}\log p\to-2gc_d`$. Starting points inside $`K`$ change the probability by at most a polynomial factor, by first hitting a specified point with probability at least $`c r^{2-d}`$. Starts outside reduce to first entrance. Zero interlacement intensity itself would give an empty trace.

Even the unrestricted radius equivalent and escape exponent follow from this cost. Section 7 gives the reduction, including why a loose polynomial deadline suffices. The excursion comparison loses the time between visits.

There is also an earlier implication for short deadlines. Projection modulo $`m=2r+1`$ takes coverage of $`D_r`$ to coverage of the entire torus. If $`\alpha\lt\alpha_0`$, choose

```math
 \frac{\alpha}{dgv}\lt\gamma'\lt\frac{2}{d}.
```

Eventually $`T_r\lt\gamma'g m^d\log(m^d)`$. The upper bound [LSX, (0.6), Corollary 0.3 and Appendix A] is $`\exp(-m^{d(1-\gamma')+o(1)})`$, uniformly over starting points by translation. This proves the strict subthreshold part of (1) and, by the union bound of §7, the weak bound $`\rho(\beta)\le(\beta/\alpha_0)^{1/d}`$. At equality the power estimate leaves the logarithmic factor undetermined. A torus visit can use a different lift of a site, so coverage of the torus gives no converse implication.

We prove (1)–(3) directly below. We first charge a factor $`e^{-s/r^2}`$ for every step, including steps outside the cube. This gives a transform for the full elapsed time. The upper estimate uses the visits to well-separated sites, the lower estimate a reversible chain of successive visits to an enlarged cube. We then recover deterministic deadlines by tilting at fixed positive values of $`s`$.

## 3. Scaling the capacity with killing

Let $`P`$ denote the walk kernel. We use the following estimates from [LL, Theorems 2.1.3 and 4.3.1]. For every fixed $`0\lt B\lt\infty`$ and all sufficiently large $`j`$,

```math
 \begin{aligned}
 \sup_x P^j(0,x)&\le C(1+j)^{-d/2},
 \\ P^j(0,x)+P^{j+1}(0,x)&\ge c_B j^{-d/2}\quad (|x|\le B\sqrt j),
 \\ G(x)&\asymp (1+|x|)^{2-d}.
 \end{aligned}
 \tag{5}
```

The second estimate accommodates the two parities. We also use interior Harnack [LL, Theorem 6.3.9]. Constants in inequalities may depend on the dimension and fixed auxiliary parameters.

For $`\lambda\ge0`$ retain each next step independently with probability $`p=e^{-\lambda}`$, stopping before the first step not retained. The start counts as a visit. Write $`P_y^\lambda`$ for this path law. With $`p=1`$ the path is infinite. Define

```math
 \begin{aligned}
 G_\lambda&=\sum_{j\ge0}p^jP^j,
 \\ e_{K,\lambda}(x)&=\mathbf1_K(x)\bigl(1-E_x[p^{T_K^+}\mathbf1_{\{T_K^+\lt\infty\}}]\bigr),
 \\ \mathop{\mathrm{cap}}_\lambda(K)&=\sum_x e_{K,\lambda}(x).
 \end{aligned}
```

Here and below a discounted expression restricted to a finite hitting time is taken to be zero on the complementary event. At $`\lambda=0`$ these are the ordinary Green kernel, equilibrium measure and capacity. Decomposing according to the last visit to $`K`$ gives $`h=G_\lambda e_{K,\lambda}\le1`$, equal to one on $`K`$. Transience justifies the decomposition even at zero.

For $`\lambda>0`$ the operator $`G_\lambda=(1-pP)^{-1}`$ is positive definite on $`\ell^2`$. The identity $`(1-pP)h=e_{K,\lambda}`$ makes the cross term with any variation vanishing on $`K`$ zero. Consequently, with $`e_i`$ the coordinate unit vectors,

```math
 \mathop{\mathrm{cap}}_\lambda(K)=
 \min_{\substack{f\in\ell^2(\mathbb Z^d)\\ f=1\ {\rm on}\ K}}
 \left\{\frac{p}{2d}\sum_{x,i}(f(x+e_i)-f(x))^2
       +(1-p)\sum_x f(x)^2\right\}.
 \tag{6}
```

For all $`\lambda\ge0`$ the reciprocal capacity is the minimum of $`\langle\nu,G_\lambda\nu\rangle`$ over probability measures on $`K`$. Indeed, the normalised equilibrium measure has constant potential on $`K`$, so the cross term with a signed difference of mass zero vanishes. The remaining quadratic form is nonnegative, also at zero by entrywise convergence on finite sets as $`\lambda\downarrow0`$.

For fixed $`s,b>0`$ and integer $`k_r=br+O(1)`$ we claim

```math
 r^{2-d}\mathop{\mathrm{cap}}_{s/r^2}(D_{k_r})
 \ \longrightarrow\ C_b(s)=b^{d-2}C(b^2s).
 \tag{7}
```

The right side is the variational minimum for $`bD`$ by a change of scale. For the upper bound sample a smooth compactly supported function equal to one near $`bD`$ on the lattice of mesh $`1/r`$. Riemann sums in (6) give its continuum energy. These tests suffice. Dilate an admissible function by replacing $`h(x)`$ with $`h(x/(1+\delta))`$, changing the two terms by factors $`(1+\delta)^{d-2}`$ and $`(1+\delta)^d`$. Cut it off at large distances using cutoffs tending to one with bounded gradients, and mollify within the margin created by dilation. Both operations approximate the dilated function in $`H^1`$.

For the lower bound extend a lattice minimiser as a constant on each cell $`x/r+[0,1/r)^d`$, obtaining $`u_r`$. The scaled minimum is

```math
 \frac{p}{2d}\sum_i\|r(u_r(\cdot+e_i/r)-u_r)\|_2^2
       +r^2(1-p)\|u_r\|_2^2,\qquad p=e^{-s/r^2}.
```

Both coefficients have positive limits. Along a subsequence attaining the lower limit, pass to weak $`L^2`$ limits of the functions and differences. Translating against a smooth compactly supported test identifies the difference limits as the weak derivatives of the function limit. The limit equals one on every compact subset of the interior of $`bD`$, hence almost everywhere on $`bD`$. Weak lower semicontinuity proves (7).

To identify the value at zero, discard times after $`r^2/\sqrt s`$ for $`0\lt s\lt1`$. By (5), uniformly for $`x\in D_r-D_r`$,

```math
 \begin{aligned}
 G(x)&\ge G_{s/r^2}(0,x)
 \\ &\ge e^{-\sqrt s}\left(G(x)-C r^{2-d}s^{(d-2)/4}\right)
 \ge (1-\delta_s)G(x),\qquad \delta_s\longrightarrow0
 \quad(s\downarrow0).
 \end{aligned}
```

Comparing minimum probability energies and taking reciprocals gives

```math
 (1-\delta_s)\mathop{\mathrm{cap}}_{s/r^2}(D_r)
 \le\mathop{\mathrm{cap}}(D_r)\le\mathop{\mathrm{cap}}_{s/r^2}(D_r).
```

A fixed small $`s`$ and (7) give strictly positive finite bounds for the lower and upper limits after scaling. Sending $`s\downarrow0`$ identifies both with $`C(0+)`$, which exists by monotonicity. This proves the claim about $`c_d`$ and extends (7) to $`s=0`$ by rescaling. We have used no $`H^1`$ minimiser at zero.

## 4. The transform and its upper bound

For fixed $`s\ge0`$ let $`\lambda=s/r^2`$ and let $`\mathcal F_r`$ denote coverage of $`D_r`$ by the retained path. Define

```math
 Z_{r,y}(s)=E_y[e^{-sH_r/r^2}\mathbf1_{\{H_r\lt\infty\}}]
           =P_y^\lambda(\mathcal F_r).
```

Indeed, the probability of retaining at least $`j`$ steps is $`e^{-\lambda j}`$. We will show

```math
 \lim_{r\to\infty} L_r^{-1}\log Z_{r,0}(s)
 =\lim_{r\to\infty} L_r^{-1}\log\sup_y Z_{r,y}(s)
 =-A(s).
 \tag{8}
```

### A weighted occupation bound

Fix $`0\lt\eta,\epsilon\lt1/4`$. Put $`m=\lfloor\eta r\rfloor`$, $`K=D_{r-m}`$, and let $`f`$ be the convolution of $`e_{K,\lambda}`$ with uniform probability on $`D_m`$. This nonnegative function is supported in $`D_r`$ and satisfies

```math
 F=\sum_x f(x)=\mathop{\mathrm{cap}}_\lambda(K)\asymp r^{d-2},\qquad
 \|f\|_\infty\le F/|D_m|=O(r^{-2}),\qquad G_\lambda f\le1 .
```

The last inequality averages translations of the last-exit identity. Let $`L_x`$ count visits to $`x`$ on the retained path and let $`V=\sum_x f(x)L_x`$. Then

```math
 \sup_y E_y^\lambda e^{\theta V}\le(1-\theta)^{-1}
 \qquad (0\lt\theta\lt1).
 \tag{9}
```

Ordering the $`k`$ time indices in $`V^k`$ bounds its expectation by $`k!`$ times the sum over weakly increasing indices. Survival probabilities multiply over the gaps, including zero gaps. The ordered sum results from applying $`u\mapsto G_\lambda(fu)`$ to the constant one $`k`$ times. Its supremum is at most one. Summation over $`k`$ gives (9).

### Visits to separated sites

We show that the probability of $`\mathcal F_r`$ together with

```math
 V\lt2(1-\epsilon)^4 g F\log r
 \tag{10}
```

is at most $`\exp(-a_r L_r)`$ for some $`a_r\to\infty`$, uniformly over starts. Fix a large integer $`l`$, independent of $`r`$. Partition $`D_r`$ by coordinates modulo $`10l`$. For one class $`I`$ use the inner boxes $`x+D_l`$ and outer boxes $`x+D_{3l}`$, $`x\in I`$. The outer boxes are disjoint, and a single exit step cannot land in another one.

Seek the first entrance into any inner box, including time zero. From this entrance keep a piece of path up to the first exit from its outer box. Repeat the search from that exit. There are almost surely finitely many pieces, even for the infinite walk by transience. Record the finite exterior strings, the order of the pieces, and each complete piece's entrance and exit sites. If death interrupts a piece, record just its entrance and the fact of interruption. Otherwise record exterior termination, or final nonreturn for the infinite walk. Leave the durations of the pieces and all absolute times unobserved.

Conditional on this countable record, the complete pieces are independent. For any compatible list of their strings, the joint weight is a factor determined by the exterior data times the product of $`(p/(2d))^k`$ over strings of lengths $`k`$, where $`p=e^{-\lambda}`$. An interrupted piece sums to a factor depending only on its entrance, and final nonreturn to a factor depending only on the last exit. Admissibility of each complete string imposes just its own first-exit and endpoint conditions. Normalising separately gives a walk in each box conditioned on successful exit at the specified site. Fixing the total elapsed time here would destroy this factorization.

Discard the site whose inner box contains the starting point, if any, and the site of any interrupted piece. Keep their boxes in the construction. Every visit to any remaining $`x\in I`$ belongs to one of its complete pieces. Such a piece enters at $`a`$ with $`\|a-x\|_\infty=l`$ and exits at $`b`$. Let its conditional probability of visiting $`x`$ be $`p_i`$ and its number of visits be $`N_i`$.

For the walk without killing, write $`\tau`$ for exit from $`x+D_{3l}`$, $`T_x`$ for first hitting $`x`$ from time zero, and $`h_b(z)=P_z(S_\tau=b)`$. The conditional hit probability is

```math
 P_a(T_x\lt\tau)\frac{h_b(x)}{h_b(a)}
 \le C G(a-x)/g\le C' l^{2-d}.
```

Indeed, Harnack compares $`h_b`$ throughout $`x+l[-1,1]^d`$ using the larger open cube $`x+l(-2,2)^d`$, and the unrestricted hitting probability is $`G(a-x)/g`$. For fixed $`l`$ the conditional probabilities with killing converge uniformly to these probabilities as $`r\to\infty`$. There are finitely many translated endpoint types, each feasible denominator has positive limit, and the extra path weight is $`p^\tau`$.

Given a hit and the prescribed successful exit, the count is geometric on the positive integers with mean

```math
 m_{l,\lambda}=\left(1-E_x[p^{T_x^+}\mathbf1_{\{T_x^+\lt\tau\}}]\right)^{-1},
 \qquad T_x^+=T_{\{x\}}^+ .
```

Each additional return contributes the same factor in the geometric series. Only the terminal excursion determines the exit site. Thus $`m_{l,\lambda}\le g`$, and its limit as $`r\to\infty`$ increases to $`g`$ as $`l\to\infty`$. Choose $`l`$ large and then $`r`$ large so that, conditionally on the record,

```math
 -\log(1-p_i)\le\frac{p_i}{1-\epsilon},\qquad
 E N_i=m_{l,\lambda}p_i\ge(1-\epsilon)g p_i,\qquad
 E N_i^2\le2g^2p_i .
 \tag{11}
```

### Coverage forces occupation

Call a remaining site deficient if $`\sum_{i\ {\rm at}\ x}p_i\lt2(1-\epsilon)^2\log r`$. Its conditional probability of no visit is the product of $`1-p_i`$ over its pieces, at least $`r^{-2+2\epsilon}`$ by (11). The miss events for different remaining sites of this class are conditionally independent. If there are at least $`r^{d-\epsilon}`$ deficient sites, the conditional probability of covering all of them is at most $`\exp(-r^{d-2+\epsilon})`$.

Otherwise write $`F_I=\sum_{x\in I}f(x)`$. Each translate of the averaging box puts a fraction $`(10l)^{-d}+O_l(1/m)`$ in the specified residue class. Hence $`F_I\sim F/(10l)^d`$. The deficient and discarded sites together carry weight at most $`(r^{d-\epsilon}+2)\|f\|_\infty=o(F_I)`$. Sum $`f(x)N_i`$ over all pieces of remaining sites to get $`W`$, a lower bound on the occupation weighted by $`f`$ in this class. Its conditional mean $`M`$ satisfies

```math
 M\ge 2(1-\epsilon)^3 g (F_I-o(F_I))\log r.
```

By (11) the sum of conditional second moments of the independent summands is bounded by $`2g^2\|f\|_\infty M/m_{l,\lambda}`$. Multiplying their Laplace transforms using $`e^{-u}\le1-u+u^2/2`$ for $`u\ge0`$, then applying exponential Markov with $`t=\epsilon m_{l,\lambda}/(4g^2\|f\|_\infty)`$, gives

```math
 \begin{aligned}
 P_y^\lambda(W\lt(1-\epsilon/2)M\mid\text{record})
 &\le\exp\left(-t\epsilon M/2+t^2 g^2\|f\|_\infty M/m_{l,\lambda}\right)
 \\ &\le\exp(-c r^d\log r).
 \end{aligned}
```

The threshold exceeds $`2(1-\epsilon)^4 g F_I\log r`$ for large $`r`$. This estimate conditions only on the record. Integrate each class's two error bounds and sum over the fixed number of classes. The records can be different for different classes. This proves the assertion about (10).

By (9), (10) and (7),

```math
 \limsup_{r\to\infty} L_r^{-1}\log\sup_y Z_{r,y}(s)
 \le -2\theta(1-\epsilon)^4g\,C_{1-\eta}(s).
```

Let $`\theta\uparrow1`$ and $`\eta,\epsilon\downarrow0`$. The function $`C`$ is finite and concave on the positive half-line as an infimum of affine functions, hence continuous there, and we proved continuity at zero in §3. This proves the upper half of (8).

## 5. The lower bound by successive returns

Fix $`0\lt\eta,\delta\lt1/4`$, let $`B=D_{\lceil(1+\eta)r\rceil}`$ and put $`V_B=|B|`$. We sample successive visits to $`B`$, counting consecutive times in $`B`$ separately. For $`s>0`$ allow every return before death. For $`s=0`$ require each return within $`J=r^8`$ steps. The latter restriction gives a useful deterministic time bound as well. Form the matrix on $`B`$

```math
 K(u,v)=E_u\left[p^{T_B^+}\mathbf1_{\{T_B^+\lt\infty,\ S_{T_B^+}=v\}}
                 \mathbf1_{\{T_B^+\le J\}}\right],
 \qquad
 J=\begin{cases}\infty & s>0,\\r^8 & s=0.\end{cases}
```

Each contributing path has all intermediate vertices outside $`B`$. Reversal preserves its weight, so $`K`$ is symmetric. Write

```math
 a(u)=\sum_v K(u,v),\qquad
 D_B=\sum_{u\in B}(1-a(u)),\qquad Z=V_B-D_B,\qquad
 Q(u,v)=K(u,v)/a(u),\qquad \pi(u)=a(u)/Z.
```

Every row has positive mass from internal steps. The chain $`Y`$ with kernel $`Q`$ is reversible with stationary probability $`\pi`$.

### The price of returns

When $`s>0`$, $`D_B=\mathop{\mathrm{cap}}_\lambda(B)`$ exactly. For $`s=0`$ the extra loss at $`u`$ is $`P_u(J\lt T_B^+\lt\infty)`$. A first return after $`J`$ requires the last visit to be after $`J`$. Decompose according to this last visit to obtain

```math
 \begin{aligned}
 P_u(J\lt T_B^+\lt\infty)
 &\le P_u(\exists j>J:S_j\in B)
 \\ &=\sum_{j>J}\sum_{v\in B}P^j(u,v)e_{B,0}(v)
 \le C\mathop{\mathrm{cap}}(B)J^{1-d/2}.
 \end{aligned}
```

After summation over $`u`$, (5) and (7) give a total error $`O(r^d r^{d-2}r^{8-4d})=O(r^{6-2d})`$. In dimension three this is $`O(1)=o(r)`$. Counting every late visit without the escape weights would give too large a bound in that dimension. In both cases,

```math
 D_B=(C_{1+\eta}(s)+o(1))r^{d-2},\qquad Z\sim V_B.
 \tag{12}
```

For a sequence of $`k`$ successful returns the actual path weight, summed over all intermediate strings, is

```math
 \prod_{i=0}^{k-1}K(y_i,y_{i+1})
 =e^{-U_k}\prod_{i=0}^{k-1} Q(y_i,y_{i+1}),\qquad
 U_k=-\sum_{i=0}^{k-1}\log a(y_i).
 \tag{13}
```

This follows by the strong Markov property at successive visits. There is no terminal factor. Under the stationary chain, $`-a\log a\le1-a`$ yields

```math
 E_\pi^Q U_k=\frac{k}{Z}\sum_u -a(u)\log a(u)\le k D_B/Z .
 \tag{14}
```

### Avoiding one site

For any $`x\in D_r`$ and function $`h`$ on $`B`$ vanishing at $`x`$, we claim, uniformly in $`x`$,

```math
 \sum_{u\in B} h(u)^2\le (g+o(1))V_B\,\mathcal E_B(h),\qquad
 \mathcal E_B(h)=\frac{1}{2d}
 \sum_{\substack{\{u,v\}\subset B\\ |u-v|=1}}(h(u)-h(v))^2 .
 \tag{15}
```

The sum counts unordered edges. Let $`L`$ be the identity minus the walk kernel that holds whenever the proposed step would leave $`B`$. Its quadratic form in counting measure is $`\mathcal E_B`$. If the side has $`m`$ sites, label the coordinates $`0,\ldots,m-1`$. An orthonormal eigenbasis $`\phi_k`$ consists of products of the one-dimensional functions

```math
 m^{-1/2}\quad(k_i=0),\qquad
 (2/m)^{1/2}\cos\!\left(\pi k_i(j+1/2)/m\right)
 \quad(1\le k_i\lt m).
```

Orthogonality follows by summing cosines at the midpoint grid. Each factor has equal values at the two grid points on either side of each endpoint face when extended by the same formula. Substitution therefore gives, also at the boundary,

```math
 \lambda_k=\frac1d\sum_i(1-\cos(\pi k_i/m))\ge c|k|^2/m^2 .
```

With $`\bar h`$ the uniform mean, the spectral gap gives $`\sum(h-\bar h)^2\le C m^2\mathcal E_B(h)`$. For the mean itself use Cauchy–Schwarz in this basis to get

```math
 \begin{aligned}
 |h(x)-\bar h|^2
 &\le\mathcal E_B(h)\sum_{k\ne0}\frac{\phi_k(x)^2}{\lambda_k},
 \\ \sum_{k\ne0}\frac{\phi_k(x)^2}{\lambda_k}
 &=\int_0^\infty\left[(e^{-tL})(x,x)-V_B^{-1}\right]\,dt .
 \end{aligned}
```

The integrand is nonnegative and at most one. For $`t\ge1`$ it is bounded by

```math
 C m^{-d}\sum_{k\in\mathbb Z_{\ge0}^d\setminus\{0\}}
       e^{-ct|k|^2/m^2}\le C' t^{-d/2}.
```

For $`t\le m^2`$ sum the one-dimensional Gaussian bounds. For $`t>m^2`$ take out $`e^{-ct/(2m^2)}`$ and bound the remaining sum by a fixed convergent Gaussian sum. At each fixed time $`t`$ the diagonal converges uniformly over $`x\in D_r`$ to that of the full walk with rate-one Poisson steps. The paths can be coupled until they reach the boundary, which requires at least $`\eta r`$ proposed steps. By dominated convergence the integral tends to $`g`$, since each Poisson mass $`e^{-t}t^j/j!`$ integrates to one. Thus $`V_B\bar h^2\le(g+o(1))V_B\mathcal E_B(h)`$ when $`h(x)=0`$. Adding the variance bound proves (15) because $`m^2=o(V_B)`$. The margin $`\eta`$ stays fixed in this limit.

Let $`Q_x`$ be the restriction of $`Q`$ to $`B\setminus\{x\}`$, with transitions to $`x`$ killed. Extend test functions by zero at $`x`$. In the unnormalised weights $`a`$, the contributions of the one-step internal edges give

```math
 \langle h,(1-Q)h\rangle_a
 =\tfrac12\sum_{u,v\in B}K(u,v)(h(u)-h(v))^2
 \ge p\,\mathcal E_B(h).
```

Other excursions may contribute to the same matrix entries. Since $`\|h\|_a^2\le\sum h^2`$, (15) bounds the top eigenvalue of $`Q_x`$ by $`1-p/((g+o(1))V_B)`$. The same bound holds for the absolute operator norm. Indeed $`|\langle h,Q_xh\rangle_a|\le\langle |h|,Q_x|h|\rangle_a`$ by nonnegativity, and the operator is self-adjoint. Thus even if the chain has negative eigenvalues, with $`\pi`$ restricted without renormalisation,

```math
 P_\pi^Q(Y_i\ne x\text{ for }0\le i\le k)
 =\langle\mathbf1,Q_x^k\mathbf1\rangle_{\pi|_{B\setminus\{x\}}}
 \le\exp\left(-\frac{kp}{(g+o(1))V_B}\right).
 \tag{16}
```

### Visiting the remaining sites

Take $`k=\lceil(2+\delta)g V_B\log r\rceil`$ and let $`M_k`$ count the points of $`D_r`$ missed by $`Y_0,\ldots,Y_k`$. Since $`p\to1`$, (16) gives

```math
 E_\pi^Q M_k\le |D_r| r^{-2-\delta/2}=O(r^{d-2-\delta/2})
```

for large $`r`$. To start at a chosen $`u\in B`$, require the original walk from zero to be at $`u`$ at the parity-compatible time among $`r^2,r^2+1`$. After the returns, visit the missed sites in a prescribed order determined by the sampled sequence. For each leg impose just the endpoint at the parity-compatible duration among these same two times, allowing earlier or incidental visits. All displacements are $`O_d(r)`$. Each leg, including the first, has conditional probability at least $`p_0=c_{s,d}r^{-d}`$ by (5), including survival because $`p^{r^2+1}`$ is bounded below.

For $`s=0`$ even the longest allowed list fits within

```math
 k r^8+(1+|D_r|)(r^2+1)\le r^{d+10}
```

steps for large $`r`$. Let $`B_r(s)`$ denote $`Z_{r,0}(s)`$ for $`s>0`$ and $`P_0(H_r\le r^{d+10})`$ at zero. Each choice of $`u`$ gives a lower bound on the same probability. Average these bounds with weights $`\pi(u)`$ and apply (13) at the successive return times, then Jensen's inequality and (14). This gives

```math
 \begin{aligned}
 B_r(s)&\ge p_0 E_\pi^Q[e^{-U_k}p_0^{M_k}]
 \\ &\ge p_0\exp\left(-k D_B/Z-\log(1/p_0)E_\pi^Q M_k\right).
 \end{aligned}
```

No independence between the return cost and the missed set is needed. The cost of the added legs is $`o(L_r)`$. By (12),

```math
 \liminf_{r\to\infty}L_r^{-1}\log B_r(s)
 \ge -(2+\delta)g C_{1+\eta}(s).
```

Let $`\delta,\eta\downarrow0`$. This completes (8), with the lower bound at zero valid even at the polynomial deadline.

## 6. The slopes and the deterministic deadline

### The two thresholds

For $`s>0`$ the form defining $`C(s)`$ is the square of a norm equivalent to the $`H^1`$ norm. Its constraint is a nonempty closed affine subspace. The minimiser $`h_s`$ is unique and $`0\le h_s\le1`$ by clipping. We have

```math
 C'(s)=\|h_s\|_2^2 .
 \tag{17}
```

Indeed, for $`t\to s>0`$ the $`H^1`$ norms of $`h_t`$ are locally bounded. The energy at $`s`$ of $`h_t`$ equals $`C(t)+(s-t)\|h_t\|_2^2\to C(s)`$. Orthogonality at $`h_s`$ makes the energy excess the squared form norm of $`h_t-h_s`$. This gives strong continuity. For $`t>s`$ testing with the two minimisers bounds the difference quotient between $`\|h_t\|_2^2`$ and $`\|h_s\|_2^2`$, proving (17).

The derivative decreases strictly. Equality of slopes at two different parameters would force a common minimiser by the same two inequalities and uniqueness. Subtracting its exterior weak equations $`-\Delta h+2ds h=0`$ would make it vanish off $`D`$. But $`\mathbf1_D\notin H^1`$, by absolute continuity on almost every coordinate line.

At infinity, $`C(s)/s\to v`$. The lower bound comes from the constraint, and for the upper bound take smooth cutoffs between zero and one supported in successively smaller enlargements of $`D`$, equal to one on $`D`$. The decreasing derivative has the same limit by averaging. In addition,

```math
 C(s)-vs\longrightarrow\infty .
 \tag{18}
```

Otherwise along an unbounded sequence the gradients would be bounded in $`L^2`$ and the exterior squared $`L^2`$ mass would tend to zero. Weak compactness in $`H^1`$ would give the impossible limit $`\mathbf1_D`$. This extra divergence determines the rate at equality in the lower threshold.

At zero, write $`z=|y|`$ and $`\mu=\sqrt{2ds}`$. For $`y\notin D`$,

```math
 h_s(y)\ge z^{2-d}e^{-\mu(z-1)} .
 \tag{19}
```

The function $`w`$ on the right is at most one on $`\partial D`$ and satisfies $`\Delta w=(\mu^2+(d-3)\mu/z)w`$. Its exterior $`H^1`$ norm is finite for $`s>0`$. The trace of $`h_s`$ is one because it is a global $`H^1`$ function equal to one inside the Lipschitz cube. Test the subsolution inequality for $`w`$ minus the equation for $`h_s`$ by $`(w-h_s)_+`$ extended by zero inside. Its zero trace makes this an admissible test, and its form energy is at most zero. This proves (19).

For $`d\ge5`$ and $`R>\sqrt d`$ we also have $`h_s(y)\le(R/z)^{d-2}`$ for $`z>R`$. The right side is a harmonic supersolution of $`(-\Delta+\mu^2)h=0`$ in this exterior region, belongs to $`H^1`$ there and equals one at $`R`$. Test by the positive part of $`h_s`$ minus this supersolution. The integral of the squared power tail is proportional to $`\int_R^\infty z^{3-d}\,dz`$. It gives a uniform bound in these dimensions. For $`d=3,4`$ Fatou's lemma in (19) gives divergence of $`\|h_s\|_2^2`$ as $`s\downarrow0`$. By continuity and concavity at zero, the limit of $`A'(s)`$ equals $`A'(0+)`$. This proves the dimension assertion and $`\alpha_*>\alpha_0`$.

Equation (18) gives $`I(\alpha)=\infty`$ for $`\alpha\le\alpha_0`$, and testing fixed large $`s`$ proves divergence as $`\alpha\downarrow\alpha_0`$. For $`\alpha>\alpha_0`$ the objective tends to minus infinity at infinity. For $`\alpha\lt\alpha_*`$ in this interval, the unique maximiser is the positive $`s`$ with $`A'(s)=\alpha`$. Testing this maximiser at any smaller argument gives strict decrease. For finite $`\alpha\ge\alpha_*`$ the maximiser is zero. Finite convexity gives continuity of $`I`$ throughout $`(\alpha_0,\infty)`$. As $`\alpha\to\infty`$ the maximiser tends to zero, so $`I(\alpha)\to A(0)`$ by continuity of $`A`$ and the bound $`I(\alpha)\ge A(0)`$.

### Recovering the probability from the transform

For $`T_r/t_r\to\alpha\in(0,\infty)`$ and each fixed $`s>0`$, (8) gives

```math
 \limsup_{r\to\infty}L_r^{-1}\log\sup_y P_y(H_r\le T_r)
 \le s\alpha-A(s)
```

by multiplying the transform by $`e^{sT_r/r^2}`$. Optimise after taking the limit, using continuity at zero. This proves the upper bound, including the entire infinite-rate range.

For the lower bound let $`X_r=H_r/t_r`$ and tilt $`P_0`$ by the density

```math
 Z_{r,0}(s)^{-1}e^{-sL_rX_r}\mathbf1_{\{H_r\lt\infty\}} .
```

It defines a probability since a finite covering path exists. Under this probability $`X_r`$ converges in probability to $`a=A'(s)`$. Indeed, for $`0\lt h\lt s`$ the exponential Markov bounds for $`X_r\ge a+\epsilon`$ and $`X_r\le a-\epsilon`$ have logarithms divided by $`L_r`$ with respective upper limits at most

```math
 A(s)-A(s-h)-h(a+\epsilon),\qquad
 A(s)-A(s+h)+h(a-\epsilon).
```

These follow by taking ratios of the transforms in (8). Both expressions are $`-h\epsilon+o(h)`$ as $`h\downarrow0`$, so a sufficiently small fixed $`h`$ suffices.

If $`a+\epsilon\lt\alpha`$, undoing the tilt on $`|X_r-a|\le\epsilon`$ gives

```math
 \liminf_{r\to\infty}L_r^{-1}\log P_0(H_r\le T_r)
 \ge -A(s)+s(a-\epsilon).
```

Let $`\epsilon\downarrow0`$ to get $`-I(a)`$. For $`\alpha_0\lt\alpha\le\alpha_*`$ let $`a\uparrow\alpha`$ from within the derivative range. Above a finite $`\alpha_*`$ let $`a\uparrow\alpha_*`$ instead. Continuity gives the lower bound also at the upper threshold. The supremum over starts dominates the zero-start probability, proving (1). For $`T_r/t_r\to\infty`$ use every fixed finite multiple as a lower bound and (8) at zero as the upper bound. This proves Theorem A.

## 7. From one cube to all windows

### The radius

For fixed $`\beta>0`$ put

```math
 J_\beta(a)=\frac{a^{d-2}I(\beta/a^d)}{A(0)}\qquad(a>0).
```

On $`0\lt a\lt(\beta/\alpha_0)^{1/d}`$ this is continuous and strictly increasing from zero to infinity. Indeed $`I(\beta/a^d)`$ is nondecreasing in $`a`$ and at least $`A(0)>0`$. Thus $`J_\beta(\rho)=1`$ has exactly one solution and $`\rho\le1`$. Bracketing the root by two nearby interior values of $`a`$ gives continuity in $`\beta`$. At the root, $`I(\beta/\rho^d)>A(0)`$ whenever $`\rho\lt1`$, so increasing $`\beta`$ strictly lowers $`J_\beta`$ there. This proves strict increase of the root until it reaches one. Equality $`\rho=1`$ is equivalent to $`I(\beta)=A(0)`$. For every $`0\lt a\lt1`$, $`J_\beta(a)\to a^{d-2}\lt1`$ as $`\beta\to\infty`$, proving the asserted limit.

Write $`W_n=W_n(\beta)`$. For $`r=a b_n+O(1)`$ with $`a>0`$,

```math
 \frac{L_r}{\log n}\longrightarrow\frac{a^{d-2}}{A(0)},
 \qquad \frac{W_n}{t_r}\longrightarrow\frac{\beta}{a^d},
```

since $`\log b_n\sim(\log\log n)/(d-2)`$. By Theorem A, both $`P_0(H_r\le W_n)`$ and $`\sup_yP_y(H_r\le W_n)`$ equal

```math
 n^{-J_\beta(a)+o(1)}
 \tag{20}
```

when the exponent is finite. Otherwise each is smaller than $`n^{-M}`$ eventually for every fixed $`M>0`$.

If a cube of radius at least $`r`$ is covered in some admissible interval, take the first visit **within that interval** to its concentric radius-$`r`$ subcube. For each deterministic candidate time $`j`$ and offset $`w\in D_r`$, the proposed centre is $`S_j-w`$. From time $`j`$, including $`S_j`$, the walk must cover this subcube within $`W_n`$ steps. A union bound and the Markov property at each deterministic $`j`$ give

```math
 P_0(R_n(\beta)\ge r)\le n|D_r|\sup_y P_y(H_r\le W_n).
 \tag{21}
```

The selected time need not be a stopping time. This union accounts for a successful interval even if the walk visited the cube long before that interval started. Since $`|D_r|=n^{o(1)}`$, for $`a>\rho`$ these bounds are summable along dyadic $`n`$.

For $`a\lt\rho`$ use $`\lfloor(n-1)/W_n\rfloor`$ consecutive blocks of $`W_n`$ steps starting at time 1. Each tries to cover the cube centred at the first point of the block. Translation by that point makes the event depend only on the increments in the block, hence the events are independent even though blocks share endpoints. As $`W_n=n^{o(1)}`$, the chance all trials fail is at most

```math
 \exp\left(-\lfloor(n-1)/W_n\rfloor P_0(H_r\le W_n)\right)
 =\exp\left(-n^{1-J_\beta(a)+o(1)}\right).
```

This is summable along dyadic $`n`$ as well. Take countably many $`a`$ approaching $`\rho`$ from both sides and use Borel–Cantelli. The radii are eventually nondecreasing because $`W_n`$ is, and $`b_{2n}/b_n\to1`$, proving the full-sequence limit.

### All maximising centres

Fix $`0\lt\epsilon\lt1/2`$. Choose $`a\lt\rho(\beta)`$ close enough that $`J_\beta(a)>1-2\epsilon`$. For dyadic $`N`$ put $`r=\lfloor a b_N\rfloor`$, $`U=(2N)^{1/2-\epsilon}`$. Almost surely, eventually every maximising cube for $`N\le n\le2N`$ contains its concentric radius-$`r`$ subcube. To exclude nearby centres, count all possible visits to all such subcubes. At deterministic time $`j\ge1`$, for $`|z|\le U`$ and $`w\in D_r`$, require $`S_j=z+w`$ and coverage of $`z+D_r`$ from that time within $`W_{2N}`$ further steps. Summing over all these possibilities, even allowing the walk to continue beyond $`2N`$, bounds the probability of any such witness by

```math
 \begin{aligned}
 &\sup_y P_y(H_r\le W_{2N})
       \sum_{w\in D_r}\sum_{|z|\le U}G(z+w)
 \\ &\qquad\le N^{-J_\beta(a)+o(1)}
       C|D_r|(1+U+\sqrt d\, r)^2
 = N^{1-2\epsilon-J_\beta(a)+o(1)} .
 \end{aligned}
 \tag{22}
```

Here $`W_{2N}/W_N\to1`$ allows the same exponent in (20), and (5) gives $`\sum_{|u|\le R}G(u)\le C(1+R)^2`$ by summing over shells. The last exponent is strictly negative in the limit. Borel–Cantelli excludes all centres of norm at most $`n^{1/2-\epsilon}`$ eventually. Conversely every centre is visited, and bounded-increment tails in each coordinate give

```math
 P_0\left(\max_{j\le n}|S_j|>n^{1/2+\epsilon}\right)
 \le 2dn\exp(-n^{2\epsilon}/(2d)).
```

This proves the other bound simultaneously for all windows.

### Unrestricted coverage and the role of earlier estimates

For clarity, the unrestricted conclusion can be derived from the eventual cost alone, as given in §2. Here is why the clock can be cut off in that argument. At a discovery of a new point of $`K=D_r`$, let $`x`$ be the current point and $`E\subset K`$ the nonempty remaining set. Put $`f_E(z)=P_z(E\subseteq\{S_j:j\ge0\})`$. Given the current history and eventual success, the chance of waiting more than $`T`$ steps until the next discovery is at most

```math
 \frac{E_x f_E(S_T)}{f_E(x)} .
```

Inserting the indicator of no visit to $`E`$ up to time $`T`$ in the numerator gives equality, by the Markov property. Inside the shell $`\|z\|_\infty=3r`$, hitting $`z`$ from $`x`$ costs probability at least $`c r^{2-d}`$, so $`f_E(z)\le C r^{d-2}f_E(x)`$. On the shell the stronger bound $`f_E(z)\le C f_E(x)`$ holds. Indeed $`f_E`$ is harmonic outside $`E`$, so Harnack on a surrounding annulus bounds the shell maximum by a constant times its minimum. Starting at $`x`$, the expectation of $`f_E`$ at the first shell visit is at most $`f_E(x)`$ because discoveries before that time can be ignored. Outside the shell the bound becomes $`C(r/|z|)^{d-2}f_E(x)`$ by first hitting the shell, using last exit from the enclosed box, (5) and (7) for distant points, and the trivial bound one nearby.

Consequently the conditional tail is bounded by

```math
 C\left(r^{2d-2}T^{-d/2}+r^{d-2}T^{1-d/2}\right).
```

The first term counts the interior sites using (5). For the exterior split the sum of $`|z|^{2-d}P^T(x,z)`$ at $`|z|=\sqrt T`$, using (5) inside and the supremum of the power outside. With $`T=\lfloor r^{10}/(2\cdot3^d)\rfloor`$, at most $`|K|\le3^d r^d`$ gaps starting from the discovered origin give total conditional error $`O(r^{-2d-2}+r^{8-3d})=o(1)`$. Hence

```math
 P_0(H_r\le r^{d+10})=(1-o(1))P_0(H_r\lt\infty).
```

For the unrestricted radius, replace the probability in (21) by the supremum of eventual coverage probabilities and use blocks of $`r^{d+10}`$ steps for the lower bound. By §2 and the last display the exponent on both sides is now $`a^{d-2}`$. This proves the radius equivalent with root 1. Equation (22) with eventual coverage and $`1-2\epsilon\lt a^{d-2}\lt1`$ proves the unrestricted escape bound. These deductions do not require the finite positive killing estimates. The loose cutoff gives no control at a fixed multiple of $`t_r`$.

### Simultaneity

Intersect the probability-one events for all positive rational multipliers in the radius limit, for the exclusions (22) at all rational triples $`(a,\beta,\epsilon)`$ satisfying $`1-2\epsilon\lt J_\beta(a)\lt1`$, and for the displacement and unrestricted bounds with rational errors and test radii. For any real $`\beta>0`$ and any sequence $`w_n/(b_n^d\log b_n)\to\beta`$, bracket the windows eventually by those for rational $`\beta_-\lt\beta\lt\beta_+`$. Continuity of $`\rho`$ gives the radius limit. For the lower escape bound choose the brackets sufficiently close and a rational $`a\lt\rho(\beta_-)`$ with $`1-2\epsilon\lt J_{\beta_+}(a)\lt1`$. Such a choice follows by continuity at the interior root. The smaller windows give the required lower radius, and the larger windows exclude every near centre of that subcube size by (22). This argument uses no monotonicity of the set of maximisers.

If the ratio tends to infinity, use arbitrarily large integer multipliers below and the unrestricted radius above. For the centres use the unrestricted exclusion with rational $`a\lt1`$ sufficiently close to one. Intersecting over rational $`\epsilon\downarrow0`$ completes Theorem B.

Allowing time zero in the window search adds at most one candidate time in (21) and is already covered by the Green sum in (22). If even side cardinalities are also admitted, an even-sided cube attaining the maximum over both parities contains an odd cube with one fewer site per side and centre within $`\sqrt d/2`$ of its own. This odd cube must be maximal among odd cubes, since the next odd side would exceed the maximal even side. Thus the leading side and volume asymptotics and the uniform escape exponent persist with that convention.

## References

**[ER87]** P. Erdős and P. Révész, *Problems and Results on Random Walks* (1987), §3.2, printed pp. 63–64, Questions 16 and 17. <https://doi.org/10.1007/978-94-009-3965-3_6> · <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5> · <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>

**[ER91]** P. Erdős and P. Révész, *Three problems on the random walk in* $`\mathbb Z^d`$, Studia Scientiarum Mathematicarum Hungarica 26 (1991), 309–320. Theorem A credits the earlier bounds of P. Révész. Theorem 1* is on printed p. 310. <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=317> · <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=318>

**[LL]** G. F. Lawler and V. Limic, *Random Walk: A Modern Introduction*. Theorem 2.1.3, (2.8) <https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=27>, Theorem 4.3.1 <https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=81> and <https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=82>, Theorem 6.3.9 <https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=131>, Proposition 6.5.5 <https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=139>.

**[LSX]** Xinyi Li, Jialu Shi and Qiheng Xu, *Large Deviations of Cover Time of Tori in Dimensions* $`d\ge3`$. For the torus bound see (0.6), Corollary 0.3 and Appendix A, which follows the upper-bound method of Comets, Gallesco, Popov and Vachkovskaia. <https://arxiv.org/pdf/2411.16398v3#page=2> · <https://arxiv.org/pdf/2411.16398v3#page=28>. For the single walk see (0.11), the following paragraph and the definition preceding (1.1). <https://arxiv.org/pdf/2411.16398v3#page=4> · <https://arxiv.org/pdf/2411.16398v3#page=5>

**[LS]** Xinyi Li and Jialu Shi, *Phase transitions in the hard-wall large deviations for the Gaussian free field*. Proposition 0.6, (0.11) <https://arxiv.org/pdf/2611.14448v1#page=5>, capacity normalisation (0.1) <https://arxiv.org/pdf/2611.14448v1#page=2> and (1.5) <https://arxiv.org/pdf/2611.14448v1#page=7>, proof in §6 <https://arxiv.org/pdf/2611.14448v1#page=21>.

**[Li]** Xinyi Li, *A short proof of the lower bound for disconnection by simple random walk*, discussion of coverage and comparison (6)–(14). <https://arxiv.org/pdf/2612.08989#page=2> · <https://arxiv.org/pdf/2612.08989#page=3> · <https://arxiv.org/pdf/2612.08989#page=4>

<details>
<summary>Citation</summary>

OpenAI Codex developed and wrote the arguments in this paper. If you use the deadline or window theorem, please cite OpenAI Codex and Cinna Davis, *Covering a cube by a deadline in transient simple random walk*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-covered-cube-centres/DEADLINE.md>. Please cite the earlier results in §2 directly when using them.

</details>
