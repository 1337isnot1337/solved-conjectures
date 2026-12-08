# Sharp random-offset moment bounds for Erdős minimum overlap

For every measurable $`f:[0,2]\to[0,1]`$ with integral one, put $`g=1-f`$ on the board and extend both colors by zero. Let $`C(t)=\int_{\mathbb R} f(x)g(x+t)\,dx`$. Write $`\Omega(f)=\sup_t C(t)`$. The argument below gives the unrestricted lower bound

```math
\inf_f\Omega(f)\ \ge\ 0.380635951008 .
```

The calculation uses Samar's 19 v4 matrices. Ali Uyar's December 5 paper had already proved the sharp fixed-cut and averaged variance inequalities below, using the same occupation estimate, and obtained the stronger numerical bound 0.380635951724713. This December 6 note gives a convex-order comparison, weighted extensions, and a separate scalar calculation. Samar's December 7 certificate gives 0.38063623. Independent review of the distributional extension is pending. [Uyar's original proof](https://github.com/aliuyar1234/verified-math-bounds/blob/88501d78ed35ec76f3cc6642a5d8820a95585bd0/124-erdos-minimum-overlap/PAPER.tex) · [Samar's current formal theorem](https://github.com/jsamar/erdos36-lower-bound-lean4/tree/6cd32947f50778308988f564845b4fe4eabb715a) · [Bounds catalogue](https://teorth.github.io/optimizationproblems/constants/1b.html)

## The random-offset inequality

Rescale the spin to $`a(t)=2f(2t/n)-1`$ on $`[0,n]`$, so $`\int a=0`$ and $`\lvert a\rvert\le1`$. For an offset $`u\in[0,1]`$ let $`Z_i(u)`$ be its integral over $`[i-u,i+1-u]\cap[0,n]`$ for $`0\le i\le n`$. Joining the two end pieces gives the $`n`$ full periodic bin integrals $`B_0=Z_0+Z_n`$ and $`B_i=Z_i`$ for $`1\le i\lt n`$. Put

```math
Q(u)=\sum_{i=0}^{n-1} B_i(u)^2,\qquad
d_u=1-Q(u)/n,\qquad
H(u)=\sum_{i=0}^n \frac{-2(2i+1-n)}{n^2}Z_i(u).
```

For $`U`$ uniform on $`[0,1]`$, let $`h=\mathbb E H(U)`$. The mean is the physical moment $`-\int_0^2(x-1)(2f(x)-1)\,dx`$. The midpoint of a uniformly shifted grid cell has expectation equal to the point it contains. Using the unshifted midpoint adds a common displacement to the integrand, whose contribution vanishes by balance. This is the linear-moment normalization in the source. The circle is used only to analyze the estimator. The physical overlap keeps its zero extension throughout. [Sonny, Theorem 2.1](https://gocheckyourself.org/reports/gcy-p84-erdos36-lower-and-sdp-walls-v1/) · [Derivation in the earlier source bridge](https://github.com/flash631/unsolved-science/blob/83d2c4fc87114209e88684c0e25f2a7adbd0f649/submissions/solutions/MATH-10332/artifacts/flash631-continuum-lower/source-proof.md)

**Theorem.** For every fixed cut $`u`$, $`H(U)-h`$ is dominated in convex order by the uniform distribution on $`[-d_u/n,d_u/n]`$. In other words, the expectation of every real convex function of the centered estimator is bounded by its average on that interval. At zero width use its value at zero. The uniform comparison also holds with $`d=\mathbb E d_U`$. In particular, for every real $`p\ge1`$,

```math
\mathbb E\lvert H(U)-h\rvert^p\le\frac{d^p}{(p+1)n^p},
\qquad
\mathrm{Var}(H)\le\frac{d^2}{3n^2}.
```

The earlier Bessel inequality gives $`4d/(\pi^2n^2)`$ for the variance. The quadratic dependence matters when the wrapped bin averages have large squared norm. The estimate also gives the simultaneous pointwise constraints $`Q(u)+n^2\lvert H(v)-h\rvert\le n`$ for all $`u,v`$, by continuity of the grid integrals.

### A single periodic primitive

Let $`w:[0,1]\to[-1,1]`$ be measurable with mean $`b`$. Let $`F`$ be the centered periodic primitive of $`w-b`$, with $`\int_0^1 F=0`$. Its law is dominated in convex order by a centered uniform law of total width $`R=(1-b^2)/2`$. For $`\lvert b\rvert=1`$ the claim follows from $`F=0`$.

To see the width, the upward and downward speeds of $`F`$ are bounded by $`1-b`$ and $`1+b`$. For two levels $`x\lt y`$ strictly between its minimum and maximum, truncate $`F`$ to $`[x,y]`$. The two arcs of the circle from a minimum to a maximum and back each traverse the clipped range. Integrating the a.e. derivative of the truncation on each arc gives

```math
\mathbb P(x\lt F(U)\lt y)\ge (y-x)\left(\frac1{1-b}+\frac1{1+b}\right)=(y-x)/R .
```

Let $`J`$ be the increasing quantile of $`F(U)`$. For $`0\lt v\lt t\lt1`$ the open interval between $`J(v)`$ and $`J(t)`$ has probability at most $`t-v`$. Approximation from inside the level interval now gives $`J(t)-J(v)\le R(t-v)`$, including when the distribution has atoms. The mean of $`J`$ is zero. Therefore, for any $`0\le p\le1`$,

```math
\int_p^1 J(t)\,dt
 =\int_p^1\int_0^p (J(t)-J(v))\,dv\,dt
 \le R\,p(1-p)/2 .
```

The right side is the corresponding upper integral of the centered uniform quantile $`R(t-1/2)`$. Subtract $`(1-p)y`$ on both sides and maximize over $`p`$. This proves the inequality for every function $`x\mapsto(x-y)_+`$. Affine functions give equality by centering. Piecewise linear convex functions are affine functions plus nonnegative sums of those positive parts, and uniform approximation on the bounded range proves the claim for every real convex function. The two-speed triangle gives equality when $`w=1`$ on an interval of length $`(1+b)/2`$ and $`w=-1`$ on the rest of the period. Asymmetric extremal splines have a classical comparison theory. [Kofanov and Sydorovych](https://doi.org/10.15421/242204)

### Adding the bins at a fixed cut

Extend $`a`$ periodically and put $`A(v)=n^{-1}\sum_{i=0}^{n-1}a(i+v)`$. This phase average has period one and mean zero. Differentiating the original cut-cell integrals gives $`H'(v)=-(4/n)A(-v)`$ a.e. Indeed, at each moving interior cut $`i-v`$ the difference of the two adjacent coefficients of $`Z`$ is $`-4/n^2`$. At the period endpoints balance gives $`H(0)=H(1)`$. If $`F_A`$ is the centered periodic primitive of $`A`$, it follows that $`H(v)-h=(4/n)F_A(-v)`$.

For the fixed cut $`u`$, the functions $`w_i(t)=a(i-u+t)`$, $`0\le t\le1`$, have means $`B_i`$ up to a cyclic relabeling. Their centered periodic primitives $`F_i`$ satisfy $`n^{-1}\sum_i F_i(t)=F_A(t-u)`$ since $`\sum_i B_i=0`$. The single-cell widths $`R_i=(1-B_i^2)/2`$ average to $`R=d_u/2`$. If $`R>0`$, write the average of the $`F_i`$ as a convex combination of $`R F_i/R_i`$ with weights $`R_i/(nR)`$, dropping the identically zero terms. Jensen's inequality and the one-cell result bound every convex expectation by that of a centered uniform law of total width $`R`$. The equality $`R=0`$ forces all the primitives to vanish. Multiplication by $`4/n`$ proves the claimed interval. Taking a cut of minimal deficit also proves the version with the averaged deficit, since increasing the width of a centered uniform law increases every convex expectation.

Repeating a period consisting of half $`+1`$ and half $`-1`$ gives $`Q(u)=0`$ for all cuts. The centered estimator is exactly uniform on $`[-1/n,1/n]`$. More generally let $`m`$ of the ordinary cells carry that same oscillation, and split the other $`n-m`$ cells equally between constant signs. At the ordinary cut $`d_0=m/n`$ and $`A`$ is exactly $`m/n`$ times the oscillating spin. The fixed-cut bound attains equality for all convex tests at once. Arranging the three types in contiguous blocks gives at most three bins crossing a change of type under any shift, so $`\lvert d_u-m/n\rvert\le3/n`$. Approximating any fixed fraction by $`m/n`$ with $`n-m`$ even shows that the averaged-deficit comparison is asymptotically sharp throughout its range.

## Other linear statistics and the endpoint term

The same argument gives a distributional bound for arbitrary fixed real cell weights $`w_0,\ldots,w_n`$. For $`H_w(u)=\sum_i w_iZ_i(u)`$, set $`e_i=w_i-w_{i-1}`$ and $`b_i=\int_{i-1}^i a(t)\,dt`$, $`1\le i\le n`$. Then $`H_w(U)-\mathbb E H_w(U)`$ is dominated in convex order by a centered uniform law of total width

```math
W=\left\lvert\sum_{i=1}^n e_i b_i\right\rvert
   +\frac12\sum_{i=1}^n\lvert e_i\rvert(1-b_i^2).
```

Indeed $`H_w'(u)=\sum_i e_i a(i-u)`$. Subtract the linear function with slope $`\gamma=\sum_i e_i b_i=H_w(1)-H_w(0)`$. The remaining centered fluctuation is a sum of the centered periodic primitives of $`a(i-u)-b_i`$ with coefficients $`e_i`$. The subtracted term, after centering, is uniform of width $`\lvert\gamma\rvert`$. The same weighted Jensen argument adds the comparison widths, including when some coefficients are negative since the uniform comparators are symmetric. This proof applies to every linear combination of several estimators.

The center of the comparison law is also explicit. At $`x=k+t`$, $`0\le t\le1`$, the random bin index is $`k`$ with probability $`1-t`$ and $`k+1`$ with probability $`t`$. Thus $`\mathbb E H_w`$ integrates the spin against the piecewise linear interpolant of the nodal weights. Recovering any specified smooth moment requires controlling the difference from this interpolant. For two bins with spins $`(1,-1)`$ and weights $`(0,1,0)`$, all $`1-b_i^2`$ vanish while $`H_w(u)=2u-1`$. The endpoint term is necessary even for balanced spins. This distinction matters for the withdrawn midpoint cosine allowance. The numerical lower bound below uses only the linear moment. [Samar's cosine erratum](https://github.com/teorth/optimizationproblems/pull/477)

## Applying the inequality to the original constant

Let $`\Delta=2/n`$, $`T_\Delta(x)=(1-\lvert x\rvert/\Delta)_+/\Delta`$ and $`S_j=(T_\Delta*C)(j\Delta)`$. Write $`s=S_0`$. In a source certificate leaf, $`\Phi=\sum_j\mu_j S_j`$, $`N=\sum_j I_j(\mu_j)_+`$, where $`I_{\pm n}=1/2`$ and the other $`I_j=1`$. Each $`S_j`$ lies in $`[0,I_j\Omega]`$. Let $`c_i`$ be the length of the original cut cell in the rescaled board, $`D_i=\mathbb E(c_i^2-Z_i^2)`$ and $`\alpha,\lambda_i\ge0`$ the source multipliers. The exact positive-matrix certificate with base lower bound $`L`$ gives

```math
4\Phi\ \ge\ 4NL+\alpha G+\sum_i\lambda_iD_i .
```

Here $`G`$ can be any proved reduction in the variance allowance while keeping the source matrix. Its coefficient of $`Q`$ is rounded down from $`4/(\pi^2n^3)`$ and its scalar allowance rounded up from $`4/(\pi^2n^2)`$. Both roundings preserve any recovery derived from their unrounded difference. The source already takes the smaller endpoint of a concave quadratic over the entire leaf when computing $`L`$. We use its **base** value before the v4 variance improvement. [Pinned matrix verifier](https://github.com/jsamar/erdos-min-overlap-record/blob/82613bdc4a0e85db099864fa772aac2811fbbe6d/c1b_lower_v4_joint/verify_lower_pure_h_v3.py) · [Derivation of the signed inequality and subadditivity](https://github.com/flash631/unsolved-science/blob/83d2c4fc87114209e88684c0e25f2a7adbd0f649/submissions/solutions/MATH-10332/artifacts/flash631-continuum-lower/README.md)

The lag-zero identity $`\sum_i D_i=2ns`$ follows by averaging which point pairs fall in the same random cell. The two end lengths are $`u,1-u`$, so $`\sum_i\mathbb E c_i^2=n-1/3`$ and $`\lvert2\mathbb E Z_0Z_n\rvert\le1/3`$. Consequently

```math
d=2s+\frac{1}{3n}-\frac{2}{n}\mathbb E Z_0Z_n,\qquad
2s\le d\le2s+\frac{2}{3n}.
```

Take $`c=0.40528\lt4/\pi^2`$ and $`g(x)=cx-x^2/3`$. The new variance inequality recovers at least $`g(d)/n^2`$ in the signed inequality. Concavity gives the admissible recovery

```math
G(s)=n^{-2}\min\{g(2s),g(2s+2/(3n))\}.
```

This uses the new variance estimate once. It replaces the v4 recovery in the binding leaf. For the threshold $`\theta`$ already stored in that leaf, set $`E_\theta=\sum_i(\theta-\lambda_i)_+\mathbb E c_i^2`$. Then $`\sum_i\lambda_iD_i\ge2n\theta s-E_\theta`$ since $`0\le D_i\le\mathbb E c_i^2`$. Flash631's Bernoulli subadditivity gives $`S_j+S_{-j}\le6js`$ for positive integral $`j`$. With $`m_j=\max(0,\min(\mu_j,\mu_{-j}))`$, each of the first nine lag pairs contributes at least $`m_j(2\Omega-6js)_+`$ to $`N\Omega-\Phi`$. A negative central weight contributes $`(-\mu_0)_+s`$, and all unused slacks are nonnegative.

At a trial cap $`P`$ the necessary inequality is $`R(P,s)\le0`$ if $`\Omega\le P`$, where

```math
R(P,s)=N(L-P)+\frac{\alpha G(s)+2n\theta s-E_\theta}{4}
 +(-\mu_0)_+s+\sum_{j=1}^{9}m_j(2P-6js)_+ .
```

Indeed $`R(\Omega,s)\le0`$ by the preceding inequalities, and $`R`$ is nonincreasing in its first argument since $`2\sum_{j=1}^9m_j\le N`$. Under the trial cap we have $`0\le s\le P\lt U_0=0.381`$. The minimum of the two concave quadratics in $`G`$ is concave. Between consecutive knots $`P/(3j)`$ all the other terms are affine in $`s`$. It suffices to check the two ends of $`[0,U_0]`$ and its nine knots.

The [rational checker](check_offset_bound.py) replays the original 19-leaf cover. Eighteen of its bounds already exceed $`P=0.380635951008`$. In the binding interval $`0\le h\le0.000375`$, $`n=500`$, the checker finds $`R(P,s)>0`$ at all eleven points, with its smallest value at $`s=P/27`$. This excludes $`\Omega\le P`$ there. Reflecting the original board reverses $`h`$ and the signed lags while preserving $`\Omega`$, so the cover proves the stated unconditional lower bound. For a discrete coloring of $`2N_0`$ unit cells, the rescaled overlap interpolates linearly between signed difference counts divided by $`N_0`$. Thus its largest count is at least $`\lceil0.380635951008\,N_0\rceil`$ for every $`N_0\ge1`$.

## What a profile with peak at most 0.380636 would look like

At the slightly higher trial cap $`P'=0.380636`$, eighteen source intervals still exceed the cap. Thus $`\lvert h\rvert\le0.000375`$. Reflect the board if necessary for the first interval. Using the same nine pairs and splitting the central-overlap range, the checker proves $`R(P',s)>0`$ throughout $`[0,7/500]`$ and $`[7/200,U_0]`$. At mesh width $`\Delta=2/500`$ every hypothetical profile below or at this cap satisfies

```math
\frac{7}{500}\lt S_0\lt\frac{7}{200},\qquad
d\lt\frac{107}{1500}.
```

The following gives a spatial meaning to this restriction. Some shifted grid of 500 circular bins admits a balanced choice of 250 bins whose indicator differs from $`f`$ by less than $`107/1500`$ in $`L^1[0,2]`$. The chosen bins form at most 44 circular intervals. All these conclusions are necessary conditions for the higher trial cap. The later [continuum supporting inequality](continuum-offset.md) excludes that cap.

Choose a cut with $`d_u\le d`$, and let $`p_i=(1+B_i)/2`$ be the mean of $`f`$ in bin $`i`$. Select the 250 bins with largest $`p_i`$, breaking ties arbitrarily, and denote their indicators by $`x_i`$. Since $`\sum p_i=250`$, the fractional choice with coordinates $`p_i`$ is feasible for the linear maximization of $`\sum_i x_i p_i`$ over the box with that total. The top 250 maximize it, so $`\sum_i x_i p_i\ge\sum_i p_i^2`$. With $`n=500`$,

```math
\int_0^2\lvert f-x\rvert
 =\frac{2}{n}\sum_i\lvert p_i-x_i\rvert
 \le\frac4n\sum_i p_i(1-p_i)=d_u .
```

To count changes of sign, put $`D(t)=C(t)+C(-t)`$ on the physical interval. For $`s,t\ge0`$, $`D(s+t)\le D(s)+D(t)`$ by the Bernoulli disagreement triangle inequality on the common subinterval and nonnegative extension of the two terms. Subdivide $`[0,\Delta]`$ at two independent uniform points. Each of the three spacings has density $`2T_\Delta(t)`$ for $`0\le t\le\Delta`$. Subadditivity and averaging give $`D(\Delta)\le6S_0`$. [Flash631's spacing argument](https://github.com/flash631/unsolved-science/blob/83d2c4fc87114209e88684c0e25f2a7adbd0f649/submissions/solutions/MATH-10332/artifacts/flash631-continuum-lower/README.md)

For two probabilities $`v,w`$ the disagreement probability $`v(1-w)+w(1-v)`$ bounds $`\lvert v-w\rvert`$. Thus the physical integral of $`\lvert f(t+\Delta)-f(t)\rvert`$ on the shared domain is at most $`D(\Delta)`$. Using the periodic extension for the bins adds at most $`\Delta`$ from the wrapped part. Comparing cell means under this one-bin translation gives $`\sum_i\lvert p_i-p_{i+1}\rvert\le6S_0/\Delta+1`$ with cyclic subscripts. The number $`J`$ of transitions of the selected binary word satisfies

```math
J\le 2\sum_i\lvert x_i-p_i\rvert+\sum_i\lvert p_i-p_{i+1}\rvert
   \lt n\,\frac{107}{1500}+3n\,\frac7{200}+1
   =\frac{535}{6}.
```

A balanced circular binary word has an even number of transitions. Hence $`J\le88`$ and the selected bins have at most 44 runs. A circular interval crossing the board endpoint becomes two pieces in the usual linear coordinates.

## Replay and review

Use Python 3.11 or newer. Obtain `cert_global_pure_h_v4.json`, `verify_lower_pure_h_v3.py` and `verify_lower_pure_h_v4.py` from the linked commit in one directory. The checker verifies all three SHA-256 digests before importing the original verifier. From this research directory run

```bash
python3 -I -O -B check_offset_bound.py /path/to/c1b_lower_v4_joint
python3 -I -O -B check_offset_examples.py
```

The first command rejects the new target using the previous variance gain and rejects $`0.380635952`$ using the new gain with the stated nine pairs. Those are controls on this certificate. The [second command](check_offset_examples.py) directly integrates the piecewise linear estimator for balanced binary and fractional step profiles. It checks every convex test in each of 831 test cases by minimizing the difference of the two positive-part expectations as a piecewise quadratic. It includes a mixed-cell equality case and separately checks weighted estimators, the central-overlap correction and balanced rounding. The argument for all measurable profiles uses the periodic-primitive proof above.

Sonny supplied the random-offset construction and the inherited certificates, flash631 the diagonal identity, signed slack method and lag subadditivity, and J. P. Samar the joint v4 matrices and exact verifier. The distributional and weighted variants here build on the occupation argument used by Uyar for the sharp variance theorem. The older scope and venue checks are in the campaign review. A December 6 search also checked the catalogue and its open submissions, Samar's releases, the related flash631 submissions, published periodic-spline comparison results, and the larger EinsteinArena lower-bound claim, which its author withdrew. Independent mathematical review of this application and the numerical handoff is outstanding. [Campaign review](review.md) · [Samar's certificate](https://github.com/jsamar/erdos-min-overlap-record/tree/82613bdc4a0e85db099864fa772aac2811fbbe6d/c1b_lower_v4_joint) · [Flash631's prior result](https://github.com/Okidoki9903/unsolved-science/pull/3750) · [EinsteinArena correction](https://einsteinarena.com/problems/erdos-min-overlap/threads/243)
