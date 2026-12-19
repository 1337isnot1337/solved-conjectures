# A middle-half obstruction for the original minimum-overlap problem

**Theorem under review.** Let $`f,g`$ be balanced complementary densities on $`[-1,1]`$, extended by zero, and $`\Omega(f)=\sup_s\int f(x)g(x+s)\,dx`$. If the first color's central mass $`m=\int_{-1/2}^{1/2}f`$ satisfies $`7/16\le m\le9/16`$, then $`\Omega(f)>191/500=0.382`$. At or below that peak, one color has strictly more than nine sixteenths of the central mass. This applies eventually to every minimizing sequence by [Haugland's explicit upper bound](https://arxiv.org/abs/1609.08000).

In the discrete problem, if $`n`$ is even and every signed difference multiplicity of a balanced partition of $`\{1,\dots,2n\}`$ is at most $`191n/500`$, one color occupies strictly more than $`9n/16`$ of the middle $`n`$ integers. Replace integer $`i`$ by its indicator cell of width $`1/n`$ on $`[-1,1]`$. The continuum peak is the largest multiplicity divided by $`n`$ by affine interpolation. For odd $`n`$, give each of the two boundary cells half weight. Either unweighted middle block differs from that count by at most one half.

The proof reuses finite dual matrices of J. P. Samar and Sonny. It bounds a binned cosine statistic on every displacement of the grid. The original continuum use of Samar's cosine variance estimate was withdrawn by its author. The argument below uses the verified finite matrix as an algebraic inequality and supplies a different estimate under the central-mass hypothesis. The earlier pure linear-moment bounds and their continuum reduction are due to Sonny. The proof of the [eight-band bound](uniform-eight-bands.md) is independent of the semidefinite certificates. [Samar's matrices and code](https://github.com/jsamar/erdos-min-overlap-record/tree/188ae0dec682f586eba2e59306045b30ce72f659/c1b_lower_n380_idea4) · [Erratum](https://github.com/teorth/optimizationproblems/pull/477) · [Sonny, Theorem 2.1](https://gocheckyourself.org/reports/gcy-p84-erdos36-lower-and-sdp-walls-v1/)

## A deterministic bound for the statistic in the matrix

Put $`z=2f-1`$ on the interval, $`n=120`$, $`\Delta=2/n`$, and use the translated coordinate $`y=x+1`$. With $`u\in[0,1]`$, cut $`[0,2]`$ at $`(i+u)\Delta`$ for $`i=0,\ldots,n-1`$. Write $`Z_i=\Delta^{-1}\int_{I_i}z`$ for the resulting $`n+1`$ normalized bin integrals, indexing from zero. Let
```math
w_i=\cos(\pi(2i+1-n)/n),\qquad L(u)=\frac1n\sum_{i=0}^n w_i Z_i .
```
The weights are periodic with $`w_n=w_0`$, and a complete period sums to zero. Define $`\phi_u(y)=w_i`$ on $`I_i`$. Each original grid cell $`[j\Delta,(j+1)\Delta]`$ has fraction $`u`$ of weight $`w_j`$ and fraction $`1-u`$ of weight $`w_{j+1}`$. Hence $`\int\phi_u=0`$ and $`L(u)=\int_0^2\phi_u(y) f(y-1)\,dy`$.

Put $`\theta=5/8`$ and let $`t(y)`$ be $`\theta`$ on the central interval and $`-\theta`$ outside it. Since $`0\le f\le1`$,
```math
L(u)\le \theta(2m-1)+\int_0^2(\phi_u-t)_+
       \le \theta/8+\int_0^2(\phi_u-t)_+ .
```
Every ordinary grid cell lies on one side of the central cut. Its contribution to the last integral is affine in $`u`$. At $`u=1`$ and $`u=0`$ the two upper bounds are respectively
```math
\frac{\theta}{8}+\frac2n\sum_{j=0}^{n-1}(w_{j+s}-t_j)_+,\qquad s=0,1 .
```
They are below $`0.347706`$ and $`0.348579`$ by rational arithmetic. In the calculation use $`p=314159/100000\lt\pi`$ and replace $`\cos(\pi r)`$ for $`0\le r\le1`$ by the Taylor polynomial for $`\cos(pr)`$ ending at degree 16. Monotonicity on $`[0,\pi]`$ and the alternating tail give an upper bound. The same mass range holds for the complement and its estimator equals $`-L(u)`$. Thus for **every** offset,
```math
\lvert L(u)\rvert\lt T,\qquad T=349/1000 .
```
Also $`P(u)=(Z_0+Z_n)^2+\sum_{i=1}^{n-1}Z_i^2\le n`$. The two boundary bin capacities sum to one.

## Using the finite certificate

Take $`h`$ to be the signed linear moment in the random-offset estimator. Its magnitude is $`\lvert\int_{-1}^1xz(x)\,dx\rvert\le1`$. Reflection of the whole interval preserves both the peak and central mass and permits $`h\ge0`$. For $`h\ge2/125`$, the twelve original pure linear-moment certificate intervals from $`[0.016,0.026]`$ to $`[0.82,1]`$ cover the range contiguously. Their checked lower bounds all exceed $`191/500`$. These bounds use Sonny's random-offset reduction for the signed overlap and its linear-moment Bessel estimate. [Underlying linear-moment proof](https://gocheckyourself.org/reports/gcy-p84-erdos36-lower-and-sdp-walls-v1/) · [Archived certificates](https://doi.org/10.5281/zenodo.24592093)

For $`0\le h\le H=2/125`$ use the first size-120 matrix in Samar's pinned file. Let $`N_+=\sum_j(\mu_j)_+ I_j`$ for its lag weights, with $`I_j=1`$ except $`I_{\pm n}=1/2`$. Denote the four multipliers called `alpha`, `beta`, `alpha_c1`, `beta_c1` by $`\alpha,\beta,\gamma,\delta`$. The checker verifies $`N_+>0`$, $`\alpha,\beta,\gamma\ge0`$. Its rational matrix computation gives a constant $`K`$, called `base_fr`, and the scalar surrogate
```math
b_0=\min_{\substack{a\in\{0,0.0015\}\\p\in\{0,0.34\}}}
\frac{K-\alpha a^2+\beta a-\gamma p^2+\delta p}{4N_+}.
```
This expression is a number computed from the matrix. The point $`(0,s)`$ with $`s=17/50`$ is among its corners, so $`K\ge4N_+b_0+\gamma s^2-\delta s`$. [Finite matrix and corner computation](https://github.com/jsamar/erdos-min-overlap-record/blob/188ae0dec682f586eba2e59306045b30ce72f659/c1b_lower_n380_idea4/verify_lower_c1_rlt_tri.py#L224-L326)

To see exactly which inference from the matrix is used, evaluate its nonnegative quadratic form on $`(1,v,Z_0,\ldots,Z_n)`$ with the source's boundary offset coordinate $`v`$ and take the expectation in $`u`$. Use the tent-kernel lag bound, the linear-moment Bessel inequality and the box and three-point inequalities as in the source. Before replacing the cosine terms, their contribution on the lower-bound side is
```math
-\gamma\mathbb E[L^2+P/n^3]+\delta\mathbb E[L].
```
The square comes from the outer product of the binned-cosine weights. The diagonal and wrapped corner entries of the matrix supply $`P/n^3`$, and the constant-to-bin entries supply the linear term. The verifier uses rational approximations to the weights and deducts the uniform `cos_round_cost` from $`K`$. This covers the rounding error in both terms. The source's $`K`$ also already deducts $`\gamma/n^2`$. Thus our bounds $`\lvert L\rvert\le T`$ and $`P\le n`$ give
```math
4N_+\Omega(f)\ge K-\alpha h^2+\beta h-\gamma T^2-\lvert\delta\rvert T .
```
In particular the comparison uses neither a mean identity for the binned cosine nor a cosine variance estimate. Substitution of the finite lower bound for $`K`$ gives
```math
\Omega(f)\ge b_0-
\frac{\alpha H^2+\gamma(T^2-s^2)+\lvert\delta\rvert(T+s)}{4N_+}
>0.382068572 .
```
Together with the pure linear-moment intervals this proves the stated threshold.

## Restricting the search for the unrestricted constant

After possibly exchanging the colors, every profile of peak at most $`191/500`$ has $`m>9/16`$. Haugland's profile lies below the cap. It follows that restricting the infimum to $`m>9/16`$ leaves the exact Erdős constant unchanged. Reflection can still orient the signed linear moment.

This restriction gives two linear inequalities **at each offset** for a random-offset semidefinite program on any grid size $`n`$ divisible by four. In the coordinates above let $`a=n/4`$, $`b=3n/4`$. The union of bins $`a+1,\dots,b`$ is the central interval shifted right by $`u\Delta`$. Bins $`a,\dots,b-1`$ instead shift it left by $`(1-u)\Delta`$. The integral of $`z`$ over the original interval is $`2m-1>1/8`$. A shift of distance $`d`$ loses at most $`2d`$ since $`\lvert z\rvert\le1`$. Hence
```math
\Delta\sum_{i=a+1}^{b}Z_i+2u\Delta\ge1/8,\qquad
\Delta\sum_{i=a}^{b-1}Z_i+2(1-u)\Delta\ge1/8 .
```
Each nonnegative slack can also be multiplied by $`1\pm Z_j`$ for each interior bin. Averaging yields valid inequalities in the first and second moments already used by the finite program. Whether they improve an unrestricted numerical lower bound requires a new dual certificate.

## Reproduction and attribution

The [checker](check_central_mass.py) takes the path to `c1b_lower_n380_idea4` in commit `188ae0dec682f586eba2e59306045b30ce72f659` of `jsamar/erdos-min-overlap-record`. Run `python3 check_central_mass.py /path/to/c1b_lower_n380_idea4`. It pins the certificate and the two imported verifier sources by SHA-256, checks the endpoint trigonometric sums, replays the finite matrix and compares the corrected lower value to the threshold. It then replays the twelve pure linear-moment intervals and checks adjacency. Python source digests use the line endings in Git. The upstream manifest for the cosine verifier uses CRLF line endings.

The finite matrices, dual weights, exact matrix verifiers and linear-moment estimates are the work of Samar and Sonny. The claimed contribution here is the uniform central-mass estimate for the displaced bins and its use with their matrices to exclude the entire middle-mass interval. The old global cosine-certificate claim remains withdrawn. The sharp peak at a prescribed central mass, and the unrestricted Erdős constant, remain open. The structural result has an author replay and awaits independent mathematical review. [Primary data](https://github.com/jsamar/erdos-min-overlap-record/tree/188ae0dec682f586eba2e59306045b30ce72f659/c1b_lower_n380_idea4) · [Catalogue and correction](https://teorth.github.io/optimizationproblems/constants/1b.html)
