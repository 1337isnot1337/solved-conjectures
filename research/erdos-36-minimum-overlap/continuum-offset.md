# A continuum lower bound of 0.3806361 for Erdős's minimum overlap problem

**December 6 certificate (independent review pending).** Let $`f:[0,2]\to[0,1]`$ be measurable with integral one. Put $`g=1-f`$ on the board, extend both functions by zero, and put $`C(t)=\int_{\mathbb R} f(x)g(x+t)\,dx`$. Then

```math
\sup_{t\in[-2,2]} C(t)>P,\qquad P=0.3806361 .
```

In particular, the infimum of these suprema is at least $`P`$. For every balanced partition of the first $`2m`$ integers, some signed difference between the two classes occurs at least $`\lceil Pm\rceil`$ times. Indeed the profile constant on the $`2m`$ intervals of length $`1/m`$ interpolates linearly between the signed difference counts divided by $`m`$. The exact minimum-overlap constant remains open. The proof and rational certificate below have author checks and await independent mathematical review. [Original problem, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

Samar's joint certificate gives a lower floor of 0.3806359418554163650082545. The [earlier scalar calculation](offset-moment.md) gave 0.380635951008 using the sharp variance bound proved by Uyar on December 5. The additional constraint here is that the masses on *every displacement of the grid* are integrals of one measurable function. A single supporting affine functional exploits this constraint. A step function specifies the functional, while the resulting inequality applies to every admissible density.

Samar's December 7 proof raises the public lower bound to 0.38063623. The argument below records the supporting functional and its limit at a higher trial peak. [Samar's formal theorem](https://github.com/jsamar/erdos36-lower-bound-lean4/tree/6cd32947f50778308988f564845b4fe4eabb715a) · [Uyar's paper](https://github.com/aliuyar1234/verified-math-bounds/blob/88501d78ed35ec76f3cc6642a5d8820a95585bd0/124-erdos-minimum-overlap/PAPER.tex)

## The budget in the first moment interval

Work in the scaled coordinates $`n=500`$, $`\Delta=2/n`$, $`a(x)=2f(\Delta x)-1`$ for $`0\le x\le n`$. Thus $`\lvert a\rvert\le1`$ and $`\int_0^n a=0`$. For a uniform offset $`u\in[0,1]`$ define

```math
I_i(u)=[i-u,i+1-u]\cap[0,n],\quad
c_i=\lvert I_i(u)\rvert,\quad Z_i(a,u)=\int_{I_i(u)}a(x)\,dx,\quad
v_a=(1,u-1/2,Z_0,\ldots,Z_n).
```

Assume that the peak is at most $`P`$. Reflecting the board if necessary makes its physical first moment $`h=-\int_0^2(x-1)(2f(x)-1)\,dx`$ nonnegative. Eighteen of Samar's nineteen certified first-moment intervals give a lower bound of at least 0.3806376225050294. Only the interval $`0\le h\le0.000375`$ remains. Use its positive definite matrix $`M`$ on $`v_a`$, lag weights $`\mu_j`$, diagonal multipliers $`\lambda_i`$ and threshold $`\theta`$. Define $`N=\sum_j I_j^*(\mu_j)_+`$ with endpoint factors $`I_{\pm n}^*=1/2`$ and all others one. Put $`w_i=(\lambda_i-\theta)_+`$, $`D_i=\mathbb E(c_i^2-Z_i^2)`$, and let $`e`$ be the multiplier on the first boundary row, of sign $`-1`$ and indices $`0,n`$. [Samar's joint certificate and verifier](https://github.com/jsamar/erdos-min-overlap-record/tree/82613bdc4a0e85db099864fa772aac2811fbbe6d/c1b_lower_v4_joint) · [Flash631's signed matrix identity](https://github.com/flash631/unsolved-science/blob/83d2c4fc87114209e88684c0e25f2a7adbd0f649/submissions/solutions/MATH-10332/artifacts/flash631-continuum-lower/source-proof.md)

Let $`P_*=0.380635951008`$ and let $`s`$ be the central overlap averaged against the area-one triangular kernel of width $`\Delta`$ on each side. The [scalar residual](offset-moment.md#applying-the-inequality-to-the-original-constant) satisfies $`R(P_*,s)>0`$ on $`[0,0.381]`$, which contains the whole feasible range. Its positive-part lag terms are nondecreasing in the trial peak, so $`R(P,s)\ge R(P_*,s)-N(P-P_*)`$. Keeping the positive matrix, the positive diagonal excess and the boundary row in the signed identity gives

```math
\mathbb E[v_a^TMv_a]+\sum_i w_iD_i+
e\mathbb E[c_0c_n-Z_0Z_n]
\le-4R(P,s)\lt K,\qquad K=4N(P-P_*)\lt6\times10^{-7}.
```

In detail, $`\sum_iD_i=2ns`$ and $`0\le D_i\le\mathbb E c_i^2`$. Charging the deficit at rate $`\theta`$ and allowing its full cost where $`\lambda_i\lt\theta`$ leaves at least $`\sum_i w_iD_i`$ beyond the scalar residual. Rearranging the source matrix polynomial puts $`\mathbb E[v_a^TMv_a]`$ on the same side as the diagonal excess. For the selected signed pair the recovered excess is $`e(1/6-\mathbb E Z_0Z_n)`$, since $`\mathbb E c_0c_n=1/6`$. The unused inequalities all have nonnegative slack. The [edge-budget derivation](profile-rigidity.md#the-budget-left-by-the-lower-bound) gives the same rearrangement at the earlier trial peak.

## The two end blocks have the same sign

Let $`E=\{1,\ldots,52\}\cup\{448,\ldots,499\}`$. Each $`w_i`$ on $`E`$ exceeds $`10^{-5}`$ and the two weights at 1 and 499 exceed $`0.0004`$. For $`A(x)=\int_x^{x+1}a(y)\,dy`$, the interior cells satisfy $`Z_i(a,u)=A(i-u)`$ and $`D_i=\int_{i-1}^i(1-A^2)`$. Their sum on $`E`$ is less than 0.06. Since $`A`$ is 2-Lipschitz, a zero on either covered interval costs at least $`\int_0^{1/2}(1-4t^2)\,dt=1/3`$ on one side. Thus $`A`$ has constant signs $`\sigma_L,\sigma_R`$ on $`[0,52]`$ and $`[447,499]`$ respectively.

Put $`r_L=1-\sigma_LA(0)`$ and $`r_R=1-\sigma_RA(499)`$. On the first and last unit intervals the Lipschitz bound on $`1-\sigma A`$ gives triangular areas $`r_L^2/4,r_R^2/4`$. These are bounded by $`D_1,D_{499}`$ respectively since $`1-A^2\ge1-\sigma A`$ there. Hence $`(r_L+r_R)^2\le8K/0.0004\lt0.11^2`$. On the truncated end bins, $`\lvert Z_0-\sigma_Lc_0\rvert\le r_L`$ and $`\lvert Z_n-\sigma_Rc_n\rvert\le r_R`$ because each integrates part of the corresponding full tip deficit. If the signs differed then

```math
\mathbb E(c_0c_n-Z_0Z_n)\ge
2\mathbb E(c_0c_n)-r_L\mathbb E c_n-r_R\mathbb E c_0
\ge 1/3-0.11/2 .
```

Multiplication by $`e>0.000009`$ exceeds the entire budget. The signs therefore agree. When both are negative replace $`f(x)`$ by $`1-f(2-x)`$ on the board. This operation preserves each signed overlap by change of variables, preserves $`h`$, and makes both signs positive. The budget applies to this oriented profile. On each selected full cell $`0\le Z_i(a,u)\le1`$ at every offset, so $`D_i\ge1-\mathbb E Z_i`$. Set $`p_i=w_i`$ on $`E`$ and zero elsewhere. The oriented profile must now satisfy

```math
\mathcal F(a)=\mathbb E[v_a^T M v_a]+\sum_i p_i(1-\mathbb E Z_i(a,u))\lt K .
```

## A supporting inequality on the physical interval

The map $`a\mapsto Z(a,u)`$ is linear. For any bounded test function $`y`$ define

```math
H_i(u)=2(Mv_y(u))_{i+2}-p_i,\qquad
G(x)=\int_0^1 H_{\lfloor x+u\rfloor}(u)\,du .
```

The point $`x=n`$ and bin-boundary ties have no effect on the integrals. Expanding the quadratic about $`y`$ and dropping the nonnegative squared difference gives $`\mathcal F(a)\ge\mathcal F(y)+\int_0^nG(x)(a(x)-y(x))\,dx`$. Indeed the coefficient of $`Z_i(a-y,u)`$ is $`H_i(u)`$, and Fubini's theorem assigns it to exactly those $`x`$ with $`\lfloor x+u\rfloor=i`$. Let $`B`$ be the principal submatrix of $`M`$ on the spin coordinates. In $`\mathcal F(y)-\int Gy`$ the terms linear in $`Z(y,u)`$ cancel, leaving one negative copy of the spin quadratic. The two other coordinates contribute $`M_{00}+M_{11}/12`$ since the centered uniform offset has mean zero and variance $`1/12`$. Finally $`\int a=0`$ and $`\lvert a\rvert\le1`$ give, for any constant $`m`$,

```math
\mathcal F(a)\ge M_{00}+M_{11}/12+\sum_i p_i
-\mathbb E[Z(y,u)^T B Z(y,u)]-\int_0^n\lvert G(x)-m\rvert\,dx .
```

There is no regularity or grid restriction on $`a`$ in this step. The freedom to choose a step function belongs to the supporting functional.

## Exact evaluation

The [witness](continuum-offset-witness.json) specifies $`y`$ on four equal pieces of each grid bin, with integer numerators and common denominator $`2^{22}`$. A numerical box-constrained quadratic minimization supplied these 2,000 values. Write $`r=4`$ and $`Z_k=Z(y,k/r)`$. Between these phase knots $`Z(y,u)`$ and $`H_i(u)`$ are affine since every moving bin boundary remains in one constant piece of $`y`$. The expectation of the spin quadratic is therefore exactly

```math
\frac1{3r}\sum_{k=0}^{r-1}
\bigl(Z_k^TBZ_k+Z_k^TBZ_{k+1}+Z_{k+1}^TBZ_{k+1}\bigr).
```

On each physical fine cell write $`x=(j+t)/r`$ for $`0\le t\le1`$. At $`t=0`$, the bin index is constant on each open phase interval $`(k/r,(k+1)/r)`$, giving $`g_0=G(j/r)`$ by the trapezoid rule for affine functions. As $`t`$ increases, just one phase interval changes bins. Its index is $`k=r-1-(j\bmod r)`$ and $`i=\lfloor(j+k)/r\rfloor`$. In local phase coordinates the switch is at $`1-t`$. Thus the derivative in $`t`$ is $`(H_{i+1}-H_i)((k+1-t)/r)/r`$. It is affine with endpoint values $`d_L,d_R`$, and the three quadratic Bernstein coefficients of $`G`$ on this cell are

```math
g_0,\qquad g_0+d_L/2,\qquad g_0+(d_L+d_R)/2 .
```

Subdivide each quadratic twice at its midpoint. For the median $`m`$ of all resulting coefficients, the triangle inequality bounds $`\int\lvert G-m\rvert`$ by the sum of $`\lvert b-m\rvert/(12r)`$ over every resulting coefficient $`b`$. Indeed each Bernstein basis function is nonnegative and has integral one third on a unit interval, and the subpieces have length $`1/(4r)`$. This enclosure covers the continuous range between all knots.

The exact lower bound on $`\mathcal F(a)`$ is at least **0.000000599197134296**. The allowable budget is less than **0.000000595979784591**. Their exact difference exceeds 0.000000003217349705. This contradiction proves the theorem. The underlying optimization and its stopping condition play no role in the inequality.

## A limit of the uniform-budget argument

There is a balanced step profile satisfying the two end signs and lying in the binding first-moment interval for which $`\mathcal F\lt0.000000659168173540`$. To obtain it, add 509 to the ordinate numerator at zero-based index 218 in the witness and keep the denominator fixed. The checker verifies balance, the box constraint, both end signs on all phases by affine interpolation, and the physical first moment. Direct integration of the full quadratic and the linear penalty gives the stated upper bound. It lies below $`4N(0.38063612-P_*)`$. Thus even an exact minimization of this functional over balanced profiles with these end signs and this moment interval would leave the uniform-budget test inconclusive at 0.38063612.

The example identifies a missing restriction. Its smoothed central overlap exceeds 0.220232280838, from $`2ns=n-1/3-\mathbb E\sum_i Z_i^2`$. At peak at most 0.38063612 the exact scalar residual is positive throughout $`[0.1,0.381]`$ and the other eighteen source intervals are excluded. Every feasible profile there must have $`s\lt0.1`$. Retaining this relation between the central overlap and the same displaced bin masses is one way to strengthen the argument. The example bounds the method's reach and supplies no upper bound on the Erdős constant.

## Replay and review

Run the following from this research directory with the three files from [Samar's pinned release](https://github.com/jsamar/erdos-min-overlap-record/tree/82613bdc4a0e85db099864fa772aac2811fbbe6d/c1b_lower_v4_joint).

```bash
python3 -I -O -B check_continuum_offset.py /path/to/c1b_lower_v4_joint
```

The [standard-library verifier](check_continuum_offset.py) authenticates those files, replays all nineteen parameter intervals and the eleven reference residual endpoints, and obtains the spin block by running the original positive-definiteness check on the binding matrix. It checks the gradient's continuity and integrates it independently against each of the 2,000 fine-cell indicators. The zero test function fails to certify the bound. The same sufficient comparison with the submitted witness also fails at 0.38063612. Independent review should check the sign and units of the budget, the two end signs at the increased cap, and the physical integral in the supporting inequality. [Research review and prior work](review.md)
