# End colors, central color and variation at a trial overlap of 0.380636

Let $`f:[0,2]\to[0,1]`$ have integral one, let $`g=1-f`$ on the board and extend both colors by zero. Write $`C(t)=\int f(x)g(x+t)\,dx`$. Suppose $`\sup_t C(t)\le P=0.380636`$. Then one of the two color densities $`u\in\{f,g\}`$ satisfies

```math
\int_{[0,0.208]\cup[1.792,2]}(1-u(x))\,dx\lt\frac1{6000},
\qquad
\int_{[0.96,1.04]}u(x)\,dx\lt\frac1{990}.
```

The same color dominates both ends and the other color dominates the center. The total variation of $`f`$ on the board exceeds $`115/6`$, allowing infinite variation. In particular a finite binary step profile at this peak must have at least 20 interior jumps. We also obtain a reflection estimate for the cumulative mass. These necessary conditions motivated the later exclusion of this trial peak. The exact constant remains open. [Stronger continuum bound](continuum-offset.md) The [previous bound](offset-moment.md) gives $`0.380635951008`$ unconditionally.

## The budget left by the lower bound

Use the notation of the [random-offset estimate](offset-moment.md). After reflection if needed, only the first of the 19 parameter intervals can reach $`P`$. Its mesh is $`n=500`$, $`\Delta=2/n`$, and its triangularly smoothed central overlap $`s=S_0`$ lies in $`(0.014,0.035)`$. Let $`P_*=0.380635951008`$ and let $`N`$ be the sum of the positive lag weights with the two endpoint factors. The previous checker proves $`R(P_*,s)>0`$ on the full range. Increasing the trial peak to $`P`$ decreases $`R`$ by at most $`N(P-P_*)`$ since its lag-pair positive parts are nondecreasing. Put

```math
K=0.000000196,\qquad 4N(P-P_*)\lt K .
```

Write $`M`$ for the source's positive definite matrix on $`v=(1,U-1/2,Z_0,\ldots,Z_n)`$, where $`U`$ is a uniform grid offset. The $`Z_i`$ are the spin integrals on the cut cells in units of the mesh. Write $`c_i`$ for their lengths in the same units, $`D_i=\mathbb E(c_i^2-Z_i^2)`$, and $`w_i=(\lambda_i-\theta)_+`$ for the excess of each diagonal multiplier over the threshold in the binding interval. The terms discarded in the derivation of $`R`$ include

```math
\mathbb E[v^TMv]+\sum_i w_iD_i+
 e\,\mathbb E[c_0c_n-Z_0Z_n]\lt K,                         \tag{1}
```

where $`e>0.000009`$ is the first boundary pair weight. Indeed, the diagonal estimate retains $`2n\theta s-\sum_i(\theta-\lambda_i)_+\mathbb E c_i^2`$, so its excess is at least $`\sum_i w_iD_i`$. The matrix contributes with a positive sign when its defining polynomial is rearranged. The boundary row has sign $`-1`$ and constant $`\mathbb E c_0c_n=1/6`$. The displayed terms are therefore bounded in sum by $`-4R(P,s)\lt K`$. Unused lag slacks in the units of $`NP-\sum_j\mu_j S_j`$ have the corresponding budget $`K/4`$. [Pinned source matrix](https://github.com/jsamar/erdos-min-overlap-record/blob/82613bdc4a0e85db099864fa772aac2811fbbe6d/c1b_lower_v4_joint/verify_lower_pure_h_v3.py) · [Derivation of the signed inequality](https://github.com/flash631/unsolved-science/blob/83d2c4fc87114209e88684c0e25f2a7adbd0f649/submissions/solutions/MATH-10332/artifacts/flash631-continuum-lower/source-proof.md)

## Locating the three signs

On the rescaled board set $`a(x)=2f(\Delta x)-1`$ and $`A(x)=\int_x^{x+1}a(y)\,dy`$. The sliding mean $`A`$ is 2-Lipschitz. For an interior cell, $`Z_i(U)=A(i-U)`$, so $`D_i=\int_{i-1}^i(1-A^2)`$. Let $`E`$ be the indices 1 through 52 together with 448 through 499. Their weights exceed $`10^{-5}`$. Thus $`\sum_{i\in E}D_i\lt0.0196`$. A zero of $`A`$ on either interval $`[0,52]`$ or $`[447,499]`$ would cost at least $`\int_0^{1/2}(1-4t^2)\,dt=1/3`$ on one side. Write $`\sigma_L,\sigma_R`$ for the two constant signs there.

For $`238\le i\le262`$ the weights exceed $`3.3\times10^{-7}`$, giving total deficit less than $`2/3`$ on $`[237,262]`$. A zero at distance at least one half from both endpoints costs at least $`2/3`$ using both sides. In particular all the cells $`240\le i\le260`$ have one sign $`\sigma_C`$ at every offset.

Set $`r_L=1-\sigma_L A(0)`$ and $`r_R=1-\sigma_R A(499)`$. On the left interval, $`1-A^2\ge1-\sigma_L A`$. The latter function is at least $`r_L-2x`$ up to $`x=r_L/2`$. The analogous estimate at the right gives $`r_L^2+r_R^2\le4(D_1+D_{499})`$. Both of these weights exceed $`0.0004`$, so $`r_L+r_R\lt0.063`$. The two end pieces of the cut grid belong to those full end bins. At every cut,

```math
\lvert Z_0-\sigma_Lc_0\rvert\le r_L,\qquad
\lvert Z_n-\sigma_Rc_n\rvert\le r_R .
```

If the signs were opposite, then $`c_0c_n-Z_0Z_n\ge2c_0c_n-c_0r_R-c_nr_L`$. Its mean exceeds $`1/3-0.063/2`$, using $`\mathbb E c_0=\mathbb E c_n=1/2`$. The boundary row alone would exceed (1). The end signs agree.

## Excluding a common sign at the ends and center

If all three signs agree, replacing $`f(x)`$ by $`1-f(2-x)`$ if necessary makes them all positive. This operation preserves every signed overlap and the source moment $`h`$. Put $`x_i=\mathbb E Z_i`$ and take $`p_i=w_i`$ on $`E\cup\{240,\ldots,260\}`$, zero elsewhere. In each of these full bins $`D_i\ge1-x_i`$ under the positive sign. Jensen's inequality applied to $`M`$ in (1) therefore requires

```math
F(x)=(1,0,x)^TM(1,0,x)+\sum_i p_i(1-x_i)\lt K .
```

The means satisfy $`\sum_i x_i=0`$ and $`\lvert x_i\rvert\le b_i`$, with $`b_0=b_n=1/2`$ and $`b_i=1`$ otherwise. For any test vector $`y`$ let $`G=\nabla F(y)`$. A supporting affine function for this convex quadratic and the balance identity give, for every scalar $`m`$,

```math
F(x)\ge F(y)-G^Ty-\sum_i b_i\lvert G_i-m\rvert .
```

The [checker](check_profile_rigidity.py) stores 251 integers giving a symmetric $`y`$ with denominator 2048. Symmetry is used only to encode this test vector. With $`m`$ the median of $`G`$, the right side exceeds $`0.00000936978464`$ using the exact source matrix. This exceeds $`K`$ and proves $`\sigma_C=-\sigma_L`$. Floating-point optimization identified the test vector. The exclusion depends only on the displayed supporting inequality and rational evaluation.

To obtain the physical masses, $`x_i`$ integrates $`a`$ against $`(1-\lvert t-i\rvert)_+`$ on the rescaled board. The hats for the end indices sum to one on $`[1,52]\cup[448,499]`$. The missing unit intervals at the tips have spin deficits $`r_L,r_R`$. The integral of the minority density over both physical end intervals is therefore below $`(0.063+0.0196)/500\lt1/6000`$. The center hats cover $`[240,260]`$ with sum one. Their weights exceed $`3.9\times10^{-7}`$, so the analogous minority integral is below $`K/(500\cdot3.9\times10^{-7})\lt1/990`$.

## Reflection and variation

For $`0\le t\le2`$ the autocorrelation of $`f`$ cancels on subtracting the two orientations. Thus

```math
C(t)-C(-t)=\int_0^t(f(x)-f(2-x))\,dx .
```

For each unused pair $`33\le j\le196`$, both weights exceed $`0.001`$. Its residual controls the integral of $`2P-C(t)-C(-t)\ge\lvert C(t)-C(-t)\rvert`$ against the translated tent $`T_\Delta(t-j\Delta)`$, times that weight. Those tents sum to $`1/\Delta`$ throughout $`[33\Delta,196\Delta]`$. Their common budget gives

```math
\int_{0.132}^{0.784}
 \left\lvert\int_0^t(f(x)-f(2-x))\,dx\right\rvert\,dt
 \lt 1.96\times10^{-7}.
```

Flash631 previously obtained lower estimates on the measure of shifts with near-maximal overlap using a signed tent functional. Here both signs on the same interval control the cumulative reflected mass. [Earlier level-set estimates](https://github.com/flash631/unsolved-science/blob/83d2c4fc87114209e88684c0e25f2a7adbd0f649/submissions/solutions/MATH-10332/artifacts/flash631-continuum-lower/level_sets/README.md)

Write $`D(t)=C(t)+C(-t)`$ and $`v_0(x)=f(x)(1-f(x))`$. Expanding the square gives

```math
D(t)=2C(0)-\int_0^t v_0-\int_{2-t}^2v_0+
 J(t),\qquad J(t)=\int_0^{2-t}(f(x+t)-f(x))^2\,dx .
```

For $`0\le t\le\Delta`$ the two end integrals together are less than $`1/6000`$ because $`v_0`$ is bounded by the end minority density. Averaging against $`2T_\Delta`$ on $`[0,\Delta]`$ gives $`2C(0)\le2s+1/6000`$. Now let $`T`$ be a nonnegative random shift of density $`T_\Delta(t-9\Delta)`$. The ninth lag pair already spent $`m_9(2P-54s)_+`$ in $`R(P,s)`$, where $`m_9=\min(\mu_9,\mu_{-9})>0`$. Its remaining slack is at least $`m_9(\min(2P,54s)-\mathbb ED(T))`$. This is nonnegative by flash631's lag inequality and has budget $`K/4`$. Consequently

```math
\mathbb EJ(T)\ge \min(2P-2s,52s)-1/6000-K/(4m_9)>0.69 .
```

The last bound uses the two previously certified endpoints of the $`s`$ interval. For a function of bounded variation, $`\int_0^{2-t}\lvert f(x+t)-f(x)\rvert dx\le t\,\mathrm{TV}(f)`$ by integrating the variation measure on each segment of length $`t`$. The integrand bounds the squared difference since $`0\le f\le1`$. Using $`\mathbb ET=9\Delta`$ gives $`\mathrm{TV}(f)>0.69/(9\Delta)=115/6`$.

## Replay and scope

Run the following with the three authenticated files from [Samar's v4 release](https://github.com/jsamar/erdos-min-overlap-record/tree/82613bdc4a0e85db099864fa772aac2811fbbe6d/c1b_lower_v4_joint).

```bash
python3 -I -O -B check_profile_rigidity.py /path/to/c1b_lower_v4_joint
```

The checker replays the 19 original parameter intervals, the scalar exclusions, both boundary signs, all weight thresholds, the exact supporting bound and a zero-vector rejection control. The fixed-vector computation uses integer matrix products and rational scalars. Exact step profiles also check the reflection and translation identities in both orientations. The sharp random-offset estimate, this conditional structure and the unrestricted numerical lower bound await independent mathematical review. The subsequent continuum supporting inequality excludes this peak using the end signs and the exact grid displacements. [Later bound](continuum-offset.md) [Campaign review](review.md)
