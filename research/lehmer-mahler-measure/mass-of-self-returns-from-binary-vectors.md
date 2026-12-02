# Principal records with many self-return lengths from binary vectors

Let $`\lambda\le B`$ be a Salem number with totally real trace field $`F`$, even degree $`d=[F:\mathbb Q]`$, discriminant $`D=|\mathrm{disc}(F)|`$ and root discriminant $`r=D^{1/d}`$. Use the totally definite quaternion algebra split at every finite place. On the principal binary slice give proper quaternion record $`i`$ probability proportional to the reciprocal of its stabilizer order. Let $`Z_i(H)`$ count distinct lengths of parallel-tangent perpendiculars between distinct lifts of that record, with $`\cosh\Delta\le H`$.

Suppose $`d\to\infty`$ and $`r\to\infty`$. There are constants $`L_B,C_B>1`$ such that eventually
```math
  \Pr\{Z_i(H)\ge 2^d\}\ge C_B^{-d}
  \qquad (H\ge H_*=L_B^d D^{5/4}).                                    \tag{BV1}
```
If also $`\log r=o(\log d)`$, the $`d`$th root of this probability tends to one. The represented lengths may vary from one record to another. The [unit-reflection theorem](self-return-count-from-spacelike-unit-reflections.md) gives a common length on a proportion tending to one at the larger cutoff $`D^{3/2+\epsilon}`$.

## A binary vector determines the perpendicular

Put $`E=F(\lambda)`$, $`y=\lambda-\lambda^{-1}`$ and $`\delta=y^2`$. At the primary place $`\delta_0>0`$, and $`-4\le\delta_\sigma<0`$ at the other real places. Work in the principal lattice $`O_E\perp M_i`$ with norm $`Q=N_{E/F}+N_B`$. For $`a,b\in O_F`$ set $`x=a+yb`$, $`s=N_{E/F}(x)=a^2-\delta b^2`$, and $`c=1-s`$. Suppose $`s_0<0`$ and $`0<s_\sigma<1/8`$ elsewhere. If $`z\in M_i`$ has norm $`c`$, then $`v=(x,z)`$ and $`1_E`$ both have norm one. Each reflection $`r_u(w)=w-B_Q(w,u)u`$ in such a vector preserves the lattice, since $`B_Q`$ is the full integral polar form. Both reflections preserve the primary time sheet. Their product $`r_vr_{1_E}`$ is thus a proper lattice isometry carrying the original plane $`E`$ to $`r_vE`$.

Choose the future unit vector $`e`$ on the primary line of $`x`$, and a unit spacelike tangent $`h`$ in $`E`$ perpendicular to $`x`$. The reflection $`r_v`$ fixes $`h`$. The geodesic segment from $`e`$ to $`r_ve`$ is perpendicular to $`h`$ at both ends and its parallel transport fixes $`h`$, since $`h`$ is orthogonal to their span. Polarizing the reflection identity gives
```math
                  \cosh\Delta=1-2s_0=2c_0-1>1.                         \tag{BV2}
```
The two feet lie on different lifts of the same marked axis. A represented $`c`$ therefore gives a self-return, and distinct $`c`$ give distinct lengths by injectivity of the primary embedding. [Principal marked lattice and its stabilizer](joint-binary-quaternion-packet.md).

## Producing distinct norms in one height range

All bounds below are at $`H=H_*`$. For any fixed $`L_B>1`$ we eventually have $`H\le D^{3/2}`$, and the exponential constants in the counting estimates can be chosen independently of $`L_B`$. Choose pairs satisfying
```math
  |a_0|\le\frac{\sqrt H}{16B},\qquad
  \frac{\sqrt H}{4B}<\sqrt{\delta_0}\,b_0\le\frac{5\sqrt H}{16},
  \qquad |a_\sigma|\le1/16,\quad |b_\sigma|\le1/8\quad(\sigma\ne0).
```
The centered box for $`a`$ contains at least $`C_B^{-d}\sqrt H/\sqrt D`$ lattice points. Indeed a translate of its half-sized box contains at least the volume of that half-box divided by $`\sqrt D`$ by averaging. Subtracting one point gives that many points in the centered box. For the displaced $`b`$ box set $`T=\sqrt{H/(4\delta_0)}`$. Minkowski gives $`u\in O_F`$ with $`0<u_0\le T/4`$ and $`|u_\sigma|\le1/32`$, since $`\delta_0`$ is bounded in terms of $`B`$ and eventually $`T/4\cdot32^{1-d}>\sqrt D`$. Multiplication by the largest trace $`\lambda^j+\lambda^{-j}`$ ($`j\ge0`$) keeping the primary coordinate at most $`T/2`$ gives a center with primary coordinate in $`(T/(2B),T/2]`$ and compact absolute values at most $`1/16`$. Consecutive primary traces have ratio at most $`B`$. Translate the nonnegative-primary half of the centered box of half-widths $`T/8,1/16,\ldots,1/16`$ by this center. The same averaging argument gives at least $`C_B^{-d}\sqrt H/\sqrt D`$ choices of $`b`$. [Trace translation and the centered box](self-return-count-from-spacelike-unit-reflections.md#counting-distinct-self-returns).

Thus there are at least $`C_B^{-d}H/D`$ distinct $`x`$. Both absolute primary values $`|a_0\pm\sqrt{\delta_0}b_0|`$ are comparable to $`\sqrt H`$ with constants depending only on $`B`$. We have $`s_0<0`$, $`|s_0|\asymp_B H`$, $`1-2s_0\le H`$, and $`0<s_\sigma<1/8`$ elsewhere. In particular $`C_B^{-d}H\le A_c=N_{F/\mathbb Q}(c)\le H`$. For fixed $`s`$, the integral ideal $`(x)`$ divides $`(s)O_E`$. The number of possibilities is at most $`\tau_F((s))^2\le C_B^d`$ because $`|N_{F/\mathbb Q}s|\le H\le D^{3/2}`$, and the divisor bound follows prime by prime in the split, inert and ramified cases. [Ideal divisor estimate after SM3](second-moment-of-realized-rank-one-returns.md).

For a fixed such ideal, two choices of $`x`$ differ by a relative norm-one unit. Their primary absolute-value ratio lies in a bounded interval depending only on $`B`$. At the compact places the conjugates of this unit have modulus one. For any quotient $`\beta\ne1`$ of two such units with positive primary values, $`1\le|N_{E/\mathbb Q}(\beta-1)|\le 2^{2d-2}|\beta_0-1|^2/|\beta_0|`$. Hence the positive primary values in the interval are $`C_B^{-d}`$-separated, yielding at most $`C_B^d`$ possibilities even after allowing both signs. The set $`\mathcal C`$ of distinct $`c`$ therefore has cardinality at least $`C_B^{-d}H/D`$. To check that these elements generate distinct ideals, suppose $`(c)=(c')`$. Then $`c/c'`$ is a unit whose primary value is bounded, while $`|c_\sigma/c'_\sigma-1|\le1/7`$ elsewhere. The integral norm of $`c/c'-1`$ forces $`c=c'`$ for large $`d`$.

## First and second moments

Write $`X_c(i)`$ for the number of norm-$`c`$ vectors in $`M_i`$, $`X=\sum_{c\in\mathcal C}X_c`$, $`m_c=\mathbb E X_c`$ and $`m=\sum_c m_c`$. The exact one-vector mean gives $`m_c=\sigma_1((c))/M`$ with $`M=D^{3/2}\zeta_F(2)/(4\pi^2)^d`$. Consequently
```math
 m\ge C_B^{-d}\frac{H^2}{D^{5/2}},\qquad
 \max_c m_c\le C_B^d\frac{H}{D^{3/2}}.                               \tag{BV3}
```
Here $`\sigma_1`$ is the sum of absolute ideal-divisor norms. The upper bound uses $`\sigma_1((c))\le A_c\tau_F((c))`$. [Exact individual-vector mean](brandt-mixing-for-realized-rank-one-returns.md#the-exact-norm-brandt-correspondence).

A dependent ordered pair with norms $`c,c'`$ has second vector $`\pm tz`$ for $`t^2=c'/c`$ in $`F`$. Let $`\mathfrak j`$ be the denominator ideal with exponent $`\max(0,-v(t))`$ at each prime. Both vectors are integral precisely when $`z\in\mathfrak jM_i`$. The [one-vector formula with prescribed ideal content](short-perpendiculars-from-one-interior-trace.md#a-quadratic-seed-from-an-actual-perpendicular) gives mean $`2\sigma_1(\mathfrak g)/M`$, where $`\mathfrak g=(c)\mathfrak j^{-2}=\gcd((c),(c'))`$. Pairs with nonsquare ratio have zero dependent contribution.

Group the ideals allowing such pairs by their squarefree ideal part, writing $`(c)=\mathfrak b\mathfrak a^2`$ in each group. Since $`\sigma_1(\mathfrak g)\le C_B^d N\mathfrak g`$, the relevant normalized kernel is
```math
 W_{\mathfrak a,\mathfrak a'}=
 \frac{N\mathfrak g}{\sqrt{A_c A_{c'}}}
 =\frac1{N\mathfrak m\,N\mathfrak n},\qquad
 (\mathfrak m,\mathfrak n)=
 (\mathfrak a/\mathfrak h,\mathfrak a'/\mathfrak h),\quad
 \mathfrak h=\gcd(\mathfrak a,\mathfrak a').
```
In a fixed row the pair $`(\mathfrak m,\mathfrak n)`$ determines $`\mathfrak a'`$, and $`N\mathfrak m\,N\mathfrak n\le H`$. For $`\eta=1/\log d`$, Rankin's inequality bounds the row sum by $`H^\eta\zeta_F(1+\eta)^2\le C_B^d`$, using $`D\le(4B^2d)^d`$ and SM4. Distinctness of the ideals $`(c)`$ is used here. The symmetry of $`W`$ and $`2\sqrt{A_c A_{c'}}\le A_c+A_{c'}`$ show that the total dependent mean is at most $`C_B^d\sum_c A_c/M\le C_B^d m`$.

For an independent pair sum the Gram estimates over polar entries $`\rho\in O_F`$ satisfying $`|\rho_\sigma|<2\sqrt{c_\sigma c'_\sigma}`$. Put $`V=2^d\sqrt{A_cA_{c'}}`$. Uniformly $`V\ge D`$ eventually and the absolute Gram-discriminant norm is at most $`4^dH^2\le D^4`$. The box estimate GI1 gives at most $`C^dV/\sqrt D`$ entries and SM2 bounds each Gram mean by $`C_B^d V/D^{5/2}`$. Summing yields an independent contribution at most $`C_B^d m_c m_{c'}`$. [Box estimate GI1](gaussian-interpolation-for-short-perpendiculars.md). [Gram mean SM2](second-moment-of-realized-rank-one-returns.md).

Under $`\log r=o(\log d)`$, the sharper arithmetic estimate SC2 applies uniformly. For the mixed semicircle weight, scale the embedding lattice by the reciprocals of the half-widths $`2\sqrt{c_\sigma c'_\sigma}`$. Its determinant is $`\sqrt D/V`$, and every nonzero dual vector has coordinate product of absolute value at least $`J=V/D`$, by the codifferent norm bound. Here $`J^{1/d}\to\infty`$ uniformly. The proof of SC3 by a smooth majorant and Poisson summation therefore gives
```math
 \sum_\rho |N(\rho^2-4cc')|^{1/2}
 \le (2\pi)^d\,A_c A_{c'}D^{-1/2}\exp(o(d)),
```
over the same positive-definite Gram entries. Indeed the unscaled product of semicircle weights is multiplied by $`V`$, and the integral of each unit semicircle is $`\pi/2`$. The factor $`(8\pi^3)^d`$ in SC2 times $`(2\pi)^d`$ equals $`(4\pi^2)^{2d}`$, so the independent mean is at most $`m_c m_{c'}\exp(o(d))`$. [Semicircle and arithmetic estimates SC2–SC4](semicircle-second-moment-of-rank-one-returns.md).

## How many lengths occur on a record

Write $`Z=\#\{c\in\mathcal C:X_c>0\}`$. The diagonal estimate for an individual norm is $`\mathbb E X_c^2\le 2m_c+C_B^d m_c^2`$, since the only dependent partners are a vector and its negative. At $`H_*`$, BV3 and $`r\to\infty`$ imply $`C_B^d\max_c m_c\to0`$. By Cauchy–Schwarz and evenness of every $`X_c`$, we obtain uniformly
```math
         \frac{m_c}{2+o(1)}\le\Pr(X_c>0)\le\frac{m_c}{2}.
```
Thus $`\mathbb E Z=(1+o(1))m/2`$ and $`2Z\le X`$. In the general case the mixed bounds give $`\mathbb E X^2\le C_B^d m+C_B^d m^2`$. Under the slow root-discriminant assumption they give $`\mathbb E X^2\le C_B^d m+\exp(o(d))m^2`$. Increase $`L_B`$ in BV3 so that $`m/5\ge 2^d`$ and the first term divided by $`m^2`$ tends to zero. Applying Paley–Zygmund to $`Z`$ at half its mean proves the probability bound in BV1, and the degree-root limit under the additional assumption. BV2 gives $`Z_i(H_*)\ge Z`$, and monotonicity extends both conclusions to larger cutoffs. A uniform Mahler gap remains open.
