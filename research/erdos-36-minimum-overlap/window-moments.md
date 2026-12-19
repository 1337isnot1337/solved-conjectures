# Window masses in the random-grid formulation of Erdős #36

For a balanced measurable density $`f:[0,2]\to[0,1]`$, put $`g=1-f`$ on the board, extend both by zero, and write $`C(t)=\int f(x)g(x+t)\,dx`$. The Erdős constant $`c_*`$ is the infimum of $`\sup_t C(t)`$. This note gives a finite relaxation using moments of degree at most two. One additional variance constraint on moving windows gives an explicit error bound and recovers $`c_*`$ in the limit. On a 192-cell grid, two prefix masses suffice to exclude every reweighting of the 262 profiles in three published mixture examples at cap 0.382. The exact numerical constant remains open. [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704) · [Sonny's random grid and mixture examples](https://gocheckyourself.org/reports/gcy-p84-erdos36-lower-and-sdp-walls-v1/)

## The central overlap constrains the fixed mean vector

Set $`\Delta=2/n`$. In units of one mesh cell, let $`a(x)=2f(\Delta x)-1`$ on $`[0,n]`$ and zero outside. For uniform $`u\in[0,1]`$ define

```math
I_i=[i-u,i+1-u]\cap[0,n],\qquad
Z_i=\int_{I_i}a,\qquad c_i=\lvert I_i\rvert,\qquad x_i=\mathbb E Z_i .
```

The indices run from $`0`$ to $`n`$, including both ends. Let $`s=(T_\Delta*C)(0)`$, where $`T_\Delta(t)=(1-\lvert t\rvert/\Delta)_+/\Delta`$. Then

```math
\sum_{i=0}^n x_i^2\ \ge\ n-\tfrac12-3ns .
\tag{1}
```

Equality holds for every binary profile constant on the native cells. In the binding 500-cell interval of Samar's v4 certificate, peak at most **0.3806375** forces $`s\lt0.09`$ and hence $`\sum_i x_i^2>364.5`$. The other eighteen intervals already exceed that trial peak. The checker evaluates the [earlier scalar residual](offset-moment.md#applying-the-inequality-to-the-original-constant) on the full interval $`[0.09,0.381]`$. Reflection handles either sign of the physical first moment. The [December 6 example](continuum-offset.md#a-limit-of-the-uniform-budget-argument) has $`\sum_i x_i^2\le\mathbb E\sum_i Z_i^2\lt280`$, so assigning its mean vector a smaller central overlap cannot make it pass (1) at this cap.

**Proof.** Write $`D_i=\mathbb E(c_i^2-Z_i^2)`$. Counting pairs in the same displaced cell gives $`\sum_i D_i=2ns`$, and $`\sum_i\mathbb E c_i^2=n-1/3`$. For an interior cell the map $`X(u)=Z_i(u)`$ takes values in $`[-1,1]`$ and is 2-Lipschitz. We claim $`\mathrm{Var}(X)\le\mathbb E(1-X^2)/2`$. [Lag-zero identity](https://github.com/flash631/unsolved-science/blob/83d2c4fc87114209e88684c0e25f2a7adbd0f649/submissions/solutions/MATH-10332/artifacts/flash631-continuum-lower/README.md)

Change the sign of $`X`$ if necessary so that $`\mathbb EX=1-d`$ with $`0\le d\le1`$. Its increasing quantile $`J`$ is 2-Lipschitz. Indeed crossing between two interior levels takes at least half their difference in time between those levels. This lower bound on the mass of every interior level interval gives the quantile bound, also in the presence of atoms by taking limits. The increasing function $`Y(t)=\min(1,1-2\sqrt d+2t)`$ has the same mean. Up to $`t=\sqrt d`$, $`J-Y`$ is nonincreasing. Beyond that point it is nonpositive. Thus its sign changes at most once from positive to negative. Since its integral vanishes and $`J+Y`$ is increasing, $`\int(J-Y)(J+Y)\le0`$. In particular

```math
\mathrm{Var}(X)\le\mathrm{Var}(Y)=\tfrac43 d^{3/2}-d^2
\le \bigl(1-(1-d)^2\bigr)/3 .
```

The last inequality follows from $`2d(1-\sqrt d)^2\ge0`$. Rearranging proves the claim. For either truncated end cell, $`Z_i(u)`$ is 1-Lipschitz, so $`\mathrm{Var}(Z_i)\le1/12`$ by the independent-copy formula for variance. Summing gives $`\sum_i\mathrm{Var}(Z_i)\le ns+1/6`$. Subtract this from $`\mathbb E\sum_i Z_i^2=n-1/3-2ns`$ to obtain (1). For a native binary step profile, an interior cell mass is constant at a sign or affine between opposite signs. The interior variance inequality is exact in both cases. Both truncated end masses are signed capacities, with variance $`1/12`$ and deficit zero.

## A finite second-moment relaxation and its error

Fix integers $`n\ge2`$ and $`1\le m\le n`$. Use formal variables $`A_i,B_i`$ for the two color masses on the cut cells, in units of $`\Delta`$. Set both to zero for indices outside $`0,\ldots,n`$. A moment table is a linear functional $`L`$ on polynomials of degree at most two, with $`L(1)=1`$ and $`L(q^2)\ge0`$ for every affine $`q`$. Write $`\bar A_i=L(A_i)`$, $`\bar B_i=L(B_i)`$ and $`\mathrm{Var}_L(W)=L(W^2)-L(W)^2`$. Require the following.

1. Both means are nonnegative and $`\bar A_i+\bar B_i=b_i`$, where $`b_0=b_n=1/2`$ and all interior $`b_i=1`$. Each color has total mean $`n/2`$.
2. At every integer lag $`j`$, $`\Delta\sum_i L(A_iB_{i+j})\le U`$, with $`U\ge0`$. Only $`\lvert j\rvert\le n`$ have nonzero terms.
3. For $`W_i^A=\sum_{h=0}^{m-1}A_{i+h}`$ and the corresponding $`W_i^B`$, impose the aggregate constraint

```math
T=\sum_{i=1-m}^{n}
 \bigl(\mathrm{Var}_L(W_i^A)+\mathrm{Var}_L(W_i^B)\bigr)
 \le (n+m)/6 .
\tag{2}
```

Let $`L_{n,m}`$ denote the infimum of these feasible caps. Then

```math
L_{n,m}\le c_*\le
\frac{nL_{n,m}+2m}{n+m}+\frac1{6m^2}.
\tag{3}
```

Taking $`m=\lceil n^{1/3}\rceil`$ gives $`0\le c_*-L_{n,m}=O(n^{-2/3})`$. The squared means in (2) matter. Dropping them would constrain a different set of tables.

**Physical feasibility.** For a single profile use $`A_i=\int_{I_i} f(\Delta x)\,dx`$ and the same definition for $`g`$. Their means satisfy the first condition. The probability that two points at displacement $`t`$ lie in bins with index difference $`j`$ is $`(1-\lvert t/\Delta-j\rvert)_+`$. Integrating against the two colors gives $`\Delta\sum_i\mathbb E A_iB_{i+j}=(T_\Delta*C)(j\Delta)\le\sup C`$. Each $`W_i^A(u)=\int_{i-u}^{i+m-u}f(\Delta x)\,dx`$ is 1-Lipschitz as a function of $`u`$. A shift of size $`h`$ replaces one strip of length $`h`$ by another, each carrying mass between zero and $`h`$. For independent uniform offsets $`u,v`$, $`\mathrm{Var}(W_i^A)=\mathbb E(W_i^A(u)-W_i^A(v))^2/2\le\mathbb E(u-v)^2/2=1/12`$. The same estimate holds for $`B`$. There are $`n+m`$ windows per color, proving (2).

**Reconstruction from a table.** Make two step functions with heights $`p_i=L(W_i^A)/m`$ and $`q_i=L(W_i^B)/m`$ on $`n+m`$ consecutive cells of length $`\Delta`$. They have mass one, and $`0\le p_i+q_i\le1`$ because the native mean capacities are at most one. For any lag $`j`$, averaging the lag inequalities over the two summation indices in the windows gives $`\Delta\sum_i L(W_i^A W_{i+j}^B)/m^2\le U`$. The two centered affine window variables satisfy Cauchy–Schwarz by positivity of $`L`$ on squares. Thus

```math
\Delta\sum_i p_i q_{i+j}
\le U+\frac{\Delta}{m^2}\sum_i
 \sqrt{\mathrm{Var}_L(W_i^A)\mathrm{Var}_L(W_{i+j}^B)}
\le U+\frac{\Delta T}{2m^2}.
```

Linear interpolation gives this bound at every physical shift. Compress the interval horizontally by $`n/(n+m)`$ to length two. Each color now has mass $`n/(n+m)`$ and the peak scales by that same factor. Add $`d=(1-p-q)/2`$ on the compressed interval to both colors, where $`p,q`$ now denote the compressed functions. The two new densities are complementary and balanced. The extra overlap is at most $`2\int d=2m/(n+m)`$ at every shift, by bounding the other color in each of the two added product integrals by one. The constructed profile therefore has peak at most

```math
\frac{nU+2m}{n+m}+\frac{T}{(n+m)m^2}.
\tag{4}
```

This only uses the stated properties of the table. In particular the upper-bound construction applies even when no probability measure realizes the supplied second moments. Taking feasible caps down to their infimum proves (3). Smoothing and restoration of balanced mass also appear in flash631's step-profile approximation and in the earlier consecutive-lag argument. Here the covariance bound controls the cost of replacing formal window products by products of deterministic means. [Flash631's grid approximation](https://github.com/Okidoki9903/unsolved-science/pull/3730) · [Earlier consecutive-lag estimate](coarse-lag-sums.md)

**Finite semidefinite programs.** One can replace (2) by a finite union of convex conditions with the same convergence rate. For each window mean $`x`$ choose a unit interval $`[\ell,\ell+1]\subset[0,m]`$ with integer endpoints and require that it contain $`x`$. In (2) replace every $`x^2`$ by its affine secant on the chosen interval. Physical moments pass at least one choice of intervals. Since the secant exceeds $`x^2`$ by $`(x-\ell)(\ell+1-x)\le1/4`$, the exact $`T`$ in a passing table is at most $`(n+m)(1/6+1/2)`$. Formula (4) then gives (3) with $`2/(3m^2)`$ as the final term for this union's infimum. Each individual branch has a positive semidefinite moment matrix and affine constraints. The number of branch assignments can be large.

## Two prefixes on the published 192-cell examples

The following smaller test can be applied at fixed resolution. For an interior knot $`k`$, let $`P_k(u)=\sum_{i=0}^{k-1}Z_i(u)=\int_0^{k-u}a(x)\,dx`$. Each $`P_k`$ is 1-Lipschitz. For any two knots $`k,l`$, choose a vector $`v`$ of $`\ell^1`$ norm one perpendicular to $`(\mathbb EP_k,\mathbb EP_l)`$. If both means vanish, any such unit vector works. The projection has mean zero and Lipschitz constant at most one, giving

```math
\min_{\lvert v_1\rvert+\lvert v_2\rvert=1}
\mathbb E(v_1 P_k+v_2 P_l)^2\le 1/12 .
\tag{5}
```

For each fixed direction this is a linear expression in the ordinary second moments of the displaced cells. The choice of direction can depend on the profile.

Take the 262 listed even step profiles in Sonny's three mixture files, on their native grid $`n=192`$. Allow arbitrary probability weights on their union and optional exchanges of the two colors at each atom. If every averaged native tent overlap is at most $`191/500=0.382`$, **every direction** in (5) for $`(k,l)=(33,66)`$ gives a second moment **greater than 0.088**. Thus no such reweighting can have the prefix Gram matrix of a single measurable profile. This excludes the three published examples and all reweightings meeting the cap. Other profiles and other feasible tables remain possible. [Source report, section 3.1](https://gocheckyourself.org/reports/gcy-p84-erdos36-lower-and-sdp-walls-v1/) · [Pinned atom data](https://github.com/SonnyChecksIn/GoCheckYourself-Releases/tree/b6e8efbf82057b813a8c8304c2b886237defc943/releases/gcy-p84-erdos36-lower-and-sdp-walls-v1/gcy-p84-erdos36-lower-and-sdp-walls-v1/data)

**Certificate.** For a step spin $`z_0,\ldots,z_{191}`$ let $`p_k=\sum_{i\lt k}z_i`$. The prefix is affine with phase mean $`m_k=(p_{k-1}+p_k)/2`$ and slope $`d_k=-z_{k-1}`$. Up to overall sign a unit direction has the form $`(t,\sigma(1-t))`$ for $`0\le t\le1`$ and $`\sigma=\pm1`$. The atom's projected second moment is the convex quadratic

```math
Q(t)=(t m_k+\sigma(1-t)m_l)^2+
      (t d_k+\sigma(1-t)d_l)^2/12 .
```

For each direction interval $`J`$, the [certificate](prefix-direction-cover.json) supplies nonnegative lag multipliers $`\lambda_j`$. Its 12 intervals cover both signs, including every endpoint. At each atom the checker verifies

```math
\min_{t\in J} Q(t)+\sum_j\lambda_j(S_j-191/500)>11/125>1/12 .
```

Here $`S_j=(V_{j-1}+4V_j+V_{j+1})/6`$ for the atom's signed knot overlaps $`V_j`$, by integrating the area-one tent against the linearly interpolated overlap. This includes $`j=0`$ using evenness. Summing the inequality with any probability weights satisfying the averaged cap proves the assertion for every $`t\in J`$. Exchanging colors changes both prefix signs and preserves the signed knot values for even profiles. Floating-point linear programming found the multipliers. The checker uses rationals throughout the direction and atom comparisons.

## Replay and scope

From this directory run

```bash
python3 -I -O -B check_window_moments.py /path/to/p84/data /path/to/c1b_lower_v4_joint
```

The [checker](check_window_moments.py) pins the three atom files and Samar's v4 inputs by SHA-256, replays the original 19 intervals, verifies all 12 direction intervals on 262 atoms, and checks reconstruction at three window widths on 141 balanced profiles. It also checks all 193 weighted tent knots for each original mixture and verifies (5) individually on every atom. Twenty native binary examples check equality in (1). The proof of convergence applies to all moment tables satisfying the stated constraints. The 192-cell calculation concerns the listed atom family and gives no new numerical lower bound on the unrestricted constant. The [independent mathematical review](https://github.com/1337isnot1337/solved-conjectures/pull/1279#issuecomment-7521743011) records the boundary, covariance, mass-restoration and prefix arguments it checked, and lists the computations it replayed. [Samar's v4 inputs](https://github.com/jsamar/erdos-min-overlap-record/tree/82613bdc4a0e85db099864fa772aac2811fbbe6d/c1b_lower_v4_joint) · [Research audit and updated source comparison](review.md)
