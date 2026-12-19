# Which records carry the parallel-tangent perpendiculars?

Use the even-trace-degree, finite-split quaternion model on the principal Salem slice. Let $`d=[F:\mathbb Q]`$, $`D=|\mathrm{disc}(F)|`$, $`\lambda\le B`$, and assume $`d\to\infty`$, $`D^{1/d}\to\infty`$. Put the proper genus probability $`\pi`$ on quaternion records and push it forward by reversal to geometric records. Fix a target lift of record $`i`$. Let $`n_i(H)`$ count all incoming lifts with parallel transported tangents and distance cosine at most $`H`$, modulo the pure translations along the target. Both ends belong to the principal slice. This includes self-returns and arcs between different records. Write $`\mu=\mathbb E_\pi n_i(H)`$. The probability law of the second endpoint of a uniformly stabilizer-weighted arc is $`n_i(H)\,d\pi(i)/\mu`$. Indeed the geometric mass at that endpoint is $`n_i(H)/(\rho_i w_i)`$ and its geometric record probability is $`2/(m_H\rho_iw_i)`$. [Weights and endpoint conventions](rank-one-short-perpendicular-incidence.md).

For every fixed $`K>1`$ and $`A_B^dD\le H\le D^K`$, for all sufficiently large degrees,
```math
 \frac{\|n_i(H)-\mu\|_{L^2(\pi)}}{\mu}
       \le C_{B,K}^{d}\frac{D^{3/4}}{H}.                               \tag{ED1}
```
In particular, if a set of geometric records has probability $`\eta`$, its share of the full incoming rank-one arc mass differs from $`\eta`$ by at most
```math
     C_{B,K}^{d}\frac{D^{3/4}}{H}\sqrt{\eta(1-\eta)} .                  \tag{ED2}
```
At the lower cutoff the relative standard deviation is at most $`D^{-1/4+o(1)}`$. For $`H\ge D^{3/2+\epsilon}`$ within the stated polynomial range, each individual record has $`n_i(H)/\mu=1+o(1)`$, uniformly. Earlier Brandt mixing bounded the probability that a record has any incident arc. Here the random variable counts all those arcs with their physical multiplicities. [Earlier incidence probability](brandt-mixing-for-realized-rank-one-returns.md).

## An exact sum over binary projection maps

In a target lattice $`O_E\perp M_i`$ represent an incoming lift by an integral time-preserving norm isometry $`f=(C,U)`$ from $`O_E`$. Its adjoint $`f^\dagger`$ for the full polar forms is integral because the marked source is an orthogonal direct summand. The binary map $`C:E\to E`$ and its adjoint are integral. For parallel tangents $`1-C^\dagger C`$ has rank one. Use the representatives of binary maps occurring somewhere in the principal slice, modulo pre- and post-composition by pure translations of the two binary planes. For each representative select the unit $`x_C`$ of (RI5) outside the kernel. There is a unique $`F`$-linear form $`\ell`$ with that kernel and $`\ell(x_C)=1`$. Every possible quaternion map has the form $`U(x)=\ell(x)b`$, with
```math
   N_B(b)=\nu_C=1-N_{E/F}(C x_C),\qquad
   0\lt N_{F/\mathbb Q}\nu_C\le (H^2-1)\sinh^2 L ,
```
where $`L`$ is the common primitive pure period. The residual binary quadratic form is exactly $`\nu_C\ell(x)^2`$ because it has the stated kernel and value at $`x_C`$. Thus any such $`b`$ gives an isometry with the same future-sheet choice. [Binary map orbits and the spacelike unit](rank-one-short-perpendicular-incidence.md).

Let $`v_\ell\in E`$ be given by $`B_E(x,v_\ell)=\ell(x)`$. Integrality of $`U`$ requires $`b\in\ell(O_E)^{-1}M_i`$. The formula $`U^\dagger(z)=B_{M_i}(b,z)v_\ell`$ and polar unimodularity of $`M_i`$ show that integrality of $`U^\dagger`$ imposes a second fractional-ideal condition. Together they are exactly
```math
 b\in\mathfrak j_C M_i,\qquad
 \mathfrak j_C=\ell(O_E)^{-1}\cap\{a\in F:av_\ell\in O_E\}.
```
These equalities can be checked locally on free lattices over each discrete valuation ring. The ideal $`\mathfrak j_C`$ is integral since $`1\in\ell(O_E)`$. It depends only on the binary map and its chosen unit.

Conversely every vector counted by these two conditions gives an actual marked lift. The integral isometry and its integral adjoint split off $`f(O_E)`$ orthogonally. Witt cancellation identifies the complement rationally with the original quaternion space. Locally at every finite place its polar lattice is unimodular and the rational space is split. A rational isotropic vector scaled to a primitive integral vector has a partner of polar pairing one. Subtracting its quadratic norm times the first vector from the partner splits off a hyperbolic plane, also in residue characteristic two. Repeat in the remaining split plane. Local hyperbolic basis swaps correct determinant signs. The full lattice stabilizer level therefore gives one of the actual principal binary and quaternion records in the given component, as in the completion proof for the explicit maps (LR2). [Marked completion and local splitting](realized-rank-one-perpendiculars.md). [Actual records in the quotient](joint-binary-quaternion-packet.md).

Write $`r_i(\nu;\mathfrak j)`$ for the number of vectors of norm $`\nu`$ in $`\mathfrak j M_i`$. The exact multiplicity is
```math
                  2n_i(H)=\sum_{[C]} r_i(\nu_C;\mathfrak j_C).          \tag{ED3}
```
Indeed for a fixed image plane its saturated integral binary lattice is determined by the plane. Its time-preserving integral parametrizations modulo the source pure translations have exactly two classes: the norm-one units give the pure translations and composing with $`x\mapsto-\bar x`$ gives the other class. The left pure translations act freely on distinct incoming planes. Finally the double pure-translation action fixes no binary map except by the identity: writing $`C(x)=a x+b\bar x`$, both coefficients are nonzero, and fixing them requires simultaneously $`m+n=m-n=0`$ for the two translation exponents. Thus on each orbit normalizing $`C`$ leaves exactly the vectors in (ED3), with neither a stabilizer factor nor an extra quaternion-class multiplicity.

## Uniform control of the variation

Put $`A_C=N_{F/\mathbb Q}((\nu_C)\mathfrak j_C^{-2})`$. This is a positive integer since we keep occurring representatives, and $`A_C\le (H^2-1)\sinh^2 L\ll_B H^2`$. On each right-order probability space $`Y_R`$ the exact determinant correspondence gives the same mean for this row, namely $`\sigma_1((\nu_C)\mathfrak j_C^{-2})/M`$, where $`M=D^{3/2}\zeta_F(2)/(4\pi^2)^d`$. The nonconstant Brandt operator bound gives
```math
 \|r_i(\nu_C;\mathfrak j_C)-\mathbb E_R r_i(\nu_C;\mathfrak j_C)\|_2
     \le \sqrt{a_R/M}\,\sqrt{A_C}\,\tau_F((\nu_C)\mathfrak j_C^{-2})
     \le C_{B,K}^{d} H D^{-3/4}.
```
Here $`a_R`$ is the norm-one unit count of the right order, bounded by $`3^{4d}`$; $`\tau_F`$ counts ideal divisors. The fixed-polynomial-discriminant divisor bound applies since $`A_C\ll_B D^{2K}`$. The local proof for fractional content divides by an ideal generator at each finite place and does not require a global generator. [Exact mean and centered Brandt bound at arbitrary ideal content](sphere-packing-in-binary-classes-of-small-effective-norm.md). [Normalized Brandt action and unit bound](brandt-mixing-for-realized-rank-one-returns.md). [Uniform ideal divisor bound](second-moment-of-realized-rank-one-returns.md).

The possible determinants $`w=\det C`$ are algebraic integers with $`|w_0|\le H`$ and $`|w_\sigma|\le1`$ at all compact places. The box estimate (GI1) bounds their number by $`C^d H/\sqrt D`$ in the stated range. Each determinant gives at most $`C_{B,K}^d`$ binary map orbits, by (RI3)–(RI4) and the same divisor bound. Summing centered row norms by the triangle inequality in (ED3) gives $`\|n_i(H)-\mu\|_2\le C_{B,K}^{d} H^2 D^{-5/4}`$ on **each** right-order space. Their means agree row by row, so this holds on the full mixture. The geometric lower count (LR1) gives $`\mu=2N_1(H)/m_H\ge c_B^{-d}H^3 D^{-2}`$. Division proves (ED1); applying Cauchy–Schwarz with the centered indicator of the selected records proves (ED2). Each atom on $`Y_R`$ has probability at least $`1/(3^{4d}M)`$ by the norm-one unit bound, so the relative sup norm on each right order is at most $`C_{B,K}^{d}D^{3/2}/H`$. [Box upper bound](gaussian-interpolation-for-short-perpendiculars.md). [Lower count of physical arcs](realized-rank-one-perpendiculars.md).

For example, outside record probability at most $`4C_{B,K}^{2d}D^{3/2}/H^2`$, every target has at least $`\mu/2`$ incoming pure-translation orbits. The same target has at least that many self-return orbits of distance cosine at most $`2\sinh^2(L/2)(H^2-1)-1`$, by the recordwise transfer (TS1); multiplication by the fixed target stabilizer index converts both weighted counts to pure-translation orbits. This controls concentration at the indicated discriminant scales. The bound gives no positive lower bound for the Salem period $`L`$, and hence leaves the uniform Mahler gap open. [Recordwise self-return transfer](transferring-parallel-perpendiculars-to-self-returns.md).
