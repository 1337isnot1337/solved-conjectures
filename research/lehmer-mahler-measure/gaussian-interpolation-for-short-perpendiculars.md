# Gaussian interpolation for the arithmetic parameters of short perpendiculars

For a totally real field $F$ of degree $d$ and absolute discriminant $D$, a fractional ideal $I$ and positive real numbers $h_\sigma$, put $V=\prod_\sigma h_\sigma/N_F I$. The number of Minkowski images of elements of $I$ in any translate of the box $\prod_\sigma[-h_\sigma,h_\sigma]$ is at most
```math
 C^d
 \begin{cases}
  1,              & 0\lt V\le1,
  \\ \sqrt V,        & 1\le V\le D,
  \\ V/\sqrt D,      & D\le V .
 \end{cases}                                                          \tag{GI1}
```
The constant $C$ is absolute. The square-root saving in the middle range applies at the cutoff used to count parallel-tangent perpendiculars. On the principal binary slice it gives simultaneous collars of radius $c\log D$ for every fixed $c<3/10$ on a set of auxiliary probability $1-p$ with $p^{1/d}\to0$ as $D^{1/d}\to\infty$, under the bounded-measure, even-trace-degree hypotheses of RI1 and RT1. [Rank-one compression and multiplicities](rank-one-short-perpendicular-incidence.md). [Rank-two compression and weights](rank-two-short-perpendicular-incidence.md).

## Primal and dual estimates

Write $`T=\mathop{\mathrm{diag}}(h_\sigma^{-1})`$ and $\Lambda=T\sigma(I)$, where $\sigma$ denotes the full real embedding. The Euclidean dual is $`\Lambda^*=T^{-1}\sigma(\mathfrak D_F^{-1}I^{-1})`$ by the trace pairing. The absolute norms of nonzero elements of $I$ and $\mathfrak D_F^{-1}I^{-1}$ are at least $N_F I$ and $(D N_F I)^{-1}$ respectively. Thus arithmetic–geometric mean on the squares of the coordinates gives
```math
 \det\Lambda=\sqrt D/V,\qquad
 \lambda_1(\Lambda)\ge\sqrt d\,V^{-1/d},\qquad
 \lambda_1(\Lambda^*)\ge\sqrt d\,(V/D)^{1/d}.                         \tag{GI2}
```

Let $`\rho_s(\Gamma)=\sum_{x\in\Gamma}\exp(-\pi\|x\|^2/s^2)`$. If $\lambda_1(\Gamma)\ge s\sqrt d$, then $\rho_s(\Gamma)\le C_0^d$ for an absolute $C_0$. Indeed, ball packing bounds the number of points of norm at most $(k+1)s\sqrt d$ by $(2k+3)^d$. Summing the Gaussian majorant over the shells $`k s\sqrt d\le\|x\|<(k+1)s\sqrt d`$ gives this claim with $C_0=\sum_{k\ge0}(2k+3)e^{-\pi k^2}<\infty$. An arbitrary translated unit box contains at most $e^{\pi d}\rho_1(\Lambda)$ points, since the Gaussian on the box centered at its translate is at least $e^{-\pi d}$. Poisson summation bounds the shifted Gaussian sum by its unshifted value by taking absolute values of the Fourier phases.

For $1<V<D$, put $s_-=V^{-1/d}$ and $s_+=(D/V)^{1/d}$. GI2 gives
```math
 \rho_{s_-}(\Lambda)\le C_0^d,\qquad
 \rho_{s_+}(\Lambda)
 =\frac{s_+^d}{\det\Lambda}\rho_{1/s_+}(\Lambda^*)
 \le C_0^d\sqrt D.                                                    \tag{GI3}
```
Regev and Stephens-Davidowitz, Theorem 5.5, prove approximate logarithmic convexity in the logarithm of the Gaussian scale, with loss at most $2e^{4d}$. Apply it to the intermediate scale $1$. The interpolation weight on the upper endpoint is $\log(1/s_-)/\log(s_+/s_-)=\log V/\log D$. Consequently
```math
 \rho_1(\Lambda)\le 2e^{4d}C_0^d(\sqrt D)^{\log V/\log D}
                =2e^{4d}C_0^d\sqrt V.                               \tag{GI4}
```
For $V\le1$ use the primal minimum in GI2 at scale one. For $V\ge D$ use the dual minimum and Poisson summation at scale one. This also handles $D=1$ and the endpoints. These three estimates prove GI1. [Regev and Stephens-Davidowitz, Theorem 5.5, p. 29](https://arxiv.org/pdf/1611.05979#page=29).

## Counts for the two possible ranks

Keep the notation of RI1 and RT1, with $H=\cosh T$ and $1\le H\le D$. The signed determinant $w\in O_F$ has $|w_0|\le H$ and $|w_\sigma|\le 1$ at all other places. GI1 gives at most $C^d\sqrt H$ choices uniformly in the field. For rank one, RI2–RI6 already bound the number of compressions above each such determinant by $H^\epsilon\exp(o_{B,\epsilon}(d))$ and bound their mean quaternion multiplicities by a constant to the $`d`$th power times $D^{-3/2}H^{2+\epsilon}\sinh^2 L$. Renaming the arbitrary positive loss gives
```math
 \frac{N_1(H)}{m_H}\le C_{B,\epsilon}^d
       D^{-3/2}H^{5/2+\epsilon}\sinh^2 L.                              \tag{GI5}
```
This counts ordered self- and cross-returns between all principal binary records. It keeps the same proper-genus and reversal weights.

For rank two, fixing $w$ leaves $U\in\mathfrak d_{E/F}^{-1}$ in compact intervals of length at most $1/4$ and a primary interval of length $H^2$, by RT2. Its parameter $V$ in GI1 is at most $R H^2$, where $R=N_F\mathfrak d_{E/F}=\exp(o_B(d))$. This bounds the number of $U$ values by $\exp(O_B(d))(1+H+H^2/\sqrt D)$. Multiplying by the determinant count, by the same norm-ideal divisor bound per binary map, and by the IG13 mean for the Gram matrix in RT3 gives
```math
 \frac{N_2(T)}{m_H}\le C_{B,\epsilon}^d
 D^{-5/2+\epsilon}H^{3/2+6\epsilon}
                         (1+H+H^2/\sqrt D).                            \tag{GI6}
```
At $H\ge\sqrt D$ the right hand side is at most $3 C_{B,\epsilon}^dD^{-3+\epsilon}H^{7/2+6\epsilon}$. Below $\sqrt D$, monotonicity of the counting function permits the bound at $\sqrt D$. Consequently $(N_2(T)/m_H)^{1/d}\to0$ for $\cosh T\le D^\theta$ with any fixed $\theta<6/7$ on bounded-measure sequences with $D^{1/d}\to\infty$. Choose $\epsilon$ sufficiently small for the fixed $\theta$. [Integral Gram mean IG13](integral-gram-pairs-in-the-quaternion-genus.md#6-a-uniform-upper-bound-on-bounded-salem-families).

For both ranks simultaneously GI5 gives the smaller admissible exponent $\theta<3/5$. Take $0<\theta<3/5$ and $T=\theta\log D$, so $\cosh T\le D^\theta$. Remove every principal record incident to one of the counted ordered perpendiculars, in either direction. By CP5 the removed probability is at most $(N_1(\cosh T)+N_2(T))/m_H$, with vanishing $`d`$th root. The retained records all have disjoint open collars of radius $T/2$ including disjointness from their own nontrivial translates. GC4 preserves the protected covariance coefficient on the surviving probability. This establishes the stated $3/10$ collar coefficient. A gap for the Salem numbers would also require control at the scale of the geodesic-period covariance. [Mass and antipodal stabilizer](common-perpendiculars-and-normal-directions.md#from-a-perpendicular-count-to-a-retained-mass). [Protected covariance on retained records](geometric-collars-on-the-principal-binary-packet.md#probability-period-and-physical-energy-on-the-same-records).
