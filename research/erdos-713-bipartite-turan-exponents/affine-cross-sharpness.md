# Sharp coefficient for arbitrary affine cross-edge deletions

**Partial result toward Erdős #713.** For the [mixed-side quadrilateral chain](mixed-side-counterexample.md), the sharp coefficient in the [masked affine cross model](masked-affine-cross-moments.md) is

```math
 L=\frac{1+2\lambda_*-\lambda_*^2}{2(1+\lambda_*)^{3/2}},
 \qquad \lambda_*=\sqrt{10}-3.
```

The model allows arbitrary graphs within the paired and singleton parts, and any subgraph of the available affine cross edges, including split cross edges. It requires the paired-vertex condition and a positive density of vertices in the affine plane. The proof below closes the finite-dimensional upper optimization, using an interval certificate on a compact region where the bound is strictly below $L$. The [partial duplication construction](affine-bilinear-templates.md#attainment-and-remaining-gap) attains $L$. This does not settle the unrestricted chain. See the [later counterexamples to the general conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-713-bipartite-turan-exponents/README.md).

## Bounds used in the certificate

Use the [limiting variables](masked-affine-cross-moments.md#an-upper-optimization) $a,b,d,\xi,\eta,v,u$. In particular, $u$ and $v$ are mean internal degrees in units of the field size, and $d$ is the fraction of the cross support deleted. Set $s=2a+b$, $r=b/s$, and $p=1-r$. The earlier paired bounds cover $r\le11/29$ or $s(1-d)^2\le31/40$. In the remaining region,

```math
 \frac{11}{29}\le r\le1,\qquad
 \frac{31}{40}\le s\le\frac{29}{20},\qquad
 0\le d\le\frac{27}{100}.
```

These follow from $a+b\le1$ and $s(1-d)^2\ge31/40$, using $(73/100)^2<31/58$. The certificate also uses $s\le2/(1+r)$ and $d\le\xi,\eta\le1$, $\xi+\eta\le1+d$.

In units of $\sqrt s$ define the internal degree bounds and their sum bound by

```math
 V=\sqrt{p[1-b(1-2d+d\eta)]},\qquad
 U=\sqrt{r[1-a(1-2d+d\xi)]},
```

```math
 C=\frac1{\sqrt s}+d\left(
 \sqrt{p[1-b(1-\xi)^2]}+\sqrt{r[1-a(1-\eta)^2]}\right).
```

The coefficient is at most $(pV+rU+2pr\sqrt{s}(1-d))/2$. A second upper bound replaces $pV+rU$ by $pC+(r-p)U$ for $r\ge1/2$ and by $rC+(p-r)V$ for $r\le1/2$. These expressions follow by writing the weighted degree sum as the smaller weight times the sum of the two degrees plus the difference of the weights times the more heavily weighted degree.

## Region containing the optimum

Use the region

```math
 \frac{13}{100}\le a\le\frac{195}{1000},\qquad
 \frac45\le b\le\frac78,\qquad 0\le d\le\frac7{100}.
```

Here $b/2\ge a$. With $u_0=\sqrt{b(1-a)}$, concavity of the square root gives $u\le u_0+dab(2-\xi)/(2u_0)$. Using the sum bound before dividing by $\sqrt s$ shows that the normalized edge count in units of the field size cubed is at most

```math
 a+(b/2-a)u_0+2ab+adH,
```

where

```math
 H=\sqrt{2a[1-b(1-\xi)^2]}+\sqrt{b[1-a(1-\eta)^2]}
     -2b+\frac{(b/2-a)b(2-\xi)}{2u_0}.
```

Only the second term of $H$ depends on $\eta$, and it increases with $\eta\in[0,1]$. The certificate bounds $H$ above by zero throughout this region, using $a+b\le1$, $\xi\in[0,1]$, and $\eta\le\min(1,107/100-\xi)$. Thus deleting edges cannot increase this upper estimate within the region. Its value at $d=0$ is at most $L s^{3/2}$ by the [complete cross optimization](complete-affine-cross-edges.md#optimizing-the-moments) for $s\ge31/40$ and $2a\le b$. That part of the complete cross bound uses just $u\le u_0$ and the sum bound, exactly as here.

## Verification

The [companion checker](verify-affine-cross-sharpness.cpp) uses intervals with dyadic endpoints. The outer check starts with the whole remaining region in $(r,s,d,\xi,\eta)$, splitting first at $r=1/2$. Each box is intersected with interval consequences of the listed constraints. It can then be dropped if it lies within the region containing the optimum or if a coefficient upper bound is below $259/500$. Otherwise it is bisected, with the two closed children covering the parent. The separate inner check uses the same procedure for $H$. The comparison $(259/500)^2<2209/8232\le L^2$ is exact.

The outer check evaluates the two displayed coefficient bounds by ordinary interval operations. It can also use the first-order mean value formula at the center of the box, enclosing all derivatives over the whole box. This version may use any convex combination of the two upper bounds, which is still an upper bound. It skips differentiation when a square-root argument has no strictly positive lower enclosure.

The checks cover real boxes, including between grid points. All endpoints are outward rounded by integer arithmetic. Square-root endpoints are checked by integer squaring. The bisection order and selection of the convex combination affect only running time. The checker fails if a box needing further proof can no longer be bisected. From this directory, compile and run with a C++17 compiler that supports 128-bit integers.

```sh
c++ -O3 -std=c++17 verify-affine-cross-sharpness.cpp -o /tmp/verify-affine-cross-sharpness
/tmp/verify-affine-cross-sharpness
```

## Extension to other cross supports

The same bound holds with a general available cross matrix $P$ in place of the affine matrix. Here $P$ is a zero-one matrix on the physical parts $A,B$. Suppose a scale $Q\to\infty$ satisfies $|A|/2+|B|\le Q^2$ and $|A|+|B|\ge\delta Q^2$, and the operator norm of $P-J/Q$ is $o(Q)$, where $J$ is the all-one matrix. If all cross edges lie in $P$, the proof applies with $Q$ replacing the field size. The norm hypothesis supplies the two degree error vectors with squared norm $o(Q^4)$ and the vanishing endpoint covariance used in the [deletion variance bound](masked-affine-cross-moments.md#one-variance-budget-for-both-endpoints). All subsequent estimates depend only on the paired condition and the normalized densities. The conclusion also holds if $o(Q^3)$ cross edges lie outside $P$, since they can be removed at a lower-order cost.
