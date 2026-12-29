# A fractional Sobolev bound for short torus packets

This note improves the spectral regularity in the saved
[Salem packet trace inequality](coherent-packet-gram-scale.md#2-every-nonzero-gram-eigenvalue)
from one derivative to any order strictly greater than one half. All
constants below are independent of the field, degree and finite
level after retaining the exact factor $`V_{\rm all}/(h_TL_*)`$.
It does not bound the special theta source in the resulting curve
Sobolev norm.

## 1. The source theorem and the exact geometric setup

Lekkas--Voskou, *Large sieve inequalities for periods of Maass
forms*, Research in Number Theory 10 (2024), article 73,
[Theorem 3, printed page 3](https://link.springer.com/content/pdf/10.1007/s40993-024-00559-w.pdf),
proves a coherent spectral large-sieve inequality for geodesic
periods, with spectral cost $`T+X/\delta`$. Its stated constant
depends on the geodesic and Fuchsian group. That theorem therefore
cannot be imported with a uniform constant in this campaign.
The proof below derives the spectral-cutoff estimate directly
from the already proved disjoint tubes, keeping their exact
probability normalization.

Use the [actual finite source fixer](torus-packet-curve-axes.md#1-the-finite-data-and-the-union-of-marked-curves)
$`K_H`$, the full marked compact curve union $`Y`$, and
the scalar compact-invariant space from AP and PGS. Its
[physical area and probability measure](anisotropic-ternary-doubling.md#5-the-retained-marked-finite-volume)
are retained explicitly below. Put
```math
 V=\mathop{\rm area}(Y)=V_{\rm all},\qquad
 h=h_T,\qquad 0\lt L=L_*\le 1/10,
 \qquad d\mu_Y=V^{-1}dA.
 \tag{SPT1}
```
The positive scalar Laplacian $`\Delta`$ uses curvature minus
one. On the finite compact orbifold union it is self-adjoint
with discrete spectrum. For $`s\ge0`$, define
```math
 \|G\|_{H^s_{\rm prob}}^2
   =\|(1+\Delta)^{s/2}G\|_{L^2(\mu_Y)}^2.
```
Thus the spectral weight is $`(1+\lambda)^s`$, not
$`(1+\lambda)^{2s}`$.

Index distinct unoriented packet axes by
$`I=C_T/(c\sim c^{-1})`$. For the $`i`$-th axis let $`m_i`$
be its packet multiplicity and $`e_i`$ the degree of the cyclic
Fermi-cylinder cover of its embedded orbifold tube. The actual
[AP multiplicity identity](torus-packet-curve-axes.md#4-the-packet-trace-inequality-with-exact-multiplicities) is
```math
                         m_i e_i=2.
 \tag{SPT2}
```
The [short-axis theorem](ternary-area-and-period-trace.md#5-a-short-axis-tube-at-the-actual-marked-level)
gives pairwise disjoint radius-one tubes. The cylinder has
coordinates $`s_0\pmod L`$, $`|r|<1`$, and metric
$`dr^2+\cosh^2r\,ds_0^2`$. All integrations below retain the
cover degree $`e_i`$; no torsion-free global cover or equal-area
component assumption is used. Write
```math
 \|\mathcal PG\|_{\rm pkt}^2
       =h^{-1}\sum_{c\in C_T}|\mu_c(G)|^2.
```

## 2. A radius-dependent trace inequality

Scaling the proved [one-dimensional OT6 inequality](ternary-area-and-period-trace.md#6-the-period-trace-estimate-and-disjoint-sums) gives,
for $`0<r_0\le1`$ and a smooth complex function $`u`$,
```math
 |u(0)|^2
   \le \frac1{r_0}\int_{-r_0}^{r_0}|u(r)|^2\,dr
       +\frac{r_0}{2}\int_{-r_0}^{r_0}|u'(r)|^2\,dr.
```
Indeed apply OT6 to $`u(r_0 t)`$ on $`[-1,1]`$;
the derivative coefficient before bounding it by one half is
$`(1-t^2)/2`$. The inequality extends to $`H^1`$ functions.

On the $`i`$-th cylinder apply this to
```math
              u_i(r)=\frac1L\int_0^L G(s_0,r)\,ds_0.
```
Jensen bounds each integral of $`|u_i|^2`$ and $`|u_i'|^2`$
by $`L^{-1}`$ times the corresponding cylinder integral.
Replacing $`dr\,ds_0`$ by
$`\cosh r\,dr\,ds_0`$ only increases those upper bounds.
Also $`|\partial_rG|\le|\nabla G|`$. Multiply by $`m_i/h`$,
pass from the cylinder to the actual tube using $`e_i`$,
and sum disjoint tubes. By SPT2,
```math
 \|\mathcal PG\|_{\rm pkt}^2
 \le \frac{2V}{hL}
       \left(r_0^{-1}\|G\|_{\rm prob}^2
                   +\frac{r_0}{2}\|\nabla G\|_{\rm prob}^2\right).
 \tag{SPT3}
```
This holds for every smooth $`G`$, including coherent sums
from different representations and different eigenvalues.
The endpoint $`r_0=1`$ follows by increasing radii if needed.

## 3. An absolute coherent spectral-cutoff bound

Let $`T\ge1`$ and suppose
$`G=\mathbf1_{[0,T^2]}(\Delta)G`$. Green's identity on
the compact orbifolds and the spectral theorem give
```math
                    \|\nabla G\|_{\rm prob}^2
                         \le T^2\|G\|_{\rm prob}^2.
```
Taking $`r_0=T^{-1}`$ in SPT3 yields
```math
 \boxed{\displaystyle
  \|\mathcal P\mathbf1_{[0,T^2]}(\Delta)G\|_{\rm pkt}^2
       \le\frac{3VT}{hL}
               \|\mathbf1_{[0,T^2]}(\Delta)G\|_{\rm prob}^2.}
 \tag{SPT4}
```
This estimate is for the full cutoff space, not just a
single Hecke eigenfunction. No sum of individual period
squares or packet-cardinality trace bound is substituted.
Finite level enters only through the actual quotient, its
spectrum, and $`V`$; no unrecorded field-dependent constant
appears.

## 4. Dyadic summation and fractional source regularity

Put $`\Lambda=(1+\Delta)^{1/2}`$ and
$`R_j=\mathbf1_{[2^j,2^{j+1})}(\Lambda)`$, $`j\ge0`$.
For a finite spectral sum, SPT4 with $`T=2^{j+1}`$ gives
```math
 \|\mathcal PR_jG\|_{\rm pkt}
       \le\sqrt{\frac{6V}{hL}}\,
                                  2^{j/2}\|R_jG\|_{\rm prob}.
```
For every $`s>1/2`$, the triangle inequality followed by
Cauchy--Schwarz therefore gives
```math
 \begin{aligned}
 \|\mathcal PG\|_{\rm pkt}^2
 &\le \frac{6V}{hL}
       \left(\sum_{j\ge0}2^{-(s-1/2)j}
                         2^{sj}\|R_jG\|_{\rm prob}\right)^2
 \\ &\le \frac{6V}{hL}
       \left(\sum_{j\ge0}2^{(1-2s)j}\right)
       \sum_{j\ge0}2^{2sj}\|R_jG\|_{\rm prob}^2
 \\ &\le \frac{6}{1-2^{\,1-2s}}\,
                       \frac{V}{hL}\|G\|_{H^s_{\rm prob}}^2.
 \end{aligned}
 \tag{SPT5}
```
Consequently $`\mathcal P`$ extends continuously from finite
spectral sums to $`H^s_{\rm prob}`$. For smooth $`G`$ this
extension is the actual period map: spectral cutoffs converge
in every Sobolev order and hence smoothly on the fixed compact
orbifold union. Equivalently, density identifies the extension
with the usual trace.

The constant deteriorates as $`s\downarrow1/2`$; no assertion
at the endpoint is made. At $`s=1`$ the previously saved PGS
constant is sharper. The new information is the smaller
admissible source regularity.

## 5. The exact remaining source condition

On the actual scalar cuspidal spectrum, SPT5 bounds the
coherent packet Gram with weights
$`w_\pi=(1+\lambda_\pi)^s`$. This is an actual-level geometric
bound. [OC compares the actual map](coherent-toric-vector-reduction.md#4-the-coherent-operator-inequality)
to the Gross--Prasad map in
the other direction, so SPT5 is not by itself an upper bound
for NC's normalized Gross--Prasad matrix $`Z`$.

For the [particular geometric observable](torus-packet-curve-axes.md#5-the-exact-observable-and-the-remaining-curve-norm)
$`G=\mathcal B_C(\mathcal J_Af)`$, it is now sufficient for
TC11 to prove
```math
 \|G\|_{H^s_{\rm prob}}^2
       \le B_s\|\mathcal B_Ef\|_{\rm Haar}^2
 \quad\text{for some }s>1/2.
```
Then
```math
       A_{d,E}\le
         \frac{6}{1-2^{\,1-2s}}\frac{V_{\rm all}}{h_TL_*}B_s.
 \tag{SPT6}
```
This condition retains the actual marked volume and finite
source fixer. Neither the ambient CK/AM bound nor the modular
SD bound proves it. The source may have a nonzero curve mean;
SPT5 already includes that component. If desired, TW's bound
two treats the one-dimensional block separately.

A [canonical minimal-source continuation](minimal-theta-source.md)
removes the kernel of the original theta lift while preserving every
packet period and its coefficient-source norm bound. Its exact
relative restriction norm is finite for each fixed input; no uniform
bound is inferred, and a common actual source level is retained.

The packet geometry used here is proved for the Salem
F-ternary curve. The elementary analytic argument applies
to any compact hyperbolic orbifold packet with these same
uniform tube and multiplicity hypotheses, but those
hypotheses are not established here for the higher-rank
quotients of other reciprocal signatures.

## 6. A compatible local fractional branching estimate

Retain the [local CB conventions](continuous-ternary-branching.md#1-the-exact-primary-and-tensor-parameters): $`\nu_\lambda`$ is the
probability spectral measure of the unit Gaussian vector,
$`\xi\ge0`$, and [CB10](continuous-ternary-branching.md#4-a-bound-from-the-first-lowering-row) gives
```math
 \int(1+\xi)^{-1}\,d\nu_\lambda(\xi)
          \le\frac{M+1}{M+1+\delta_0},
 \qquad
 (1+\lambda)\int(1+\xi)^{-1}\,d\nu_\lambda(\xi)
          \le4(M+1).
```
For $`0<s<1`$, concavity of $`x\mapsto x^s`$ and the fact
that $`\nu_\lambda`$ has mass one imply
```math
 \begin{aligned}
 \int(1+\xi)^{-s}\,d\nu_\lambda(\xi)
  &\le\left(\int(1+\xi)^{-1}\,d\nu_\lambda(\xi)\right)^s,
 \\ (1+\lambda)^s
     \int(1+\xi)^{-s}\,d\nu_\lambda(\xi)
  &\le[4(M+1)]^s.
 \end{aligned}
```
Thus weighted Cauchy--Schwarz yields, for every genuine
vector in the indicated weighted local Hilbert space,
```math
 (1+\lambda)^s
       \left|\int\psi(\xi)\,d\nu_\lambda(\xi)\right|^2
 \le[4(M+1)]^s
             \int(1+\xi)^s|\psi(\xi)|^2\,d\nu_\lambda(\xi).
 \tag{SPT7}
```
In particular the interval $`1/2<s<1`$ is compatible with
SPT5 and a polynomial local cost $`O(M^s)`$. This does not
identify an automorphic restriction distribution with such
a Hilbert vector. The [global arithmetic and source-realization
obligation](continuous-ternary-branching.md#5-the-remaining-arithmetic-spectral-map)
remains.

## Written-proof review

The author reread the saved OT tube/trace proof, AP finite
packet and multiplicity proof, PGS probability normalization,
and CB9--CB12 before writing SPT1--SPT7. The actual published
Lekkas--Voskou Theorem 3 and its dependence statement were
read in the PDF and HTML. This proof does not assume a
uniform version of their unspecified constant.
The coordinating and five-flow researchers independently read
the complete actual SPT1--SPT7 proof and passed its mathematics.
Both reopened the saved dependencies and the published
Lekkas--Voskou theorem, including its dependence statement.
No numerical tests or formal verification are claimed.

The coordinating and five-flow researchers then read the complete saved
proof and both navigation changes. Both final saved-file mathematical
and navigation reviews passed; no mathematical correction was requested.
