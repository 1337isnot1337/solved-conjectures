# Uniform positive-unit sums with explicit degree constants

This supporting estimate retains the degree dependence in the
positive-unit sum arising in a Hilbert Petersson formula. The
classical positive-unit height gap has a short proof below. Its
application gives an explicit translated Bessel-orbit bound,
without a field-dependent choice of balanced representatives.
It does not bound the actual genus-theta correlation or prove
a Mahler-measure gap.

Let $`F`$ be totally real of degree $`d`$, put
$`U^+=O_F^{\times,+}`$ and define
```math
 \begin{gathered}
 H=\{x\in\mathbb R^d:\ \textstyle\sum_jx_j=0\},\qquad r=d-1,
 \\ \lambda(\eta)=(\log\sigma_j(\eta))_{j=1}^d,\qquad
 \Lambda=\lambda(U^+),\qquad
 a=\log\frac{1+\sqrt5}{2}.
 \end{gathered}
```
Use the restriction of the $`\ell^1`$ norm to $`H`$.

## 1. The classical positive-unit separation

For $`\eta\ne1`$ in $`U^+`$, no conjugate equals one.
The product of its conjugates is one, and the nonzero integer
$`N_{F/\mathbb Q}(\eta-1)`$ has absolute value at least one.
Writing $`\lambda=\lambda(\eta)`$ gives
```math
 1\le|N_{F/\mathbb Q}(\eta-1)|
   =\prod_{j=1}^d2\sinh(|\lambda_j|/2).
```
The function $`t\mapsto\log(2\sinh(t/2))`$ is strictly
concave for $`t>0`$. Jensen's inequality therefore yields
```math
 1\le\left[2\sinh\left(\frac{\|\lambda\|_1}{2d}\right)\right]^d,
 \qquad \|\lambda\|_1\ge2ad.
 \tag{UP1}
```
Applying this to the quotient of two positive units proves
the same separation for distinct points of $`\Lambda`$.
These are totally positive units of $`F`$, not the Salem
relative units of $`E`$. No Salem gap is assumed.

## 2. A uniform translated exponential sum

For every $`v\in H`$ and $`s>0`$, the open norm balls of
radius $`ad`$ about $`\Lambda-v`$ are disjoint. Consequently
```math
 \sum_{\lambda\in\Lambda}e^{-s\|\lambda-v\|_1}
 \le e^{sad}\frac{(d-1)!}{(sad)^{d-1}}.
 \tag{UP2}
```
Indeed, on the ball centered at $`\lambda-v`$, the triangle
inequality gives
```math
 e^{-s\|\lambda-v\|_1}\le e^{sad}e^{-s\|x\|_1}.
```
Integrate this inequality over each ball and sum. If $`V`$
is the volume of the unit ball in $`H`$, radial layer cake gives
```math
 \int_H e^{-s\|x\|_1}\,dx=\frac{Vr!}{s^r},\qquad
 \mathop{\mathrm{vol}}\{x\in H:\|x\|_1\lt ad\}=V(ad)^r.
```
Their ratio proves UP2. Boundaries have measure zero, and
Tonelli's theorem justifies the infinite sum and proves its
convergence. No regulator or lattice covolume is used. When
$`d=1`$, both the unit group and $`H`$ are trivial, and
UP2 remains valid.

For $`\delta>0`$, set
```math
 b=\frac{\delta a}{2},\qquad
 P_\delta(d)=e^{bd}\frac{(d-1)!}{(bd)^{d-1}},\qquad
 C_\delta=\frac{e^{b-1}}b.
```
Stirling's formula gives, for fixed $`\delta`$, the explicit
degree growth
```math
 P_\delta(d)=C_\delta^d
                       \exp(O_\delta(\log(d+1))).
 \tag{UP3}
```
Since $`\sum_j\lambda_j=0`$, the centered sum is exactly
the unit factor occurring in the Petersson error estimate:
```math
 \sum_{\eta\in U^+}\prod_{\sigma_j(\eta)<1}\sigma_j(\eta)^\delta
 =\sum_{\lambda\in\Lambda}e^{-\delta\|\lambda\|_1/2}
 \le P_\delta(d).
 \tag{UP4}
```

In particular $`C_1<2`$ and $`C_{1/2}<4`$. Here is a
rational check. Since $`(1+\sqrt5)/2>21/13`$ and
$`\log x\ge2(x-1)/(x+1)`$ for $`x\ge1`$, we have
$`a>8/17`$. The function $`e^{b-1}/b`$ decreases on
$`(0,1)`$. For $`\delta=1`$, use $`b>4/17`$ and
$`e^{13/17}>17/8`$, which follows from the exponential
Taylor sum through degree three. For $`\delta=1/2`$, use
$`b>2/17>1/9`$ and $`e^{8/9}>9/4`$, already implied
by the Taylor sum through degree two. Both values of $`b`$
are below one because $`a<1`$. One can choose the exact
value $`\delta=49/100<1/2`$: then $`b>49/425>1/9`$
gives $`C_\delta<9e^{-8/9}<4`$ by the same certificate.

## 3. A Bessel-orbit bound without balancing representatives

The standard integral formulas for $`J_1`$ give
$`|J_1(x)|\le\min(x/2,1)`$ for $`x>0`$. For any
positive $`x_1,\ldots,x_d`$, put
```math
 t=\left(\prod_j\frac{x_j}{2}\right)^{1/d},\qquad
 v_j=\log(x_j/2)-\log t,
```
so $`v\in H`$. For $`\eta\in U^+`$, write
$`B_\eta=\prod_j|J_1(x_j/\sigma_j(\eta))|`$.
The small-argument bound gives $`B_\eta\le t^d`$.
The product of the two elementary bounds gives
```math
 \begin{aligned}
 B_\eta
 &\le\exp\left(
    \frac{d\log t-\|v-\lambda(\eta)+(\log t)\mathbf1\|_1}{2}
              \right)
 \\ &\le\max(1,t)^d e^{-\|v-\lambda(\eta)\|_1/2}.
 \end{aligned}
```
Interpolate these inequalities with exponents $`1-\delta`$
and $`\delta`$, where $`0<\delta<1`$, and apply UP2:
```math
 \sum_{\eta\in U^+}\prod_{j=1}^d
        \left|J_1\left(\frac{x_j}{\sigma_j(\eta)}\right)\right|
 \le P_\delta(d)\,
       t^{(1-\delta)d}\max(1,t)^{\delta d}.
 \tag{UP5}
```
When $`t\le1`$, the last factor is one. The estimate is
uniform in the shape of the entire tuple $`x`$. It does
not require a balanced representative for a positive-unit
orbit. It is an absolute estimate and uses no Kloosterman
cancellation.

## 4. Include the finite positive square classes

Put $`U=O_F^\times`$ and let $`\mathcal E`$ be any set
of representatives for $`U^+/U^2`$, the finite quotient
in Hamieh–Tanabe's Proposition 1.3. The combined unit and
square-class sum satisfies
```math
 \sum_{\epsilon\in\mathcal E}\sum_{\eta\in U^+}
    \prod_{j=1}^d
    \left|J_1\left(
          \frac{x_j\sqrt{\sigma_j(\epsilon)}}{\sigma_j(\eta)}
                 \right)\right|
 \le P_{\delta/2}(d)\,
        t^{(1-\delta)d}\max(1,t)^{\delta d}
       \qquad(0<\delta<1).
 \tag{UP6}
```
To prove this, the vectors
```math
       \tfrac12\lambda(\epsilon)-\lambda(\eta)
                  \quad(\epsilon\in\mathcal E,\ \eta\in U^+)
```
lie in $`\tfrac12\Lambda`$ and are distinct. Equality
between two of them would imply
$`\epsilon/\epsilon'=(\eta/\eta')^2\in U^2`$.
The chosen representatives then agree, and injectivity of
the logarithm on positive units gives $`\eta=\eta'`$.
The half lattice has separation $`ad`$. Repeat the UP5
interpolation and apply UP2 with half its ball radius.
This replaces $`P_\delta(d)`$ by $`P_{\delta/2}(d)`$;
no cardinality factor $`|U^+/U^2|`$ is needed.

For $`\delta=49/100`$, the new parameter is
$`b=\delta a/4>49/850>1/18`$. Therefore
```math
 C_{\delta/2}<18e^{-17/18}<8,
```
since the exponential Taylor sum through degree two gives
$`e^{17/18}>9/4`$. The combined orbit constant in UP6
is thus $`C^d\exp(O(\log(d+1)))`$ for an explicit
$`C<8`$. Other ideal, sign and finite-type sums in a
Petersson formula are not included in this unit-only bound.

## 5. Source comparison and the remaining correlation

The primary comparison is Hamieh–Tanabe,
[*Determining Hilbert Modular Forms by Central Values of
Rankin–Selberg Convolutions: The Level Aspect*](https://tildesites.bowdoin.edu/~ntanabe/level-aspect.pdf),
author version dated March 3, 2016. Its Lemma 1.1 uses
field-dependent balancing constants. Sections 1.2–1.3 define
the automorphic space and give Proposition 1.3, the Hilbert
Petersson formula. Section 6.2, printed pp. 13–14, extracts
the positive-unit factor in equations (6.2)–(6.5).
UP5–UP6 replace the elementary Bessel and unit part of that
estimate for parallel weight two, retaining explicit degree
constants and arbitrary translations in the logarithm lattice.

The full adapted-cusp Petersson diagonal has size
$`\sqrt{D_F}(4\pi)^d`$ in that paper's normalization.
Bounding its entire space does not, by itself, recover the
[auxiliary adjoint norm gain](maximal-order-auxiliary-source.md#2-physical-holomorphic-source-and-its-adjoint).
The actual finite-type trace formula, local Kloosterman
bounds, source projection and physical measure still have
to be matched. These unit estimates do not prove the
[coupled genus-theta lower bound](auxiliary-genus-theta-correlation.md#4-cancel-the-packet-and-geometric-factors-before-estimating).
The Salem and general reciprocal-signature gaps remain open.

## Written-proof review

The coordinating researcher derived and read UP1–UP5. The
tensor researcher independently read the entire actual draft
and passed its mathematical review, checking the positive-unit
separation, translated norm-ball integral, degree constants,
product-min identity and Bessel interpolation. Both actually
read Hamieh–Tanabe's setup and Proposition 1.3 on printed
pp. 3–6, and Section 6.2 on pp. 13–14 through the unit
extraction and following ideal estimate. These are the cited
source passages; no full-paper proof audit is claimed.
The coordinating researcher proposed the explicit choice
$`\delta=49/100`$ and the half-lattice refinement UP6.
The tensor researcher checked their complete arguments,
including the exact positive square-class quotient in the
primary formula, before including them here.

The tensor researcher integrated and read the complete saved
proof and both navigation changes. The coordinating researcher
also read the complete saved proof and both navigation changes
and passed their final review, including UP6 and the explicit
choice of delta. No formal verification or quantitative lower
correlation is claimed.
