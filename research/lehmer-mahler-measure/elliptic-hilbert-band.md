# An elliptic Hilbert-band count doubles the admissible exponential budget

**Reviewed research, 2026-12-01.** The coefficient bound used in HB can be
sharpened by counting the actual ellipses for the lower matrix row.
Use the saved [HB physical band and coefficient argument](hilbert-km-curve-adjunction.md#8-a-hilbert-band-with-uniformly-bounded-orbit-multiplicity) and the
[DT/NT diagonal auxiliary construction](diagonal-auxiliary-plane-optimization.md).
For the same physical weight-one source, this gives an exponential
constant strictly below 820/3. In the normalized diagonal auxiliary
construction, the resulting arithmetic factor is strictly below 1/16.
Consequently an actual density-and-spectral estimate of
 $`16^d\exp(o(d))`$ would suffice for the Salem gap. That estimate is not
proved here. No source, lattice, level, or measure is changed.

## 1. The band and the integer-norm packing rule

Let F be totally real of degree d. Retain the HB physical source
measure and a half-open fundamental parallelepiped P for the embedded
ring of integers O_F. Set
```math
 a=\frac1{19},\qquad b=\frac9{76},\qquad
 \mathcal B=P\times(a,b)^d,\qquad
 j=\int_a^b e^{-4\pi y}\frac{dy}{y}.
 \tag{EB1}
```
Replacing closed height intervals by open ones changes no integral.
It excludes the upper endpoint in the counting argument below.

Any axis-parallel box with all sides strictly less than one contains
at most one point of the embedded O_F: a nonzero difference would
have nonzero integer norm of absolute value less than one. It follows
that a box with side lengths l_1,...,l_d contains at most
```math
                 \prod_{j=1}^d(\lfloor l_j\rfloor+1)
 \tag{EB2}
```
such points. Partition each side into that many pieces of length
strictly less than one. Endpoints may be assigned to either adjacent
piece. This rule requires no basis-shape, discriminant, or PID bound.

## 2. Count the lower row without discarding its ellipse

Fix z=x+iy in the band and a matrix in SL_2(O_F) carrying z back
to the band. Write its lower row (c,e). At each real embedding,
```math
 (c_jx_j+e_j)^2+c_j^2y_j^2
          \le \frac{y_j}{a}=:r_j,\qquad 1\lt r_j<\frac94.
 \tag{EB3}
```
For fixed c, its allowed e_j interval has length
```math
 w_j(c_j)=2\sqrt{r_j-c_j^2y_j^2},\qquad 0\le w_j<3,
 \tag{EB4}
```
provided the radicand is nonnegative; otherwise there are no such
rows. The center -c_j x_j does not affect EB2. The number of possible
e is therefore at most the product of floor(w_j)+1.

For 0<=w<3, floor(w)+1 is the sum of the three indicators w>=k,
for k=0,1,2. Expanding this product and then summing over c gives a
sum indexed by tuples (k_1,...,k_d) in {0,1,2}^d. For a fixed tuple,
the permitted c lies in the rectangle
```math
 |c_j|\le \frac{\sqrt{r_j-k_j^2/4}}{y_j}.
```
All radicands are positive since r_j>1. Apply EB2 again and factor
the resulting finite sum. The number of lower rows is at most
```math
 \prod_{j=1}^d S(r_j),\qquad
 S(r)=\sum_{k=0}^2
       \left(\left\lfloor
           \frac{38\sqrt{r-k^2/4}}r
              \right\rfloor+1\right).
 \tag{EB5}
```
This counts actual pairs of algebraic integers. It never treats the
values at different embeddings as independent choices.

## 3. The exact uniform bound S(r)<=82

Put F(r)=sqrt(r)+sqrt(r-1/4)+sqrt(r-1). This function is concave
on [1,infinity). Its tangent at r_0=6/5 has slope A=F'(r_0).
Writing that tangent as Ar+B gives
```math
 \begin{aligned}
 A&=\frac12\left(\sqrt{\frac56}
                   +\sqrt{\frac{20}{19}}+\sqrt5\right),
 \\ A+B&=F(6/5)-\frac15F'(6/5)
       =\frac{11}{10}\sqrt{\frac56}
         +\frac{17}{20}\sqrt{\frac{20}{19}}
         +\frac1{10}\sqrt5.
 \end{aligned}\tag{EB6}
```
The following rational upper bounds are checked by squaring:
```math
 \sqrt{\frac56}<\frac{9129}{10000},\qquad
 \sqrt{\frac{20}{19}}<\frac{513}{500},\qquad
 \sqrt5<\frac{22361}{10000}.
```
They give A<167/80<21/10 and A+B<20999/10000<21/10.
For r>=1, concavity now gives
```math
 F(r)\le Ar+B=(A+B)+A(r-1)<\frac{21}{10}r.
```
Consequently EB5 satisfies
```math
 S(r)\le \frac{38 F(r)}r+3
        <\frac{414}{5}=82.8,
 \qquad S(r)\le82
 \tag{EB7}
```
because S(r) is an integer. Thus the number of lower rows is at
most 82^d, uniformly in the field and the real part of z.

For a fixed unimodular lower row, any two integral upper rows differ
by lambda(c,e), with lambda in O_F. Indeed, if (a_0,b_0) is one
upper row, the determinant identity gives
lambda=a_0 Delta b-b_0 Delta a. The corresponding images of z differ
by the translation lambda. At most one lies in the half-open P.
It follows that every orbit meets the band at most 82^d times.
Counting matrices only overcounts elliptic or central identifications.
The bound holds for each subgroup of SL_2(O_F) used in HB and for
unitary coefficient-vector norms.

## 4. A rational lower bound for the band integral

Archimedes’ bounds $`223/71<\pi<22/7`$ are sufficient throughout.
Since the integrand in EB1 decreases with pi, put
u=88/133 and v=198/133 and use the odd Taylor polynomial of degree
seven for exp(-x). Also
```math
 \log(9/4)=4\sum_{m\ge0}\frac1{(2m+1)5^{2m+1}}
                >\frac{304}{375}.
```
The positive Taylor remainder gives the entirely rational estimate
```math
 \begin{aligned}
 j&>\frac{304}{375}
       +\sum_{k=1}^7\frac{(-1)^k(v^k-u^k)}{k\,k!}
 \\ &=\frac3{10}
       +\frac{30667016130295753}{121739452416042433875}
       >\frac3{10}.
 \end{aligned}\tag{EB8}
```
The displayed equality is rational arithmetic, rather than a
floating-point integration assertion.

## 5. The same coefficient source and the stronger sufficient budget

Parseval on P and the physical weight-one height measure give
sqrt(D_F) j^d |a_f(1)|^2 as a lower bound for the band norm.
The preceding orbit count bounds the same band norm above by
82^d times the physical Petersson norm. For a unitary coefficient
vector Phi, Cauchy--Schwarz in its fiber gives, exactly as in HB,
```math
 \|Q_\Phi\|_{\rm phys}^2
       \le \|\Phi\|^2 D_F^{-1/2} C_{\rm ell}^d,
 \qquad C_{\rm ell}=\frac{82}{j}<\frac{820}{3}.
 \tag{EB9}
```
No compact index or component mass is introduced. This replaces
the constant C_H=255/j_1 in the saved DT and NT norm estimates;
all their other factors and their source hypotheses remain.

In particular put
```math
 \gamma_{\rm ell}
   =\frac{C_{\rm ell}\sqrt3}{32\pi^3\sqrt{58.6}}.
```
Using sqrt(58.6)>153/20, sqrt(3)<1733/1000 and pi>223/71 gives
```math
 \gamma_{\rm ell}
   <\frac{25430650283}{407208900240}<\frac1{16}.
 \tag{EB10}
```
Thus the actual unchanged marked-density and spectral product
J_I R_max,I <=16^d exp(o_B(d)) would make the NT upper bound for
volume times energy decay exponentially. The same period-two tube
lower bound then excludes a sequence of Salem numbers tending to
one. If the [cyclic-source/local-system reduction](quaternary-cyclic-orbit-collar.md) is used instead,
its actual orbit rank, base density and constrained energy must all
be retained in this product; this proof does not estimate them.

The estimate 16^d exp(o_B(d)) remains unproved. This is a strict
improvement of the sufficient quantitative target, not a proof of
the Salem gap or of the full Mahler conjecture.

## Review status

The author read the complete proof. The independent five-flow and
tensor reviewers each read the complete actual proof and reopened
the HB physical band and NT arithmetic dependencies. Both reviews
passed, including independent exact-fraction checks of EB6, EB8 and
EB10. The tensor reviewer also read the complete saved proof and
passed it. The source, lattice, level and physical measure remain
unchanged in this coefficient improvement.
Numerical exploration suggested the band; only the displayed
integer-packing, concavity and exact rational estimates are used.
