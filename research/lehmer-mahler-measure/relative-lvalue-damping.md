# Exponential damping of relative Hecke values in reciprocal trace fields

**Partial research (2026-11-30).** At a fixed Mahler ceiling, the
relative Hecke value divided by the square root of the trace-field
discriminant has exponential damping after multiplication by
$`e^d`$, where $`d`$ is the trace-field degree.
This holds in every reciprocal signature,
with a stronger constant for totally real trace fields. It removes
the relative-value growth obligation in the [packet estimate TC12](torus-packet-period.md#5-a-remaining-packet-estimate-and-its-exact-consequence).
The packet restriction estimate TC11, a Cartan-period bound and
Lehmer's conjecture remain unproved.

Fix $`B>1`$. Let $`\alpha>1`$ be a Salem number of degree
$`2d`$, with $`M(P)=\alpha\le B`$, and set
$`E=\mathbb Q(\alpha)`$, $`F=\mathbb Q(t)`$,
$`t=\alpha+\alpha^{-1}`$. Thus $`F`$ is totally real of degree
$`d`$. Write $`D_F,D_E`$ for absolute field discriminants and
$`\chi=\chi_{E/F}`$ for the nontrivial primitive quadratic Hecke
character, so $`L_F(s,\chi)=\zeta_E(s)/\zeta_F(s)`$.

We prove the uniform asymptotic inequality

```math
 \limsup_{d\longrightarrow\infty}
 \ \sup_{\substack{\alpha\ {\rm Salem},\ [E:\mathbb Q]=2d
                    \\ \alpha\le B}}
 \left(\frac{e^d L_F(1,\chi)}{\sqrt{D_F}}\right)^{1/d}
 \le \frac{e}{\sqrt{58.6}}<1.
 \tag{LF1}
```

An empty degree family imposes no condition. Equivalently, for every
$`c>e/\sqrt{58.6}`$ there is a constant $`C_{B,c}`$, independent
of the field and degree, such that the quantity inside parentheses
before the $`1/d`$ power is at most $`C_{B,c}c^d`$.
The argument is effective in principle and uses no zero-free region
or lower bound for $`L_F(1,\chi)`$.

## 1. A discriminant bound for the trace generator

Let $`G(T)`$ be the monic minimal polynomial of $`t`$.
The integer polynomials
$`C_j(T)`$ defined by
$`C_j(z+z^{-1})=z^j+z^{-j}`$ are monic of degree $`j`$ for
$`j\ge1`$. The change from $`1,T,\ldots,T^{d-1}`$ to
$`1,C_1,\ldots,C_{d-1}`$ has determinant one.

At each of the $`d-1`$ compact real conjugates of $`t`$,
all the latter entries except the initial one have absolute value
at most two. At the expanding conjugate they have absolute value
at most $`2\alpha^{d-1}`$. Hadamard's inequality applied to this
evaluation matrix gives

```math
 |\mathop{\mathrm{Disc}}G|
 \le (4d)^d\alpha^{2d-2},
 \qquad
 X_d:=\log|\mathop{\mathrm{Disc}}G|
 \le d\log(4d)+(2d-2)\log B.
 \tag{LF2}
```

This is the discriminant of the order $`\mathbb Z[t]`$, not
just the smaller field discriminant.

## 2. Small residue degrees, including ramification

Fix a rational prime $`p`$ and an integer $`f\ge1`$.
Let $`N_{p,f}(F)`$ count prime ideals of $`F`$ above $`p`$
with residue degree $`f`$, without restricting ramification.
Factor over $`\mathbb Q_p`$

```math
 G=\prod_{\mathfrak p\mid p}g_{\mathfrak p}.
```

Each factor is monic in $`\mathbb Z_p[T]`$ and has degree
$`e_{\mathfrak p}f_{\mathfrak p}`$. The reduction of $`t`$
in the residue field at $`\mathfrak p`$ has a monic irreducible
polynomial $`h_{\mathfrak p}`$ of degree
$`j_{\mathfrak p}\mid f_{\mathfrak p}`$, and

```math
 \overline g_{\mathfrak p}
   =h_{\mathfrak p}^{\,e_{\mathfrak p}f_{\mathfrak p}/j_{\mathfrak p}}.
 \tag{LF3}
```

Indeed, the reductions of all local conjugates of $`t`$ form
the Frobenius orbit of its residue, with equal multiplicities.
If two primes have residue degree $`f`$ and the same polynomial
$`h`$, their two reductions have greatest common divisor of
degree at least $`f`$. The corresponding Sylvester matrix
therefore has nullity at least $`f`$ modulo $`p`$.
Its Smith normal form shows that

```math
 v_p\mathop{\mathrm{Res}}(g_{\mathfrak p},g_{\mathfrak q})
 \ge f.
 \tag{LF4}
```

This is why large ramification indices cause no loss in this
estimate. Every possible $`h`$ has degree dividing $`f`$;
their disjoint nonempty root sets lie in $`\mathbb F_{p^f}`$,
so there are at most $`p^f`$ choices. The factorization formula
for the discriminant, followed by Cauchy--Schwarz on these groups
of primes, yields

```math
 \begin{aligned}
 v_p\mathop{\mathrm{Disc}}G
 &\ge
   2f\sum_h\binom{N_h}{2}
 \\ &\ge f\left(\frac{N_{p,f}(F)^2}{p^f}-N_{p,f}(F)\right).
 \end{aligned}
 \tag{LF5}
```

The discriminants of the individual monic factors have nonnegative
valuation and may be discarded. Combining LF2 and LF5 gives

```math
 N_{p,f}(F)\le p^f+
       \sqrt{\frac{p^f X_d}{f\log p}},
 \qquad
 \sup_{\alpha\le B}\frac{N_{p,f}(F)}d\longrightarrow0
 \quad(d\longrightarrow\infty).
 \tag{LF6}
```

## 3. An Euler product with subexponential growth

For every fixed $`\varepsilon>0`$, LF6 implies

```math
 \sup_{\alpha\le B}
 \frac{\log\zeta_F(1+\varepsilon)}d
 \longrightarrow0.
 \tag{LF7}
```

It suffices to give a quantitative proof for
$`0<\varepsilon\le1/4`$; monotonicity then covers larger
$`\varepsilon`$. For a prime power $`q=p^f`$, write
$`N_q=N_{p,f}`$. Each such integer determines its prime and
exponent uniquely. LF6 gives
$`N_q\le q+\sqrt{qX_d/\log2}`$, while $`N_q\le d`$ always.
Also
$`-\log(1-q^{-1-\varepsilon})
 \le c_\varepsilon q^{-1-\varepsilon}`$,
where $`c_\varepsilon=(1-2^{-1-\varepsilon})^{-1}`$.

Split the Euler product at $`Y=\lfloor\sqrt d\rfloor`$
and enlarge each prime-power sum to the sum over all positive
integers in that range. Elementary integral estimates give

```math
 \log\zeta_F(1+\varepsilon)
 \le c_\varepsilon
 \left[
 \frac{Y^{1-\varepsilon}}{1-\varepsilon}
 +\sqrt{\frac{X_d}{\log2}}\,
       \frac{Y^{1/2-\varepsilon}}{1/2-\varepsilon}
 +\frac{dY^{-\varepsilon}}{\varepsilon}
 \right].
 \tag{LF7a}
```

By LF2, the three terms are respectively
$`O_\varepsilon(d^{1/2-\varepsilon/2})`$,
$`O_\varepsilon(\sqrt{\log(4d)+2\log B}\,
 d^{3/4-\varepsilon/2})`$, and
$`O_\varepsilon(d^{1-\varepsilon/2})`$.
They are uniformly $`o(d)`$ at fixed $`B,\varepsilon`$,
proving LF7. No limiting assumption on the root discriminant
is used.

## 4. A near-one convexity bound retaining the field Euler product

We prove an elementary estimate valid for every nontrivial primitive
finite-order Hecke character of a totally real degree-$`d`$ field.
Let its finite conductor norm times $`D_F`$ be $`\mathcal Q`$.
The completed function is

```math
 \Lambda(s,\chi)=\mathcal Q^{s/2}
       \prod_{j=1}^d\Gamma_{\mathbb R}(s+a_j)L_F(s,\chi),
 \qquad
 \Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2),
 \qquad a_j\in\{0,1\}.
 \tag{LF8}
```

It is entire of order one and satisfies the functional equation
with $`\overline\chi`$ and a root number of absolute value one.
These precise conventions are in Jesse Thorner and Asif Zaman,
[*An explicit bound for the least prime ideal in the Chebotarev
density theorem*, Algebra & Number Theory 11 (2017),
Section 2B, printed page 1141, (2-3)--(2-6)](https://msp.org/ant/2017/11-5/ant-v11-n5-p04-p.pdf).
For the present relative quadratic character,
$`\mathcal Q=D_E/D_F`$, and the parities consist of one zero
and $`d-1`$ ones. The latter also follows directly by dividing
the completed Dedekind zeta functions of $`E`$ and $`F`$.

Fix $`0<\varepsilon\le1/4`$. For both parities $`a`$,
the gamma quotient on the left boundary satisfies the absolute bound

```math
 \left|
 \frac{\Gamma_{\mathbb R}(1+\varepsilon-it+a)}
      {\Gamma_{\mathbb R}(-\varepsilon+it+a)}
 \right|
 \le16(1+|t|).
 \tag{LF9}
```

To verify this without an implicit Stirling constant, put
$`y=t/2`$ and use absolute values to conjugate the numerator.
For $`a=0`$, shift the denominator using
$`\Gamma(z+1)=z\Gamma(z)`$. The remaining ratio has real
arguments $`(1+\varepsilon)/2`$ and $`1-\varepsilon/2`$.
For $`a=1`$, shift the denominator likewise; the real arguments
are $`1+\varepsilon/2`$ and $`(3-\varepsilon)/2`$.
In either case they are $`A,A+c`$ in $`[1/2,3/2]`$ with
$`c=1/2-\varepsilon>0`$. The beta integral gives

```math
 \left|\frac{\Gamma(A+iy)}{\Gamma(A+c+iy)}\right|
 \le\frac{\Gamma(A)}{\Gamma(A+c)}
 \le\sqrt{2\pi}\,e^2.
```

The last inequality follows from log-convexity
$`\Gamma(A)\le\sqrt\pi`$ and the elementary lower integral
$`\Gamma(A+c)\ge\int_1^2u^{-1/2}e^{-2}\,du
\ge e^{-2}/\sqrt2`$.
The shifted linear factor is at most $`(1+|t|)/2`$;
the remaining power of $`\pi`$ is $`\pi^{-1/2-\varepsilon}`$.
This proves the safely rounded LF9.

Write $`Z=\zeta_F(1+\varepsilon)`$.
The Euler product gives $`|L_F(1+\varepsilon+it,\chi)|\le Z`$.
The functional equation and LF9 give

```math
 |L_F(-\varepsilon+it,\chi)|
 \le Z\,\mathcal Q^{1/2+\varepsilon}
                     [16(1+|t|)]^d.
```

Apply the three-lines principle in $`[-\varepsilon,1+\varepsilon]`$
to $`L_F(s,\chi)/(s+2)^d`$. The denominator has no zero there.
The boundary bounds are respectively
$`Z\mathcal Q^{1/2+\varepsilon}(16\sqrt2)^d`$ and
$`Z/(3+\varepsilon)^d`$.
The finite-order growth of the completed function and reciprocal
gamma factors justifies the unbounded-strip principle, for example
after multiplying by $`e^{\delta s^2}`$ and taking
$`\delta\downarrow0`$.
The left-boundary interpolation weight at $`s=1`$ is
$`\vartheta=\varepsilon/(1+2\varepsilon)`$. Therefore

```math
 \begin{aligned}
 |L_F(1,\chi)|
 &\le Z\,\mathcal Q^{\varepsilon/2}
       (16\sqrt2)^{d\vartheta}
       \frac{3^d}{(3+\varepsilon)^{d(1-\vartheta)}}
 \\ &\le
 \zeta_F(1+\varepsilon)\,
 \mathcal Q^{\varepsilon/2}\,
 (48\sqrt2)^{d\varepsilon/(1+2\varepsilon)}.
 \end{aligned}
 \tag{LF10}
```

In particular the last exponential base tends to one with
$`\varepsilon`$. The field Euler product occurs to power one,
not as $`\zeta(1+\varepsilon)^d`$.

## 5. Relative conductor and exponential damping

The relative discriminant divides the discriminant of the order
$`\mathcal O_F[\alpha]`$, namely the ideal generated by
$`t^2-4=(\alpha-\alpha^{-1})^2`$.
At each compact real trace embedding the absolute value of this
generator is at most four; at the expanding embedding it is
$`(\alpha-\alpha^{-1})^2`$.
The discriminant tower identity consequently gives

```math
 \mathcal Q=\frac{D_E}{D_F}
 \le D_F\,4^{d-1}(\alpha-\alpha^{-1})^2
 \le D_F\,4^d B^2.
 \tag{LF11}
```

This is the same relative-discriminant argument used in the
[trace-field-line covolume bound](cartan-dynamics-interface.md#all-trace-field-lines-have-a-uniform-middle-rank-volume-bound). Odlyzko's unconditional
1977 Theorem 1, equation (5), on printed page 210 gives, for this
totally real field,

```math
 D_F\ge58.6^d e^{-70}.
```

The positive auxiliary term in that equation may be discarded.
The exact primary source is
[*Lower bounds for discriminants of number fields. II*](https://www.jstage.jst.go.jp/article/tmj1949/29/2/29_2_209/_pdf).
This is the previously reviewed unconditional bound, with no
generalized Riemann hypothesis or large-degree exception.

Combining LF7, LF10 and LF11 gives, uniformly for $`\alpha\le B`$
and each fixed $`0<\varepsilon\le1/4`$,

```math
 \begin{aligned}
 \frac{e^dL_F(1,\chi)}{\sqrt{D_F}}
 &\le
 B^\varepsilon\zeta_F(1+\varepsilon)
 \left[e\,2^\varepsilon
       (48\sqrt2)^{\varepsilon/(1+2\varepsilon)}\right]^d
 D_F^{-(1-\varepsilon)/2}
 \\ &\le
 B^\varepsilon e^{35(1-\varepsilon)}
 \exp(o_{B,\varepsilon}(d))
 \left[
 \frac{e\,2^\varepsilon
       (48\sqrt2)^{\varepsilon/(1+2\varepsilon)}}
      {58.6^{(1-\varepsilon)/2}}
 \right]^d.
 \end{aligned}
 \tag{LF12}
```

Take a limsup in degree and then let $`\varepsilon\downarrow0`$.
This proves LF1. The equivalent all-degree bound follows because
for each fixed finite set of degrees LF10 and
$`\zeta_F(1+\varepsilon)\le\zeta(1+\varepsilon)^d`$
give a field-independent bound after LF11 and $`D_F\ge1`$.

## 6. What this removes from the packet estimate

Retain the [unproved packet restriction estimate TC11](torus-packet-period.md#5-a-remaining-packet-estimate-and-its-exact-consequence), with constant
$`A_{d,E}`$, and the already proved polynomial $`P_d`$ in the
[Haar-norm estimate GN12](slow-theta-norm.md#5-the-uniform-slow-projection-bound).
The exact TC12 inequality and LF1 now imply, for any fixed
$`c>e/\sqrt{58.6}`$,

```math
 |\mu_1 f_{\rm slow}|^2
 \le
 \frac{4\pi\,C_{B,c}\,P_d\,A_{d,E}}{L_*}\,c^d.
 \tag{LF13}
```

Here $`2^{2-r_f}\le4`$ was used and no period estimate was
assumed beyond the explicitly conditional TC11.
At fixed Mahler ceiling, $`P_d`$ is polynomial in degree.
Thus the relative $`L`$-value in TC12 no longer requires an
independent hypothesis. A bound for $`A_{d,E}`$ with suitable
growth, and the other Cartan spectral contributions, remain open.

More precisely, an estimate
$`A_{d,E}\le\mathop{\mathrm{poly}}(d)b^dL_*^{-\eta}`$ with
$`b<\sqrt{58.6}/e`$ and $`0\le\eta<1`$ would suffice to give
$`|\mu_1f_{\rm slow}|\le C L_*^{-(1+\eta)/2}`$.
Choose $`c`$ with $`e/\sqrt{58.6}<c<1/b`$ in LF13; the
factor $`(bc)^d`$ absorbs the polynomial. This is a conditional
sublinear period exponent, not an estimate for the faster remainder.

The Chebyshev, Sylvester and Euler-tail arguments above are proved
directly. The Hecke completion/order and the previously reviewed
Odlyzko and relative-discriminant normalizations are the external
dependencies. No numerical test is used as proof.

## 7. The arithmetic damping holds in every reciprocal signature

The arithmetic argument has a signature-uniform continuation.
Let $`P`$ now be any monic irreducible reciprocal integral polynomial
of degree $`2d`$, with $`P(0)=1`$, a noncyclotomic root
$`\alpha`$, and $`M(P)\le B`$.
Set $`E=\mathbb Q(\alpha)`$ and
$`F=\mathbb Q(\alpha+\alpha^{-1})`$. The inverse-root involution
has fixed field $`F`$ and $`[F:\mathbb Q]=d`$.
For each of the $`d`$ embeddings of $`F`$ into $`\mathbb C`$, choose one
extension to $`E`$, write its root as $`\alpha_i`$, and put

```math
 A_i=\max(|\alpha_i|,|\alpha_i|^{-1})\ge1,
 \qquad
 \prod_{i=1}^d A_i=M(P).
 \tag{LF14}
```

The product counts both embeddings at a complex place of $`F`$.
It follows by grouping all embeddings of $`E`$ into inverse
pairs; each pair contributes exactly $`A_i`$ to Mahler measure.
The $`i`$-th Chebyshev evaluation row has Euclidean norm at
most $`2\sqrt d\,A_i^{d-1}`$. Hadamard therefore gives
$`|\mathop{\mathrm{Disc}}G|\le(4d)^dM(P)^{2d-2}`$ without
a reality assumption. Its logarithm has the same upper bound
$`X_d\le d\log(4d)+(2d-2)\log B`$, so LF3--LF7a hold
in all these fields.

Likewise
$`|\alpha_i-\alpha_i^{-1}|\le2A_i`$, so the relative
discriminant argument gives

```math
 \frac{D_E}{D_F}
 \le D_F\,|\mathop{\mathrm{N}}_{F/\mathbb Q}(t^2-4)|
 \le D_F\,4^d M(P)^2.
 \tag{LF15}
```

The Hecke completion in the cited Thorner--Zaman source applies
to arbitrary number fields and still has $`d`$ real gamma
factors. At a complex place of $`F`$ the finite-order character
is trivial on the connected group $`\mathbb C^\times`$;
its factor is
$`\Gamma_{\mathbb C}(s)=
\Gamma_{\mathbb R}(s)\Gamma_{\mathbb R}(s+1)`$.
Thus LF9--LF10 apply without change.

Finally the same unconditional Odlyzko formula gives
$`D_F\ge58.6^{r_1}21.8^{2r_2}e^{-70}
\ge21.8^d e^{-70}`$.
Repeating LF12 and letting $`\varepsilon\downarrow0`$ proves

```math
 \limsup_{d\longrightarrow\infty}
 \ \sup_{\substack{P\ {\rm irreducible\ reciprocal\ noncyclotomic},
                    \ \deg P=2d\\M(P)\le B}}
 \left(\frac{e^dL_F(1,\chi_{E/F})}{\sqrt{D_F}}\right)^{1/d}
 \le\frac{e}{\sqrt{21.8}}<1.
 \tag{LF16}
```

For totally real trace fields, in particular Salem inputs,
the sharper constant in LF1 still holds.
This extends the arithmetic damping only: TC11--TC12 and the
specific packet application LF13 retain their Salem scope.

## 8. Fixed cyclotomic resultants remove the exponential relative-discriminant loss

The following application of Bilu's established equidistribution theorem
sharpens the relative-discriminant cost in LF11 and LF15. It applies
in every reciprocal signature. Its use in the quaternary geometric
construction is still restricted to the Salem case.

Fix $`B>1`$ and a monic cyclotomic polynomial Q, or a fixed finite
product of them. Uniformly over monic irreducible noncyclotomic
integer polynomials P with $`P(0)\ne0`$, $`\deg P=n`$ and
$`M(P)\le B`$, we have

```math
 0\le\log|\mathop{\mathrm{Res}}(P,Q)|=o_{B,Q}(n).
 \tag{RC1}
```

The resultant is a nonzero integer. Every root z of P lies in the
fixed annulus $`B^{-1}\le|z|\le B`$: the upper bound follows from
Mahler measure, and the lower follows because the product of the
other root moduli is at most B while the nonzero integer constant
term has absolute value at least one.

If the uniform upper bound fails, choose counterexamples with
$`n_k\to\infty`$ and roots $`\alpha_k`$ such that their normalized
logarithmic resultants are at least some $`\varepsilon>0`$.
Their heights satisfy
$`h(\alpha_k)=\log M(P_k)/n_k\le\log B/n_k\to0`$.
This is a strict sequence in $`\mathbb G_m`$: every proper
algebraic subgroup is finite torsion, and none of these roots is
a root of unity. By [Bilu, *Limit distribution of small points on
algebraic tori*, Theorem 1.1, printed p. 465](https://people.math.harvard.edu/~demarco/Math295/Bilu_equidistribution.pdf),
the empirical root measures $`\mu_k`$ converge weakly to Haar
probability m on the unit circle. The actual theorem's strictness,
height and measure conventions, and its one-dimensional Proposition
3.3 on printed p. 468, were read.

For $`T>0`$ put $`g_T(z)=\max(\log|Q(z)|,-T)`$ on the annulus.
It is bounded and continuous, including at the zeros of Q, and
extends to a bounded continuous function on $`\mathbb C^\times`$.
Consequently

```math
 \frac{\log|\mathop{\mathrm{Res}}(P_k,Q)|}{n_k}
 \le\int g_T\,d\mu_k\longrightarrow\int g_T\,dm.
```

As T increases, the last integrals decrease to
$`\int\log|Q(z)|\,dm=\log M(Q)=0`$. This identity follows by
factoring Q into unit-circle linear factors and integrating their
logarithms; the logarithmic singularities are integrable. It
contradicts the fixed positive lower bound, proving RC1. Only upper
truncations were passed through weak convergence.

Equivalently, for every $`\eta>0`$ there is $`C_{B,Q,\eta}`$ such that

```math
 |\mathop{\mathrm{Res}}(P,Q)|\le C_{B,Q,\eta}e^{\eta n}.
 \tag{RC2}
```

The finitely many remaining degrees have finitely many such
polynomials, since $`|a_j|\le\binom nj B`$. No effective constant
is claimed from this qualitative argument.

Now let P be irreducible reciprocal and noncyclotomic of degree
$`2d`$, and retain $`E=\mathbb Q(\alpha)`$,
$`F=\mathbb Q(t)`$, $`t=\alpha+\alpha^{-1}`$.
Inversion is the nontrivial F-automorphism, so $`[E:F]=2`$ and
$`[F:\mathbb Q]=d`$. The order $`\mathcal O_F[\alpha]`$ has basis
$`1,\alpha`$ and discriminant $`t^2-4`$. Hence

```math
 R_E:=\mathop{\mathrm N}_F\mathfrak d_{E/F}
      =\frac{D_E}{D_F^2}
 \le|\mathop{\mathrm N}_{F/\mathbb Q}(t^2-4)|
      =|P(1)P(-1)|=\exp(o_B(d)).
 \tag{RC3}
```

For the norm identity, use
$`N_{E/F}(\alpha-\alpha^{-1})=-(t^2-4)`$ and take its
absolute norm; the norm from E of $`\alpha-\alpha^{-1}`$ is,
up to sign, $`P(1)P(-1)`$. The constant term is one. RC1 with
$`Q=X^2-1`$ proves the last equality. This includes complex trace
embeddings and imposes no Salem signature.

For the Salem quaternary construction write $`E=F(\sqrt\Delta)`$
and $`K=F(\sqrt{-\Delta})`$. The latter is complex at the primary
real place and split real at the others. Its relative discriminant
satisfies

```math
 \mathfrak d_{K/F}\mid4\mathfrak d_{E/F},\qquad
 D_K\le4^dD_E=4^dD_F^2\exp(o_B(d)).
 \tag{RC4}
```

Indeed, at each finite place choose an integral quadratic basis
$`1,w`$ over the local DVR, including the split-etale case. Its
discriminant $`\delta`$ generates the local discriminant ideal
of E and represents the squareclass $`\Delta`$. The element
$`\sqrt{-\delta}`$ is integral in the local quadratic algebra
for K. Its order with basis $`1,\sqrt{-\delta}`$ has discriminant
$`-4\delta`$, divisible by the maximal-order discriminant. This
proves the ideal divisibility at every place, including dyadic
places. The factor $`4^d`$ has not been removed.

The field-discriminant part of the prospective quaternary
norm/volume comparison therefore obeys

```math
 \frac{D_F^{5/2}\sqrt{D_E}}{D_K^{3/2}}
 \ge8^{-d}\frac{D_F^{5/2}}{D_E}
 =8^{-d}\frac{\sqrt{D_F}}{R_E}
 \ge8^{-d}\sqrt{D_F}\exp(-o_B(d)).
 \tag{RC5}
```

The actual hyperbolic volume constant, quaternion ramification,
finite source matrices, symmetry-orbit rank and marked-component
mass are separate. RC5 controls only the discriminant factor;
it supplies neither a period bound nor a Mahler gap.

## 9. Written-proof review

The author, coordinating researcher and an independent reviewer
read LF1--LF16 and the quantified Euler estimate LF7a. Both
independent actual-draft mathematical reviews passed, including
the ramified Sylvester argument, the field Euler factor in
convexity, and the complex-embedding extension. The primary-source
checks included the stated Thorner--Zaman completion/order page
and the actual Odlyzko printed page 210, equation (5).
The coordinating researcher and independent reviewer also passed
the complete saved LF proof, the revised TC consequence, the
campaign README and local navigation. No numerical tests or
Lean verification were used. The packet restriction and
faster Cartan remainder remain open.

The coordinating researcher wrote and read RC1--RC5 as an application
of the established Bilu theorem. The tensor and three-flow researchers
each read the complete actual draft and the cited primary-source
statements and passed the mathematical review, including the explicit
nonzero-constant-term guard, upper truncations, uniformity and both
relative-discriminant calculations. Both independent reviewers also read
the complete saved RC extension and its exact diff against LF and passed
the final review; the coordinator read the saved extension and all changes.
No new equidistribution theorem or effective constant is claimed.
