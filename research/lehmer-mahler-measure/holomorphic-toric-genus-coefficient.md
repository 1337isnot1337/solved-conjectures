# A positive holomorphic toric coefficient of the finite-split genus section

**Reviewed research, 2026-12-01.** For the
[even-degree finite-split quaternion source](quaternion-ramification-source-choice.md),
this proves a positive toric coefficient of an explicitly translated
actual genus Eisenstein section. The character exists globally, is
unramified at every finite place, and has the angular types required
by the literal holomorphic section. Its distinguished real transform
has only a subexponential cost along a hypothetical Salem sequence
tending to one. This does not lower-bound the genus multiplication
operator on the specified determinant fiber.

Keep the Salem extension $`E/F`$, even degree $`[F:\mathbb Q]=d\ge2`$,
the primitive norm-one unit $`\beta>1`$, and $`L=\log\beta`$.
Use the actual auxiliary $`P=2O_B`$, where $`B`$ is totally definite
and split at every finite place. Write $`D=D_F`$ and
$`R_E=N_F(\mathfrak d_{E/F})`$, so $`D_E=D^2R_E`$.
The [literal relative-character section](genus-different-and-compact-fiber.md)
satisfies

```math
\Theta_{\rm gen}(g)=D^{-1}E_0(1,gb).
```

The different translate $`b`$ and its scalar remain in that identity.
All calculations below concern $`E_0`$, without replacing its finite
section by a newvector.

## 1. A normalized real weight-two Godement test

Use $`d^\times t=dt/|t|`$ on $`\mathbb R^\times`$. Put

```math
\begin{aligned}
\Phi_2(u,v)&=-\pi^2(u+iv)^2e^{-\pi(u^2+v^2)},

\\ h_s(g)&=|\det g|^{1/2+s}
\int_{\mathbb R^\times}\Phi_2((0,t)g)|t|^{1+2s}\,d^\times t .
\end{aligned}
\tag{HZ1}
```

For $`k_\theta=
\left(\begin{smallmatrix}\cos\theta&\sin\theta\\-\sin\theta&\cos\theta\end{smallmatrix}\right)`$,
direct integration gives

```math
h_s(k_\theta)=\pi^{1/2-s}\Gamma(3/2+s)e^{2i\theta}.
```

Indeed $`(0,t)k_\theta=(-t\sin\theta,t\cos\theta)`$, so the
polynomial factor becomes $`\pi^2t^2e^{2i\theta}`$.
Substitute $`v=\pi t^2`$ in the two half-line integrals.
At $`s=1/2`$ the scalar is exactly one. Thus

```math
h_{1/2}(1)=1,\qquad h_{1/2}(k_\theta)=e^{2i\theta},
\tag{HZ2}
```

with left diagonal character $`|a/d|`$ and trivial center.
This is the normalized lowest weight-two section obtained from
the actual rank-four quaternion Gaussian. The polynomial is a
second realization of the same section.

For a real matrix $`M`$ with positive determinant, define
$`\Phi_M(v)=|\det M|\Phi_2(vM)`$. At this point of the family,

```math
h_{\Phi_M}(g)=h_{\Phi_2}(gM).
\tag{HZ3}
```

This follows directly from HZ1. The determinant factor must be
retained when changing torus coordinates. A holomorphic induced
family through this value suffices: the actual real weight two
annihilates the spherical constant residue, as in the
[global normalization proof](global-rankin-probability-normalization.md).

## 2. The split real Tate transform and its two parities

Choose an integral nonsquare $`\tau\in O_F`$ with
$`E=F(\sqrt\tau)`$. At the distinguished place $`\tau>0`$.
Use the literal embedding and coordinates

```math
\iota(a+b\sqrt\tau)=
\begin{pmatrix}a&b\tau\\b&a\end{pmatrix},\qquad
M=\mathop{\mathrm{diag}}(\sqrt\tau,1),\qquad
x=a+b\sqrt\tau,\quad y=a-b\sqrt\tau.
```

For $`\epsilon\in\{0,1\}`$ and real $`r`$, take the
central-trivial character

```math
\lambda_{\epsilon,r}(x,y)
=\mathop{\mathrm{sgn}}(xy)^\epsilon|x/y|^{ir}.
```

The local Tate integral at one, with the product of $`dt/|t|`$,
is

```math
Z_{\rm sp}=
\int_{(\mathbb R^\times)^2}
\Phi_M((0,1)\iota(x,y))\lambda_{\epsilon,r}(x,y)|xy|
\,d^\times x\,d^\times y.
```

Its exact values are

```math
Z_{\rm sp}=
\begin{cases}
2\sqrt\tau\,\pi r/\cosh(\pi r/2),&\epsilon=0,

\\ 2\sqrt\tau\,\pi r/\sinh(\pi r/2),&\epsilon=1.
\end{cases}
\tag{HZ4}
```

At $`r=0`$ the values are respectively zero and $`4\sqrt\tau`$.
Both are positive when $`r>0`$.

To prove the formula, observe that $`(0,1)\iota=(b,a)`$ and

```math
\Phi_M(b,a)=\sqrt\tau
\left[-\frac{i\pi^2}{2}(x^2-y^2)+\pi^2xy\right]
e^{-\pi(x^2+y^2)/2}.
```

Set $`p=\pi/2`$. For $`m\ge0`$ integral, the Mellin integral

```math
J_{m,\epsilon}(r)=
\int_{\mathbb R^\times}
x^m\mathop{\mathrm{sgn}}(x)^\epsilon e^{-px^2}
|x|^{1+ir}\,d^\times x
```

vanishes when $`m+\epsilon`$ is odd. Otherwise it equals
$`p^{-(m+1+ir)/2}\Gamma((m+1+ir)/2)`$.
For even parity only the difference of the $`m=2,0`$ terms
survives. The gamma recurrence makes it
$`2r\sqrt\tau|\Gamma((1+ir)/2)|^2`$.
For odd parity only $`xy`$ survives, giving
$`4\sqrt\tau|\Gamma(1+ir/2)|^2`$.
Euler reflection gives

```math
\left|\Gamma\left(\frac12+\frac{ir}{2}\right)\right|^2
=\frac{\pi}{\cosh(\pi r/2)},\qquad
\left|\Gamma\left(1+\frac{ir}{2}\right)\right|^2
=\frac{\pi r/2}{\sinh(\pi r/2)}.
```

This proves HZ4 and its limit at zero. An eigen-coordinate test
without the normalizing determinant of $`M`$ has different
phases and constants; it is not the test used here.

## 3. The definite real transform

At a definite place, put $`z=a+i\sqrt{|\tau|}b`$ and
$`M=\mathop{\mathrm{diag}}(\sqrt{|\tau|},1)`$. Then

```math
\Phi_M((0,1)\iota(z))
=\sqrt{|\tau|}\pi^2\overline z^{\,2}e^{-\pi|z|^2}.
```

For the complex trace character, self-dual additive Haar is
$`2\,du\,dv`$, so $`d^\times z=2\,dr\,d\theta/r`$ for
$`z=re^{i\theta}`$. A central-trivial character is
$`e^{im\theta}`$ with $`m`$ even. Its Tate integral at one
vanishes unless $`m=2`$, and in that case

```math
Z_{\rm def}=2\pi\sqrt{|\tau|}.
\tag{HZ5}
```

Angular integration proves the vanishing. The remaining integral
is
$`4\pi^3\sqrt{|\tau|}\int_0^\infty r^3e^{-\pi r^2}\,dr
=2\pi\sqrt{|\tau|}`$.
The compensating exponent is therefore $`+2`$ in this orientation.
Changing the complex embedding or taking the antiholomorphic
section changes its sign. This is not the angular-trivial binary
coefficient line.

## 4. Globally existing unramified angular characters

The full norm-one unit group is $`\{\pm\beta^n:n\in\mathbb Z\}`$.
Its relative rank is one, and $`E`$ has only the roots of unity
$`\pm1`$ because it has real embeddings.
Let $`\theta_\sigma`$ be an argument of $`\sigma(\beta)`$ at each
definite place, and put

```math
\Theta=\sum_{\sigma\ {\rm definite}}\theta_\sigma
\pmod{2\pi}\in[-\pi,\pi],\qquad
\epsilon\equiv d-1\pmod2,\qquad
r_n=\frac{2\pi n-\Theta}{L}.
\tag{HZ6}
```

Here $`d`$ is even, so the actual forced parity is odd.
The even split calculation above remains a supporting local identity.
Define on $`T(F_\infty)`$

```math
\zeta_{\infty,n}(t)=
\mathop{\mathrm{sgn}}(t_0)^\epsilon|t_0|^{ir_n}
\prod_{\sigma\ {\rm definite}}t_\sigma
```

and make it trivial on $`K_T`$. The parity kills $`-1`$ and
HZ6 kills $`\beta`$, hence it is trivial on all rational
norm-one units in $`T(F_\infty)K_T`$.

The image $`J`$ of this subgroup in the compact quotient
$`A=T(F)\backslash T(\mathbb A_F)`$ is compact and open.
Its quotient is the finite packet class group $`C_E`$.
The relative unit lattice makes the archimedean direction compact
modulo $`\pm\beta^{\mathbb Z}`$; the finite factor is compact.
Thus the character descends continuously to $`J`$.
The [compact-character extension argument](all-binary-compact-fiber.md)
extends it to a character $`\zeta_n`$ of $`A`$.
Define

```math
\lambda_n(y)=\zeta_n(y/\iota(y)).
```

This is a unitary Hecke character of $`E`$, trivial on
$`\mathbb A_F^\times`$. It is unramified at every finite
$`E`$-place: for an integral unit $`y`$, its quotient
$`y/\iota(y)`$ lies in $`T(O_v)`$. At infinity it has precisely

```math
\lambda_n(x,y)=\mathop{\mathrm{sgn}}(xy)^\epsilon|x/y|^{ir_n},
\qquad
\lambda_n(z_\sigma)=(z_\sigma/|z_\sigma|)^2.
\tag{HZ7}
```

Different finite-class extensions do not change these conductor
or archimedean statements.
Restriction to the norm-one torus doubles both the angular exponents
and the primary frequency. HZ6 is an actual subprogression of the
one obtained by imposing monodromy only on that restriction.
No square root in a finite class group is assumed.
The choice $`n=1`$ gives

```math
\frac{\pi}{L}\le r_1\le\frac{3\pi}{L}.
\tag{HZ8}
```

## 5. Positivity and nonvanishing of the finite Hecke value

For $`\lambda=\lambda_n`$, the character $`\lambda^2`$ is
nontrivial: its definite angular exponent is four and $`d\ge2`$.
For real $`\sigma>1`$, the Euler products give

```math
\zeta_E(\sigma)^3|L_E(\sigma,\lambda)|^4
|L_E(\sigma,\lambda^2)|\ge1.
\tag{HZ9}
```

The logarithm is a sum of nonnegative prime-power terms
$`3+4\cos t+\cos2t=2(1+\cos t)^2`$.
Both nontrivial Hecke functions are holomorphic at one.
A zero of $`L_E(1,\lambda)`$ would make its fourth power
dominate the order-three zeta pole, contradicting HZ9.
Thus it is nonzero.

In fact

```math
L_E(1,\lambda)>0.
\tag{HZ10}
```

Triviality on base ideles implies
$`\lambda^\iota=\lambda^{-1}`$.
At a split $`F`$-place the Euler parameters are inverse unit
complex numbers, giving a positive product on the real interval
$`\sigma>1`$.
At an unramified field place $`\lambda(\pi_E)=1`$, since the
uniformizer can be chosen in $`F`$.
At a ramified field place $`\lambda(\pi_E)^2=1`$, since
$`\pi_E^2`$ is a base uniformizer times a unit.
The parameter is $`\pm1`$, again giving a positive factor.
The nonzero limit is therefore positive.
This uses standard Hecke continuation with the scope already
retained in the [uniform edge-value argument](uniform-tempered-edge-lower-bound.md);
it gives no quantitative lower bound uniform in $`D,d`$.

## 6. The literal finite section as a Godement test

At a finite place set $`e=v(2)`$, $`\delta=v(\mathfrak D_F)`$,
$`q=Nv`$ and $`c_F=\mathop{\mathrm{vol}}(O_v,dx)=q^{-\delta/2}`$.
Use trace-self-dual additive Haar and
$`d^\times t=\zeta_{F_v}(1)\,dt/|t|`$.
For the relative-character section of $`1_{2O_{B_v}}`$,
the [literal split-quaternion calculation](split-quaternion-rankin-section.md)
gives

```math
f_{0,v}(k)=q^{-2\max(2e-v(c(k)),0)}.
```

Define

```math
\Phi_v(u,v)=c_F^{-1}
1_{\pi^{2e}O_v}(u)1_{O_v}(v).
```

For a primitive bottom row $`(c,d)`$, the integration variable
lies in $`\pi^{\max(2e-v(c),0)}O_v`$.
The geometric sum in the finite counterpart of HZ1 is
$`c_F/(1-q^{-2})`$ times the corresponding power of $`q`$.
It follows that

```math
h_{\Phi_v}(k)=\zeta_{F_v}(2)f_{0,v}(k).
\tag{HZ11}
```

The same left induced transformation proves the identity for
every $`g`$. Almost all $`\Phi_v`$ equal $`1_{O_v^2}`$,
so their tensor is a genuine global Schwartz function.
The convergent scalar product $`\zeta_F(2)`$ is retained.
There is no division-quaternion place in this step; its signed
Steinberg section cannot be inserted into HZ11.

## 7. The order integral and its exact positive correction

Put $`\theta=\sqrt\tau`$. The finite test cuts out the actual order

```math
R_v=O_v+\pi^{2e}O_v\theta
=O_v+\pi^{m_v}O_{E_v},
```

where $`m_v\ge0`$ is its conductor exponent.
Write $`\mu_E=\mathop{\mathrm{vol}}(O_{E_v}^\times,d^\times x)
=q^{-d_{E_v}/2}`$; for a split algebra the local zeta factor is
the product over its two factors.
For an unramified character trivial on $`F_v^\times`$, set

```math
I_m(\lambda)=\int_{R_v\cap E_v^\times}
\lambda(x)|x|_{E_v}\,d^\times x.
```

Every $`x\in R_v\setminus\pi^mO_{E_v}`$ has $`\lambda(x)=1`$.
In the split case its two valuations are equal below $`m`$.
In the unramified field case the character is trivial everywhere.
In the ramified field case its valuation is even: write
$`x=a+\pi^my`$ with $`a\in O_v`$ and $`v_E(x)<2m`$.
This works in every residue characteristic.

Relative to additive $`O_{E_v}`$-volume one, the order has volume
$`q^{-m}`$ and $`\pi^mO_{E_v}`$ has volume $`q^{-2m}`$.
On the latter set $`\lambda(\pi^m)=1`$.
Converting multiplicative to additive Haar at Tate point one yields

```math
I_m(\lambda)=\mu_Eq^{-m}
\left[(1-q^{-m})\zeta_{E_v}(1)+q^{-m}L_{E_v}(1,\lambda)\right].
\tag{HZ12}
```

This also covers $`m=0`$.
Each local $`L`$-factor is positive and at most $`\zeta_{E_v}(1)`$.
Consequently

```math
\begin{aligned}
C_v&=(1-q^{-m})\frac{\zeta_{E_v}(1)}{L_{E_v}(1,\lambda)}+q^{-m},

\\ I_m&=\mu_Eq^{-m}L_{E_v}(1,\lambda)C_v,\qquad
C_v\ge1,\qquad C_v=1\quad(m=0).
\end{aligned}
\tag{HZ13}
```

These are exact formulas for the literal section and embedding,
not a product of absolute-value estimates.

## 8. Global matching and cancellation of the order index

Take the tensor of the real $`\Phi_M`$ and the finite $`\Phi_v`$.
Let $`M_\infty`$ have real components
$`\mathop{\mathrm{diag}}(\sqrt{|\tau_v|},1)`$ and finite components
one. At Yang's parameter $`s=1/2`$, HZ3 and HZ11 give

```math
h_\Phi(g)=\zeta_F(2)f_0(1,gM_\infty).
```

The Hecke unfolding of a single Eisenstein series therefore yields

```math
\begin{aligned}
P_n&=
\int_{E^\times\mathbb A_F^\times\backslash\mathbb A_E^\times}
E_0(1,\iota(x)M_\infty)\lambda_n(x)\,d^\times x

\\ &=\zeta_F(2)^{-1}\prod_v Z_v(\Phi_v,\lambda_n).
\end{aligned}
\tag{HZ14}
```

The quotient Haar comes from the specified multiplicative Tate
measures. Its volume is $`2L_F(1,\eta_{E/F})`$, as in Yang's
equation (2.7). It is neither probability Haar nor the
$`h_EL`$ measure of the binary packet.

First unfold where $`\Re s`$ is large, then continue the single
Tate integral and Eisenstein series to $`s=1/2`$.
The weight-two section kills the spherical residual functional,
so the value depends only on the actual section displayed above.
This uses the single-series Hecke identity; it does not continue
the two-series Motohashi identity outside its stated strip.

The order $`O_F[\theta]`$ has discriminant $`4\tau`$.
The norm of its index in the maximal order is therefore
$`2^d\sqrt{|N_F(\tau)|/R_E}`$.
Multiplying the nonconstant generator by four gives
$`R=O_F+4O_F\theta`$ and

```math
N[O_E:R]=\prod_vq_v^{m_v}
=8^d\sqrt{|N_F(\tau)|/R_E}.
\tag{HZ15}
```

This may be checked locally and requires no global integral basis
for $`O_E`$; local bases containing one suffice.
The finite products of $`\mu_E`$ and $`c_F^{-1}`$ are respectively
$`D_E^{-1/2}`$ and $`D^{1/2}`$.
The real product from HZ4–5 is

```math
2^d\sqrt{|N_F(\tau)|}\,\pi^{d-1}w_\epsilon(r_n),
\qquad
w_0(r)=\frac{\pi r}{\cosh(\pi r/2)},\quad
w_1(r)=\frac{\pi r}{\sinh(\pi r/2)},\quad w_1(0)=2.
```

Substituting HZ13 and HZ15 into HZ14, with $`D_E=D^2R_E`$,
cancels the relative discriminant and the chosen generator:

```math
\boxed{\displaystyle
P_n=\frac{\pi^{d-1}}{4^d\sqrt D\,\zeta_F(2)}
w_\epsilon(r_n)L_E(1,\lambda_n)\prod_v C_v.}
\tag{HZ16}
```

The correction product is finite. In particular,

```math
P_1\ge
\frac{\pi^{d-1}}{4^d\sqrt D\,\zeta_F(2)}
w_\epsilon(r_1)L_E(1,\lambda_1)>0.
\tag{HZ17}
```

Here $`\lambda_1`$ denotes the adjacent-mode character of this
note, not the trivial packet-extension convention in AB.

## 9. The primary frequency cost along a short Salem orbit

Voutier's classical theorem states that a nonzero algebraic number
$`a`$ of degree $`n\ge2`$ which is not a root of unity satisfies

```math
\log M(a)>
\frac14\left(\frac{\log\log n}{\log n}\right)^3.
\tag{VF1}
```

For a Salem number $`M(\beta)=\beta`$, hence

```math
\frac1L\lt Q_d:=
4\left(\frac{\log(2d)}{\log\log(2d)}\right)^3.
\tag{VF2}
```

This applies to the primitive unit. If the original Salem number
$`\alpha`$ generates $`E`$ and $`\alpha=\beta^m`$, then
$`\mathbb Q(\alpha)\subseteq\mathbb Q(\beta)\subseteq E`$,
so $`\beta`$ still has degree $`2d`$.
Its primary pair and unit-circle conjugates make it Salem.
For every fixed $`A>0`$ and $`B\ge0`$,

```math
Q_d^A\bigl(\log(2+Q_d)\bigr)^B=o(d).
\tag{VF3}
```

Indeed the logarithm of the left side is
$`O_{A,B}(\log\log d)`$.
Thus any loss
$`\exp(C(1+L^{-1})^A(\log(2+L^{-1}))^B)`$
with fixed parameters is $`\exp(o(d))`$.
This uses a degree-dependent theorem, not a uniform lower bound
for $`L`$.

To distinguish the two frequency conventions, write the positive
norm-one torus as $`t_s=(e^s,e^{-s})`$.
For a coefficient line with unit monodromy $`e^{i\vartheta}`$,
$`\vartheta\in[-\pi,\pi]`$, its admissible real frequencies are

```math
\omega_n=\frac{2\pi n-\vartheta}{L}.
\tag{VF4}
```

The split Tate character $`|x/y|^{ir}`$ has value $`e^{2irs}`$
on this torus. On this coefficient line its parameter is
$`r_n=(2\pi n-\vartheta)/(2L)`$.
Choosing the adjacent index gives

```math
\frac{\pi}{2L}\le r_1\le\frac{3\pi}{2L}.
\tag{VF5}
```

This coefficient-line statement alone would not construct a
global Hecke character with the required finite conductor.
The global construction in HZ6–7 supplies one on a subprogression;
its interval is the doubled interval HZ8.

For $`r>0`$, both $`w_0(r),w_1(r)`$ are positive, and
$`\cosh x,\sinh x\le e^x`$ for $`x\ge0`$ imply

```math
w_0(r),w_1(r)\ge\pi r e^{-\pi r/2}.
```

In the coefficient-line interval VF5 this gives

```math
\min(w_0(r_1),w_1(r_1))
\ge\frac{\pi^2}{2L}e^{-3\pi^2/(4L)}.
\tag{VF6}
```

For the actual globally existing character in HZ8 it gives

```math
w_\epsilon(r_1)\ge
\frac{\pi^2}{L}e^{-3\pi^2/(2L)}
=\exp(-o(d))
```

along a hypothetical sequence $`L\to0`$, by VF2–3.
Both weights are at most two: use $`\sinh x\ge x`$ for the
odd branch, and $`\cosh x\ge1+x^2/2\ge x`$ for the even branch.
Squaring or taking a fixed power preserves the subexponential
comparison.

More generally, a nonzero primary transform on the chosen interval
with
$`|\log|w(r)||\le C(1+|r|)^A(\log(2+|r|))^B`$
has the same conclusion for fixed parameters.
The exclusion of zeros is part of that hypothesis.
This controls one distinguished real place or a bounded number
of such factors. Repeating $`\exp(C/L)`$ at $`d`$ places would
give $`\exp(Cd/L)`$, which is not $`\exp(o(d))`$.
The other angular, finite and conductor costs remain separate.

## 10. The remaining product comparison

HZ16 is a nonzero toric coefficient of the actual translated
$`E_0`$ section, with all its measures and local tests matched.
The short-period estimate controls its one distinguished real
factor. The global nonvanishing statement for this particular
coefficient is proved, rather than inferred from Parseval.

The translation $`M_\infty`$ is explicit and is a positive central
factor times an $`\mathrm{SL}_2`$ element. Simultaneously translating
the binary and genus factors is unitary for their product
probability norm. Translating only one factor does not provide
that comparison.

Most importantly, HZ16 is a toric period of $`E_0`$ alone.
It is not a norm of $`\Xi_\nu E_0`$ on the
[specified compact determinant fiber](all-binary-compact-fiber.md).
Its definite angular characters differ from the original binary
coefficient line. A bounded source-matched restriction functional,
or a positive reciprocity or seesaw identity with every field
constant retained, is still needed to compare it with the
all-binary genus-product moment. Neither its torus measure nor its
$`L`$-value can replace that missing comparison.

The finite-split hypothesis also matters. At an odd division place
of the original $`B_0`$, the
[literal division section](relative-rankin-transport-and-division.md)
is one on the Iwahori cell and $`-q^{-1}`$ on the other compact
cell. For an integral unramified quadratic torus its primitive-row
test against an unramified character has mean

```math
\frac1{q+1}-\frac{q\,q^{-1}}{q+1}=0.
```

A nonzero global $`L`$-value cannot repair that literal vanishing.
No division-place extension, spectral-remainder bound, or lower
genus-product norm is asserted here.

## Sources and written-proof review

The author, coordinating and three-flow reviewers read the complete
HZ1–17 proof and reopened its actual KS, DG/GR, AB and frequency
interfaces. They directly read
[Yang, arXiv:2610.22728v2](https://arxiv.org/html/2610.22728v2),
Sections 1.7.1, 2.1, 2.5 including the single-series unfolding, and
3.1.1. Those passages supply the Tate measures, section convention
and single Eisenstein toric identity. The holomorphic polynomial,
all local transforms and the order-index cancellation are derived
above. No full audit of Yang's Motohashi theorem or quantitative
remainder is claimed.

The coordinating researcher derived VF1–6. The author, coordinator
and five-flow reviewer read the complete argument and the exact
theorem statement in
[Voutier, arXiv:1211.3110v1, 13 November 2012](https://arxiv.org/pdf/1211.3110v1),
PDF page 3, with its height convention on page 1.
The published theorem is in *Acta Arithmetica* 74 (1996), 81–95.
This is a statement-level use of the classical theorem, not a new
audit of its proof or computational inputs.
Compact-character extension retains the primary-read scope of AB.

The author, coordinating and three-flow reviewers read the entire saved
conversion and both complete navigation diffs, preserving the passed
arguments and their scopes. Scoped Markdown checks and repair
idempotence pass. No numerical experiment or formal verification is
claimed.
