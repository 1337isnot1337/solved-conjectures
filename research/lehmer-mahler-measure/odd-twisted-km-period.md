# An odd Kudla--Millson period with an exact primitive-unit coefficient

For a Salem field of degree $`2d`$, an explicit odd finite Schwartz vector gives a holomorphic cusp form of weight $`d`$ whose normalized principal torus period begins

```math
 H_\phi(\tau)=\frac{2}{L_*}q^d+\sum_{m>d}a_mq^m,
 \qquad L_*a_m\in\mathbb Z.
```

Here $`L_*`$ is the positive primitive relative-unit logarithm. Negative-primary norm orbits integrate to zero, so the first coefficient has no contribution from the faster channels of the scalar Gaussian. The source is supported on integers and has a finite modulus supported only above two and the relative discriminant. Its torus-unit stabilizer has index exactly two and retains the primitive positive period.

This is a new period source in the Salem case. It does not bound its Petersson norm, its complete modular stabilizer index, or a varying-field period operator. The previous scalar theta norms are not transferred to this different weight and finite vector.

A [positive auxiliary adjunction](km-compact-cycle-adjunction.md) now
preserves every actual compact KM period with a holomorphic source
norm factor $`D_F^{-1/4}`$. The
[closed one-form tube inequality](closed-one-form-period-tubes.md)
gives a period target without a Sobolev derivative loss. The
[actual KM norm and finite Weil orbit](km-one-form-norm-and-period-bound.md)
now make that bound explicit and remove its scalar modular index.
The actual tube overlap and physical quotient volume remain
uncontrolled.

## 1. A quadratic character with the required signs

Let $`\alpha`$ be Salem, $`E=\mathbb Q(\alpha)`$, $`F=\mathbb Q(\alpha+\alpha^{-1})`$, and $`[F:\mathbb Q]=d`$. Write $`\iota`$ for the involution. Order the two real embeddings so that $`\sigma_+(\alpha)>1`$, and put

```math
 c=\alpha-\alpha^{-1}\in\mathcal O_E,\qquad \iota(c)=-c.
 \tag{CT1}
```

The element $`c`$ is positive at $`\sigma_+`$ and negative at $`\sigma_-`$, so it is nonzero and nonsquare. Let $`\psi_c`$ be the quadratic idele-class character attached to $`E(\sqrt c)/E`$. Its local factors are the quadratic Hilbert symbols $`(c,x)_{E_w}`$. Its real factors are respectively one and sign, and its complex factors are trivial.

Restrict it to $`T=\mathop{\mathrm{Res}}_{F/\mathbb Q}R^1_{E/F}\mathbb G_m`$, and call the resulting automorphic character $`\chi`$. The [relative-unit convention](torus-packet-period.md#1-scope-and-the-classical-seesaw-dependency) is

```math
 U^1=\{\pm\beta^j:j\in\mathbb Z\},\qquad
 \sigma_+(\beta)>1,\qquad L_*=\log\sigma_+(\beta).
```

Global reciprocity and the real sign give

```math
 \chi_f(\beta^j)=1,\qquad \chi_f(-\beta^j)=-1.
 \tag{CT2}
```

The classical inputs are the Hilbert-symbol and reciprocity statements in [Milne, *Class Field Theory*, v4.03, August 6, 2020](https://www.jmilne.org/math/CourseNotes/CFT.pdf), III Theorem 4.4 and Remark 4.5, printed pp. 113--114, and V Proposition 5.2, Theorem 5.3 and Example 5.4, pp. 178--179. The exact cited passages were read.

For a place $`v`$ of $`F`$, norm functoriality gives

```math
 \prod_{w\mid v}(a,t_w)_{E_w}
 =\left(a,\prod_{w\mid v}N_{E_w/F_v}(t_w)\right)_{F_v},
 \qquad a\in F_v^\times.
```

This is the local reciprocity diagram in Milne III Lemma 3.2, p. 107. Therefore

```math
 \left.\chi_{ac}\right|_{T(F_v)}
 =\left.\chi_c\right|_{T(F_v)}.
 \tag{CT3}
```

One may choose the scalar separately at each finite place when constructing local extensions of the already fixed torus character. These local scalars need not come from a single global scalar.

An intrinsic expression follows from Hilbert 90. Write $`t=y/\iota(y)`$; invariance of the symbol under $`\iota`$ and norm functoriality give

```math
 \begin{aligned}
 (c,t)_E
 &=(c,y)_E(\iota(c),y)_E
 =(-c^2,y)_E
 \\ &=(-1,y)_E=(-1,N_{E/F}(y))_F.
 \end{aligned}\tag{CT4}
```

For an etale local algebra the symbols mean the product over its factors. Replacing $`y`$ by $`ay`$, with $`a\in F^\times`$, changes the final norm by a square. At a split place, $`t=(u,u^{-1})`$ gives simply $`(-1,u)_{F_v}`$. Any two nonzero anti-invariant generators differ by an $`F`$-scalar, so the restricted character is independent of that choice. This includes replacing $`\alpha`$ by $`\beta`$. No simultaneous global conductor minimization is asserted.

## 2. An intrinsic finite modulus and the actual Schwartz vector

Let $`\mathfrak d_{E/F}`$ be the relative discriminant, and set

```math
 \mathfrak R_{E/F}
 =\prod_{w\ {\rm ramified\ in}\ E/F}\mathfrak P_w,
 \qquad
 \mathfrak m=4\mathcal O_E\mathfrak R_{E/F},
 \qquad M_{\mathfrak m}=N_{E/\mathbb Q}\mathfrak m.
 \tag{CT5}
```

At each finite $`v`$, choose $`a_v\in F_v^\times`$ so that all valuations of $`z_v=a_vc`$ in $`E_v`$ are zero or one, with one possible only in a ramified quadratic factor. In the split case the two coordinates of $`c`$ have the same valuation. In an unramified quadratic field a scalar changes the valuation by one; in a ramified quadratic field it changes it by two. These facts prove the claim.

For $`w\mid v`$ put $`\lambda_w(x)=(z_v,x)_{E_w}`$. Their product restricts to $`\chi_v`$ by CT3. The quadratic conductor-discriminant formula, Milne V Theorem 3.27, p. 165, and the order basis $`1,\sqrt z`$ give

```math
 v_w(\mathfrak f_{\lambda_w})
 \le v_w(4z_v)
 \le 2v_w(2)+1_{\{w\ {\rm ramified\ in}\ E/F\}}.
```

Indeed the field discriminant divides the basis discriminant $`4z_v`$; the split character has conductor one. Thus $`\lambda_w`$ is trivial on $`1+\mathfrak P_w^{v_w(\mathfrak m)}`$ when $`w\mid\mathfrak m`$, and is unramified otherwise. In particular,

```math
 \left.\chi_v\right|_{T(\mathcal O_v)}=1
 \quad\text{at every odd place unramified in }E/F.
 \tag{CT6}
```

Extra odd primes dividing a chosen $`c`$ therefore do not force a compact torus level. More precisely, at an odd ramified place CT4 shows that the compact character is trivial when $`q_v\equiv1\pmod4`$. When $`q_v\equiv3\pmod4`$, it is the nontrivial character of the reduction $`T(\mathcal O_v)\to\{\pm1\}`$. This follows because $`(-1,\cdot)_{F_v}`$ is then unramified quadratic, a uniformizer norm has valuation one, and the pro-$`p`$ kernel has no quadratic character. This refinement is not needed below.

Use the following vector, replacing the preliminary vector from a single global ambient character:

```math
 \phi_f=\prod_w\phi_w,\qquad
 \phi_w(x)=
 \begin{cases}
 \lambda_w(x)1_{\mathcal O_w^\times}(x),&w\mid\mathfrak m,
 \\ 1_{\mathcal O_w}(x),&w\nmid\mathfrak m.
 \end{cases}\tag{CT7}
```

It is supported in $`\widehat{\mathcal O}_E`$, is real with values in $`\{0,\pm1\}`$, and is constant on additive $`\mathfrak m`$-cosets. The unit cutoff ensures local constancy at zero; a ramified multiplicative character times $`1_{\mathcal O_w}`$ would not have this property. Addition by $`\mathfrak P_w^{v_w(\mathfrak m)}`$ preserves unit support and changes a unit by a factor on which $`\lambda_w`$ is trivial.

For
$`K_T=T(\mathbb A_f)\cap\widehat{\mathcal O}_E^\times`$,

```math
 \phi_f(tx)=\chi_f(t)\phi_f(x),\qquad \phi_f(1)=1.
 \tag{CT8}
```

This follows locally from multiplication preserving unit support and from CT6 outside the modulus. Consequently

```math
 \phi_f(\beta^j)=1,\qquad
 \phi_f(-\beta^j)=-1,\qquad
 \phi_f(-x)=-\phi_f(x).
```

The full finite torus-unit fixer is exactly

```math
 K_T^\chi=\ker(\chi_f|_{K_T}),\qquad [K_T:K_T^\chi]=2.
 \tag{CT9}
```

The converse follows by evaluating invariance at $`x=1`$, and $`-1`$ proves the index is two. This is the kernel of the global product character; separate triviality at every local factor is not required. All positive integral norm-one units remain, so the positive primitive period is exactly $`L_*`$.

## 3. Finite norms and conductor budgets

With additive finite Haar measure giving $`\widehat{\mathcal O}_E`$ volume one,

```math
 \|\phi_f\|_2^2
 =\prod_{w\mid\mathfrak m}(1-(Nw)^{-1})\le1.
 \tag{CT10}
```

This differs from the finite coefficient-module norm. The lattice $`L_{\mathfrak m}=\mathfrak m`$, with
$`Q(x)=\mathop{\mathrm{Tr}}_{F/\mathbb Q}(x\iota(x))`$,
is even integral and stable under $`\iota`$. Since $`\mathcal O_E\subset L_{\mathfrak m}^\vee`$, its coefficient vector is

```math
 \Phi_{\mathfrak m}
 =\sum_{a\in\mathcal O_E/\mathfrak m}\phi_f(a)e_{a+L_{\mathfrak m}}.
```

The displayed basis vectors are distinct and orthonormal. Hence

```math
 \begin{aligned}
 \|\Phi_{\mathfrak m}\|^2
 &=M_{\mathfrak m}\prod_{w\mid\mathfrak m}(1-(Nw)^{-1})
 \le M_{\mathfrak m},
 \\ |D(L_{\mathfrak m})|&=D_E M_{\mathfrak m}^2.
 \end{aligned}\tag{CT11}
```

No disappearance of this coefficient cost in a theta norm is asserted. Nor is the torus index two a bound for the full modular or orthogonal source stabilizer.

A ramified prime of a quadratic extension has relative residue degree one, so

```math
 M_{\mathfrak m}
 =16^d N_E(\mathfrak R_{E/F})
 \le16^d N_F(\mathfrak d_{E/F})
 =16^d\frac{D_E}{D_F^2}.
 \tag{CT12}
```

Let $`P`$ be the minimal polynomial of $`\alpha`$. The order $`\mathcal O_F[\alpha]`$ has relative basis discriminant $`(\alpha-\alpha^{-1})^2`$. Taking norms gives

```math
 N_F(\mathfrak d_{E/F})
 \le|N_E(\alpha-\alpha^{-1})|
 =|P(1)P(-1)|
 \le4^{d-1}(\alpha-\alpha^{-1})^2.
```

Thus, in particular,

```math
 M_{\mathfrak m}\le16^d|P(1)P(-1)|
 \le64^dM(P)^2.
 \tag{CT13}
```

The same order argument applies to $`\beta`$: it has degree two over $`F`$, since a norm-one element of $`F`$ is $`\pm1`$. Its compact conjugates have modulus one. It follows that

```math
 M_{\mathfrak m}
 \le16^d4^{d-1}(\beta-\beta^{-1})^2
 =64^d\sinh(L_*)^2.
 \tag{CT14}
```

All ideals here still have integer norm at least one. The original global character $`\psi_c`$ has conductor dividing $`4c\mathcal O_E`$, with the same coarse norm bound but potentially extra prime factors. CT7 avoids these by local scalar choices; it need not come from one globally adjusted ambient Hecke character.

## 4. The normalized axis kernel and its orbit integrals

Write $`\tau=u+iv`$, $`x_\pm=\sigma_\pm(x)`$, and
$`\eta=N_{E/F}(x)`$. Let $`\eta_0=x_+x_-`$ be the primary value and $`\eta_1,\ldots,\eta_{d-1}`$ the other real conjugates. Use the [scalar axis majorant](torus-packet-period.md#2-exact-support-of-relative-norm-one)

```math
 Q_t(x)=\frac{x_+^2e^{-2t}+x_-^2e^{2t}}2+
              \sum_{j=1}^{d-1}\eta_j.
```

Normalize the restricted Kudla--Millson one-form so that its $`dt`$ coefficient is

```math
 K_\phi(\tau,t)=\sqrt v\sum_{x\in\mathcal O_E}
 \phi_f(x)(x_+e^{-t}+x_-e^t)
 e^{2\pi iuQ(x)-2\pi vQ_t(x)}.
 \tag{TK4}
```

The zero term vanishes. The split-place form and the positive-definite factors are those in [Branchereau, *Kudla Millson lift of toric cycles and restriction of Hilbert modular forms*, author version January 12, 2025](https://romain-branchereau.github.io/Hilbert%20restrictions_revised_final.pdf), Sections 3.4--3.5, especially (3.73)--(3.83), printed pp. 18--19. The actual formulas were read. TK4 fixes our normalization explicitly; no full adelic cycle-volume or norm constant from that source is substituted.

The kernel is $`\beta`$-periodic in $`t`$, by CT8. Define its normalized positive-component period by

```math
 H_\phi(\tau)=\frac1{L_*}\int_0^{L_*}K_\phi(\tau,t)\,dt.
 \tag{TK5}
```

On a compact $`\tau`$ set and $`0\le t\le L_*`$, the positive majorant uniformly dominates a Euclidean norm. The Gaussian series and its fixed derivatives therefore converge absolutely and uniformly. Grouping vectors into $`\beta^{\mathbb Z}`$-orbits and unfolding are justified.

For $`x\ne0`$, every nonprimary $`\eta_j`$ is positive. If $`\eta_0>0`$, write

```math
 x_+=\epsilon\sqrt{\eta_0}e^\ell,\qquad
 x_-=\epsilon\sqrt{\eta_0}e^{-\ell},
 \qquad \epsilon\in\{\pm1\}.
```

The orbital integral, apart from $`\phi_f(x)/L_*`$, its $`u`$ factor and compact-place exponential, is

```math
 \int_{\mathbb R}2\epsilon\sqrt{v\eta_0}\cosh s\,
                  e^{-2\pi v\eta_0\cosh(2s)}\,ds
 =\epsilon e^{-2\pi v\eta_0}.
 \tag{TK6}
```

Indeed $`y=\sinh s`$ gives $`\cosh(2s)=1+2y^2`$ and
$`\int_{\mathbb R}e^{-4\pi v\eta_0y^2}\,dy=(2\sqrt{v\eta_0})^{-1}`$.
Thus the orbit contributes

```math
 \frac{\epsilon\phi_f(x)}{L_*}
 e^{2\pi i\tau\mathop{\mathrm{Tr}}_{F/\mathbb Q}(\eta)}.
 \tag{TK7}
```

If $`\eta_0<0`$, the two real coordinates have opposite signs. The linear factor becomes proportional to $`\sinh s`$, while the Gaussian is even. Its absolutely convergent full-line integral is zero. Every negative-primary orbit therefore vanishes separately. This produces a holomorphic expansion supported only on totally positive integral relative norms.

## 5. The first coefficient and cuspidality

For totally positive $`\eta\in\mathcal O_F`$,

```math
 \frac{\mathop{\mathrm{Tr}}_{F/\mathbb Q}(\eta)}d
 \ge N_{F/\mathbb Q}(\eta)^{1/d}\ge1.
 \tag{TK8}
```

Equality forces all conjugates to be one, hence $`\eta=1`$. There are no terms of index below $`d`$, and only relative norm one can occur at index $`d`$.

An integral norm-one vector is a unit, with inverse $`\iota(x)`$. These vectors have exactly two $`\beta^{\mathbb Z}`$-orbits, represented by $`1`$ and $`-1`$. Their real signs and finite values agree by CT2 and CT8. Each contributes $`1/L_*`$. Consequently

```math
 H_\phi(\tau)=\frac2{L_*}q^d+\sum_{m>d}a_mq^m,
 \qquad q=e^{2\pi i\tau},\qquad L_*a_m\in\mathbb Z.
 \tag{TK9}
```

For fixed index, only finitely many orbits occur: the totally positive trace simplex contains finitely many points of $`\mathcal O_F`$, and only finitely many integral ideals have a specified relative norm. Generators of the same ideal and relative norm differ by a relative unit. Alternatively, absolute orbital convergence and the discrete equal-sized nonzero contributions imply finiteness.

The whole norm-one subseries gives a direct check:

```math
 4\sqrt v\,e^{2\pi idu-2\pi v(d-1)}
 \sum_{j\in\mathbb Z}\cosh(jL_*-t)
                  e^{-2\pi v\cosh(2(jL_*-t))}.
```

Its normalized integral is exactly $`(2/L_*)e^{2\pi id\tau}`$. There is no packet-class or unoriented-axis conversion in this computation.

The finite Schwartz vector has a congruence stabilizer for its Weil action. Kudla--Millson covariance makes the compact-cycle period modular of weight $`d`$ for that actual stabilizer, with its actual multiplier. Translation by one fixes the source because $`Q`$ is integral on its support. TK9 thus has integral Fourier indices at infinity.

The orbital calculation proves holomorphy. At any rational modular cusp, covariance replaces $`\phi_f`$ by another finite Schwartz vector. Its support lies in a fractional lattice, and it remains $`\beta`$-invariant because the finite Weil and torus actions commute. The same orbit integration kills negative-primary norms. The zero vector still contributes zero; surviving positive norms have a discrete set of traces bounded away from zero. For example, a support contained in $`N^{-1}\mathcal O_E`$ gives trace at least $`d/N^2`$. Hence the constant term vanishes at every cusp. This also agrees with Branchereau's Theorem 3.3.

This is the principal positive-component period. A weighted full-packet theta lift has additional component and measure normalizations; no identification of $`H_\phi`$ with a normalized automorphic-induction eigenform is made.

## 6. A subexponential endpoint factor

The following supporting bound reuses [the saved circle-energy and Dirichlet identities](arithmetic-energy-shifts.md#1-weighted-root-energy). Let $`P`$ be monic irreducible of degree $`n\ge2`$, let $`m_P=\log M(P)`$, and let $`|z|=1`$. Then

```math
 \log|P(z)|
 \le m_P+2+
 \sqrt{n(\log n+2m_P+2)(\log n+2/n)}.
 \tag{UE1}
```

Interpret the left side as $`-\infty`$ when $`P(z)=0`$. Put $`\rho=1/n`$, let $`\sigma_{a,\rho}`$ be probability arc measure on the circle centered at $`a`$ of radius $`\rho`$, and set

```math
 \mu=\sigma_{0,1},\qquad
 \nu=\frac1n\sum_{\alpha:P(\alpha)=0}\sigma_{\alpha,\rho},
 \qquad \tau_0=\nu-\mu.
```

With $`I(\lambda)=\iint\log(1/|x-y|)\,d\lambda(x)d\lambda(y)`$, the distinct-root cross energies have nonpositive sum: circle averaging can only increase logarithmic distances, and $`|\mathop{\mathrm{disc}}P|\ge1`$. Each self-energy is $`\log(1/\rho)`$. Also $`I(\mu)=0`$ and
$`-I(\nu,\mu)=\int\log^+|w|\,d\nu(w)\le m_P/n+\rho`$.
Therefore

```math
 I(\tau_0)\le\frac{\log n+2m_P+2}{n}.
 \tag{UE2}
```

Let $`\eta_z=\sigma_{z,\rho}-\mu`$ and
$`a_z=\int\log^+|w|\,d\sigma_{z,\rho}(w)`$.
Since $`|z|=1`$, $`0\le a_z\le\log(1+\rho)\le\rho`$. The circle potentials give

```math
 I(\eta_z)=\log(1/\rho)+2a_z\le\log n+2/n,
 \qquad I(\mu,\eta_z)=-a_z.
 \tag{UE3}
```

Jensen's circle identity and then pointwise truncation give

```math
 \frac{\log|P(z)|}{n}
 \le\int\log|w-z|\,d\nu(w)
 \le\int\log\max(|w-z|,\rho)\,d\nu(w).
```

There is no root-separation assumption. Since
$`U^{\eta_z}(w)=-\log\max(|w-z|,\rho)+\log^+|w|`$,

```math
 \begin{aligned}
 \frac{\log|P(z)|}{n}
 &\le\int\log^+|w|\,d\nu(w)-I(\nu,\eta_z)
 \\ &\le\frac{m_P}{n}+\rho+a_z-I(\tau_0,\eta_z)
 \\ &\le\frac{m_P}{n}+2\rho+
              \sqrt{I(\tau_0)I(\eta_z)}.
 \end{aligned}\tag{UE4}
```

The last step is Cauchy--Schwarz for the finite-energy zero-mass circle measures, justified by the [saved energy--Dirichlet identity](arithmetic-energy-shifts.md#2-a-regularized-inversion-pair). Inserting UE2 and UE3 proves UE1.

For the reciprocal polynomial, applying this at both signs gives

```math
 \log|P(1)P(-1)|
 \le2m_P+4+
 2\sqrt{n(\log n+2m_P+2)(\log n+2/n)}.
 \tag{UE5}
```

Thus CT13 improves to

```math
 M_{\mathfrak m}\le4^n
 \exp\!\left(
 2m_P+4+
 2\sqrt{n(\log n+2m_P+2)(\log n+2/n)}
 \right).
 \tag{UE6}
```

At fixed Mahler ceiling the extra endpoint factor is
$`\exp(O(\sqrt n\log n))`$. The dyadic factor $`4^n`$ remains explicit. This estimate supplies neither a complete modular-level index nor a Petersson norm bound.

## 7. Scope and written-proof review

CT3--CT4 and the local construction apply to general quadratic extensions. At every split real place the restricted character is sign, and at nonsplit real and complex places it is trivial. With several split real places its value at $`-1`$ is $`(-1)`$ to their number, so CT9's exact index-two conclusion is specifically the Salem assertion. No maximal-real-rank hypothesis is supplied when the trace field has complex places.

The global character has an [explicit D4 parameter induced from a CM field](cm-induced-torus-parameter.md). Its adjoint is a sum of three quadratic characters, and its relative finite conductor is bounded by $`16^d|P(1)P(-1)|^2`$. This identifies an arithmetic parameter; matching the actual KM vector, cycle normalization and diagonal restriction norm remains separate.

The [full Hilbert coefficient calculation](hilbert-odd-torus-coefficients.md) now fixes the character-weighted probability cycle: it has $`2h_T`$ positive components and first diagonal coefficient $`2/(h_TL_*)`$. Its finite orbital sums are integral and obey an ideal-divisor bound; recovering the principal component still retains the class-number factor. This is a coefficient and measure identity, with no Petersson estimate.

The holomorphic source above replaces the scalar Gaussian; it does not identify the two theta representations or transfer their norms. Its first coefficient isolates the primitive reciprocal period exactly. The source-matched KM norm continuation retains the actual physical volume and tube overlap in its period lower bound. Controlling those quantities, or an improved source-specific comparison, remains necessary for a uniform conclusion. Integrality of $`L_*H_\phi`$ alone gives no such estimate. The Mahler-measure gap remains open.

The coordinating and tensor researchers independently read the complete character, KM coefficient and endpoint-energy arguments. The three-flow researcher separately read all three actual drafts. All passed their mathematical reviews; the actual Milne and Branchereau passages and the saved energy dependencies were checked as recorded above. The selected local Schwartz vector CT7 has the exact properties used in the KM orbit calculation.

The coordinating and three-flow researchers then read the complete saved proof and both navigation changes. Both passed the final mathematical and navigation review on the saved files. No numerical tests or Lean verification are claimed.
