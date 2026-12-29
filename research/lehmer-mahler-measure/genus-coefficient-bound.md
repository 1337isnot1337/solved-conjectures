# A coefficient bound for the genus input

**Supporting analysis (2026-11-30).** This gives a concrete coefficient
estimate for a genus-averaged replacement of the positive theta factor
in the [direct Rankin–Cohen construction](rankin-cohen-auxiliary.md).
It also records the matching physical-lattice Poisson identity. These
are inputs to the [exact anisotropic counting formula](anisotropic-linking.md#an-exact-finite-counting-interface),
not an estimate for the complete regularized lift. No absolute
unfolding through the polar factor $`\Delta^{-d}`$ is asserted.

## Exact positive average and coefficient normalization

Let $`T`$ be a positive even integral lattice of even rank $`R>4`$.
Write $`A=T^\vee/T`$ and let $`\ell=\ell(A)`$ be the minimum number
of generators of its finite abelian discriminant group. Assume
$`R-\ell>4`$. All quadratic forms use $`Q(x)=B(x,x)/2`$.
Average each genus theta series over $`O(A)`$, using any discriminant
identification, and take the normalized mass-weighted average

```math
 \mathcal E_T
 =\frac{\displaystyle\sum_{[T']\in\mathop{\mathrm{gen}}(T)}
        |O(T')|^{-1}\Theta_{T'}^{\rm sym}}
       {\displaystyle\sum_{[T']\in\mathop{\mathrm{gen}}(T)}
        |O(T')|^{-1}},
 \qquad
 \Theta_{T'}^{\rm sym}
    =\frac1{|O(A)|}\sum_{\sigma\in O(A)}\sigma\Theta_{T'}.
 \tag{G1}
```

This is independent of the chosen module identifications. It has
nonnegative rational Fourier coefficients, a common denominator,
constant vector $`\mathbf e_0`$, and is $`O(A)`$-invariant.
The common denominator follows from the finite genus and the finite
sums in (G1), not merely from coefficientwise rationality.

The classical vector-valued Siegel–Weil identity identifies (G1)
with the weight-$`R/2`$ Eisenstein series having constant vector
$`\mathbf e_0`$. One precise source is
[Bruinier–Zuffetti, Theorem 3.4 and the preceding symmetrization definition](https://arxiv.org/pdf/2607.06285),
printed pages 6–7. This is used as a classical dependency.

For $`n>0`$ with $`n-Q(\mu)\in\mathbb Z`$, write
$`e_T(\mu,n)`$ for its coefficient. Put

```math
 \alpha_p(\mu,n)
 =\lim_{s\to\infty}p^{-s(R-1)}
    \#\{x\in T/p^sT:
            Q(x+\mu)-n\equiv0\pmod{p^s}\}.
```

The expression in the congruence is integral at $`p`$, even if
$`n`$ and $`Q(\mu)`$ are individually nonintegral. The exact
coefficient formula is

```math
 e_T(\mu,n)
 =\frac{(2\pi)^{R/2}}{\Gamma(R/2)\sqrt{|A|}}
       n^{R/2-1}\prod_p\alpha_p(\mu,n).
 \tag{G2}
```

For normalization,
[Bruinier–Kuss, equation (4.16), and the local specialization in the proof of Theorem 4.8](https://www.mathematik.tu-darmstadt.de/media/algebra/homepages/bruinier/publikationen/eis.pdf)
give the Euler product with constant coefficient $`2`$. Use their
negative lattice $`T^-`$ so their dual Weil convention is the positive
theta convention here, then divide their Eisenstein series by two.
Their local representation condition becomes $`Q(x+\mu)=n`$ after
changing $`x`$ to $`-x`$. The factor
$`2^{R/2+1}\pi^{R/2}`$ consequently becomes $`(2\pi)^{R/2}`$,
giving (G2). This also agrees with the archimedean density obtained
by differentiating the volume of $`Q\le n`$.

## Uniform control of every local factor

Fix a prime $`p`$. The Jordan decomposition gives an orthogonal
splitting

```math
 T\otimes\mathbb Z_p=U\perp K,
 \qquad \mathop{\mathrm{rank}}U=r_p\ge R-\ell(A_p)\ge R-\ell,
 \tag{G3}
```

where $`U`$ is unimodular. At $`p=2`$ this zero-scale block is even
unimodular, since $`T`$ is even. Its rank is therefore even; no odd
unimodular quadratic form is being used at $`2`$. The coset $`\mu`$
can be represented entirely in $`K^\vee`$ because $`U^\vee=U`$.

For $`a\ge1`$ and $`p\nmid t`$, define the normalized quadratic
Gauss sum of $`U`$ by

```math
 G_U(t,p^a)=p^{-ar_p}
          \sum_{x\in U/p^aU}e(tQ(x)/p^a),
 \qquad e(z)=e^{2\pi iz}.
```

Its absolute value is exactly $`p^{-ar_p/2}`$ at every prime,
including $`2`$. Indeed, squaring the unnormalized sum and putting
$`x=y+z`$ gives

```math
 \left|\sum_xe(tQ(x)/p^a)\right|^2
 =\sum_z e(tQ(z)/p^a)\sum_y e(tB(y,z)/p^a)
 =p^{ar_p}.
 \tag{G4}
```

The inner sum vanishes unless $`z=0\pmod{p^a}`$ by unimodularity
and the unit condition on $`t`$. This argument uses integrality of
$`Q`$ and perfectness of $`B`$, so the dyadic case has no additional
Gauss factor.

Normalize the finite-level representation count as
$`\alpha_{p,s}=p^{-s(R-1)}N_{p,s}`$. Additive-character orthogonality,
grouping nontrivial characters by conductor $`p^a`$, gives an
$`a=0`$ term exactly equal to $`1`$. For each $`a\ge1`$, the
$`U`$ factor has magnitude $`p^{-ar_p/2}`$ by (G4), and the
normalized $`K`$ factor has magnitude at most $`1`$. Therefore

```math
 |\alpha_{p,s}(\mu,n)-1|
 \le\sum_{a=1}^s(p^a-p^{a-1})p^{-ar_p/2}.
 \tag{G5}
```

The conductor-$`a`$ term is independent of $`s`$ once $`s\ge a`$,
since the integral polynomial $`Q(x+\mu)-n`$ reduces modulo
$`p^a`$. The series is absolutely convergent for $`r_p>2`$, so
its limit is the local density. Separating its trivial term yields

```math
 0\le\alpha_p(\mu,n)
 \le1+(1-p^{-1})
       \frac{p^{1-r_p/2}}{1-p^{1-r_p/2}}
 \le\frac1{1-p^{1-(R-\ell)/2}}.
 \tag{G6}
```

The same estimates show absolute convergence of the Euler product
because $`R-\ell>4`$. Equations (G2) and (G6) prove the explicit bound

```math
 0\le e_T(\mu,n)
 \le
 \frac{(2\pi)^{R/2}}{\Gamma(R/2)\sqrt{|A|}}
       n^{R/2-1}\zeta\bigl((R-\ell)/2-1\bigr).
 \tag{G7}
```

There is no restriction to unramified primes, integral $`n`$ or the
zero discriminant component in this estimate.

## Application to the direct input and the remaining pairing

For the [first-bracket construction](rankin-cohen-auxiliary.md#the-full-reciprocal-lattice-and-the-direct-input)
take $`T=P_E`$, of rank $`R=14d-6q\ge8d`$. Its discriminant module
is that of $`L_E^-`$, hence $`\ell\le2d`$. The preceding estimate
gives, for every positive admissible index and every component,

```math
 e_{P_E}(\mu,n)
 \le
 \frac{(2\pi)^{R/2}}{\Gamma(R/2)\sqrt{|A_E|}}
     n^{R/2-1}\zeta(3d-1).
 \tag{G8}
```

The substitution $`g=\mathcal E_{P_E}/\Delta^d`$ preserves the
direct proof: $`g`$ has nonnegative rational coefficients with a
common denominator, depth $`d`$ and leading coefficient $`1`$.
It is already $`O(A_E)`$-invariant. After denominator clearing,
the first-bracket sign argument, fixed collar and normalized linking
inequality hold unchanged. The leading normalization changes $`h_E`$
to $`1`$. For the
[scalar Salem second bracket](rankin-cohen-auxiliary.md#a-second-bracket-retains-the-scalar-salem-case),
one must instead genus-average its actual padded positive lattice
of rank $`22d-6`$; the general estimate (G7) applies to that lattice
as well, and preserves its required weight. One does not substitute
the unpadded rank-$`(14d-6)`$ lattice into the second bracket.
No integral modular input is asserted after dividing by the leading
coefficient.

For reference, the determinant factor in (G8) has an exact matching
Poisson identity. At a Cartan point $`Z`$, let $`Q_Z`$ be the positive
majorant on the original $`L_E`$ and write

```math
 \Theta_L^Z(y)=\sum_{x\in L}e^{-2\pi y Q_Z(x)}.
```

The majorant bilinear form has determinant
$`|\det L_E|=|A_E|`$. Its Euclidean dual lattice is the Cartan
involution applied to $`L_E^\vee`$, which has the same majorant theta
series. Consequently

```math
 \frac1{\sqrt{|A_E|}}\Theta_{L_E^\vee}^Z(y)
       =y^{-d}\Theta_{L_E}^Z(1/y).
 \tag{G9}
```

For a nonzero integral $`x\in O_E`$, the reciprocal Cartan weights
have product $`1`$. Arithmetic–geometric mean over all $`2d`$
embeddings gives

```math
 Q_Z(x)\ge d\,|N_{E/\mathbb Q}x|^{1/d}\ge d.
 \tag{G10}
```

These identities specify a possible determinant cancellation when
coefficient estimates are paired with physical dual-lattice theta
kernels. They do not justify separating the signed Rankin–Cohen
terms, interchanging a polar modular integral with an Eisenstein
sum, or dropping regularization boundaries. The factor
$`\Delta^{-d}`$ grows at rational cusps; the actual lift retains
polynomial factors, index constraints and signed subtraction.
A uniform upper estimate for the normalized boundary period has
not been deduced from (G7)–(G10).

## Review and verification

**Written review (2026-11-30).** The coordinating and independent
mathematical reviewers passed the complete off-file proof and
primary-source comparison. Both reviewers then independently reread the final repository proof,
dependency links and README summary and passed them. The reviews covered the normalized genus average,
Bruinier–Kuss coefficient convention, unimodular local splitting,
dyadic Gauss sum, conductor-zero term, convergent local/product
bounds, Poisson determinant factor and Cartan arithmetic–geometric
mean. They also checked the distinct positive-lattice ranks for the
first and scalar second brackets. The Siegel–Weil and Bruinier–Kuss
formulas are classical dependencies; no newness is claimed for them.
This is a symbolic written argument. No numerical test, Lean
verification or uniform analytic upper bound is claimed.
