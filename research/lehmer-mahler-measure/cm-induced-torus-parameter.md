# The D4 parameter behind the odd norm-one character

This note gives a parameter calculation for the Salem source in [the odd-twisted KM note](odd-twisted-km-period.md). It identifies an explicit two-dimensional Artin representation induced both from the Salem field and from a CM field. It proves the adjoint factorization and a finite-conductor budget. It does not identify the principal KM period with a normalized automorphic eigenform, compute the character-weighted packet normalization, or bound a Petersson norm or diagonal restriction.

## 1. The splitting field and its two inductions

Let $`P`$ be the minimal polynomial of a Salem number $`\alpha`$ of degree $`2d\ge4`$. Put

```math
F=\mathbb Q(\alpha+\alpha^{-1}),\qquad
E=\mathbb Q(\alpha),\qquad
c=\alpha-\alpha^{-1},\qquad
D=c^2\in O_F,\qquad K=F(i).
\tag{DC1}
```

The real embeddings of $`F`$ give $`D`$ one positive value and $`d-1`$ negative values. Thus neither $`D`$ nor $`-D`$ is a square in the totally real field $`F`$. Also $`D`$ is not a square in $`K`$: if $`(a+bi)^2=D`$ with $`a,b\in F`$, its imaginary coefficient gives $`ab=0`$, contrary to these two exclusions.

Choose $`t`$ with $`t^2=c`$, and set $`L=K(t)`$. Since $`i\in K`$, the polynomial $`X^4-D`$ splits over $`K(t)`$. Its Galois group over $`K`$ is a subgroup of the group of fourth roots of unity acting on $`t`$. If its degree were at most two, $`t^2`$ would be in $`K`$, making $`D`$ a square there. Consequently $`[L:K]=4`$ and $`[L:F]=8`$.

The automorphisms

```math
r(t)=it,\quad r(i)=i,\qquad
s(t)=t,\quad s(i)=-i
```

are well defined. For the second one, $`[F(t):F]=4`$ and $`F(t)\cap K=F`$, so the nontrivial automorphism of $`K/F`$ extends while fixing $`F(t)`$. They satisfy

```math
G=\mathop{\mathrm{Gal}}(L/F)
 =\langle r,s:r^4=s^2=1,\ srs=r^{-1}\rangle,
\qquad
\mathop{\mathrm{Gal}}(L/E)=H=\langle r^2,s\rangle.
\tag{DC2}
```

In particular $`G`$ is the dihedral group of order eight, $`L/K`$ is cyclic quartic, and $`E=F(t^2)`$ is the original Salem quadratic extension.

Let $`\psi=\psi_c`$ be the quadratic character of $`E`$ belonging to $`E(\sqrt c)/E=F(t)/E`$. In the quotient $`H`$ it is given by

```math
\psi(r^2)=-1,\qquad \psi(s)=1.
```

Here and below class field theory identifies finite-order Hecke characters with their one-dimensional Galois representations; replacing Artin reciprocity by its inverse merely replaces a quartic character by its inverse.

The induced representation $`\rho=\mathop{\mathrm{Ind}}_H^G\psi`$ has a model

```math
\rho(r)=
\begin{pmatrix}0&-1\\1&0\end{pmatrix},
\qquad
\rho(s)=
\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
\tag{DC3}
```

Its restriction to $`\langle r\rangle`$ is the sum of the characters taking $`r`$ to $`i`$ and $`-i`$. Neither of those lines is fixed by $`s`$, so $`\rho`$ is irreducible. If $`\lambda`$ is the quartic character of $`K`$ defined by $`\lambda(r)=i`$ on $`\mathop{\mathrm{Gal}}(L/K)`$, then

```math
\rho
 \simeq\mathop{\mathrm{Ind}}_{E/F}\psi_c
 \simeq\mathop{\mathrm{Ind}}_{K/F}\lambda,
\qquad
\lambda^{\iota_K}=\lambda^{-1}.
\tag{DC4}
```

Here $`\iota_K`$ is the nontrivial automorphism of $`K/F`$. These are equalities of Artin representations, including all ramified local factors. The field $`K=F(i)`$ is CM. Since $`\lambda`$ has order four, it differs from its conjugate; the right side is the parameter one would use for the corresponding CM-induced cuspidal automorphic representation. No automorphic-induction theorem or normalization of that representation is used in the statements proved here.

## 2. The determinant, adjoint and exact L-factors

Write $`\eta=\eta_{E/F}`$ and $`\delta=\eta_{K/F}=\chi_{-1,F}`$. Their values on the displayed generators are

```math
\eta(r)=-1,\quad\eta(s)=1,\qquad
\delta(r)=1,\quad\delta(s)=-1.
```

Equation DC3 gives $`\det\rho=\delta`$. On the three-dimensional trace-zero endomorphism space, the matrices

```math
\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
\begin{pmatrix}0&1\\1&0\end{pmatrix}
```

transform by $`\delta,\eta,\eta\delta`$, respectively. Therefore

```math
\mathop{\mathrm{Ad}}\rho
 =\eta\oplus\delta\oplus\eta\delta,
\qquad
L_{\rm fin}(s,\mathop{\mathrm{Ad}}\rho)
 =L_{\rm fin}(s,\eta)
  L_{\rm fin}(s,\delta)
  L_{\rm fin}(s,\eta\delta).
\tag{DC5}
```

All three characters are nontrivial and distinct, because the three quadratic subfields are $`F(\sqrt D)`$, $`F(i)`$ and $`F(\sqrt{-D})`$. Thus DC5 does not conceal a zeta factor.

The determinant is odd at every real place. Every real complex-conjugation matrix in $`\rho`$ consequently has eigenvalues $`1,-1`$. Among the three adjoint characters exactly one is even and two are odd at each real place: at the primary place $`\eta`$ is even, and at every other place $`\eta\delta`$ is even. With

```math
\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2),\qquad
\Gamma_{\mathbb C}(s)=2(2\pi)^{-s}\Gamma(s),
```

the archimedean factors are exactly

```math
L_\infty(s,\rho)=\Gamma_{\mathbb C}(s)^d,\qquad
L_\infty(s,\mathop{\mathrm{Ad}}\rho)
 =\bigl(\Gamma_{\mathbb R}(s)
        \Gamma_{\mathbb R}(s+1)^2\bigr)^d.
\tag{DC6}
```

Consequently, completion by these gamma factors, without conductor or discriminant powers, retains the product identity DC5. At $`s=1`$ its archimedean factor is $`\pi^{-2d}`$. Any completed analytic-conductor convention must still insert its stated arithmetic powers; DC6 does not remove them.

## 3. The character on the norm-one torus and the extension ambiguity

Let $`T=\ker(N_{E/F}:E^\times\to F^\times)`$ and $`\chi=\psi_c|_{T(\mathbb A_F)}`$, as in the saved odd-KM construction. The nontrivial automorphism $`\iota`$ of $`E/F`$ sends $`c`$ to $`-c`$. Bilinearity of the quadratic Hilbert symbol gives

```math
\psi_c^\iota=\psi_{-c}
 =\psi_c\,\psi_{-1,E},\qquad
\psi_c/\psi_c^\iota=\psi_{-1,E}
 =\delta\circ N_{E/F}.
\tag{DC7}
```

The last character is nontrivial, since $`E`$ has a real embedding and hence does not contain $`i`$. This also proves the irreducibility criterion for the left induction in DC4 directly. On $`F`$ ideles, norm compatibility and $`N_{E/F}c=-D`$ give $`\psi_c|_{\mathbb A_F^\times}=\chi_{-D,F}=\eta\delta`$, consistent with $`\det\rho=\eta\,\psi_c|_{\mathbb A_F^\times}=\delta`$.

There are two different uses of a character of $`E`$ here. The direct extension $`\psi_c`$ restricts to $`\chi`$ on $`T`$. In contrast, pulling $`\chi`$ back under the Hilbert–90 parametrization gives

```math
\chi(y/\iota y)=\psi_{-1,E}(y)
              =\delta(N_{E/F}y).
\tag{DC8}
```

That pullback is $`\iota`$-invariant. Its induction is the reducible representation $`\delta\oplus\delta\eta`$, not the irreducible $`\rho`$ of DC4. Thus a theta/SL2 comparison cannot interchange the direct extension with the Hilbert–90 pullback.

For a global scalar $`a\in F^\times`$, let $`\epsilon_a=\chi_{a,F}`$. The norm compatibility of the Hilbert symbol gives

```math
\psi_{ac}=\psi_c(\epsilon_a\circ N_{E/F}),\qquad
\psi_{ac}|_T=\chi,\qquad
\mathop{\mathrm{Ind}}_{E/F}\psi_{ac}
 =\rho\otimes\epsilon_a.
\tag{DC9}
```

In particular the determinant and adjoint in DC5 remain unchanged, although the finite conductor of the chosen two-dimensional extension can change. The independently chosen local scalars in [CT4–CT7](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector) need not be values of one global $`a`$ and are not asserted to define a new global Hecke character. They specify an actual Schwartz vector for the same restricted torus character.

## 4. A finite-conductor budget

Let $`\mathfrak f_\rho,\mathfrak f_\psi,\mathfrak f_\lambda`$ denote finite Artin conductor ideals, over $`F,E,K`$ respectively. The induction formula for a one-dimensional character gives

```math
\mathfrak f_\rho
 =\mathfrak d_{E/F}\,N_{E/F}(\mathfrak f_\psi)
 =\mathfrak d_{K/F}\,N_{K/F}(\mathfrak f_\lambda).
\tag{DC10}
```

The exact local formula is [Brumer–Kramer, *The conductor of an abelian variety*, Compositio Mathematica 92 (1994), printed p230, equation (2.5)](https://www.numdam.org/item/CM_1994__92_2_227_0.pdf): the induced conductor exponent is the original exponent multiplied by the residue degree, plus the discriminant exponent times the dimension. Applying it at every finite place gives DC10, including split places. The equation on the actual printed page was visually read; the rest of that paper is not needed.

Since $`c\in O_E`$, the quadratic order $`O_E[\sqrt c]`$ has discriminant $`4cO_E`$. The quadratic conductor-discriminant identity gives $`\mathfrak f_\psi=\mathfrak d_{E(\sqrt c)/E}\mid4cO_E`$. Likewise the order $`O_F[\alpha]`$ has discriminant $`c^2O_F`$, so $`\mathfrak d_{E/F}\mid c^2O_F`$. These are the same order-discriminant inputs already proved and sourced in [CT13](odd-twisted-km-period.md#3-finite-norms-and-conductor-budgets).

Set $`R_P=|P(1)P(-1)|=|N_{E/\mathbb Q}c|`$. Taking norms in DC10 yields

```math
N_F\mathfrak f_\rho
 =N_F\mathfrak d_{E/F}\,N_E\mathfrak f_\psi
 \le 16^d R_P^2.
\tag{DC11}
```

In particular the finite norm of the CM quartic conductor is at most the right side divided by $`N_F\mathfrak d_{K/F}`$. This is a bound for the specific global extension $`\psi_c`$, not an identification of its conductor with the intrinsic local Schwartz modulus from CT5.

The [endpoint-energy bound UE6](odd-twisted-km-period.md#6-a-subexponential-endpoint-factor), with $`n=2d`$ and $`m=\log M(P)`$, gives the explicit consequence

```math
\log N_F\mathfrak f_\rho
\le
d\log16+4m+8
 +4\sqrt{n(\log n+2m+2)(\log n+2/n)}.
\tag{DC12}
```

At a fixed Mahler ceiling, this is $`16^d\exp(O_M(\sqrt d\log d))`$. The absolute analytic conductor of a degree-two representation over $`F`$ also contains $`D_F^2`$ and the archimedean factor; DC11–DC12 bound only its relative finite conductor. The displayed dyadic exponential has not been removed.

## 5. The exact remaining identification and norm tasks

The principal positive-component form in the saved KM note has first coefficient $`2/L_*`$. None of DC1–DC12 changes its normalization or proves that it is an eigenform. A comparison with a single toric theta representation must first use the actual global character-weighted cycle, its positive-component class set and its probability or unnormalized measure. In particular the new index-two compact kernel cannot be replaced by the old wide packet without tracking its two positive classes over each old class.

Even after an automorphic realization of $`\rho`$ is fixed, equality with the chosen finite vector and the parallel-weight-one Hilbert theta form would need to be proved. A diagonal restriction to the weight-$`d`$ modular form then has its own norm problem. The adjoint factorization DC5 is useful input for that calculation, but is not itself a Petersson norm formula or a restriction estimate. The Hilbert–90 warning DC8 and the quadratic-twist ambiguity DC9 apply before such a comparison.

The algebraic D4 construction works more generally whenever $`-1`$ is nonsquare in a characteristic-zero field and $`D\notin F^{\times2}\cup(-F^{\times2})`$. The CM field, the totally odd archimedean calculation and the present holomorphic Salem source use the totally real, mixed-signature setting above. No extension to every reciprocal signature or Mahler gap is asserted.

The coordinating and three-flow researchers independently read the complete DC1–DC12 proof and its saved CT/UE dependencies. Both passed the mathematical and source review, including an actual visual reading of Brumer–Kramer, printed p230, equation (2.5). No paper-wide source audit or numerical test is claimed. The coordinating and three-flow researchers then read the entire saved proof and both navigation changes. Both passed the final saved-file mathematical and navigation review. No Lean verification is claimed.
