# The Gaussian shell has a uniform Haar mean on each arithmetic component

This supporting note identifies the controlled density product with the
exact Haar probability mean of the positive Gaussian shell. It applies
in every reciprocal signature in degree at least six, on the physical
lattice's own real arithmetic quotient and its finite covers, without
a genus-number factor. The proof specializes classical Siegel–Weil
and spinor-genus arguments. It does not replace the periodic Cartan
probability by Haar measure. A prime-root test at the end rules out
a uniform purely multiplicative comparison on all raw reciprocal
inputs; an additive discrepancy estimate or a justified restriction
to the least-degree core remains necessary. No Mahler gap or novelty
claim is made.

## 1. The shell and the exact mean

Keep the notation from the
[Gaussian-shell construction](null-free-shell.md#1-the-norm-shell-and-a-selector-with-prescribed-jets):
$`E=\mathbb Q(\alpha)`$, $`F=\mathbb Q(\alpha+\alpha^{-1})`$,
$`\iota(\alpha)=\alpha^{-1}`$, and

```math
 Q(x)=\mathop{\mathrm{Tr}}_{F/\mathbb Q}(x\iota x),
 \qquad B(x,y)=\mathop{\mathrm{Tr}}_{E/\mathbb Q}(x\iota y).
```

Assume $`n=2d\ge6`$. Put $`V=(E,Q)`$, $`L=O_E`$,
$`D=|\mathop{\mathrm{disc}}E|`$ and $`H=O(V)`$. The real
signature is $`(p,q)`$, with $`p\ge d\ge3`$, $`q\ge1`$
and $`p+q=2d`$. Set

```math
 K_f=\prod_\ell O(L\otimes\mathbb Z_\ell),
 \qquad X_{\rm gen}=H(\mathbb Q)\backslash H(\mathbb A)/K_f.
```

Equip this space with the invariant probability induced from total
volume one on $`[H]=H(\mathbb Q)\backslash H(\mathbb A)`$.
All real connected components and every finite-adelic genus component
are included initially. At the real base point choose coordinates
$`Q(x)=|x_+|^2-|x_-|^2`$. For $`h=(h_\infty,h_f)`$ define

```math
 \mathcal C_d(h)=\frac12
 \sum_{\substack{x\in V(\mathbb Q)\\Q(x)=d}}
 \mathbf1_{\widehat L}(h_f^{-1}x)
 \exp\!\left(-2d|\pi_-h_\infty^{-1}x|^2\right).
 \tag{SW1}
```

This is left $`H(\mathbb Q)`$-invariant and right $`K_f`$-invariant.
It is nonnegative and finite everywhere: it is $`e^{d^2}/2`$ times
a subseries of a convergent positive-definite Gaussian theta series
on a lattice. For any probability law $`\lambda`$ on $`H(\mathbb R)`$,
put $`\mathcal C_{d,\lambda}(h)=\int\mathcal C_d(hu)\,d\lambda(u)`$.
The full-genus identity is

```math
 \int_{X_{\rm gen}}\mathcal C_{d,\lambda}(h)\,dh
   =\mathcal V_{p,q}(E)\prod_\ell\beta_\ell(d)=:I.
 \tag{SW2}
```

Here $`\mathcal V`$ and $`\beta_\ell`$ are exactly
[(C1)](null-free-shell.md#6-a-uniform-continuum-level-volume-in-every-signature)
and [(LD1)](null-free-shell.md#7-local-representation-densities-add-only-a-polynomial-factor),
including the oriented factor $`1/2`$ and the covolume
$`c_Z=\sqrt D/2^d`$. Sections 4–6 prove that (SW2) also holds
for the conditional probability on every real arithmetic component
and every finite cover, including the quotient used for the Cartan
construction.

Consequently [(LD10)](null-free-shell.md#charging-low-rank-primes-to-the-discriminant)
gives, whenever $`M(P)\le B_0`$,

```math
 \frac{\sqrt d\,\nu}{\omega}\,I
 \le
 \frac{60e^{35}}{\pi^2\sqrt{2\pi}}B_0^{6\theta}
 \frac{d^3(2d)^{4\theta}\rho^d}{\sqrt{2d-1}},
 \qquad
 \theta=\frac{\log2}{\log3},\quad
 \rho=\frac{2\pi e}{21.8}<1.
```

The velocity $`\nu`$ and relative torsion order $`\omega`$ have
their [existing definitions](relative-unit-logarithms.md#velocity-normalization-and-the-prime-root-test).
This bound is uniform in field, degree and signature and decays
exponentially with degree. The law $`\lambda`$ may be the same
one-root Gaussian as in the Cartan comparison; no subgroup invariance
of that law is assumed.

## 2. The classical formula and the nonzero coefficient

Use the convergent Siegel–Weil formula over $`\mathbb Q`$ for
$`\mathrm{Sp}_2`$ and $`H=O(V)`$.
[Kudla, *Some extensions of the Siegel–Weil formula*, author version
of January 7, 2002](https://www.math.toronto.edu/~skudla/kyoto.pdf),
§I.2, printed pp. 3–4, normalizes the orthogonal measure to volume
one. Section I.4, printed p. 6, states $`E(g,s_0,\Phi)=I(g;\varphi)`$
when $`m>2r+2`$, where $`m=\dim V`$ and $`r`$ is the
symplectic genus. Here $`r=1`$, $`m=2d\ge6`$ and
$`s_0=d-1>1`$, so both the theta integral and the Eisenstein
series converge absolutely. The rational Witt index is at most
$`d`$, and hence $`m-\mathop{\mathrm{WittIndex}}\ge d>2`$
also satisfies the separate theta convergence criterion. No
regularization or boundary-case formula is used.

The source uses $`Q(x)=B(x,x)/2`$, as here. We need only a real
Gaussian and its scalar symplectic dilate: evaluate the standard
$`K`$-finite Gaussian $`e^{-2\pi Q_0(x)}`$ at
$`m(\sqrt{d/(2\pi)})`$ to obtain a scalar multiple of
$`e^{-dQ_0(x)}`$. Thus the source's $`K`$-finiteness convention
is respected. General orthogonal-root probabilities are handled
afterward by nonnegative Tonelli and Haar invariance.

Take $`\varphi_f=\mathbf1_{\widehat L}`$ and
$`\varphi_\infty(x)=e^{-dQ_0(x)}`$, where
$`Q_0(x)=|x_+|^2+|x_-|^2`$. For the real unipotent parameter
$`b`$ write

```math
 \Theta(b,h)=\sum_{x\in V(\mathbb Q)}
       \varphi(h^{-1}x)e^{2\pi i bQ(x)}.
```

On the finite support, $`Q(x)\in\mathbb Z`$. The finite
unipotents $`n(\widehat{\mathbb Z})`$ fix $`\varphi_f`$,
so the integral over $`[0,1]`$ is the full adelic Fourier
coefficient. The coefficient at $`d`$ is therefore

```math
 \begin{aligned}
 \int_0^1\Theta(b,h)e^{-2\pi i db}\,db
 &=\sum_{Q(x)=d}\mathbf1_{\widehat L}(h_f^{-1}x)
                         e^{-dQ_0(h_\infty^{-1}x)}
 \\ &=2e^{-d^2}\mathcal C_d(h).
 \end{aligned}
 \tag{SW3}
```

The positive Gaussian theta value at $`b=0`$ dominates the
integrand. Absolute theta integrability permits Fourier extraction
to commute with the probability integral. The convergent
Siegel–Weil formula identifies the result with the nonzero
coefficient of the genus-one Eisenstein series at $`s_0=d-1`$.

The identity Bruhat cell is independent of $`b`$ and has zero
coefficient at $`d\ne0`$. The other cell unfolds to the product
of local Whittaker integrals

```math
 W_{d,v}(\varphi_v)=\int_{\mathbb Q_v}
       [\omega_v(w n(b))\varphi_v](0)\,\psi_v(-db)\,db.
 \tag{SW4}
```

At $`s_0>1`$ this is the ordinary convergent coefficient; there
is no residue or additional factor two. In the global Weil
normalization, $`\omega(w)`$ is the Fourier transform for the
$`B`$-self-dual measure, up to local Weil-index scalars whose
product is one. Equivalently, this follows from rational
$`w`$-invariance of the theta series by Poisson summation in the
source's §I.2.

## 3. Matching the local measures

At a finite prime $`\ell`$, use the character of conductor
$`\mathbb Z_\ell`$ and additive Haar mass
$`\mathop{\mathrm{vol}}(\mathbb Z_\ell)=1`$. The
$`B`$-self-dual vector measure has

```math
 \mathop{\mathrm{vol}}(L\otimes\mathbb Z_\ell)
     =|\det B|_\ell^{1/2}=\ell^{-v_\ell(D)/2}.
```

Truncating (SW4) to $`\ell^{-s}\mathbb Z_\ell`$ gives,
apart from the local Weil scalar,

```math
 \begin{aligned}
 &\ell^s\mathop{\mathrm{vol}}
       \{x\in L_\ell:Q(x)-d\in\ell^s\mathbb Z_\ell\}
 \\ &\qquad=
 \mathop{\mathrm{vol}}(L_\ell)\ell^{-s(n-1)}
       \#\{x\bmod\ell^s L_\ell:Q(x)\equiv d\pmod{\ell^s}\}.
 \end{aligned}
```

Its limit is $`\mathop{\mathrm{vol}}(L_\ell)\beta_\ell(d)`$.
This is the exact stabilized density of (LD1)–(LD6).

At infinity the matrix of $`B`$ in these coordinates is
$`2\mathop{\mathrm{diag}}(I_p,-I_q)`$, so its self-dual vector
measure is $`2^d\,dx`$. Fourier inversion of the Gaussian's
pushforward under $`Q`$ gives the local coefficient, apart from
the local Weil scalar, as

```math
 2^d\int\delta(Q(x)-d)e^{-dQ_0(x)}\,dx
 =2^de^{-d^2}\int\delta(Q(x)-d)e^{-2d|x_-|^2}\,dx.
 \tag{SW5}
```

This is ordinary Fourier inversion: the real quadratic Gaussian
transform is $`O((1+|b|)^{-d})`$, hence integrable, and its
pushforward density is smooth near the nonzero level $`d`$.
The coarea convention is $`dS/|\nabla Q|`$, as in (C1).

The finite vector volumes have product $`D^{-1/2}`$. Multiplying
(SW5), the finite densities and the global Weil scalar gives

```math
 2e^{-d^2}\mathcal V_{p,q}(E)\prod_\ell\beta_\ell(d),
 \tag{SW6}
```

because $`c_Z=\sqrt D/2^d`$ and $`\mathcal V`$ includes
the oriented factor $`1/2`$. Comparison with (SW3) proves (SW2)
for the unaveraged shell. Tonelli and right Haar invariance prove
it for every probability law $`\lambda`$, with the same finite mean.

## 4. Characters of the real genus components

For each finite-adelic $`H(\mathbb R)`$-component $`X_c`$
of $`X_{\rm gen}`$, let $`m_c`$ be its conditional Haar
probability. We will prove

```math
 m_c(\mathcal C_d)=I,
 \qquad m_c(\mathcal C_{d,\lambda})=I.
 \tag{EC1}
```

Let $`H'(\mathbb A)`$ be the image of
$`\mathrm{Spin}(V)(\mathbb A)`$ in $`H(\mathbb A)`$.
Locally it is the joint kernel of determinant and spinor norm.
The adelic joint kernel is the same image: local lifts exist, and
at almost every prime they can be chosen integral. Thus the quotient
by $`H'(\mathbb A)`$ is abelian. Set

```math
 S=H(\mathbb Q)H(\mathbb R)H'(\mathbb A)K_f,
 \qquad \mathcal G=H(\mathbb A)/S.
 \tag{EC2}
```

The product $`S`$ is normal because its image modulo $`H'`$
is a product of subgroup images in an abelian group. Strong
approximation for the spin group away from the real place gives

```math
 S=H(\mathbb Q)H(\mathbb R)K_f.
 \tag{EC3}
```

Indeed rational spin elements are dense in the finite adelic spin
group. They match any finite spin element modulo the open preimage
of $`K_f`$; the real discrepancy belongs to $`H(\mathbb R)`$.
The space is indefinite and $`n\ge6`$, so its spin group is
absolutely almost simple and satisfies this strong-approximation
hypothesis. The group $`\mathcal G`$ is finite by finiteness
of the genus. By (EC3), its fibers are precisely the finite-adelic
real components of $`X_{\rm gen}`$.

These classical strong-approximation and genus statements are given
in [Schulze-Pillot, *Lecture Notes on Quadratic Forms and their
Arithmetic*](https://www.math.uni-sb.de/ag/schulze/rsp_lecturenotes_quadraticforms.pdf),
Theorem 9.15, Remark 9.16, Corollary 9.17 and Theorems 9.18 and 9.21,
printed pp. 127–130.

The pushforward of probability Haar measure to $`\mathcal G`$
is uniform. Before quotienting by $`K_f`$, right translation on
$`[H]`$ carries any fiber to any other and preserves measure.
Thus every $`X_c`$ has mass $`1/h`$, where $`h=|\mathcal G|`$.
This is the full-orthogonal-group version of the equal-spinor-genus
mass argument in [Gritsenko–Hulek–Sankaran, *The Hirzebruch–Mumford
volume for the orthogonal group and applications*, Documenta
Mathematica 12 (2007)](https://ems.press/content/serial-article-files/26000),
printed p. 224. That page also records equality of representation
weights among spinor genera.

Every $`\chi\in\widehat{\mathcal G}`$ lifts to a continuous
unitary character of $`H(\mathbb A)`$, trivial on
$`H(\mathbb Q)`$, $`H(\mathbb R)`$, $`H'(\mathbb A)`$ and
$`K_f`$. If it is nontrivial, some finite local restriction
$`\chi_\ell`$ is nontrivial.

## 5. The norm stabilizer kills nontrivial component characters

Choose $`x_0=1`$, so $`Q(x_0)=d`$. Its orthogonal complement
$`W=x_0^\perp`$ is nondegenerate of dimension $`n-1\ge5`$
and real signature $`(p-1,q)`$, hence indefinite. At every finite
prime $`\ell`$, it is isotropic because the $`u`$-invariant
of $`\mathbb Q_\ell`$ is four. Its hyperbolic plane represents
every nonzero scalar. Therefore $`H_x=O(W)`$, embedded by fixing
$`x_0`$, has full determinant/spinor-norm image:

```math
 (\det,\vartheta)(H_x(\mathbb Q_\ell))
       =\{1,-1\}\times
          \mathbb Q_\ell^\times/(\mathbb Q_\ell^\times)^2.
 \tag{EC4}
```

We use the extension to $`O`$ given by
$`\vartheta(r_v)=Q(v)`$ for a reflection. A reflection of norm
$`a`$ has image $`(-1,a)`$; its product with a norm-one
reflection has image $`(1,a)`$. This agrees with the $`SO`$
spinor norm in Schulze-Pillot's Lemma 9.10; the extension is
discussed in Remark 9.11. The local universality and
spinor-surjectivity statements also appear in Lemma 9.22.

Since $`\chi_\ell`$ factors through this joint image, a
nontrivial local character restricts nontrivially to
$`H_x(\mathbb Q_\ell)`$. Thus any nontrivial
$`\chi\in\widehat{\mathcal G}`$ restricts nontrivially to
$`H_x(\mathbb A)`$. Consider

```math
 I_\chi=\int_{[H]}\mathcal C_d(h)\chi(h)\,dh.
 \tag{EC5}
```

Its absolute integrability follows from (SW2). Witt extension makes
$`H(\mathbb Q)`$ transitive on rational vectors of norm $`d`$.
Unfold the shell sum to $`H_x(\mathbb Q)\backslash H(\mathbb A)`$
and disintegrate over $`H_x(\mathbb A)\backslash H(\mathbb A)`$.
The shell test function is constant on the left $`H_x(\mathbb A)`$
fibers, whereas $`\chi(\ell h)=\chi(\ell)\chi(h)`$.
The inner factor is the character integral on
$`H_x(\mathbb Q)\backslash H_x(\mathbb A)`$. This quotient
has finite Haar volume. Right-translation invariance makes its
nontrivial character integral zero. All interchanges are dominated
by the untwisted absolute integral. Hence

```math
 I_\chi=0\qquad(1\ne\chi\in\widehat{\mathcal G}).
 \tag{EC6}
```

Character orthogonality gives

```math
 \int_{X_c}\mathcal C_d(h)\,dh=\frac Ih,
 \qquad \mathop{\mathrm{mass}}(X_c)=\frac1h.
 \tag{EC7}
```

Their ratio proves the first equality of (EC1). Right real translation
preserves $`X_c`$ and its conditional Haar probability. Tonelli
therefore proves the second equality for every law $`\lambda`$.

## 6. Connected real quotients and finite covers

The unaveraged kernel is right invariant under
$`K_\infty=O(p)\times O(q)`$. This compact subgroup meets all
four connected components of $`H(\mathbb R)`$. Its right
action permutes transitively the connected real components of each
$`X_c`$ and preserves both kernel and measure. Thus the normalized
unaveraged mean on each connected component is $`I`$. Right
translation by any real $`u`$ takes one component to another and
preserves Haar measure, so the averaged kernel also has mean $`I`$
on each connected component.

The physical kernel pulls back from the full integral orthogonal
quotient to every finite-index arithmetic subgroup used for the
[periodic Cartan probability](cartan-dynamics-interface.md#an-invariant-measure-retaining-compact-holonomy).
A finite cover preserves normalized Haar integrals of a pulled-back
function. Hence (EC1) applies to that exact real arithmetic quotient,
without a genus-number or covering-index loss. This is a mean
identity, not a pointwise lattice bound or a replacement of the
singular Cartan probability $`\mu`$ by Haar probability.

## 7. A multiplicative comparison fails on general reciprocal inputs

Fix a monic irreducible reciprocal unit polynomial $`P_0`$ with
$`M(P_0)>1`$, and put $`L_0=\log M(P_0)`$. The
[prime-root argument (N5)–(N7)](relative-unit-logarithms.md#velocity-normalization-and-the-prime-root-test)
gives infinitely many primes $`\ell`$ for which
$`P_\ell(z)=P_0(z^\ell)`$ is irreducible. Its degree tends to
infinity while $`M(P_\ell)=M(P_0)`$. These inputs need not be
least-degree cores and are not asserted to be Salem inputs.

Let $`F_\ell`$ be the same-one-root Gaussian count for each input,
normalized by $`\sqrt{d_\ell}\nu_\ell/\omega_\ell`$. The
[balanced-window inequality (Z11)](null-free-shell.md#4-the-retained-full-signature-unit-lower-bound)
gives

```math
 \mu_\ell(F_\ell)
   \ge\frac{p_0e^{-1/32}}{32L_0}>0,
 \qquad p_0=\mathbb P(|N(0,1)|\le1/32).
 \tag{SW7}
```

By (SW2), (EC1) and (LD10), on the corresponding real arithmetic
component with Haar probability $`m_\ell`$,

```math
 \int F_\ell\,dm_\ell\longrightarrow0
 \quad\text{exponentially with degree}.
 \tag{SW8}
```

Consequently no finite absolute constant $`A`$ can satisfy
$`\mu(F)\le A\int F\,dm`$ for all raw reciprocal inputs
and these designated one-root operators.

This does not rule out an absolute uniform upper bound for
$`\mu(F)`$, a transfer with an additive bounded error, or a
multiplicative comparison under an explicitly narrower least-degree-core
hypothesis. Even exact component Haar means do not complete the
orbit estimate. A uniform arithmetic or dynamical discrepancy bound
remains necessary; no regulator bound or Mahler gap is obtained here.

## Review and verification

**Written review (2026-11-30).** The coordinating and independent
mathematical reviewers passed the final actual repository proof of
(SW1)–(SW8) and (EC1)–(EC7), with actual primary-source checks of
Kudla's probability normalization and stable range, Schulze-Pillot's
spinor and strong-approximation statements, and the equal-mass argument
of Gritsenko–Hulek–Sankaran. They checked the determinant and oriented
factors, every real component and finite cover, and the prime-root
stress test. Both also checked the final README summary, the linked
continuation of the density bound and the corrected dependency anchors.
This is a symbolic written argument; no numerical test, Lean
verification or uniform Cartan upper bound is claimed.
