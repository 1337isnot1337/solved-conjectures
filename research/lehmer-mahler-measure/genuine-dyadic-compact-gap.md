# Genuine dyadic compact characters and zero-vector gaps

The integral dyadic compact bound extends to genuine Weil actions: for quadratic level dividing $`2^a`$, $`a\ge3`$, every positive zero-vector coefficient eigenvalue is at least $`2^{-32768a}`$. Two integral factors, independently honest or genuine, also have a mixed zero/Fourier gap with an explicit absolute constant. Exact kernels and all source multiplicities are retained.

The proof constructs the cover conventions, a normal congruence splitting and the actual zero-line characters before extending [DT/DL](dyadic-integral-compact-gap.md) and the [honest mixed comparison](dyadic-honest-mixed-frame-gap.md). The [odd-indicator continuation](complete-dyadic-rallis-gap.md) supplies the remaining three-line factor in the general [DA complement](dyadic-rallis-anchor.md#3-any-dyadic-layer-of-rank-at-least-nine).

Hermitian products are linear in the first slot. Compact coefficient operators use probability Haar on the full indicated cover:

```math
\mathcal G_D(R)
 =\int_{\widetilde K}\langle\rho(k)e,e\rangle R(k)\,dk.
```

The central kernel is included in that probability; no additional factor of two is attached to an induced index or orbit average.

## 1. The cover and a transpose anti-involution

Let $`F=\mathbb Q_2`$, choose $`\psi`$ of conductor $`\mathbb Z_2`$, and use the twofold metaplectic cover $`\mathrm{Mp}_2(F)`$ with central kernel $`\{1,z\}`$. Here $`z`$ acts by minus the identity in the rank-one Weil representation. Let $`\widetilde K`$ be the inverse image of $`K=\mathrm{SL}_2(\mathbb Z_2)`$. Use the canonical upper-unipotent lifts, one standard lift $`\widetilde w`$ of $`w=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)`$, and the lower lifts

```math
\widetilde{\bar n}(t)
 =\widetilde w\,\widetilde n(-t)\,\widetilde w^{-1}.
```

They form the canonical lower-unipotent homomorphism. The general-field generator formulas are [Kudla, *Notes on the Local Theta Correspondence* (1996)](https://www.math.utoronto.ca/skudla/castle.pdf), II.4, printed pages 38--39. The cover and its intertwining identity are I.1, pages 3--4; the Weil-index identities are I.4, pages 17--18.

Take the full rank-one Schrödinger space for $`Q_0(x)=x^2`$, with self-dual measure for $`B_0(x,y)=2xy`$. Against the bilinear pairing
$`(f,h)_{\mathrm{bil}}=\int f(x)h(x)\,dx`$, both $`\widetilde n(t)`$ and $`\widetilde w`$ are symmetric operators: multiplication and the Fourier kernel are symmetric, and scalar Weil factors are unchanged by transpose.

This full rank-one action is faithful on the twofold cover. The intertwining identity says conjugation sends each Heisenberg translation/modulation at $`v`$ to that at $`gv`$. An element acting identically must therefore project to an element fixing every $`v`$, since a nonzero translation or modulation cannot act identically on all Schwartz functions. Its projection is one, and only the identity central lift acts identically.

The upper lifts, $`\widetilde w`$ and $`z`$ generate the cover: their projections generate $`\mathrm{SL}_2(F)`$, and $`z`$ supplies both lifts. Transpose fixes each generator, reverses products and squares to the identity. Faithfulness defines an anti-involution $`\widetilde\Theta`$ projecting to

```math
\Theta\begin{pmatrix}\alpha&\beta\\\gamma&\delta\end{pmatrix}
 =\begin{pmatrix}\delta&\beta\\\gamma&\alpha\end{pmatrix}.
\tag{GG1}
```

Also $`\widetilde w^2`$ is central: its rank-one action is a scalar times reflection, which commutes with both generators. Hence transpose fixes each chosen lower lift, since

```math
\widetilde w^{-1}\widetilde n(-t)\widetilde w
 =\widetilde w\widetilde n(-t)\widetilde w^{-1}.
```

The preimages of $`K`$ and $`I_j=K_0(2^j)`$ are preserved. For every quadratic space $`V`$, the same generator symmetry gives

```math
\omega_V(\widetilde\Theta(g))
 =\omega_V(g)^{\mathrm{transpose}}.
\tag{GG2}
```

The finite quadratic-module basis inherits this bilinear transpose for an even integral lattice. If its real unit zero vector $`e`$ has a character $`\eta`$ under the whole $`\widetilde I_j`$, pairing GG2 against $`e,e`$ proves $`\eta(\widetilde\Theta(i))=\eta(i)`$. This does not require $`\eta`$ to be real; $`\widetilde\Theta(i)`$ belongs to the same character subgroup.

## 2. A normal splitting from a fixed two-dimensional model

For $`Q_0=x^2`$, let $`L_0=\mathbb Z_2`$, with bilinear dual $`\tfrac12\mathbb Z_2`$. Let $`W_0`$ be the span of the normalized indicators of $`L_0`$ and $`\tfrac12+L_0`$, with unit basis $`e_0,e_1`$. Then

```math
\widetilde n(t)|_{W_0}
 =\mathrm{diag}(1,\psi(t/4)),\qquad t\in\mathbb Z_2.
```

Fourier transformation preserves $`W_0`$, so it is $`\widetilde K`$-stable. A diagonal unit preserves both cosets and acts by its scalar Weil character. For $`u\in1+8\mathbb Z_2`$, the unit is a square and its standard diagonal lift $`\widetilde m(u)`$ acts identically. Upper and lower lifts of parameters in $`4\mathbb Z_2`$ also act identically on $`W_0`$.

Let $`H_j=\ker(K\to\mathrm{SL}_2(\mathbb Z/2^j))`$. Every $`h\in H_3`$ has a Gauss decomposition with lower and upper parameters in $`8\mathbb Z_2`$ and diagonal unit in $`1+8\mathbb Z_2`$. The product of these standard lifts acts identically on $`W_0`$. Exactly one lift of $`h`$ does so, since multiplication by $`z`$ negates the action. Denote it by $`s(h)`$.

Products of such lifts still act identically, so uniqueness proves that $`s:H_3\to\widetilde K`$ is a continuous homomorphism. Its image is normal in $`\widetilde K`$, because $`W_0`$ is stable and $`H_3`$ is normal. It is preserved by transpose too. Put $`\widetilde H_j=s(H_j)`$ for $`j\ge3`$. Then

```math
\begin{aligned}
 \widetilde H_j&\text{ is normal in }\widetilde K
   \text{ and maps isomorphically to }H_j,
 \\ |\widetilde K/\widetilde H_j|
   &=2|\mathrm{SL}_2(\mathbb Z/2^j)|.
\end{aligned}\tag{GG3}
```

This is an actual splitting. It does not choose unrelated signs for individual elements.

Let $`M`$ be a quadratic $`\mathbb Z_2`$-lattice with $`Q(M)\subseteq\mathbb Z_2`$ and nondegenerate bilinear form, and let $`D=M^\vee/M`$. Suppose $`2^aq(D)=0`$, $`a\ge3`$. Upper and lower parameters in $`2^a\mathbb Z_2`$ act identically on $`\mathbb C[D]`$. A diagonal unit in $`1+2^a\mathbb Z_2`$ is a square, has trivial Weil scalar and acts trivially on $`D`$: its exponent divides $`2^a`$ by nondegeneracy of the bilinear pairing. The same Gauss decomposition shows that $`\widetilde H_a`$ acts identically. Thus the finite action factors through $`\widetilde K/\widetilde H_a`$, with central sign $`(-1)^{\mathrm{rank}(M)}`$.

## 3. The baseline character and all double-coset compatibilities

The vector $`e_0\in W_0`$ has a character $`\eta_0`$ under $`\widetilde I_3`$. In Gauss coordinates the lower factor acts identically, the upper factor fixes $`e_0`$, and the diagonal acts by a scalar. This genuine character takes values in $`\mu_4`$.

For rank $`m`$ and determinant $`\det(B)`$, the standard diagonal formula is

```math
\chi_V(u,1)=(u,\det(B))_2\,
 \gamma(u,\psi_{\mathrm{half}})^{-m},
```

with Kudla's additive-character convention. For $`V_0`$ the determinant is two. Set $`\epsilon=m\bmod2`$. Dividing by $`\chi_{V_0}^\epsilon`$ and using $`\gamma(u)^2=(-1,u)_2`$ leaves

```math
\kappa(u)=
 \left(u,(-1)^{(m-\epsilon)/2}\det(B)/2^\epsilon\right)_2.
```

This is a real quadratic unit character of conductor dividing eight. The actual zero-line character on $`\widetilde I_a`$ is consequently the restriction of

```math
\eta=\eta_0^\epsilon\kappa,\qquad \epsilon\in\{0,1\},
\tag{GG4}
```

defined on $`\widetilde I_3`$. Evaluate $`\kappa`$ on the upper-left entry of the projection; multiplication changes that entry only by an element of $`8\mathbb Z_2`$, so this is a character on $`I_3`$. Both sides of GG4 agree on the upper, lower and diagonal Gauss factors and on $`z`$. The lower factor in $`\widetilde I_a`$ has parameter divisible by $`2^a`$ and fixes the zero vector. No global-to-local multiplier identification is needed.

Let $`\widetilde F_j^\eta=\mathrm{Ind}_{\widetilde I_j}^{\widetilde K}\eta`$ for $`j\ge3`$. Its dimension is $`N_j=3\cdot2^{j-1}`$; the central kernel lies in the inducing subgroup. Normalized pullback gives the nested embeddings for $`j\ge4`$.

The base double cosets are exactly those counted in [DT1](dyadic-deep-compact-types.md#1-double-cosets-and-multiplicity-freeness): $`1,w`$ and lower $`z`$ of valuation $`1,\ldots,j-1`$, with unit labels modulo $`2^{\min(t,j-t,3)}`$. All cells are $`\eta`$-compatible for $`j\ge5`$, including genuine characters.

For $`\kappa`$ use DT's calculation. For $`\eta_0`$ use the actual $`W_0`$ action. If $`t=v_2(z)\ge2`$, the lower lift acts identically on $`W_0`$, so conjugating an intersection element preserves its character eigenvalue. If $`t=1`$, the intersection condition

```math
(\delta-\alpha)-\beta z\equiv0\pmod{2^{j-t}}
```

and $`\alpha\delta\equiv1\bmod2^j`$ imply $`\beta z\equiv0\bmod8`$, hence $`\beta\equiv0\bmod4`$. The lower entry of an $`I_j`$ element is also divisible by four. Both unipotent factors therefore act identically on $`W_0`$, and the unit diagonal is scalar. Its whole action is scalar, so conjugation by the lower lift preserves it. On the $`w`$ cell both off-diagonal entries of an intersection element are divisible by $`2^j`$, giving the same scalar argument.

GG1--GG2 fix the chosen representatives and preserve the character. Every supported biequivariant Hecke function is fixed by the anti-involution, which reverses convolution. At $`j=3,4`$, unsupported cells simply contribute zero. Therefore

```math
\begin{aligned}
 \widetilde F_j^\eta&\text{ is multiplicity-free for }j\ge3,
 \\ \widetilde F_j^\eta&\text{ has }4j-12
       \text{ constituents for }j\ge5.
\end{aligned}\tag{GG5}
```

A matching source has the conjugate $`\widetilde I_j`$-character. Its eigenspace in each irreducible $`\widetilde K`$-type is still at most one-dimensional, by the contragredient form of GG5.

## 4. Deep genuine types and their exact weights

For $`j\ge7`$, GG3 identifies $`\widetilde H_{j-3}/\widetilde H_j`$ with the same additive $`\mathfrak{sl}_2(\mathbb Z/8)`$ as in DT. The inducing character is trivial there: $`\eta_0`$ is trivial on $`\widetilde H_3`$, and $`\kappa`$ on $`1+8\mathbb Z_2`$. The normal splitting ensures that corrections to the projective coset representatives contribute no extra central sign.

The eight-point fiber action is therefore the untwisted translation action of [DT2--DT3](dyadic-deep-compact-types.md#2-four-deep-types-and-the-dyadic-collision). Its 24 primitive characters are $`\alpha L_v`$, for odd $`\alpha\bmod8`$ and $`[v]\in\mathbb P^1(\mathbb Z/4)`$, in four orbits of six. GG5 gives four new irreducibles. Their projectors are the orbit sums and preserve every fiber modulo $`2^{j-3}`$, including after lifting to higher level.

For the actual zero vector, let $`v_j=P_{\widetilde H_j}e`$. The identity
$`\widetilde I_j=\widetilde H_j\widetilde I_a`$, $`j\le a`$, gives its character. Gauss decomposition and the canonical lower lifts give exactly

```math
\langle\rho(\widetilde{\bar n}(2^{j-3}u))v_j,v_j\rangle
 =|D|^{-1}
   \sum_{\substack{x\in D\\2^jq(x)\ {\rm integral}}}
       \psi(-2^{j-3}u q(x)).
```

The upper and near-identity diagonal directions fix $`v_j`$. The primitive-character calculation thus gives

```math
\|e_\tau\|^2
 =\Pr[\,2^jq(x)\text{ is integral and }2^jq(x)\equiv r\pmod8\,],
\qquad r\in\{1,3,5,7\}.
\tag{GG6}
```

Each positive weight is at least $`2^{-3a}`$ by [DP](dyadic-quadratic-fiber-bound.md#5-finite-quadratic-two-groups-and-the-remaining-weight-problem). Dividing by $`\dim\tau\le N_a<2^{a+1}`$ gives the deep coefficient gap $`2^{-4a-1}`$, with all zeros and source multiplicities retained.

## 5. The low genuine types

Let $`v=P_{\widetilde H_6}e`$ and define $`p_r,B,z_0`$ as in [DL6--DL8](dyadic-integral-compact-gap.md#3-exact-coefficients-of-the-projected-vector). Canonical Gauss splitting gives

```math
\|v\|^2=B=\sum_rp_r,\qquad
\langle\rho(\widetilde{\bar n}(z))v,v\rangle
 =\sum_rp_r\zeta_{64}^{-zr}.
```

The long-cell formula is still exact:

```math
\langle\rho(\widetilde w)v,v\rangle
 =\gamma_D2^{-E/2},\qquad \gamma_D^8=1.
\tag{GG7}
```

For the sign check, take $`h\in H_6`$. The base product $`wh`$ has lower-left entry $`\alpha\equiv1\bmod64`$. Its upper/diagonal/$`w`$/upper Bruhat lift and $`\widetilde w s(h)`$ have the same action on $`W_0`$: the near-identity upper and diagonal factors act identically, leaving $`\rho_0(\widetilde w)`$. These lifts coincide, since $`z`$ negates that action. This proves the exact lift identity required by DL8.

The right character factors now belong to $`\mu_4`$ rather than necessarily being signs. All coefficients still belong to $`\mathbb Q(\zeta_{64})`$, with the same bounds on their Galois conjugates. The indices and probability mass are unchanged:

```math
[\widetilde K:\widetilde I_6]=96,\qquad
[\widetilde I_1:\widetilde I_6]=32,\qquad
\mathrm{vol}_{\widetilde K}(\widetilde I_1)=\frac13.
```

The lower lifts form a homomorphism, so the 32-point orbit Gram is still circulant, with probability eigenvalues $`p_r+p_{r+32}`$. The comparison $`\mathcal A_K\le\mathcal A_{I_1}`$ still follows from compact tensor projections. Source blocks of the wrong central sign vanish; matching tensor products descend, with no change in the probability normalization. GG5 makes each matching conjugate-character line at most one-dimensional. The large-$`E`$ argument [DL10--DL13](dyadic-integral-compact-gap.md#4-a-probability-lower-bound-on-an-iwahori-coefficient), including the zero-$`\beta`$ guard, therefore applies unchanged.

For $`E\le6a+4`$, use the 96-dimensional orbit Gram $`T^*T/96`$. Its entries are the same Fourier sums or long-cell scalars multiplied by elements of $`\mu_4`$. The field $`\mathbb Q(\zeta_{64})`$, integer denominator $`96\cdot2^E`$, conjugate row bound one and degree bound 3072 remain exact. [DL16](dyadic-integral-compact-gap.md#6-bounded-cardinality-exponent-a-fixed-cyclotomic-gram) gives the same low gap. Combining both ranges yields

```math
\mathrm{spec}(\mathcal G_D(R))
\subseteq\{0\}\cup[2^{-32768a},\infty),
\qquad a\ge3,
\tag{GG8}
```

for every unitary $`\widetilde K`$-source. This covers integral quadratic lattices in either parity, above their exact zero-vector compact kernels.

## 6. Two genuine or honest integral factors

Take two such factors, independently honest or genuine, and inflate $`a,b`$ to at least six. Use $`e_+\otimes\rho_-(\widetilde w)e_-`$. The open projective orbit and its index ratio remain those of [DH2](dyadic-honest-mixed-frame-gap.md#2-the-open-orbit-and-its-support-compression):
$`N_aN_b/|O|=3/2`$.

The product stabilizer character retains both central signs. GG6's projectors preserve residue fibers, so the high/high, high/low and low/low reduction still applies. The shallow models now live on

```math
\widetilde G_6=\widetilde K/\widetilde H_6,\qquad
\widetilde g=|\widetilde G_6|=393216.
```

All induced monomial entries belong to $`\mu_4`$. Multiplying central support-projector entries by $`\widetilde g`$ makes them algebraic integers in $`\mathbb Q(\zeta_{\widetilde g})`$, of degree 131072. Under every embedding the monomial representations remain unitary and the projectors remain orthogonal: cyclotomic embeddings commute with complex conjugation and preserve $`P^2=P=P^*`$. The coordinate masks are unchanged.

The shallow compression dimension is at most 9216 and $`\widetilde g^4`$ clears denominators. The [DH6 norm argument](dyadic-honest-mixed-frame-gap.md#4-an-effective-bound-for-the-finite-shallow-family) gives a positive principal-angle bound

```math
\widetilde\kappa=2^{-2^{38}},
```

since $`4\cdot9216\cdot131072\log_2\widetilde g
<4\cdot9216\cdot131072\cdot19<2^{38}`$.
Orbit synthesis on the actual supports and [IA1](interior-anchor-rallis-gap.md#1-a-coefficient-spectrum-lemma-for-a-finite-orbit) now give

```math
\mathrm{spec}(\mathcal G_{\mathrm{mix}}(R))
\subseteq\{0\}\cup
 [\,\widetilde\kappa2^{-32768(a+b)},\infty).
\tag{GG9}
```

This retains every support kernel and arbitrary source multiplicity. Neither actual cyclic factor is assumed to be the entire induced module.

## 7. The remaining indicator and review scope

An odd unimodular line has $`Q(x)=ux^2/2`$ on its indicator lattice $`\mathbb Z_2`$. That indicator is not the zero-vector indicator of an integral quadratic lattice in the same model. DA can leave one or two such lines after extracting the even rank-eight anchor. The [separate three-line orbit proof](complete-dyadic-rallis-gap.md#1-one-or-two-odd-unimodular-lines-have-the-same-three-line-orbit) supplies its exact source normalization and completes the dyadic local gap for maximal trace lattices of even rank at least 66.

No source injectivity, original determinant saving, global norm transfer or period estimate is claimed.

The author wrote and reread the complete proof. The coordinating and three-flow researchers independently read and passed the actual GG1--GG9 argument, including the faithful transpose, normal splitting, baseline character, all cover phases, probability normalization and finite-cover bounds. All three read the actual Kudla passages on printed pages 3--4, 17--18 and 38--39. The DT, DL, DH, DP and IA1 dependencies were separately reviewed; no external decomposition theorem is imported.

The coordinating and three-flow researchers also independently read the complete saved proof and all four navigation changes; both final saved-file reviews passed. Exact physical hashes and all local dependency targets were checked. No numerical computation or formal verification is claimed.
