# A probability norm for the actual odd Hilbert torus lifts

This proof uses the [actual CT vector](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector), including its unit cutoffs, and the [HF probability torus measure](hilbert-odd-torus-coefficients.md#1-haar-measure-and-the-finite-character). It treats every character needed for finite-packet Fourier inversion. The norm is the full adelic Hilbert Petersson probability norm. The [Hecke separation continuation](odd-hilbert-packet-orthogonality.md) uses these bounds to control principal recovery with inversion-orbit cost at most two. The diagonal restriction norm remains separate.

## 1. Characters, vectors and the bound

Keep the Salem extension $`E/F`$, $`[F:\mathbb Q]=d`$, $`T=\ker N_{E/F}`$, $`K_T`$, $`h=h_T`$ and $`L=L_*`$ of HF. Put $`\delta=\chi_{-1,F}`$ and let $`\chi`$ be CT's quadratic torus character. Its primary real factor is sign and its other real factors are trivial. Let $`\nu`$ run over the characters of the old wide packet $`C_T=T(F)\backslash T(\mathbb A_{F,f})/K_T`$, extended trivially at infinity. Define

```math
\tau=\chi\nu,\qquad
\mu_\nu(y)=\tau(y/\iota y)
 =(\delta\circ N_{E/F})(y)\,\nu(y/\iota y).
\tag{RN1}
```

The second equality is the [Hilbert–90 character identity](cm-induced-torus-parameter.md#3-the-character-on-the-norm-one-torus-and-the-extension-ambiguity). This finite-order Hecke character of $`E`$ is nontrivial: at its two real places it has sign on each coordinate. It satisfies $`\mu_\nu^\iota=\mu_\nu^{-1}`$. The factor $`\nu(y/\iota y)`$ is unramified at every finite place, since an integral unit $`y`$ maps to $`K_T`$. The quadratic order discriminant $`-4`$ therefore gives

```math
\mathfrak f_{\mu_\nu}\mid4O_E,\qquad
N_E\mathfrak f_{\mu_\nu}\le16^d.
\tag{RN2}
```

This is a relative finite conductor statement; an absolute analytic conductor still includes $`D_E`$.

Use exactly the finite Schwartz vector CT7. At the primary real place use
$`Q(x,y)=xy`$ and $`\phi_0=(x+y)e^{-\pi(x^2+y^2)}`$.
At every other real place use $`Q(z)=|z|^2`$ and
$`\phi_j(z)=e^{-2\pi|z|^2}`$. Write $`\phi=\phi_\infty\phi_f`$.
The Schwartz norm uses the additive measure self-dual for the polar form of $`N_{E/F}`$ and the standard global trace character.

The torus measure $`dt`$ is exactly HF: each finite $`K_{T,v}`$ has volume one, the primary real measure is $`dr/|r|`$ on both components, and the other real factors have probability measure. Thus $`\mathop{\mathrm{vol}}[T]=hL`$. Define

```math
F_\tau(g)=\frac1{hL}\int_{[T]}
 \tau(t)^{-1}\theta(g,t;\phi)\,dt.
\tag{RN3}
```

At the Hilbert upper half-plane this is $`\prod_jv_j^{1/2}`$ times the classical parallel-weight-one function in HF. Its norm below is on $`[\mathop{\mathrm{SL}}_2]`$ with Tamagawa probability measure, equivalently the Hilbert Petersson norm for the probability measure obtained from that quotient and its actual finite stabilizer. It is not replaced by a differently normalized classical integral.

Let $`s_2`$ count the places of $`F`$ above two. The bound is

```math
\boxed{\quad
\|F_{\chi\nu}\|_{\rm Hilb,prob}^2
\le
\frac{2^{s_2+1-d}}{\pi hL\sqrt{D_E}}\,
\frac{L_{E,\mathrm{fin}}(1,\mu_\nu)}
     {\zeta_{F,\mathrm{fin}}(2)}.
\quad}
\tag{RN4}
```

The finite $`L`$-value is positive: pair the Euler factors using $`\iota`$ for real $`s>1`$, then take the limit at one. The finiteness and nonvanishing for a nontrivial finite-order character follow, for example, from Milne, *Class Field Theory*, v4.03, VI Theorems 4.8--4.9 and Corollary 4.10, printed pp. 197--199, with the existence theorem. Those actual passages were read in [Milne's PDF](https://www.jmilne.org/math/CourseNotes/CFT.pdf).

## 2. The full orthogonal quotient and its source functions

Let $`O=O(N_{E/F})=T\rtimes D`$, where
$`D(\mathbb A_F)=\prod_v\{1,\iota_v\}`$ has probability Haar and
$`D(F)=\{1,\iota\}`$ is the diagonal rational subgroup of order two.
With counting measure on rational points, quotient disintegration gives

```math
\int_{[O]}f(h)\,dh_{\rm Tam}
=\frac1{hL}\int_{D(\mathbb A_F)}
                 \int_{[T]}f(td)\,dt\,dd.
\tag{RN5}
```

Indeed the product $`dt\,dd`$ gives $`[O]`$ volume $`hL/2`$. The anisotropic full orthogonal group has Tamagawa number one; thus its Haar measure is $`c\,dt\,dd`$ with

```math
c=\frac2{hL}.
\tag{RN6}
```

One may distribute this global scalar among finitely many local Haar factors. No extra determinant-component factor is inserted into a local integral. The Tamagawa convention, including the exceptional globally split binary group which is not our group, is GQT Section 2.5, printed p. 11.

Fix signs $`\epsilon_v=\pm1`$, almost all positive. Put
$`\epsilon(d)=\prod_v\epsilon_v(d_v)`$, $`e=\prod_v\epsilon_v`$, and suppose

```math
\omega(\iota_v)\phi_{\epsilon,v}
   =\epsilon_v\phi_{\epsilon,v}.
\tag{RN7}
```

If $`\tau^2=1`$ and $`e=1`$, the function
$`f_\epsilon(td)=\tau(t)\epsilon(d)`$ is an automorphic character of $`O`$ of norm one.
If $`e=-1`$ the probability $`T`$-lift of $`\phi_\epsilon`$ vanishes: the rational reflection inverts $`t`$, preserves $`\tau`$ and negates the global Schwartz vector.

If $`\tau^2\ne1`$, define instead

```math
f_\epsilon(td)=
\frac{\epsilon(d)}{\sqrt2}
\bigl(\tau(t)+e\,\tau(t)^{-1}\bigr).
\tag{RN8}
```

This is left $`O(F)`$-invariant. Rational $`T`$ acts trivially on both characters; the rational reflection inverts $`t`$ and multiplies $`\epsilon(d)`$ by $`e`$. Orthogonality of the distinct characters $`\tau,\tau^{-1}`$ on $`[T]`$ and RN5 give $`\|f_\epsilon\|=1`$.

Its source representation can be identified explicitly. Direct right translation, followed by integration over $`[T]`$ and $`D(\mathbb A_F)`$, gives

```math
\langle R(t_0d_0)f_\epsilon,f_\epsilon\rangle
=\epsilon(d_0)\prod_v
 \frac{\tau_v(t_{0,v})+\tau_v(t_{0,v})^{-1}}2.
\tag{RN9}
```

The product is finite on every fixed adele. Where $`\tau_v^2\ne1`$ this is the coefficient of the unit vector
$`(e_{\tau_v}+\epsilon_ve_{\tau_v^{-1}})/\sqrt2`$
in the irreducible two-dimensional representation
$`\mathop{\mathrm{Ind}}_{T_v}^{O_v}\tau_v`$.
Where $`\tau_v^2=1`$ it is the coefficient of its one-dimensional extension with reflection sign $`\epsilon_v`$. Almost everywhere this is the compact-fixed vector.

The restricted tensor product of these local irreducibles is irreducible, with cyclic tensor vector. The local operator algebras are the full matrix algebras on their one- or two-dimensional factors; any bounded operator commuting with all their finite tensor products is scalar, by testing on the dense finite tensor subspaces. Those same finite products make the tensor vector cyclic. Equality of all matrix coefficients identifies its cyclic realization isometrically with the source generated by $`f_\epsilon`$. This supplies the pure-tensor irreducible hypothesis without assuming an SO2 theta lift is irreducible.

Our anisotropic $`O`$ has no rational proper parabolic subgroup, so these sources are cuspidal. Their lift to $`\mathop{\mathrm{Sp}}_0`$ is zero, because its kernel is constant and each source has integral zero. This checks the first-occurrence hypothesis for the norm formula.

## 3. Matching the Rallis formula and reflection factors

The source is [Gan--Qiu--Takeda, arXiv:1207.4709v3](https://arxiv.org/pdf/1207.4709v3), Sections 11.1--11.7, printed pp. 51--55, especially Theorem 11.4. Those sections and Section 2.5 were actually read. The parameters here are

```math
n=m=2,\quad\epsilon_0=-1,\quad r=1,\quad
d(n)=1,\quad s_0=\frac12.
\tag{RN10}
```

The field called $`E`$ in GQT is $`F`$ in this orthogonal case, so their factor $`[E:F]`$ is one. The standard $`L`$-value is at $`s_0+1/2=1`$. Their Section 11.3 doubling map satisfies
$`\delta(\phi_1\otimes\overline{\phi_2})(0)=\langle\phi_1,\phi_2\rangle`$.
Equivariance makes the section at $`(h,1)`$ exactly the Schwartz matrix coefficient. This fixes its normalization.

Set

```math
I_v(\tau,\phi_v)=
\int_{T_v}\tau_v(t)^{-1}
\langle\omega(t)\phi_v,\phi_v\rangle\,dt_v.
\tag{RN11}
```

Each local integral used here converges absolutely: nonsplit tori are compact; split finite overlaps have geometric decay or compact support; the real Gaussian calculation appears below.

For RN7's reflection eigenvector the matrix coefficient is invariant under $`t\mapsto t^{-1}`$. Thus RN11 is unchanged on replacing $`\tau_v`$ by its inverse. On the other determinant component the Schwartz and source reflection signs cancel. The local zeta integral of GQT Section 11.6 is therefore exactly $`c_vI_v`$, with $`\prod_vc_v=c`$ from RN6. This also holds for RN9's two-dimensional local source, whose torus coefficient averages the inverse characters.

Rational reflection gives
$`F_{\tau^{-1}}(\phi_\epsilon)=eF_\tau(\phi_\epsilon)`$.
Substituting RN8 into RN5 proves

```math
\theta_O(\phi_\epsilon,f_\epsilon)=
\begin{cases}
F_\tau(\phi_\epsilon),&\tau^2=1,\ e=1,
\\ \sqrt2\,F_\tau(\phi_\epsilon),&\tau^2\ne1.
\end{cases}
\tag{RN12}
```

The theta integral pairs with the conjugate source in the Hermitian convention; replacing all characters by their inverses is equivalent.

At good split places the standard Satake pair of the explicit local source is
$`\tau_v(\varpi_v),\tau_v(\varpi_v)^{-1}`$; at good nonsplit places its eigenvalues are $`1,-1`$. These are the Euler factors of $`\mu_\nu`$ over $`E`$. Hence the incomplete standard $`L`$-function is $`L_E^S(s,\mu_\nu)`$. The good-place integral below gives the same normalization. No ramified-parameter identification is required: its local $`L`$-factors cancel between the global $`L`$-function and the normalized local zeta integrals of GQT (11.3).

The norm formula therefore gives

```math
\|F_\tau(\phi_\epsilon)\|^2
=a_\tau\,\mathop{\prod\nolimits_v}^{\rm reg}
 I_v(\tau,\phi_{\epsilon,v}),\qquad
a_\tau=
\begin{cases}
2/(hL),&\tau^2=1,\ e=1,
\\ 1/(hL),&\tau^2\ne1.
\end{cases}
\tag{RN13}
```

The superscript is the normalized Euler product of GQT (11.3): divide the good factors by the standard $`L`$-factors, form the absolutely convergent product, and evaluate the $`L`$-function at one. The raw product is not asserted absolutely convergent there. The next sections give its finite expression.

## 4. Exact archimedean and additive constants

At the primary place the polar form is $`xy'+yx'`$ and the self-dual measure is $`dx\,dy`$. Gaussian integration gives

```math
\|\phi_0\|^2=\frac1{4\pi},\qquad
\langle\omega(r)\phi_0,\phi_0\rangle
 =\mathop{\mathrm{sgn}}(r)\frac{r^2}{\pi(1+r^2)^2},
\qquad
I_0=\frac2\pi\int_0^\infty\frac{r\,dr}{(1+r^2)^2}
 =\frac1\pi.
\tag{RN14}
```

At a compact real place the polar form is $`2\mathop{\mathrm{Re}}(z\bar w)`$ and the measure is $`2\,dx\,dy`$. The Gaussian is rotation invariant, and

```math
I_j=\|\phi_j\|^2
=2\int_{\mathbb R^2}e^{-4\pi(x^2+y^2)}\,dx\,dy
=\frac12,\qquad
\prod_{v\mid\infty}I_v=\frac{2^{1-d}}{\pi}.
\tag{RN15}
```

These are the actual HF/TK functions, not vectors divided by their individual norms.

Put $`V_v=\mathop{\mathrm{vol}}_{\rm sd}(O_{E_v})`$ at finite places. The polar form is $`\mathop{\mathrm{Tr}}_{E_v/F_v}(x\iota y)`$; the involution preserves the maximal order and has determinant of absolute value one. The self-dual measure is therefore the trace-self-dual measure on the local $`E`$ algebra, giving

```math
\prod_{v<\infty}V_v=D_E^{-1/2}.
\tag{RN16}
```

The modulus does not replace this factor by $`|O_E/\mathfrak m|`$: the vector is a function with its actual additive measure.

## 5. Every finite local integral for the chosen vector

Since $`\nu_v|_{K_{T,v}}=1`$ and the vector has compact type $`\chi_v`$, the RN11 integrand on $`K_{T,v}`$ equals $`\|\phi_v\|^2`$. At a nonsplit place the torus is already compact. At a bad split place, necessarily dyadic for CT's intrinsic modulus, both coordinates are supported on units, so every nonunit torus translate has disjoint support. In both cases,

```math
I_v=\|\phi_v\|^2.
\tag{RN17}
```

This also holds for each dyadic reflection projection.

At a good split place let $`q=q_v`$ and $`\zeta=\tau_v(\varpi_v)`$. The overlap of $`1_{O_v^2}`$ with its valuation-$`j`$ translate is $`V_vq^{-|j|}`$. Thus

```math
I_v=V_v\sum_{j\in\mathbb Z}q^{-|j|}\zeta^{-j}
 =V_v\frac{1-q^{-2}}{|1-\zeta/q|^2}
 =V_v\frac{L_{E_v}(1,\mu_\nu)}{\zeta_v(2)}.
\tag{RN18}
```

At a good unramified nonsplit place $`\tau_v=1`$ and $`\mu_\nu`$ is unramified with value one on an $`E_v`$ uniformizer. Hence $`L_{E_v}(1,\mu_\nu)=\zeta_v(2)`$, and RN18 holds again.

For bad places set

```math
R_v=\frac{I_v}{V_vL_{E_v}(1,\mu_\nu)/\zeta_v(2)}.
\tag{RN19}
```

Every such factor is positive and at most one, as follows.

* If $`E_v/F_v`$ is ramified, unit support has measure $`V_v(1-q^{-1})`$ and $`\nu_v`$ is trivial on the entire torus. If $`\mu_\nu`$ is ramified, $`R_v=(1+q^{-1})^{-1}`$. If it is unramified with uniformizer value $`u=\pm1`$, then $`R_v=(1-u/q)/(1+1/q)\le1`$.
* If $`E_v/F_v`$ is an unramified field at a dyadic place, unit support has measure $`V_v(1-q^{-2})`$. An unramified $`\delta_v`$ pulls back to uniformizer value one, so $`R_v=1-q^{-2}`$. A ramified $`\delta_v`$ remains ramified after pullback by the unramified norm, whose map on unit groups is onto; then $`R_v=1`$.
* If $`E_v`$ is split and dyadic, unit support has measure $`V_v(1-q^{-1})^2`$. If $`\mu_\nu`$ is ramified on both factors, $`R_v=(1-q^{-1})/(1+q^{-1})`$. Otherwise its unramified values are $`\zeta,\bar\zeta`$, and
  $`R_v=(1-q^{-1})^2|1-\zeta/q|^2/(1-q^{-2})\le1-q^{-2}`$.

These exhaust the cases. In the ramified-field case $`u=\pm1`$ because $`\mu_\nu=\delta_v\circ N`$ there. In the split case an unramified $`\nu_v`$ cannot remove the ramification of $`\delta_v`$.

The normalized Euler product is consequently

```math
\mathcal I_\nu(\phi)
=\frac{2^{1-d}}{\pi\sqrt{D_E}}\,
 \frac{L_{E,\mathrm{fin}}(1,\mu_\nu)}{\zeta_{F,\mathrm{fin}}(2)}
 \prod_{v\mid2\mathfrak d_{E/F}}R_v.
\tag{RN20}
```

At bad places the conductor enters the actual function on units but causes no extra conductor or level factor in RN20. This is a local norm statement, not a modular-index or diagonal-restriction estimate.

## 6. Reflection projections and the packet-character bound

The archimedean vectors and good finite indicators are fixed by conjugation. At odd ramified places CT's unit function is also fixed: conjugation multiplies its character by $`\delta_v\circ N`$, which is one on units because $`\delta_v`$ is unramified. Thus only the $`s_2`$ dyadic factors need decomposition. Put

```math
\phi_{v,\pm}=\frac12(1\pm\omega(\iota_v))\phi_v.
\tag{RN21}
```

They are orthogonal, retain unit support, and retain compact type $`\chi_v`$ because conjugation inverts the torus and $`\chi_v^2=1`$. RN17 gives

```math
I_v(\tau,\phi_{v,+})+I_v(\tau,\phi_{v,-})
=\|\phi_v\|^2=I_v(\tau,\phi_v).
\tag{RN22}
```

All these integrals are nonnegative. There are at most $`2^{s_2-1}`$ contributing globally even sectors when $`\tau^2=1`$, and at most $`2^{s_2}`$ sectors otherwise.

Cauchy--Schwarz for the finite sum of theta lifts, without any orthogonality assertion for their images, together with RN13 and RN22 gives

```math
\begin{aligned}
\|F_\tau(\phi)\|^2
&\le 2^{s_2-1}\frac2{hL}
 \sum_{\epsilon:e=1}\mathcal I_\nu(\phi_\epsilon)
 \le\frac{2^{s_2}}{hL}\mathcal I_\nu(\phi),
 &&\tau^2=1,
\\ \|F_\tau(\phi)\|^2
&\le 2^{s_2}\frac1{hL}
 \sum_\epsilon\mathcal I_\nu(\phi_\epsilon)
 =\frac{2^{s_2}}{hL}\mathcal I_\nu(\phi),
 &&\tau^2\ne1.
\end{aligned}
\tag{RN23}
```

RN20 and $`R_v\le1`$ prove RN4 uniformly for all finite packet characters, with the actual selected vector. The saved [LF6 small-norm-prime estimate](relative-lvalue-damping.md#2-small-residue-degrees-including-ramification) gives $`s_2=o_M(d)`$ at a fixed Mahler ceiling. For each fixed $`f_0`$, the primes above two of residue degree at most $`f_0`$ are $`o_M(d)`$ in number; the remaining ones number at most $`d/(f_0+1)`$. Take the upper limit in degree and then let $`f_0`$ tend to infinity. Thus $`2^{s_2}=\exp(o_M(d))`$. This reflection count is distinct from the conductor norm.

## 7. Principal recovery and retained limitations

For the base character,

```math
L_{E,\mathrm{fin}}(1,\mu_1)
=L_{F,\mathrm{fin}}(1,\delta)
 L_{F,\mathrm{fin}}(1,\delta\eta_{E/F}).
\tag{RN24}
```

This degree-two standard character is the Hilbert--90 character, not DC's direct D4 inducing character. For other $`\nu`$, RN1 is the precise character. RN2 alone does not bound its value at one uniformly.

The HF coefficient and positive-component identities extend to $`\tau=\chi\nu`$ by inserting $`\nu_f(a)^{-1}`$ in the finite integral. The relative-norm-one coefficient stays $`2/(hL)`$. Finite-character orthogonality gives

```math
H_1(\boldsymbol\tau)
=\sum_{\nu\in\widehat C_T}\mathcal F_{\chi\nu}(\boldsymbol\tau).
\tag{RN25}
```

Here $`H_1`$ is the principal positive-component Hilbert period, and $`\mathcal F`$ denotes the classical functions attached to RN3. HF13 groups the two positive classes over an old class into $`h^{-1}\chi_f(a)^{-1}H_a`$; summing $`\nu_f(a)^{-1}`$ selects the principal class. The diagonal of RN25 is the saved principal weight-$`d`$ cusp form.

The [Hecke separation proof](odd-hilbert-packet-orthogonality.md#4-the-principal-probability-norm-with-one-inverse-period) supplies the additional orthogonality across inversion classes. It bounds the principal Hilbert norm by the sum of these squared norms with multiplicities at most two, removing an extra class-number recovery loss. RN4 and that continuation do not control diagonal restriction from the Hilbert quotient to the scalar modular curve. Its actual finite level and selected vector must remain in any restriction theorem. The calculation is Salem-only and gives neither a full-signature replacement nor a uniform primitive-period lower bound.

The coordinating and three-flow researchers independently read the complete RN1–RN25 proof, its saved CT/HF/DC/LF dependencies, and the actual GQT and Milne passages cited above. Both passed the mathematical and source review, including the full orthogonal source, probability normalization, archimedean constants and every finite local ratio. Both also read the complete saved proof and its two navigation changes and passed the final saved-file review, including the explicit residue-degree tail argument. No numerical test or Lean verification is claimed.
