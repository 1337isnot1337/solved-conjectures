# Hecke separation and the principal Hilbert norm

This continuation uses the [actual Hilbert Rallis probability norm](odd-hilbert-rallis-norm.md#1-characters-vectors-and-the-bound) and its exact finite-character family. The actual character lifts are orthogonal across inversion classes, so principal-component recovery costs at most two in the squared norm. Only one unramified Hecke operator is needed for each pair; no effective Chebotarev constant or field-dependent prime-search bound enters the estimate. The diagonal restriction remains a separate problem.

## 1. A split local model with the actual SL2 normalization

Let $`k`$ be a nonarchimedean local field with odd residue characteristic, residue cardinality $`q`$, uniformizer $`\varpi`$, and additive character of conductor $`O_k`$. Take the split quadratic plane $`Q(x,y)=xy`$, and give $`k`$ self-dual additive measure, so $`\mathop{\mathrm{vol}}O_k=1`$. Its norm-one torus is
$`t=(t,t^{-1})`$.

Fix a unitary unramified torus character $`\tau`$. We need only the even Schwartz space: the torus element $`-1`$ acts by $`f(v)\mapsto f(-v)`$, whereas $`\tau(-1)=1`$, so the $`\tau`$-coinvariant annihilates the odd part. On this even space use the hyperbolic mixed polarization, whose two Lagrangians are the tensor products of the isotropic lines of the split quadratic plane with the symplectic plane. Both group factors preserve them. The determinant-one Levi action is the ordinary right linear action in row coordinates $`v=(x,z)`$:

```math
\rho(g)f(v)=f(vg)\quad(g\in\mathop{\mathrm{SL}}_2(k)).
\tag{HO1}
```

There is no determinant multiplier for this SL2 action. In the original split-plane coordinates the change of polarization is the partial Fourier transform
$`\widehat\phi(x,z)=\int_k\phi(x,y)\psi(zy)\,dy`$,
up to the harmless choice of sign of the dual coordinate. The upper-unipotent and diagonal formulas check its coordinate normalization directly:

```math
\widehat{\omega(n(b))\phi}(x,z)=\widehat\phi(x,z+bx),
\quad
\widehat{\omega(m(a))\phi}(x,z)=\widehat\phi(ax,z/a).
\tag{HO2}
```

Here $`n(b)=\left(\begin{smallmatrix}1&b\\0&1\end{smallmatrix}\right)`$ and $`m(a)=\mathop{\mathrm{diag}}(a,a^{-1})`$. The torus action becomes

```math
\widehat{\omega(t)\phi}(v)=|t|^{-1}\widehat\phi(v/t).
\tag{HO3}
```

For a literal Weyl-sign check, Kudla p. 39 writes
$`w_+=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)`$
with the negative polar Fourier kernel. Under the displayed positive partial Fourier transform, that formula sends $`\widehat\phi(x,z)`$ to $`\widehat\phi(z,-x)`$. On the even space this equals $`\widehat\phi(-z,x)=\widehat\phi((x,z)w_+)`$. Thus it agrees with the row model on precisely the quotient used here. No such literal identification on the odd Schwartz space is needed. The diagonal, upper-unipotent and this Weyl element generate SL2.

The Levi action in Kudla, *Notes on the local theta correspondence*, I.2, Proposition 2.3 and its proof, printed pp. 8--9, and the diagonal, unipotent and natural orthogonal actions on pp. 38--39 were actually read in the [primary PDF](https://www.math.utoronto.ca/skudla/castle.pdf); the displayed p. 39 matrix and Fourier sign were also visually checked. The determinant-one restriction of the Levi splitting has no scalar. No classification theorem about a ramified theta packet is used.

On Schwartz functions supported away from the origin, the Mellin map

```math
M_\tau f(v)=
\int_{k^\times}\tau(t)^{-1}|t|^{-1}f(v/t)\,d^\times t
\tag{HO4}
```

has homogeneity
$`M_\tau f(av)=|a|^{-1}\tau(a)^{-1}M_\tau f(v)`$
and transforms the torus action into multiplication by $`\tau`$.
This is the normalized principal-series model $`I(\tau)`$:
evaluating the homogeneous function at $`(0,1)g`$ gives a function with left upper-triangular covariance $`|a|\tau(a)`$.

More precisely, the $`\tau`$-coinvariants of
$`\mathcal S(k^2\setminus\{0\})`$ are $`I(\tau)`$. Cover $`\mathbb P^1(k)`$ by finitely many compact open charts and choose a nonzero row representative on each. On each chart this is the assertion that the $`\tau`$-coinvariants of $`C_c^\infty(k^\times)`$ are one-dimensional, with quotient given by its Mellin integral. Compact open partitions glue these maps and show surjectivity and the stated kernel.

The origin quotient in
$`0\to\mathcal S(k^2\setminus0)\to\mathcal S(k^2)\to\mathbb C\to0`$
has torus character $`|t|^{-1}`$ by HO3. That character is not the unitary $`\tau`$, so its $`\tau`$-coinvariants vanish. Right exactness of coinvariants therefore shows that the full Schwartz $`\tau`$-coinvariant is a quotient of $`I(\tau)`$. This suffices; no injectivity or irreducibility of a whole local theta packet is required.

Let $`K=\mathop{\mathrm{SL}}_2(O_k)`$, with volume one, and
$`a=m(\varpi)`$. The spherical Hecke operator
$`\mathcal T=1_{KaK}`$ acts on the $`K`$-fixed line of $`I(\tau)`$ by

```math
\lambda_\tau
=q\bigl(\zeta+\zeta^{-1}\bigr)+(q-1),
\qquad \zeta=\tau(\varpi).
\tag{HO5}
```

Here is an exact coset check. Right $`K`$-coset representatives in $`KaK`$ are

```math
\begin{pmatrix}\varpi&u/\varpi\\0&\varpi^{-1}\end{pmatrix}
 \quad(u\bmod\varpi^2),\qquad
\begin{pmatrix}1&u/\varpi\\0&1\end{pmatrix}
 \quad(u\in(O_k/\varpi)^\times),\qquad
\begin{pmatrix}\varpi^{-1}&0\\0&\varpi\end{pmatrix}.
\tag{HO6}
```

After multiplication by the scalar $`\varpi`$ these are the primitive integral Hermite lattices of determinant $`\varpi^2`$. Their counts are $`q^2,q-1,1`$; hence they exhaust the $`q(q+1)`$ cosets. The normalized spherical vector takes the respective values $`q^{-1}\zeta,1,q\zeta^{-1}`$, proving HO5. This also proves the formula directly without choosing a convention for the dual-group coordinate.

The operator is self-adjoint: $`a^{-1}`$ is $`K`$-conjugate to $`a`$, so its compactly supported kernel is invariant under inversion. Its eigenvalue is real because $`|\zeta|=1`$.

## 2. Applying the local model to the actual Hilbert lifts

Keep the [RN character lifts](odd-hilbert-rallis-norm.md#1-characters-vectors-and-the-bound) $`F_{\chi\nu}`$ and $`\mu_\nu=(\chi\nu)\circ(y\mapsto y/\iota y)`$. Outside a finite set containing the places above two and $`D_E`$, every split place has the model above: the trace additive character is unramified, the [CT local vector](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector) is $`1_{O_k^2}`$, and its partial Fourier transform is the same indicator. This vector is $`K`$-fixed.

The global torus integration is a $`\tau_v=(\chi\nu)_v`$-equivariant functional on the local Schwartz factor. Thus it factors through the coinvariant in Section 1. Since taking $`K`$-fixed vectors is exact by compact averaging, HO5 implies that the actual Hilbert lift is an eigenfunction of the Hecke operator at this place, with eigenvalue

```math
\lambda_{\nu,v}
=q_v\left(\mu_{\nu,w}(\varpi_v)
             +\mu_{\nu,w}(\varpi_v)^{-1}\right)+(q_v-1),
\tag{HO7}
```

where $`w`$ is either of the two places of $`E`$ above $`v`$. Indeed the idele $`(\varpi_v,1)`$ maps under Hilbert 90 to $`(\varpi_v,\varpi_v^{-1})`$. Changing $`w`$ inverts its value and preserves HO7. Every local reflection sector has this same good-place eigenvalue, so this assertion applies to their actual sum without discarding the finite vector.

## 3. Distinct inversion classes are separated

If $`\nu'\notin\{\nu,\nu^{-1}\}`$, then

```math
\mu_{\nu'}\notin\{\mu_\nu,\mu_\nu^{-1}\}.
\tag{HO8}
```

To see this, the adelic Hilbert--90 map
$`\mathbb A_E^\times\to T(\mathbb A_F)`$ is onto. Local Hilbert 90 supplies a lift everywhere, and it supplies a unit lift at almost all places: at unramified field places scale a lift by an $`F_v`$ uniformizer to make its valuation zero; in the split case a unit torus element has the unit lift $`(t,1)`$. These local choices form an idele. Equality of the pulled-back characters therefore implies equality or inversion of $`\chi\nu`$; since $`\chi^2=1`$ this is equality or inversion of $`\nu`$.

Choose a common finite Galois extension $`M/F`$ through which both finite-order characters $`\mu_\nu,\mu_{\nu'}`$ factor, and containing $`E`$. Write $`G=\mathop{\mathrm{Gal}}(M/F)`$ and $`H=\mathop{\mathrm{Gal}}(M/E)`$. Normality and the inverse-conjugation relations give

```math
\left.\mathop{\mathrm{Ind}}_H^G\mu_\nu\right|_H
=\mu_\nu\oplus\mu_\nu^{-1},
\qquad
\left.\mathop{\mathrm{Ind}}_H^G\mu_{\nu'}\right|_H
=\mu_{\nu'}\oplus\mu_{\nu'}^{-1}.
\tag{HO9}
```

By independence of characters of a finite group, HO8 implies that these trace functions differ at some element of $`H`$. Their induced traces vanish outside $`H`$. Chebotarev therefore supplies an unramified prime of $`F`$, outside any prescribed finite set, whose Frobenius is in $`H`$ and at which the traces differ. This prime splits in $`E`$. The exact qualitative theorem used is Milne, *Class Field Theory*, v4.03, V Theorem 3.23, printed p. 164; that actual statement and paragraph were read in the [primary PDF](https://www.jmilne.org/math/CourseNotes/CFT.pdf). No quantitative least-prime theorem is required.

At this good split place, the unequal induced traces are the unequal sums in HO7. Since the Hecke operator is self-adjoint on the common adelic Hilbert probability space,

```math
\langle F_{\chi\nu},F_{\chi\nu'}\rangle=0
\quad\text{if }\nu'\notin\{\nu,\nu^{-1}\}.
\tag{HO10}
```

Cuspidality and square integrability are supplied by RN. The equality is valid for their actual finite vectors and does not rely on an identification with normalized global eigenforms, global multiplicity one, or orthogonality of different dyadic reflection sectors.

## 4. The principal probability norm with one inverse period

The [principal recovery identity RN25](odd-hilbert-rallis-norm.md#7-principal-recovery-and-retained-limitations) gives $`H_1=\sum_{\nu\in\widehat C_T}\mathcal F_{\chi\nu}`$. Apply the corresponding identity to their adelic unitary forms. Partition the characters into inversion orbits $`\mathcal O`$, and set $`r_\nu=|\{\nu,\nu^{-1}\}|\le2`$. By HO10 and Cauchy--Schwarz within each orbit,

```math
\|H_1\|_{\rm Hilb,prob}^2
=\sum_{\mathcal O}
 \left\|\sum_{\nu\in\mathcal O}F_{\chi\nu}\right\|^2
\le\sum_\nu r_\nu\|F_{\chi\nu}\|^2.
\tag{HO11}
```

Consequently RN4 gives the explicit bound

```math
\begin{aligned}
\|H_1\|_{\rm Hilb,prob}^2
&\le
\frac{2^{s_2+1-d}}{\pi hL\sqrt{D_E}\,\zeta_{F,\mathrm{fin}}(2)}
\sum_{\nu\in\widehat C_T}r_\nu L_{E,\mathrm{fin}}(1,\mu_\nu)
\\ &\le
\frac{2^{s_2+2-d}}{\pi L\sqrt{D_E}\,\zeta_{F,\mathrm{fin}}(2)}
\left(\frac1h\sum_{\nu\in\widehat C_T}
L_{E,\mathrm{fin}}(1,\mu_\nu)\right).
\end{aligned}
\tag{HO12}
```

The same upper bound with the average replaced by the maximum is immediate. No extra class-number factor remains. The principal leading coefficient is still exactly $`2/L`$; it was not normalized to one in deriving HO12.

This is a Hilbert norm, on the actual finite level with the same probability measure as RN. Bounding its diagonal restriction remains necessary. The [uniform damping continuation](uniform-hilbert-packet-damping.md) combines RN2 with the Hecke functional equation and the trace-field Euler-product bound. It bounds this entire average and gives a principal Hilbert squared-norm bound $`C_{B,c}c^d/L_*`$ for every $`c>1/117.2`$ at a fixed Mahler ceiling. HO12 and that continuation still require the diagonal coefficient/restriction estimate to obtain a primitive-period gap. The Salem signature and actual CT vector are retained.

The coordinating and three-flow researchers independently read the complete HO1–HO12 proof and the actual Kudla and Milne passages cited above. Both passed the mathematical and source review, including the even-Schwartz convention, Mellin quotient, exact SL2 Hecke eigenvalue, character separation and inversion-orbit norm estimate. The coordinating researcher also read the complete saved proof and all three navigation changes and passed the final saved-file review. No numerical test or Lean verification is claimed.
