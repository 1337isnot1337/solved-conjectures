# Packet restriction from exact local convolution

**Partial research (2026-11-30).** This gives a concrete upper
bound for the restriction operator on the first Salem theta channel.
It retains the ambient volume and transverse-convolution factor.
Neither factor is estimated sharply enough here to prove a Mahler
gap. The complete argument has passed two independent actual-file
reviews. The quantitative cost is not yet strong enough for the
period objective.

## 1. Measures, quotients and the packet

Use the Salem setup with $`2d\ge10`$, $`M\le B`$ and
$`G=\mathrm{SO}(2d-1,1)^\circ`$ in the physical orthonormal
model. Let $`K`$ fix the negative coordinate. Fix a Haar measure
$`dg`$ on $`G`$. On the connected centralizer
$`T^\circ(\mathbb R)=A\times M_T`$, use
$`dt=du\,dm_T`$, where $`A`$ translates by logarithmic distance
$`u`$ and the compact torus $`M_T`$ has mass one.

Represent the wide torus packet by compact orbits
$`\mathcal O_c=x_cT^\circ(\mathbb R)`$ in a disjoint union of
connected full-integral orthogonal quotients
$`X_j=\Gamma_j\backslash G`$, where explicitly
$`\Gamma_j=\mathrm O(\Lambda_j,Q)\cap G`$ is the full integral
stabilizer intersected with the real identity component.
Let $`V_j=\mathop{\mathrm{vol}}_{dg}(X_j)`$,
and include each quotient only once. The packet has $`h_T`$
orbits. On every orbit the connected stabilizer has covolume
$`L_*`$ for $`dt`$. In the Salem case the only relative torsion
units are $`\pm1`$, and multiplication by $`-1`$ changes the
primary split sign. Thus the connected group has no extra torsion
factor. Write $`\mu_c`$ for probability on this orbit.

This convention differs from assigning mass one to the full real
maximal compact $`\{\pm1\}\times M_T`$; the latter is the
convention in the [adelic packet volume](torus-packet-period.md#4-exact-class-number-times-primitive-period-identity)
$`h_TL_*/\omega`$. No $`\omega`$ is inserted in the connected
orbit covolume here.

Use the [small-return rigidity UB8--UB10](uniform-frame-packet-separation.md#5-small-returns-must-centralize-the-field) in the following form. If two
packet frames in a common $`X_j`$ differ by a matrix in

```math
 U_{\epsilon_0}=\{g\in G:\|g-I\|_{\mathrm F}<\epsilon_0\},
 \qquad \epsilon_0=(8B^3)^{-1},
 \tag{PC1}
```

then the packet classes agree and the connecting matrix lies in
the common physical centralizer. In particular, within one orbit
the only returns this close are its torus stabilizer returns.
The statement uses full integral quotients and all packet ideals,
exactly as in UB; it is not a base-space injectivity assertion.

## 2. A small convolution with an exact packet Gram matrix

Choose a real nonnegative $`\phi\in C_c^\infty(G)`$ of integral
one, supported in $`U_\epsilon`$, with

```math
 0<\epsilon<(64B^3)^{-1}.
 \tag{PC2}
```

Average it under conjugation by $`K`$, so that it is
$`K`$-conjugation invariant. This preserves both the mass and
the support because the Frobenius norm is invariant under
orthogonal conjugation. We do not require $`K`$-bi-invariance.
Such bi-invariance would enlarge the support to contain compact
matrices that need not be close to the identity.

Put $`\widetilde\phi(g)=\phi(g^{-1})`$,
$`b=\phi*\widetilde\phi`$ and

```math
 C_\phi=\int_{T^\circ(\mathbb R)}b(t)\,dt.
 \tag{PC3}
```

The number $`C_\phi`$ is positive and finite. The support of
$`b`$ lies in $`U_{2\epsilon+\epsilon^2}\subset U_{\epsilon_0}`$:
in the Lorentz physical model
$`\|g^{-1}-I\|_{\mathrm F}=\|g-I\|_{\mathrm F}`$, and the
product estimate is $`2\epsilon+\epsilon^2`$.

Let $`\rho_c`$ be the density with respect to physical quotient
measure $`dx`$ of the positive probability $`\mu_c*\phi`$.
For test functions,

```math
 \int_{X_j} f(x)\rho_c(x)\,dx
   =\int_{\mathcal O_c}\int_G f(xg)\phi(g)\,dg\,d\mu_c(x).
 \tag{PC4}
```

Its support is compact and it is smooth. The exact Gram identity is

```math
 \langle\rho_c,\rho_{c'}\rangle_{L^2(dx)}
       =\begin{cases}C_\phi/L_*,&c=c',\\0,&c\ne c'.\end{cases}
 \tag{PC5}
```

Different ambient quotients are orthogonal by definition. In one
quotient, unfold the periodized convolution kernel to write the
inner product as the two orbit integrals of
$`\sum_{\gamma\in\Gamma_j}b(g_c^{-1}\gamma g_{c'})`$,
where $`g_c,g_{c'}`$ run through the two frame orbits. All terms
are nonnegative, so Tonelli applies. PC1 and the support bound
annihilate the cross-class terms. For equal classes the only terms
are the torus stabilizer. Unfolding one fundamental torus domain
against that stabilizer gives $`\int_T b=C_\phi`$. Integrating
the other domain and dividing by the two orbit volumes gives
$`L_*C_\phi/L_*^2=C_\phi/L_*`$.

Consequently Bessel's inequality gives, for arbitrary
$`f_j\in L^2(X_j,dx)`$,

```math
 \sum_c|\mu_c(R_\phi f_{j(c)})|^2
       \le \frac{C_\phi}{ L_*}\sum_j\|f_j\|_{L^2(dx)}^2,
 \quad R_\phi f(x)=\int_G f(xg)\phi(g)\,dg.
 \tag{PC6}
```

This is an operator bound, so coherent sums of eigenfunctions are
allowed. It does not rely on a termwise eigenfunction estimate.

## 3. Exact recovery on the first spherical channel

Let $`f_j`$ be right-$`K`$-invariant and in the geometric
eigenspace at $`\lambda_1=2d-3`$. The convolution by the
$`K`$-conjugation invariant function $`\phi`$ preserves the
one-dimensional fixed line of every spherical irreducible
representation at this eigenvalue. On the full multiplicity
space it therefore acts by the same scalar

```math
 R_\phi f_j=a_\phi f_j,
 \qquad a_\phi=\int_G\phi(g)\varphi_1(g)\,dg.
 \tag{PC7}
```

Here $`\varphi_1`$ is the normalized spherical function with
complementary decay parameter one, in the saved curvature
$`-1`$ convention. The [spherical Poisson formula](spherical-gaussian-transfer.md#2-a-dimension-independent-spherical-multiplier-bound) gives
$`\varphi_1(a_r)\ge e^{-r}`$. For $`g\in U_\epsilon`$,
the positive coordinates of $`g e_-`$ have norm at most
$`\epsilon`$, so $`\sinh d(o,go)\le\epsilon`$ and
$`d(o,go)\le\epsilon`$. Hence

```math
 a_\phi\ge e^{-\epsilon}>0.
 \tag{PC8}
```

Combining PC6--PC8, and setting
$`N_j^2=\|f_j\|_{L^2(dx/V_j)}^2`$, gives the unconditional
restriction estimate

```math
 \frac{1}{ h_T}\sum_c|\mu_cf_{j(c)}|^2
 \le \frac{e^{2\epsilon}C_\phi}{ h_TL_*}
                    \sum_jV_jN_j^2.
 \tag{PC9}
```

For the [canonical adelic slow theta vector](torus-packet-period.md#5-a-remaining-packet-estimate-and-its-exact-consequence), the [component norm identity](slow-theta-norm.md#2-the-doubled-kernel-is-the-same-on-every-component) gives the
same $`N_j=N`$ on every ambient component. Therefore the packet
second-moment inequality TC11 holds
with the explicit, geometric choice

```math
 A_{d,E}=\frac{e^{2\epsilon}V_{\rm packet}C_\phi}{ h_TL_*},
 \qquad V_{\rm packet}=\sum_{j\text{ meeting the packet}}V_j.
 \tag{PC10}
```

Changing the ambient Haar scale multiplies $`V_{\rm packet}`$
and divides $`C_\phi`$ by the same factor. Thus their product
is unambiguous. The estimate itself is also valid for an arbitrary
coherent vector in this eigenchannel, with PC9 retaining the
individual component norms.

## 4. The remaining quantitative cost

PC10 is not yet an admissible discriminant/degree estimate for
the Mahler argument. The bump is small in the full frame group;
its transverse codimension is $`\dim G-\dim T`$, quadratic in
$`d`$. Neither the resulting local factor $`C_\phi`$ nor the
ambient probability normalization has disappeared. Projecting
the smoothed densities to right-$`K`$-invariants can reduce
norms, but it loses the disjoint support argument: compact
rotations need not be close to the identity, and UB does not
control the resulting cross-packet entries or the noncentral
same-orbit returns in the diagonal entries. Bounding the entire
centered projected Gram operator is a sharper possible next target.

This distinction is consistent with the primary relative-trace
method of [Bernstein--Reznikov, *Sobolev Norms of Automorphic
Functionals*, IMRN 2002(40)](https://u.math.biu.ac.il/~reznikov/pap/imrn-pub.pdf),
Theorem 1.1 and Proposition 1.2, pp.2156--2157, and the proof
in Section 3.2, p.2165.
Their comparison constant contains the inverse of a normalized
neighborhood volume. The author actually read those pages on
2026-11-30. PC5--PC10 are derived here from the saved UB
rigidity and spherical formula, rather than imported from that
paper.

## Written-proof review

On 2026-11-30 the coordinating researcher read PC1--PC10 in full
and a second independent reviewer checked the actual proof and
its saved UB and spherical dependencies. Both reviews passed,
including the connected torus volume, full integral quotient,
convolution Gram identity, exact spherical recovery and retained
ambient-volume cost. The explicit full-stabilizer definition
records the quotient already used in their reviews. Both reviewers
also read the complete saved proof, the TC and UB continuations,
the README and all local navigation; both final reviews passed.
The author supplied the separate Bernstein--Reznikov source check.
No numerical test, Lean verification or uniform quantitative packet
restriction claim is recorded.
