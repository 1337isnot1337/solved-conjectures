# Anisotropic ternary doubling and the full special-orthogonal mean

This continuation of the [packet-axis inequality](torus-packet-curve-axes.md)
identifies an exact central-value kernel for its remaining
physical curve norm. A determinant-character argument equates
the theta-pair kernels on the entire special-orthogonal and
orthogonal probability quotients. The anisotropic Siegel--Weil
formula then supplies a genus-two Eisenstein value, with factor
one half. The marked finite-level volume and the quantitative
estimate of that central value remain open.

## 1. Probability quotients and the determinant factor

Let $`F`$ be totally real and $`W`$ the anisotropic
ternary $`F`$-space in
[OP and AP](torus-packet-curve-axes.md#1-the-finite-data-and-the-union-of-marked-curves),
with $`q=N_{E/F}(x)+au^2`$. Its primary signature is
$`(1,2)`$ or $`(2,1)`$; every other real place is
definite. Put

```math
             H=\mathrm{SO}(W),\qquad O=O(W),\qquad Z=\mu_2.
```

All adelic quotients in this section have Haar probability.
Since $`\dim W=3`$ is odd, multiplication gives an
algebraic group isomorphism over $`F`$, every completion,
and the adeles:

```math
          O=H\times Z,\qquad (h,z)\longmapsto h(zI_W).
 \tag{FD1}
```

The determinant of $`zI_W`$ is $`z`$. The same
factorization holds on rational points, so

```math
        [O]=[H]\times[Z],\qquad
        [Z]=Z(F)\backslash Z(\mathbb A_F).
 \tag{FD2}
```

The quotients are compact; $`[Z]`$ is also abelian.
Normalized Haar measure in FD2 is the product of the
normalized Haar measures. This probability statement
does not equate Tamagawa numbers or individual finite
genus-component masses.

For Schwartz functions $`\varphi_1,\varphi_2`$ on
$`W(\mathbb A_F)`$, and fixed $`g_1,g_2`$ in the
rank-one metaplectic group over $`\mathbb A_F`$, set

```math
 K(z)=\int_{[H]}\theta(\varphi_1)(g_1,hz)
             \overline{\theta(\varphi_2)(g_2,hz)}\,dm_H(h).
```

This continuous function factors through a finite quotient
of $`[Z]`$: the finite Schwartz data have an open
central stabilizer and there are finitely many
archimedean signs.

## 2. Nontrivial determinant characters vanish

For a nontrivial continuous character $`\chi`$ of
$`[Z]`$, the corresponding Fourier coefficient of
$`K`$ is

```math
 \int_{[O]}\theta(\varphi_1)(g_1,o)
       \overline{\theta(\varphi_2)(g_2,o)}
                    \chi(\det o)\,dm_O(o).
 \tag{FD3}
```

Expand over ordered pairs $`(x,y)\in W(F)^2`$ and
group by their $`O(F)`$-orbits. These interchanges
and orbit unfoldings are absolute: the quotient is
compact, the absolute Schwartz theta sums converge
uniformly on a compact set of representatives, and
$`|\chi|=1`$.

For a rational pair put $`U=\langle x,y\rangle_F`$.
It has dimension at most two and is nondegenerate:
a vector in its radical would have $`q(v)=0`$,
contradicting anisotropy unless $`v=0`$. Its
pointwise stabilizer is

```math
                  O_{x,y}=O(U^\perp),\qquad
                  \dim U^\perp\ge1.
 \tag{FD4}
```

Choose a nonzero rational vector $`w\in U^\perp`$.
Its reflection $`r_w`$ is rational and has
determinant minus one. Choosing $`1`$ or $`r_w`$
at each place gives an adelic section of determinant.
It is adelic because $`r_w`$ is integral at almost
all finite places, and the rational constant sign
minus one maps to the rational element $`r_w`$.
Thus $`\chi\circ\det`$ is nontrivial on
$`[O(U^\perp)]`$.

The unfolded Schwartz factor is constant on this
stabilizer fiber. Its integral therefore contains

```math
          \int_{[O(U^\perp)]}\chi(\det s)\,ds=0.
 \tag{FD5}
```

Indeed right translation by an element on which the
character is nontrivial preserves Haar measure.
This argument includes a one-dimensional complement;
it uses no spinor-norm surjectivity.

Every orbit contribution to FD3 vanishes. Since
$`K`$ has finitely many Fourier characters, it is
constant. Evaluate at $`z=1`$ and average:

```math
 \begin{aligned}
 &\int_{[H]}\theta(\varphi_1)(g_1,h)
              \overline{\theta(\varphi_2)(g_2,h)}\,dm_H(h)
 \\&\qquad =
   \int_{[O]}\theta(\varphi_1)(g_1,o)
              \overline{\theta(\varphi_2)(g_2,o)}\,dm_O(o).
 \end{aligned}
 \tag{FD6}
```

The proof also applies to any fixed archimedean Lie
derivatives of the Schwartz vectors. It equates the
entire adelic probability quotients, not individual
finite genus components. The stronger
[GN4 component-character argument](slow-theta-norm.md#2-the-doubled-kernel-is-the-same-on-every-component)
is unavailable in dimension three.

## 3. The anisotropic genus-two constant

Use [Gan--Qiu--Takeda, arXiv v3, 21 January 2014](https://arxiv.org/pdf/1207.4709v3).
Section 2.5, printed page 11, fixes self-dual additive
measures, compact probability and metaplectic pushforward;
its orthogonal convention has $`\tau(O_3)=1`$.
Section 3.1, printed page 14, defines the theta integral
using orthogonal probability and gives convergence
when the Witt index is zero. Theorem 7.1, printed
page 33, says that the anisotropic Eisenstein series
is holomorphic at $`s_{m,n}=(m-d(n))/2`$ and gives
its Siegel--Weil constant.

Here the orthogonal case has $`d(n)=n+1`$.
For $`n=2,m=3,r=0`$ one has $`s_{m,n}=0`$,
and that constant is two. Using the doubled
Schwartz vector $`\varphi_1\otimes\overline{\varphi_2}`$,
the opposite additive character in the second factor,
and compatible doubling polarization, FD6 gives

```math
 K_H(g_1,g_2)
    =\tfrac12 E_F^{(2)}(0,\Phi_{\varphi_1,\varphi_2})
                                      (\iota(g_1,g_2)).
 \tag{FD7}
```

This is a holomorphic value at zero, not a regularized
theta integral or the positive-Witt-index second-term
identity. The defining Eisenstein sum need not converge
absolutely there. No additional comparison of
special-orthogonal and orthogonal Tamagawa volumes is
inserted: FD6 already uses probability on both sides.

## 4. The scalar-source quadratic form and its derivatives

Retain the trace lattice $`C=\mathop{\mathrm{Res}}_{F/\mathbb Q}W`$,
all its finite coset vectors, and the
[classical convention](centered-noncuspidal-theta-lift.md#1-lattice-source-and-mean):

```math
 \mathcal B_Cu(h)=
     \int_{\mathcal F}\langle\Theta_C(\tau,h),u(\tau)\rangle
                              v^{k_C}\,\frac{du\,dv}{v^2}.
```

The Hermitian product is linear in the first slot.
The source is smooth of the prescribed finite Weil
type and decreases exponentially at the modular
cusps with its fixed derivatives. In particular the
[exact source](positive-auxiliary-theta-contraction.md#5-the-adjoint-source-and-exact-cartan-observable)
$`u=\mathcal J_Af`$ satisfies this. The lift is
antilinear in $`u`$.

For finite basis vectors $`\mu,\nu`$, define
$`E_{\mathrm{cl},\mu,\nu}(\tau_1,\tau_2)`$ by
multiplying $`E_F^{(2)}`$ itself in FD7 by
$`(v_1v_2)^{-k_C/2}`$, without the factor one half.
Use the compatible Weil identification under restriction
of scalars, with
$`\psi_F=\psi_{\mathbb Q}\circ\mathrm{Tr}_{F/\mathbb Q}`$.
This is the normalization
$`\theta_{\mathrm{ad}}(g_\tau,h)=v^{k_C/2}\Theta_C(\tau,h)`$
in each factor, with the conjugate convention in the
second. For
$`d\mu_k(\tau)=v^{k_C}\,du\,dv/v^2`$ put

```math
 \mathscr Q_F(u)=
   \sum_{\mu,\nu}\int_{\mathcal F\times\mathcal F}
     E_{\mathrm{cl},\mu,\nu}(\tau_1,\tau_2)
       \overline{u_\mu(\tau_1)}u_\nu(\tau_2)\,
                              d\mu_k(\tau_1)d\mu_k(\tau_2).
```

Then

```math
       \|\mathcal B_Cu\|_{L^2([H],\mathrm{prob})}^2
                              =\tfrac12\mathscr Q_F(u).
 \tag{FD8}
```

Both source variables remain on the classical
$`SL_2(\mathbb Z)`$ domain. No Hilbert modular
fundamental-domain integration or classical/adelic
source norm conversion is introduced; the factor in
FD8 comes solely from FD7.

These are absolute integrals for the fixed lattice.
At fixed finite level, the compact anisotropic
quotient has finitely many compact real components.
Their lattice families give a uniform polynomial
modular-cusp bound for theta and its fixed geometric
derivatives. Source decay permits Fubini. In particular
$`\mathscr Q_F(u)\ge0`$, without asserting pointwise
positivity of its matrix entries.

Let $`X_1,X_2`$ be an orthonormal tangent basis for
the primary curvature-minus-one plane. Move right
Lie derivatives to their Schwartz vectors and form
the corresponding quadratic forms
$`\mathscr Q_F^{(1)},\mathscr Q_F^{(2)}`$;
write $`\mathscr Q_F^{(0)}=\mathscr Q_F`$.
Right compact invariance of $`G=\mathcal B_Cu`$ yields

```math
       \|G\|_{H^1([H],\mathrm{prob})}^2
                     =\tfrac12\sum_{i=0}^2\mathscr Q_F^{(i)}(u).
 \tag{FD9}
```

The sum over the two tangent vectors is compact-invariant;
the individual terms need not be. No curve Laplace
eigenvalue is inferred from an ambient eigenvalue.

## 5. The retained marked finite volume

Fix a product Haar measure $`dh=dh_\infty\,dh_f`$
on $`H(\mathbb A_F)`$ as follows. On the primary
real identity component, the compact $`SO(2)`$
has mass one and its quotient measure is hyperbolic
area. All other infinite compact factors have mass
one. Use the translated measure on the other primary
component. Define

```math
 \tau_{\mathrm{phys}}=\mathop{\mathrm{vol}}([H],dh),
 \qquad
 \kappa_H=\mathop{\mathrm{vol}}(K_H,dh_f).
```

Both symbols use this product measure, not an unstated
conversion of GQT's convention. Their ratio is unchanged
by rescaling $`dh_f`$.

Quotient disintegration over the marked components,
including their finite orbifold stabilizers, gives

```math
 V_{\mathrm{all}}:=
        \sum_{\text{all marked }j}\mathop{\mathrm{area}}(Y_j)
                    =\frac{\tau_{\mathrm{phys}}}{\kappa_H},
 \tag{FD10}
```

and, for every $`K_H`$-fixed, right
$`K_\infty`$-invariant scalar $`G`$,

```math
 \sum_{\text{all }j}\int_{Y_j}
                  (|G|^2+|\nabla G|^2)\,dA
          =V_{\mathrm{all}}\|G\|_{H^1([H],\mathrm{prob})}^2.
```

All primary real components can be represented by the
identity component using the rational integral element
$`r=m_{-1}\oplus1`$. It reverses the primary time
orientation and belongs to the finite source-fixing
$`K_H`$. This recovers AP's $`H(F)^+`$ notation
without changing the quotient formula.

The packet meets only a subset of these marked
components. Positivity and FD9 give

```math
 \sum_{j\text{ meeting the packet}}\int_{Y_j}
                        (|G|^2+|\nabla G|^2)\,dA
   \le\tfrac12 V_{\mathrm{all}}
                           \sum_{i=0}^2\mathscr Q_F^{(i)}(u).
 \tag{FD11}
```

Combine this with
[AP8](torus-packet-curve-axes.md#4-the-packet-trace-inequality-with-exact-multiplicities)
and $`u=\mathcal J_Af`$:

```math
 \frac1{h_T}\sum_c|\mu_c(\mathcal B_Ef)|^2
     \le\frac{V_{\mathrm{all}}}{h_TL_*}
                    \sum_{i=0}^2\mathscr Q_F^{(i)}(\mathcal J_Af),
 \qquad L_*\le1/10.
 \tag{FD12}
```

There is no further determinant-component factor in
this full theta-pair kernel. Individual
special-orthogonal components are not identified,
and $`V_{\mathrm{all}}=\tau_{\mathrm{phys}}/\kappa_H`$
remains. Maximal-order area cannot replace it without
the actual index and component comparison.

The central-value quadratic form, its two tangent
derivatives and its finite source still require a
quantitative bound. The absolutely integrable
high-rank rational open-kernel estimate CK3 cannot
replace this rank-three $`F`$-group central value.

A [toric central-value continuation](toric-packet-central-value-gram.md)
retains the entire packet Gram matrix, bounds its one-dimensional
character block by two, and isolates the actual test-vector costs in
the classical toric period formula. The resulting positive spectral
average and source-specific curve norm still need quantitative bounds.

## Written-proof review

The coordinating and five-flow researchers independently
read the complete actual FD1--FD12 scratch and passed
the mathematics. Both read the specified GQT v3
probability and anisotropic-formula passages. The
second review also reread the saved AP reduction.
The classical Eisenstein normalization explicitly
excludes FD7's factor one half before FD8 applies it.

The coordinating and five-flow researchers then read the complete
saved proof and both navigation changes. Both passed the final
mathematical and navigation review on the saved files.
No numerical tests or Lean verification are claimed.
