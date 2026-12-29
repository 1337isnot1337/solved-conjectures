# Uniform physical frame separation for Salem torus packets

**Partial research (2026-11-30).** Every component of the Salem
norm-one torus packet has an embedded physical frame neighborhood of
radius independent of degree, at bounded Mahler measure. Moreover,
a sufficiently small isometry between two packet Cartan lattices
must centralize the field; their packet classes then coincide.

This sharpens the earlier [frame radius FT3--FT6](cartan-dynamics-interface.md#2-integral-endomorphisms-and-isometries)
using the subsequently proved [integral Lorentz Lie minimum LH9](bounded-height-subgroup-escape.md#74-the-whole-integral-lorentz-lie-lattice-is-thick).
It supplies a local separation input for dynamics. It gives no
hyperbolic-base injectivity radius, normalized tube-volume bound,
packet restriction estimate or Mahler gap. The improvement here
has negative index one; the full reciprocal-signature problem remains open.

## 1. Physical normalization and the Lie minimum

Let $`P`$ be the Salem polynomial, $`n=2d`$ and $`M=M(P)>1`$.
Let $`\Lambda`$ be the covolume-one field lattice at any Cartan
point, including its compact holonomy translates. In physical
Euclidean coordinates the quadratic form is a positive scalar
multiple of $`J=\mathop{\mathrm{diag}}(1,\ldots,1,-1)`$.
Uniform scalar normalization of the lattice changes neither its
integral endomorphism algebra nor the physical matrix norm.
Use ordinary Frobenius norm, with no dimension normalization.

The [primal and dual arithmetic estimates](cartan-dynamics-interface.md#the-normalized-dual-lattice-has-the-same-thickness) give

```math
 \lambda_1(\Lambda),\ \lambda_1(\Lambda^\#)\ge M^{-1}.
 \tag{UB1}
```

The saved LH9 theorem gives

```math
 \begin{gathered}
 X\in\mathop{\mathrm{End}}_{\mathbb Z}(\Lambda),\qquad
 X^{\mathsf T}J+JX=0,\qquad X\ne0
 \\ \Longrightarrow\qquad \|X\|_{\mathrm F}\ge M^{-1}.
 \end{gathered}
 \tag{UB2}
```

Its two cases are explicit. If $`X`$ is not nilpotent, the
product of its nonzero eigenvalues is a nonzero integer, so its
operator norm is at least one. If it is nilpotent, the reviewed
Witt-index-one argument gives $`X^3=0`$ and $`\mathop{\mathrm{rank}}X^2=1`$.
The integral rank-one operator is $`X^2=x\otimes y`$ with
primitive $`x\in\Lambda`$ and nonzero $`y\in\Lambda^\#`$.
Thus $`\|X\|_{\mathrm F}^2\ge\|X^2\|_{\mathrm F}=|x||y|\ge M^{-2}`$.
This is the saved proof, not a claim in arbitrary signature.

## 2. Integral isometries are uniformly separated from the identity

Let $`\gamma`$ be a nonidentity integral isometry of $`\Lambda`$.
Both $`\gamma`$ and $`\gamma^{-1}`$ are integral, and

```math
 \gamma^{-1}=J\gamma^{\mathsf T}J,\qquad
 \|\gamma^{-1}-I\|_{\mathrm F}=\|\gamma-I\|_{\mathrm F}.
 \tag{UB3}
```

Put $`X=\gamma-\gamma^{-1}`$. Its adjoint relative to $`J`$
is $`-X`$, so it lies in the integral Lie lattice of UB2.
If $`X\ne0`$, then
$`M^{-1}\le\|X\|_{\mathrm F}\le2\|\gamma-I\|_{\mathrm F}`$.
If $`X=0`$, then $`\gamma^2=I`$. Its minimal polynomial
divides the squarefree polynomial $`t^2-1`$, so a nonidentity
$`\gamma`$ has eigenvalue $`-1`$ and
$`\|\gamma-I\|_{\mathrm F}\ge2`$. In either case,

```math
 \boxed{\gamma\ne I\quad\Longrightarrow\quad
              \|\gamma-I\|_{\mathrm F}\ge\frac1{2M}.}
 \tag{UB4}
```

No degree or integral-basis coordinate bound occurs. The argument
also covers torsion, parabolics and disconnected components of
the integral orthogonal group.

## 3. An embedded frame neighborhood

Let $`G=SO(n-1,1)^\circ`$ and let $`\Gamma_Z`$ be the
integral group expressed at the chosen physical Cartan frame. Set

```math
 U_\varepsilon=\{g\in G:\|g-I\|_{\mathrm F}\lt\varepsilon\},
 \qquad \varepsilon=\frac1{8M}.
 \tag{UB5}
```

The projection $`U_\varepsilon\longrightarrow\Gamma_Z\backslash G`$
is injective. If $`g_1,g_2`$ have the same image, then
$`\gamma=g_1g_2^{-1}\in\Gamma_Z`$. Equation UB3 gives
$`\|g_2^{-1}\|_{\mathrm{op}}=\|g_2\|_{\mathrm{op}}\lt1+\varepsilon`$,
and hence

```math
 \|\gamma-I\|_{\mathrm F}
 \le\|g_1-g_2\|_{\mathrm F}\|g_2^{-1}\|_{\mathrm{op}}
 \lt2\varepsilon(1+\varepsilon)
 \le\frac9{32M}\lt\frac1{2M}.
 \tag{UB6}
```

UB4 forces $`g_1=g_2`$. Passing to a subgroup of the integral
group preserves injectivity. UB1 holds at every Cartan point and
compact holonomy translate, so the same radius works there.
At $`M\le B`$, the fixed radius $`1/(8B)`$ is independent
of field and degree.

## 4. Every torus packet component has the same minima

Use exactly the [packet TC1--TC11](torus-packet-period.md).
Its finite representatives $`a_c\in T(\mathbb A_f)`$ define
invertible fractional $`\mathcal O_E`$ ideals
$`I_c=E\cap a_c\widehat{\mathcal O}_E`$.
Their absolute fractional ideal norms are one: the norm of
$`a_c`$ down to $`\mathbb A_{\mathbb Q,f}`$ is one because
its relative norm to $`F`$ is one. Therefore

```math
 x\in I_c\setminus\{0\}\quad\Longrightarrow\quad
 |N_{E/\mathbb Q}x|=N(I_c)[I_c:x\mathcal O_E]\ge1.
 \tag{UB7}
```

For the ordinary trace pairing $`\mathop{\mathrm{Tr}}_E(xy)`$,
the dual ideal is
$`I_c^\vee=\mathfrak D_E^{-1}I_c^{-1}`$, of norm $`D_E^{-1}`$.
The same index identity gives $`|N_Ey|\ge D_E^{-1}`$ for
nonzero $`y\in I_c^\vee`$. The physical covolume is
$`N(I_c)\sqrt{D_E}/2^d=\sqrt{D_E}/2^d`$.

At a packet Cartan point, write the Euclidean squared norm as
$`\tfrac12\sum_\sigma a_\sigma|\sigma(x)|^2`$, with
$`a_\sigma>0`$ and product one. The Euclidean-dual vector
associated to $`y`$ has coordinates
$`2a_\sigma^{-1}\overline{\sigma(y)}`$, exactly as in
[V8](cartan-dynamics-interface.md#the-normalized-dual-lattice-has-the-same-thickness).
AM--GM and the two norm bounds above give V6 and V10 unchanged:
after covolume normalization, both first minima are at least
$`\sqrt nD_E^{-1/(2n)}\ge1/M(P)`$.

Locally, multiplication by $`a_c`$ is a norm-one isometry from
$`\mathcal O_E`$ to $`I_c`$. Thus the latter is an integral
quadratic lattice, and Sections 1--3 apply to its integral
isometry group. UB4--UB5 hold on **every** packet component and
all its real Cartan and compact holonomy translates, with the
same radius and no $`h_T`$ factor. Componentwise injectivity
alone does not compare different packet components; that is the
next argument.

## 5. Small returns must centralize the field

Place the packet lattices in the same physical real vector space.
Write $`\Lambda_{c,t}=t\Lambda_c`$, with $`t\in T(\mathbb R)`$;
their common covolume normalization is the same for every $`c`$.
Multiplication $`A=m_\alpha`$ has the same physical matrix
at every such frame because it commutes with $`t`$. It
preserves every $`\Lambda_{c,t}`$, is a $`J`$-isometry, and

```math
 \|A\|_{\mathrm{op}},\ \|A^{-1}\|_{\mathrm{op}}\le M(P).
 \tag{UB8}
```

On the split plane its eigenvalues are $`\alpha,\alpha^{-1}`$;
on the compact planes it is a rotation. This proves UB8 in
these physical coordinates.

Suppose a real $`J`$-isometry satisfies

```math
 g\Lambda_{c,t}=\Lambda_{d,s},\qquad
 \|g-I\|_{\mathrm F}\lt\varepsilon_0=\frac1{8M^3}.
 \tag{UB9}
```

Then $`h=g^{-1}AgA^{-1}`$ is an integral isometry of the
source lattice, since $`A`$ preserves both source and target.
The exact commutator identity gives

```math
 \begin{aligned}
 \|h-I\|_{\mathrm F}
 &\le\|g^{-1}\|_{\mathrm{op}}
       \|A(g-I)-(g-I)A\|_{\mathrm F}\|A^{-1}\|_{\mathrm{op}}
 \\ &\lt2M^2(1+\varepsilon_0)\varepsilon_0
 \le\frac9{32M}\lt\frac1{2M}.
 \end{aligned}
 \tag{UB10}
```

UB4 on $`\Lambda_{c,t}`$ forces $`h=I`$, so $`gA=Ag`$.

Restore the real Cartan shifts. The map $`b=s^{-1}gt`$
carries $`I_c`$ bijectively onto $`I_d`$ and commutes with
multiplication by $`\alpha`$. It is $`\mathbb Q`$-linear
on $`E`$ because it maps a full integral lattice in $`E`$
onto another. The centralizer of $`m_\alpha`$ in
$`\mathop{\mathrm{End}}_{\mathbb Q}(E)`$ is $`E`$ itself:
if $`b(1)=x`$, then $`b(p(\alpha))=p(\alpha)x`$ for every
rational polynomial $`p`$. Thus $`b=m_x`$ for $`x\in E^\times`$.
Trace-form preservation and the nondegenerate trace pairing
give $`x\iota(x)=1`$. The ideal equality $`xI_c=I_d`$ implies

```math
 a_d^{-1}xa_c\in
 \widehat{\mathcal O}_E^\times\cap T(\mathbb A_f)=K_{T,f}.
```

Therefore $`c=d`$ as wide torus packet classes. Also
$`g\in T(\mathbb R)`$, because $`s,t,m_x`$ belong to that
torus. Distinct packet classes consequently have no isometry
within Frobenius distance $`1/(8M^3)`$ of the identity, even
after independent real Cartan and compact holonomy shifts.
A small return between these physical frames must belong to
the field centralizer.

## 6. Remaining dynamics estimates

UB5 improves the earlier frame radius of order $`1/(nM^2)`$;
UB9--UB10 additionally separate different packet classes in the
same physical model. Neither identifies this norm with a
fixed-coordinate norm in an external closing theorem, or bounds
the neighborhood's Haar volume in growing dimension. The
arithmetic orthogonal quotient volume is also uncontrolled here.

A short geodesic can close with a substantial compact rotation.
Its integral isometry can therefore be far from the identity in
Frobenius norm despite having small translation length. These
results do not bound $`L_*`$, the hyperbolic-base injectivity
radius or a singular Cartan-period functional. The
[packet convolution argument](packet-convolution-restriction.md)
uses this separation to evaluate a smoothed packet Gram matrix
and obtain a fixed-lattice restriction bound. It retains the
physical ambient-volume and local convolution factors. Uniform
control of those factors and of the
[faster spectral remainder](slow-spherical-channel.md#4-what-is-now-an-arithmetic-period-coefficient)
remains open.

## Written-proof review

The coordinating researcher wrote UB1--UB10. The Mahler and five-flow
researchers independently passed the complete actual scratch proof,
including the packet ideal and dual normalization, integral commutator,
rational centralizer and wide packet-class conclusion. Both also
passed the complete saved proof, Cartan-interface and README changes,
and local navigation. The argument reuses the saved Lie-minimum and
arithmetic-thickness proofs; no new external theorem, numerical test
or Lean verification is used.
