# Cartan thickness and an exact dynamics transfer target

Arithmetic thickness estimates put the reciprocal field lattice and
its periodic counting measure in a form suitable for dynamics. The
covolume-one lattice and its Euclidean dual both have shortest
vector at least $`1/M(P)`$ along the entire axis. Classical transference
then gives an explicit polynomial-degree radius for an embedded ball
in the physical frame quotient. In the Salem case, the later
[Lorentz packet separation argument](uniform-frame-packet-separation.md)
improves this to a degree-independent physical frame radius on every
torus packet component, and makes sufficiently small returns centralize
the field. Averaging compact holonomy gives a
genuine Cartan-invariant probability without replacing the input by
an uncontrolled power. The final section states the additional drift and
measure-comparison estimates that would bound the
[velocity-normalized shell count](relative-unit-logarithms.md#velocity-normalization-and-the-prime-root-test).
Those analytic estimates are not proved here.

## Exact determinant and shortest-vector thickness

Let $`P`$ be monic, irreducible and reciprocal of degree
$`n=2d\ge4`$, with $`M(P)>1`$. Put
$`E=\mathbb Q(\alpha)`$, $`F=\mathbb Q(\alpha+\alpha^{-1})`$,
and let $`\iota(\alpha)=\alpha^{-1}`$. On $`O_E`$ use

```math
 B(x,y)=\mathop{\mathrm{Tr}}_{E/\mathbb Q}(x\iota(y)),
 \qquad Q_E(x)=B(x,x)/2.
 \tag{V1}
```

At a point $`Z`$ of the reciprocal Cartan axis, the positive
majorant has the
[embedding-coordinate expression](relative-unit-shell.md#arithmetic-statement-and-the-majorant-conventions)

```math
 Q_Z(x)=\frac12\sum_{\sigma:E\hookrightarrow\mathbb C}
             a_\sigma|\sigma(x)|^2,
 \qquad a_\sigma>0,\qquad \prod_\sigma a_\sigma=1.
 \tag{V2}
```

Complex embeddings are counted separately. At a real split trace
place the two weights are $`a,a^{-1}`$; at a complex trace place
they are $`a,a,a^{-1},a^{-1}`$; at compact real trace places
both are $`1`$. Therefore every nonzero integral $`x`$ satisfies

```math
 Q_Z(x)\ge d\,|N_{E/\mathbb Q}x|^{1/d}\ge d.
 \tag{V3}
```

Write $`D=|\mathop{\mathrm{disc}}E|`$. The determinant of $`B`$
on $`O_E`$ has absolute value $`D`$: its matrix is the ordinary
trace-pairing matrix multiplied by the integral involution matrix,
whose determinant is $`\pm1`$. Reversing the negative directions
to form $`B_Z`$ preserves the absolute determinant. The Gram
matrix of the Euclidean squared norm $`Q_Z=B_Z/2`$ has determinant
$`D/2^n`$, so the covolume is exactly

```math
 c_Z=\frac{\sqrt D}{2^d}.
 \tag{V4}
```

The order $`\mathbb Z[\alpha]`$ has finite index in $`O_E`$.
For every conjugate $`\alpha_i`$, the Vandermonde row
$`(1,\alpha_i,\ldots,\alpha_i^{n-1})`$ has length at most
$`\sqrt n\max(1,|\alpha_i|)^{n-1}`$. Hadamard's inequality
therefore gives

```math
 D\le|\mathop{\mathrm{Disc}}P|
   =[O_E:\mathbb Z[\alpha]]^2D
   \le n^n M(P)^{2n-2}.
 \tag{V5}
```

Scale the $`Q_Z`$ realization by $`c_Z^{-1/n}`$ to obtain a
covolume-one lattice $`\Lambda_Z`$. Its first minimum obeys

```math
 \lambda_1(\Lambda_Z)
 \ge\sqrt d\,c_Z^{-1/n}
 =\sqrt n\,D^{-1/(2n)}
 \ge M(P)^{-1+1/n}
 \ge\frac1{M(P)}.
 \tag{V6}
```

Thus $`M(P)\le B_0`$ puts the entire Cartan orbit in the
shortest-vector thick part $`\lambda_1\ge1/B_0`$, with no
field-discriminant or dimension dependence in this numerical
threshold. Compact holonomy rotations preserve the same bound.

A rank-$`j`$ sublattice has minimum at least $`1/B_0`$. Its
open balls of radius $`1/(2B_0)`$ inject into its Euclidean
quotient, so, with $`v_j=\pi^{j/2}/\Gamma(j/2+1)`$,

```math
 \mathop{\mathrm{covol}}(\Lambda')
       \ge v_j(2B_0)^{-j}\qquad(1\le j\le n).
 \tag{V7}
```

The resulting inverse exterior-height bound $`(2B_0)^j/v_j`$
still grows substantially with dimension. Combining primal and dual
thickness with classical transference below gives a polynomial-degree
covering-ball radius in the physical orthogonal frame quotient.
It does not give a degree-uniform radius or identify the constants
of a fixed-coordinate dynamics theorem.

## The normalized dual lattice has the same thickness

Keep the notation of (V1)--(V6), with $`n=2d`$ and
$`D=|\mathop{\mathrm{disc}}E|`$. The same numerical lower
bound holds for the Euclidean dual of the covolume-one Cartan
lattice. This is an arithmetic statement about the full embedding
lattice, not a transference consequence of its first minimum alone.

Let $`\mathfrak D_E^{-1}`$ be the trace-dual fractional ideal:

```math
 \mathfrak D_E^{-1}
   =\{y\in E:\mathop{\mathrm{Tr}}_{E/\mathbb Q}(yO_E)
                          \subset\mathbb Z\}.
```

The majorant's real inner product is
$`\langle x,z\rangle_Z=\tfrac12\sum_\sigma
a_\sigma\sigma(x)\overline{\sigma(z)}`$; conjugate
embeddings are counted separately, and the displayed sum is real.
The weights at conjugate embeddings agree and have product one.
In $`E\otimes_{\mathbb Q}\mathbb R`$ define

```math
 \sigma(v_Z(y))=2a_\sigma^{-1}\overline{\sigma(y)}.
 \tag{V8}
```

This tuple respects complex conjugation. Direct substitution gives
$`\langle x,v_Z(y)\rangle_Z=\mathop{\mathrm{Tr}}(xy)`$.
Every integral linear functional on $`O_E`$ is represented in
this way by a unique $`y\in\mathfrak D_E^{-1}`$. Thus
(V8) is the exact trace-to-Euclidean map identifying the Euclidean
dual of the unscaled Cartan lattice.

For nonzero $`y\in\mathfrak D_E^{-1}`$,
$`|N_{E/\mathbb Q}y|\ge D^{-1}`$. One elementary way to
see this is that the integral trace-pairing matrix has determinant
of absolute value $`D`$, so
$`[\mathfrak D_E^{-1}:O_E]=D`$. Multiplication by $`y`$
sends $`O_E`$ into $`\mathfrak D_E^{-1}`$: for
$`a,b\in O_E`$, $`\mathop{\mathrm{Tr}}(yab)`$ is integral.
In integral bases of these source and target modules, this map has
a nonzero integer determinant. Comparing their covolumes therefore
writes $`|N y|`$ as that positive integer divided by $`D`$.

Using the product-one weights in (V8), AM--GM now gives

```math
 Q_Z(v_Z(y))
   =2\sum_\sigma a_\sigma^{-1}|\sigma(y)|^2
   \ge2n|N_{E/\mathbb Q}y|^{2/n}
   \ge2nD^{-2/n}.
 \tag{V9}
```

The original lattice has covolume
$`c_Z=\sqrt D/2^{n/2}`$. Scaling it by
$`c_Z^{-1/n}`$ scales its Euclidean dual by
$`c_Z^{1/n}`$. Since $`c_Z^{2/n}=D^{1/n}/2`$, the
covolume-one dual $`\Lambda_Z^\#`$ satisfies

```math
 \lambda_1(\Lambda_Z^\#)^2\ge nD^{-1/n},
 \qquad
 \lambda_1(\Lambda_Z^\#)
     \ge\sqrt n\,D^{-1/(2n)}
     \ge M(P)^{-1+1/n}\ge\frac1{M(P)}.
 \tag{V10}
```

The last two inequalities use exactly the discriminant/Hadamard
bound (V5), so no additional field-discriminant hypothesis is
introduced. Combining with (V6),

```math
 \min\{\lambda_1(\Lambda_Z),
              \lambda_1(\Lambda_Z^\#)\}\ge\frac1{M(P)}
 \tag{V11}
```

holds along the entire reciprocal Cartan axis and its compact
holonomy translates. This supplies a degree- and field-independent
lower bound for both normalized first minima when $`M(P)`$ is
bounded. It does not give comparable bounds for every middle-rank
exterior height, nor a uniform estimate for the nonzero terms in
the exact-shell Poisson sum. Those analytic estimates remain
separate from the arithmetic thickness statement.

## Classical transference gives quantitative physical frame thickness

The two first-minimum bounds give a polynomial-degree embedded
frame-ball radius through Banaszczyk's classical transference theorem.
They also separate nonzero integral operators on the field space
and on its ambient matrix space. The physical norms are specified
below; no fixed-coordinate dynamics constants are identified with
them.

### 1. The exact transference dependency

Let $`\Lambda_Z`$ be the covolume-one field lattice at a
reciprocal Cartan frame, and put $`M=M(P)>1`$. Equations (V6) and (V10) give

```math
 \min\{\lambda_1(\Lambda_Z),\lambda_1(\Lambda_Z^\#)\}
       \ge M^{-1}.
 \tag{FT1}
```

These bounds persist under the actual compact holonomy rotations.
Successive minima here are Euclidean lengths, not their squares.
[Banaszczyk, *New bounds in some transference theorems in the
geometry of numbers*, Theorem 2.1, printed p.631](https://doi.org/10.1007/BF01445125)
states
$`\lambda_i(\Lambda)\lambda_{n-i+1}(\Lambda^\#)\le n`$.
The original page was inspected in the
[Göttingen digitization](https://gdz.sub.uni-goettingen.de/content/PPN235181684_0296/1000/0/00000635.jpg);
the METS page label is 631. Applying the case $`i=n`$ to (FT1)
gives

```math
 \lambda_n(\Lambda_Z)\le nM.
 \tag{FT2}
```

Thus there are $`n`$ linearly independent lattice vectors of
length at most $`nM`$. They need not form an integral basis.

### 2. Integral endomorphisms and isometries

If $`0\ne A\in\mathop{\mathrm{End}}_{\mathbb Z}(\Lambda_Z)`$,
at least one of those independent vectors, say $`v`$, has
$`Av\ne0`$. Since $`Av\in\Lambda_Z`$, (FT1) implies

```math
 \|A\|_{\rm op}\ge\frac{|Av|}{|v|}
        \ge\frac1{nM^2},
 \qquad
 \|A\|_{\rm F}\ge\frac1{nM^2}.
 \tag{FT3}
```

In particular, the same lower bound holds for nonzero members of
the integral adjoint lattice
$`\mathfrak g\cap\mathop{\mathrm{End}}_{\mathbb Z}(\Lambda_Z)`$.
For every nonidentity lattice automorphism $`\gamma`$,
$`\gamma-I`$ is such an endomorphism, so

```math
 \|\gamma-I\|_{\rm op}\ge\frac1{nM^2}.
 \tag{FT4}
```

Uniform scalar changes of the field lattice do not change any
matrix operator norm. Thus (FT3)--(FT4) have the same values in
the unscaled physical majorant coordinates.

For the Salem Lorentz model, [UB4](uniform-frame-packet-separation.md#2-integral-isometries-are-uniformly-separated-from-the-identity)
strengthens the Frobenius displacement bound to
$`\|\gamma-I\|_{\mathrm F}\ge1/(2M)`$ for every nonidentity
integral isometry. It uses the later integral Lie-lattice minimum
and applies on every norm-one torus packet component. The
all-signature operator-norm statement FT4 remains as written.

### 3. An explicitly defined frame-ball radius

Realize the quadratic form in a majorant-orthonormal frame, and
let $`G`$ be its identity-component real orthogonal group.
Use the left-invariant path metric whose tangent norm at the
identity is the matrix Frobenius norm. Let
$`\Gamma_Z\subset\mathop{\mathrm{Aut}}(\Lambda_Z)\cap G`$
be any subgroup. For a piecewise smooth path $`g(t)`$ starting
at $`I`$, write $`X(t)=g(t)^{-1}g'(t)`$. Grönwall's inequality
and integration of $`g'=gX`$ give

```math
 \|g(1)-I\|_{\rm op}
 \le \exp\!\left(\int_0^1\|X(t)\|_{\rm F}\,dt\right)-1.
```

Combining with (FT4), every nontrivial deck transformation has

```math
 d_G(I,\gamma)\ge\log\!\left(1+\frac1{nM^2}\right).
 \tag{FT5}
```

Consequently the projection $`G\longrightarrow\Gamma_Z\backslash G`$
is injective on the open ball about $`I`$ of radius

```math
 r_{\rm frame}
 =\frac12\log\!\left(1+\frac1{nM^2}\right)
 \ge\frac1{4nM^2}.
 \tag{FT6}
```

Indeed two points in that ball identified by a deck transformation
would, by the triangle inequality and left invariance, move the
center by less than $`2r_{\rm frame}`$. At a frame represented
by $`g`$ in a fixed quotient $`\Gamma\backslash G`$, the same
argument uses $`g^{-1}\Gamma g`$ and its physical lattice
$`g^{-1}\Lambda`$. It therefore applies along the whole Cartan
path and its compact-holonomy translates.

The radius in (FT6) is a covering-map injectivity radius: an
embedded ball in the frame group. No bound for the injectivity
radius of the Riemannian exponential map, or for a quotient by a
compact stabilizer, is being asserted.

### 4. Transport and the remaining arithmetic height

For an invertible real matrix $`h`$, conjugating an integral
endomorphism from $`\Lambda_Z`$ to $`h^{-1}\Lambda_Z`$ gives

```math
 \|h^{-1}Ah\|_{\rm op}
 \ge\frac1{nM^2\,\|h\|_{\rm op}\|h^{-1}\|_{\rm op}}.
 \tag{FT7}
```

Thus the frame-ball argument also gives the corresponding
condition-number loss at a translated frame, without assuming
that it still lies on the original Cartan path.
For the [short-root matrices](root-unipotent-shell.md#2-a-short-root-estimate-and-its-degenerate-cases)
$`u_v(s)=I+sN_v+s^2N_v^2/2`$, one has
$`\|N_v\|_{\rm op}\le2`$, $`\|N_v^2\|_{\rm op}=2`$, and hence
$`\|u_v(\pm s)\|_{\rm op}\le(1+|s|)^2`$.
The same upper bound holds for the [elementary long-root
matrices](root-unipotent-shell.md#3-long-roots-and-the-collective-gaussian-block), where the quadratic term vanishes. In particular,

```math
 r_{\rm frame}(Z u_v(s))
 \ge\frac12\log\!\left(
          1+\frac1{nM^2(1+|s|)^4}\right).
 \tag{FT8}
```

This controls this specific thinness gate, with degree and root
parameter visible. It does not furnish a dimension-uniform
equidistribution estimate.

### 5. The ambient adjoint endomorphism lattice

The original bound (FT3) applies to endomorphisms of the
$n$-dimensional field space. A projector onto a Lie subalgebra
instead acts on a subspace of the matrix space. The following
separate estimate controls that ambient matrix representation.

Write $\mathcal A=\mathop{\mathrm{End}}_{\mathbb Z}(\Lambda_Z)$,
with the Frobenius norm inherited from the physical field metric.
Applying (FT2) to the primal and dual lattices gives independent
vectors $x_i\in\Lambda_Z$ and $`y_j\in\Lambda_Z^\#`$,
each of length at most $nM$. Their rank-one operators

```math
 A_{ij}(z)=\langle z,y_j\rangle x_i
       \in\mathcal A,
 \qquad \|A_{ij}\|_{\rm F}=|x_i||y_j|\le n^2M^2
 \tag{FT9}
```

are $n^2$ linearly independent matrices. They need not form an
integral basis of $\mathcal A$. Any nonzero
$T\in\mathop{\mathrm{End}}_{\mathbb Z}(\mathcal A)$
acts nontrivially on one of them. Its nonzero image has Frobenius
norm at least $1/(nM^2)$ by (FT3). Thus, for the operator norm
induced by the Frobenius norm on the matrix space,

```math
 \|T\|_{{\rm F}\to{\rm F}}\ge\frac1{n^3M^4}.
 \tag{FT10}
```

In particular, let $P$ be a rational projector on
$\mathop{\mathrm{End}}_{\mathbb Q}(E)$ with a known positive
integer denominator $D_H$ satisfying $D_HP(\mathcal A)\subset\mathcal A$.
For example, a rational projector onto $\mathop{\mathrm{Lie}}H$
can be extended to this ambient rational matrix space; its chosen
extension and denominator must be specified.
Since $C,C^{-1}$ preserve $\Lambda_Z$, $\mathop{\mathrm{Ad}}C$
is an integral automorphism of $\mathcal A$. Equation (FT10) gives

```math
 \| (\mathop{\mathrm{Ad}}C) P
           (\mathop{\mathrm{Ad}}C)^{-1}-P
       \|_{{\rm F}\to{\rm F}}
       <\frac1{D_H n^3M^4}
 \quad\Longrightarrow\quad
 (\mathop{\mathrm{Ad}}C)P(\mathop{\mathrm{Ad}}C)^{-1}=P.
 \tag{FT11}
```

Equality makes the image of $P$ invariant under $\mathop{\mathrm{Ad}}C$.
The denominator $D_H$ remains an additional arithmetic input:
this argument does not bound it or the middle exterior heights
used to encode rational subgroups. Nor does it control a change
from the physical matrix norms to prescribed rational-coordinate
norms in a dynamics theorem.

## All trace-field lines have a uniform middle-rank volume bound

There is a stronger bound for a distinguished family of rank-$`d`$
sublattices: intersections with **every** one-dimensional
$`F`$-subspace of $`E`$. Write $`D_F=|\mathop{\mathrm{disc}}F|`$
and $`D_E=D`$. For $`v\in E^\times`$, put
$`I=\{a\in F:av\in O_E\}`$ and $`\eta_v=v\iota(v)`$.
Then $`I`$ is a nonzero fractional $`O_F`$-ideal, and
$`O_E\cap vF=vI`$ is saturated of rank $`d`$. For
$`a,b\in I`$, the product $`(va)\iota(vb)=\eta_vab`$
belongs to $`O_E\cap F=O_F`$. Thus $`\eta_v I^2`$ is integral and

```math
 |N_{E/\mathbb Q}(v)|\,N_F(I)^2\ge1.
 \tag{F1}
```

In the standard Minkowski metric on $`F`$, with complex coordinates
weighted by two, $`I`$ has covolume $`\sqrt{D_F}N_F(I)`$.
The metric pulled back from $`Q_Z`$ on $`vF`$ multiplies the
coordinate at a split real place by
$`(a|v_1|^2+a^{-1}|v_2|^2)/2\ge|\eta_v|`$.
At a compact real place the factor is exactly $`|v_1|^2=\eta_v`$.
At a complex place the factor relative to the standard metric is
again $`(a|v_1|^2+a^{-1}|v_2|^2)/2\ge|\eta_v|`$,
and acts on both real coordinates. Consequently the volume factor
is at least $`\sqrt{|N_{E/\mathbb Q}(v)|}`$. By (F1),

```math
 \mathop{\mathrm{covol}}_{Q_Z}(O_E\cap vF)\ge\sqrt{D_F}.
```

Normalizing the full lattice to covolume one scales a rank-$`d`$
volume by $`c_Z^{-1/2}`$. Therefore every such sublattice satisfies

```math
 \mathop{\mathrm{covol}}_{\Lambda_Z}(O_E\cap vF)
 \ge \frac{2^{d/2}\sqrt{D_F}}{D_E^{1/4}}.
 \tag{F2}
```

Here the notation means the image under the same normalization used
for $`\Lambda_Z`$. Compact holonomy is an ambient Euclidean isometry
on both the lattice and its sublattice, so (F2) also holds on its
translates; it need not fix the subspace $`vF`$.

For $`t=\alpha+\alpha^{-1}`$, the order $`O_F[\alpha]`$
has basis $`1,\alpha`$ and relative discriminant $`(t^2-4)`$.
The order-index and discriminant-tower formulas give

```math
 D_E\le D_F^2|N_{F/\mathbb Q}(t^2-4)|.
 \tag{F3}
```

Equivalently, apply the derivative description of the different to
$`X^2-tX+1`$: $`\alpha-\alpha^{-1}`$ belongs to the relative
different. Taking its ideal norm and then using the tower formula
gives (F3). These classical identities are in
[Sutherland, MIT 18.785, Fall 2019, Lecture 12, Theorem 12.17 and
Propositions 12.25, 12.27](https://math.mit.edu/classes/18.785/2019fa/LectureNotes12.pdf).

Let there be $`s`$ real expanding trace places, $`u`$ complex
trace pairs and $`h`$ compact real trace places, so
$`d=s+2u+h`$. Write their expanding logarithms as $`a_i>0`$
and $`b_j>0`$, respectively. Then
$`L=\log M(P)=\sum_i a_i+2\sum_j b_j`$.
The local factors in the norm in (F3) are $`4\sinh^2a_i`$,
at most $`4`$ at compact places, and
$`16(\sinh^2b_j+\sin^2\theta_j)^2\le16\cosh^4b_j`$
at complex places. Hence (F2)--(F3) imply

```math
 \mathop{\mathrm{covol}}_{\Lambda_Z}(O_E\cap vF)
 \ge\prod_i(\sinh a_i)^{-1/2}\prod_j(\cosh b_j)^{-1}
 \ge2^{s/2}e^{-L/2}.
 \tag{F4}
```

The last inequality uses $`\sinh a\le e^a/2`$ and
$`\cosh b\le e^b`$. It is independent of the field and degree.
If $`s=0`$, $`\log\cosh b\le b^2/2`$ gives the sharper
bound $`e^{-L^2/8}`$. If $`s>0`$, concavity of
$`\log\sinh`$ and the same complex estimate give

```math
 \mathop{\mathrm{covol}}_{\Lambda_Z}(O_E\cap vF)
 \ge (\sinh(L/s))^{-s/2}e^{-L^2/8}.
 \tag{F5}
```

For a Salem number $`s=1,u=0`$, so the direct bound (F4) improves
to $`(\sinh L)^{-1/2}`$. A small Salem period therefore forces
large volume throughout this entire family of middle-rank sublattices.
This does not control arbitrary rational subspaces, establish an
intrinsic injectivity radius, or compare the discrete shell count
with its continuous level-volume. Those dynamical implications
remain to be proved.

## An invariant measure retaining compact holonomy

Let $`G`$ be the identity component of the real orthogonal group
of the original field lattice. Choose an arithmetic subgroup
$`\Gamma\subset O(O_E,Q_E)\cap G`$ containing
$`C^\varepsilon`$; the full integral isometry group in $`G`$
is one choice. Here
$`\varepsilon\in\{1,2\}`$ is the existing orientation choice.
At a base frame $`g_0`$, write the Cartan and compact parts as

```math
 C=g_0a_Lmg_0^{-1},\qquad L=\log M(P),
 \qquad m\in K,\qquad ma_t=a_tm.
 \tag{W1}
```

Here $`a_t`$ is the reciprocal Cartan group, and $`K`$ fixes
the reference negative plane. If $`C\notin G`$, read (W1) in
the full orthogonal group; its $`\varepsilon`$-th power lies
in $`G`$. Let $`T`$ be the compact closure of the cyclic group
generated by $`m^\varepsilon`$. Define

```math
 \int F\,d\mu
  =\frac1{\varepsilon L}\int_0^{\varepsilon L}
          \int_T F(\Gamma g_0a_tk)\,dk\,dt.
 \tag{W2}
```

This is an $`a_t`$-invariant probability on a compact immersed
abelian orbit. Indeed,
$`C^\varepsilon g_0=g_0a_{\varepsilon L}m^\varepsilon`$,
so an endpoint shift in $`t`$ is left multiplication by an element
of $`\Gamma`$ and right translation of $`k`$ by
$`m^{-\varepsilon}`$. Haar measure on $`T`$ is unchanged.
Splitting the parameter interval at its endpoints proves invariance
under every shift. This also covers finite holonomy.

For a right-$`K`$-invariant radial count, the inner average is
redundant. Thus (W2) retains the original Cartan-period average even
when the axis does not lift to a closed $`A`$-orbit in the frame
quotient. No uncontrolled power is used to remove rotations.

## The globally defined shell test

For $`0<r\le1/2`$ and a negative plane $`Z`$, put

```math
 S_r(Z)=\frac12\sum_{\substack{x\in O_E\\Q_E(x)=d}}
 H_p\left(\sqrt{\frac{-Q_E(x_Z)}{r^2(d-Q_E(x_Z))}}\right).
 \tag{W3}
```

This is $`\Gamma`$-invariant and right-$`K`$-invariant on the
frame quotient. It is nonnegative and locally bounded: its nonzero
summands have majorant norm below $`d(1+r^2)/(1-r^2)`$, so
only finitely many appear on a compact set. On the Cartan axis,
$`\mu(S_{1/2})=\mathcal B_{\rm shell}`$ and
$`\mu(S_{r_d})=\mathcal B_{\rm units}`$, where
$`r_d=(8d+1)^{-1/2}`$. The second equality uses the
[thin-shell lemma](relative-unit-shell.md). Away from the axis,
(W3) still sums over the entire integral shell, rather than a set
of relative units that need not be $`\Gamma`$-invariant.

For the velocity $`\nu`$ from
[(N1)](relative-unit-logarithms.md#velocity-normalization-and-the-prime-root-test),
the sharpened lower bounds give

```math
 \mu(\nu S_{1/2})\ge\frac1{12\sqrt{17}\,L},
 \qquad
 \mu(\sqrt d\,\nu S_{r_d})\ge\frac1{72L}.
 \tag{W4}
```

Thus either $`F_0=\nu S_{1/2}`$ or
$`F_0=\sqrt d\,\nu S_{r_d}`$ is a concrete nonnegative
test whose uniformly bounded average would imply a gap for $`L`$.
The velocity factors are necessary for this full-scope target:
[(N5)–(N7)](relative-unit-logarithms.md#velocity-normalization-and-the-prime-root-test)
give irreducible fixed-measure extensions contradicting the
corresponding raw upper bounds.

## Source-matched drift and expanding thickening

Suppose a one-parameter unipotent group is normalized by

```math
 u_ra_t=a_tu_{e^{\chi t}r},\qquad\chi>0.
 \tag{W5}
```

For right actions put $`P_tF(x)=\int_0^1F(xu_ra_t)\,dr`$.
Invariance of $`\mu`$ gives the exact identity

```math
 \mu(P_tF)
  =\frac1{e^{\chi t}}\int_0^{e^{\chi t}}
          \mu(F\circ u_v)\,dv
  =:\mu_{U,e^{\chi t}}(F).
 \tag{W6}
```

This is expanding thickening. In
[Mohammadi–Oh, *Isolations of geodesic planes*, (1.15) and Appendix 11](https://math.berkeley.edu/~amirmo/MF.pdf),
$`u_r`$ is lower triangular and
$`a_t=\mathop{\mathrm{diag}}(e^{t/2},e^{-t/2})`$, so
$`\chi=1`$. Their compact-ambient-quotient Proposition 11.4
proves, for their return function $`F_s`$ associated with closed
$`H=\mathrm{PSL}_2(\mathbb R)`$ orbits $`Y,Z`$ in compact
$`\Gamma\backslash\mathrm{PSL}_2(\mathbb C)`$,

```math
 P_tF_s\le\tfrac12F_s+
       c\,\epsilon_X^{-4}\alpha_s^4\mathop{\mathrm{Vol}}(Z),
 \qquad \alpha_s=(1-s)^{-1/(1-s)},\quad 1/3\le s<1.
 \tag{W7}
```

Corollary 11.8 integrates this using $`H`$-invariant probability,
which is $`P_t`$-stationary. Our measure is only
$`A`$-invariant; (W6) is the applicable relation. Their $`F_s`$
is not asserted to equal or uniformly dominate (W3). Ambient
injectivity, cycle volume, representation dimension and the root
rate $`\chi`$ must remain explicit in any adaptation. The
general geometrically finite case uses additional height and
Bowen–Margulis–Sullivan data; it is not covered by (W7).

## The additional comparison that would give an upper bound

Let $`F\ge F_0\ge0`$ be locally integrable for all displayed
measures. Suppose an actually proved drift gives, almost everywhere
for $`\mu`$,

```math
 P_tF\le\rho F+B,\qquad 0\le\rho<1,
 \tag{W8}
```

and suppose independently that the expanding thickening satisfies

```math
 \mu_{U,e^{\chi t}}(F)\ge\kappa\mu(F)-D,
 \qquad \kappa>\rho,\qquad D\ge0.
 \tag{W9}
```

Then (W6) and integration of (W8) prove

```math
 \mu(F_0)\le\mu(F)\le\frac{B+D}{\kappa-\rho}.
 \tag{W10}
```

Combined with (W4), this yields, respectively,

```math
 L\ge\frac{\kappa-\rho}{12\sqrt{17}\,(B+D)}
 \quad\text{or}\quad
 L\ge\frac{\kappa-\rho}{72(B+D)}.
 \tag{W11}
```

The needed estimate is a uniform bound for
$`(B+D)/(\kappa-\rho)`$. For a drift modeled on (W7), it must
include the volume and injectivity factors after normalizing the
comparison $`F\ge F_0`$. Spectral gap alone does not establish
(W9); $`A`$-invariance gives (W6), not stationarity.

Equivalently, a defect estimate
$`\mu(F)-\mu_{U,e^{\chi t}}(F)\le\theta\mu(F)+D`$
would have to satisfy $`\theta<1-\rho`$, in which case
$`\kappa=1-\theta`$. This identifies the additional inequality
to test against shell geometry and arithmetic. No drift or defect
bound for (W3) is claimed.

## Review and verification

**Written review (2026-11-30).** The coordinating and independent
mathematical reviewers passed the complete off-file thickness and
measure arguments, including determinant normalization, the
Hadamard estimate, exterior-volume scope, compact holonomy, radial
invariance and expanding-unipotent sign. Both checked the compact
quotient scope of Mohammadi–Oh's actual Proposition 11.4 and
Corollary 11.8 and the conditional transfer algebra. Both reviewers
passed the final repository proof, velocity normalization, explicit
integral-group hypothesis, dependency links and README summary.
No numerical test, Lean verification, uniform drift comparison or
Mahler gap is claimed.

**Dual-thickness review (2026-11-30).** The coordinating and independent
mathematical reviewers passed the actual off-file proof of (V8)–(V11),
including the trace-to-Euclidean map, codifferent norm bound, complex
embedding multiplicities, covolume normalization and discriminant
estimate. Both reviewers also passed the final repository proof, lead
and README summary. No numerical test, Lean verification or uniform
Poisson-tail estimate is claimed.

**Trace-field-line review (2026-11-30).** Two independent mathematical
reviewers passed the actual off-file proof of (F1)–(F5), including the
fractional ideal norm, real and complex metric determinants, normalization,
relative discriminant, all signature factors and Salem specialization.
Both checked the cited original lecture notes and passed the final
repository proof, scope and README. No numerical test, formal verification, general exterior-height
bound or discrete-count comparison is claimed.

**Transference and frame review (2026-11-30).** The coordinating and
independent mathematical reviewers read the original Banaszczyk
Theorem 2.1 scan and passed the actual (FT1)–(FT11) draft. They checked
the independent-vector arguments, physical Frobenius metric,
covering-ball radius, translated-frame condition number and the
separate ambient adjoint projector domain. Both reviewers also passed
the final saved continuation, corrected earlier scope sentence, lead,
dependency links and README summary. Scoped Markdown and whitespace
checks passed. No numerical test or Lean verification is claimed.
