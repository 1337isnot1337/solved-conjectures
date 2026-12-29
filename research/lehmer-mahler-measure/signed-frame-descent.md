# A signed root-frame transport with a displacement certificate

**Supporting reduction, 2026-11-29.** The
[zero-prefix reflection](matrix-cusp-completion.md#a-zero-prefix-reflection-lowers-the-lorentz-rank)
removes a block from one root orbit under a moment condition. This
note gives another conditional reduction, using an orthogonal root
frame fixed by a positive reversing involution. A signed matching
specifies integral reflections that transport the frame to itself.
An explicit inequality on its boost projections certifies a strict
decrease of the house. The same reverser then bounds the degree of
any surviving Salem factor. If the transported isometry has house
one, a fixed causal vector instead gives a maximal unit-paired
isotropic frame for the original Salem polynomial.

The certificate is a hypothesis, not a consequence of sign choices
or of finite ADE frame conjugacy. No universal frame-existence,
iteration, or Mahler-gap conclusion is asserted.

## Hypotheses and construction

Let $`L`$ be an integral Lorentz lattice with form $`J`$ and
signature $`(2d-1,1)`$. Let $`C\in O^+(L)`$ have irreducible
Salem characteristic polynomial $`P`$ of degree $`2d`$, with
expanding root $`\tau\gt1`$. Assume an involutive integral isometry
$`\iota\in O(L)`$ satisfies

```math
\iota C\iota=C^{-1},
\qquad V=\ker(\iota-I)\text{ is positive definite}.
```

The space $`V`$ has dimension $`d`$: the reverser exchanges each
pair of reciprocal eigenspaces, and $`P`$ has no root $`1`$ or
$`-1`$. Its orthogonal complement is the negative eigenspace of
$`\iota`$.

Choose roots $`e_1,\ldots,e_k\in L\cap V`$ with
$`J(e_i,e_j)=2\delta_{ij}`$. Write $`E`$ for their column map,
and $`E^*x=(J(e_i,x))_i`$, so $`E^*E=2I_k`$. The compressed
matrix

```math
A=E^*CE
```

is integral symmetric: reversing and fixing $`E`$ gives
$`E^*CE=E^*C^{-1}E`$. Suppose

```math
A=-B,\qquad B\in M_k(\mathbb Z),\qquad
B^T=B,\qquad B^2=I_k.
```

Such a $`B`$ is a signed permutation matrix with one- and
two-element orbits. This is the signed-matching hypothesis.
Define

```math
R=E+CEB,\qquad
w=\prod_{i=1}^k s_{r_i},\qquad T=wC,
```

where $`r_i`$ are the columns of $`R`$ and
$`s_r(x)=x-J(r,x)r`$ for a norm-two root.

Let $`\ell=\log\tau`$. In the real boost plane choose
$`p,x_0`$ with

```math
J(p,p)=1,\qquad J(x_0,x_0)=-1,\qquad J(p,x_0)=0,
\qquad \iota p=p,\quad \iota x_0=-x_0,
```

with $`x_0`$ future-pointing and the sign of $`p`$ chosen so that

```math
Cx_0=\cosh(\ell)x_0+\sinh(\ell)p.
```

Put $`t_i=J(e_i,p)`$. The extra certificate is

```math
t^TBt\gt0. \tag{1}
```

**Transport lemma.** Under these hypotheses, $`T`$ is an integral
time-cone-preserving isometry, $`\iota T\iota=T^{-1}`$, and

```math
TE=-EB,\qquad 1\le\rho(T)\lt\tau.
```

The positive frame space can be removed on its integral orthogonal
complement. If $`\rho(T)\gt1`$, its expanding Salem factor or
reciprocal quadratic has degree at most $`2(d-k)`$. These conclusions
use $`C`$ itself, without taking a power.
If $`\rho(T)=1`$, the terminal construction below preserves $`P`$
and adds only fixed directions, producing an integral maximal
unit-frame model of negative index $`k`$.

## Integral transport and the unchanged reverser

The roots in $`R`$ are orthogonal, since

```math
R^*R
=2I_k+AB+B^TA+2B^TB
=2I_k.
```

They are integral norm-two vectors, so their commuting reflections
preserve $`L`$ and the timelike cone. Their product is
$`w=I-RR^*`$. Moreover,

```math
R^*CE=A+2B=B,
\qquad
TE=CE-RB=-EB.
```

Consequently $`W=E\mathbb Q^k`$ is positive and invariant under
$`T`$ and $`T^{-1}`$. The lattice
$`L'=L\cap W^\perp`$ is integral, has Lorentz signature
$`(2d-k-1,1)`$, and is invariant under both maps. There is no
assumption that $`L`$ splits as an integral orthogonal direct sum.
All eigenvalues on $`W`$ are $`1`$ or $`-1`$, so restriction to
$`L'`$ preserves the house.

For the reverser, calculate

```math
\iota R=E+C^{-1}EB=C^{-1}RB.
```

Right multiplication by $`B`$ changes only the orthogonal root
basis of the same reflecting space. Hence

```math
\iota w\iota=C^{-1}wC,
\qquad
\iota T\iota=C^{-1}w=T^{-1}.
```

In particular, the positive lattice $`L\cap V`$ is unchanged.
The new trace operator $`T+T^{-1}`$ preserves it and is selfadjoint
for its positive restricted form.

## The displacement calculation

Every $`e_i`$ is perpendicular to $`x_0`$. On the boost plane,
$`C`$ is the Lorentz boost of parameter $`\ell`$, while its
orthogonal complement is positive. Therefore

```math
E^*Cx_0=\sinh(\ell)t,\qquad
(CE)^*x_0=-\sinh(\ell)t,\qquad
(CE)^*Cx_0=0.
```

It follows that

```math
R^*x_0=-\sinh(\ell)Bt,\qquad
R^*Cx_0=\sinh(\ell)t,
```

and thus

```math
-J(x_0,Tx_0)
=\cosh(\ell)-\sinh^2(\ell)t^TBt. \tag{2}
```

Both vectors are future-pointing unit timelike vectors, so the
right side is at least one. In curvature $`-1`$, it is the
hyperbolic cosine of their distance. By (1) that distance is
strictly less than $`\ell`$.

If $`T`$ is hyperbolic, its translation length is
$`\log\rho(T)`$ and is no greater than displacement at any point.
For completeness, decompose a unit timelike point as $`b+u`$
along its boost plane and positive orthogonal complement. If the
boost length is $`\ell_T`$, then

```math
-J(b+u,T(b+u))
=\cosh(\ell_T)(1+\|u\|^2)-J(u,Tu)
\ge\cosh(\ell_T),
```

because $`T`$ is orthogonal on that positive complement. Equality
is attained on its axis. Applying this to (2) gives
$`\rho(T)\lt\tau`$. If $`T`$ is not hyperbolic, its house is
one and the same conclusion holds.

This proof does not claim that the individual new roots are
compatible with the original positive metric, or that each
reflection separately decreases the house. It controls the whole
commuting product by one displacement calculation.

## Why the surviving degree drops by twice the frame size

Suppose $`\rho(T)\gt1`$, and let $`P'`$ be the irreducible
factor containing its expanding root. A time-cone-preserving Lorentz
isometry has only one expanding pair; all other eigenvalues have
modulus one. Thus $`P'`$ is a Salem polynomial or a reciprocal
quadratic, of degree $`2d'`$.

Its rational invariant space $`X`$ is preserved by $`\iota`$,
because $`P'`$ is reciprocal and $`\iota`$ reverses $`T`$.
There are no eigenvalues $`1,-1`$ on $`X`$, so exchanging
reciprocal eigenspaces gives

```math
\dim(X\cap V)=d'.
```

The space $`X`$ is orthogonal to $`W`$: the eigenvalues of
$`T|_W`$ are $`1,-1`$, whereas no eigenvalue of $`T|_X`$ is
their reciprocal. Therefore

```math
X\cap V\subseteq V\cap W^\perp,\qquad
d'\le d-k.
```

This proves the asserted degree bound. It does not require an
integral direct-sum splitting or identify all the extra cyclotomic
factors.

## Relation to the trace model and the remaining certificate

For a canonical root-orbit lattice
$`L=\sum_j\mathbb Z C^j a`$ with irreducible Salem polynomial,
the reverser is $`\iota(C^ja)=C^{-j}a`$. Its fixed lattice is
exactly $`\mathbb Z[C+C^{-1}]a`$. Indeed, if $`q`$ is the
monic trace polynomial of $`P`$, the cyclic module has the form

```math
\mathbb Z[z]/(P)
\cong R_0\oplus zR_0,\qquad R_0=\mathbb Z[y]/(q),
\qquad z^2-yz+1=0.
```

Here the reverser sends $`u+zv`$ to $`u+yv-zv`$. Since
$`R_0`$ is torsion-free, being fixed forces $`v=0`$.
The [trace parity calculation](root-trace-lattice-gap.md#application-to-a-compatible-lorentz-root-orbit)
makes $`J/2`$ integral on this fixed lattice. Thus the transport
preserves this same positive integral lattice and its integral new
trace operator.

For one frame vector with $`J(e,Ce)=-1`$, the certificate is
$`t_1^2\gt0`$, recovering the one-step negative-moment reduction.
For two frame vectors with zero diagonal compression and
$`J(e_1,Ce_2)=\varepsilon\in\{1,-1\}`$, it becomes

```math
-2\varepsilon t_1t_2\gt0.
```

Changing signs of the frame vectors leaves this condition unchanged.
The boost coefficients are real algebraic numbers determined by the
source and frame, so the strict inequality is an exact sign
certificate; no numerical approximation is part of the proof.

A surviving expanding space need not have a nonzero projection of
any remaining unit vector. Consequently a cyclic unit mark for the
next step is not supplied automatically. Finding a certified frame
and retaining such a mark for repeated descent remain open steps.
The terminal construction that follows allows parabolic Jordan
blocks and does not assume that house one means finite order.

## Terminal transport gives a maximal unit frame

Suppose now that $`\rho(T)=1`$. Define rational column maps

```math
Y=(I-C)^{-1}E,\qquad
V_0=(I-C)^{-1}R=Y(I+B)-EB,
\qquad F_j=V_0^*C^jV_0.
```

The inverses exist because the original irreducible Salem
polynomial has no root one. Since $`\iota Y=E-Y`$, the
orthogonality of the reverser and $`E^*E=2I`$ give

```math
Y^*E=I,\qquad Y^*CE=I-B,\qquad E^*R=I,\qquad Y^*R=B.
```

Consequently

```math
V_0^*R=(I+B)B-B=I,\qquad F_0-F_1=I. \tag{3}
```

This identity holds for every signed matching, including mixed
signs. It does not require symmetry of all the $`F_j`$.

**The exact inertia.** A time-cone-preserving Lorentz isometry
whose eigenvalues all have modulus one has a nonzero fixed causal
vector. One way to see this without a semisimplicity assumption
is to projectivize the closed future cone as a closed ball.
The isometry induces a continuous self-map of this ball, so
Brouwer's theorem gives a fixed ray. Its positive eigenvalue
must be one.

Project such a vector orthogonally off the positive invariant
space $`W`$. The result $`h\in W^\perp`$ is still fixed and
causal: subtracting its positive squared projection cannot increase
its norm. It is nonzero because a nonzero causal vector cannot
belong to $`W`$. The relation $`Th=wCh=h`$ now gives

```math
(I-C)h=(I-w)h=RR^*h,\qquad h=V_0(R^*h).
```

Thus the $`k`$-dimensional space spanned by $`V_0`$ contains a
nonzero causal vector. It has dimension $`k`$ by (3). The restriction
of a Lorentz form to such a space has exactly $`k-1`$ positive
directions: it is either Lorentz and nondegenerate, or positive
semidefinite with a one-dimensional null radical. Therefore

```math
n_+(F_0)=k-1,\qquad
\mathop{\rm rank}F_0\in\{k-1,k\}. \tag{4}
```

This includes the parabolic boundary. In particular, no bound on
the negative constant mass in a finite-order orbit is needed.

**Integral orbit pairings.** Put $`G_j=F_j-F_0`$.
Equation (3) gives $`G_0=0`$ and $`G_1=-I`$. Also

```math
2F_j-F_{j-1}-F_{j+1}
=R^*C^jR\in M_k(\mathbb Z).
```

The recurrence proves $`G_j\in M_k(\mathbb Z)`$ for every
integer $`j`$; for negative indices use
$`F_{-j}=F_j^T`$. None of these steps assumes that $`G_j`$
is symmetric.

Realize the rational form $`-F_0`$ on its nondegenerate quotient,
with spanning columns $`q_i`$. Write its dimension as
$`b=\mathop{\rm rank}F_0`$. On the orthogonal sum of the
source space and this fixed space, set

```math
\widetilde C=C\oplus I,\qquad e_i=(v_i,q_i),
```

where $`v_i`$ are the columns of $`V_0`$. Then

```math
\bigl(J(e_i,\widetilde C^j e_l)\bigr)_{i,l}=G_j,
\qquad
J(E_{\rm new},E_{\rm new})=0,\qquad
J(E_{\rm new},\widetilde C E_{\rm new})=-I_k.
```

The total negative index is $`1+n_+(F_0)=k`$ by (4).
The orbit span is the whole displayed rational space:
$`(\widetilde C-I)e_i=(-r_i,0)`$, any nonzero $`r_i`$
is cyclic in the original irreducible source, and the $`q_i`$
span the fixed summand.

The integer span of these orbits is a full lattice. It is finitely
generated by the monic unit characteristic recurrence, its pairings
are integral by the recurrence for $`G_j`$, and it is even
because its orbit generators are null. The vectors
$`e_i,\widetilde C e_i`$ have Gram matrix

```math
\begin{pmatrix}
0&-I_k
\\-I_k&0
\end{pmatrix}.
```

They therefore split off a unimodular hyperbolic lattice
integrally. Its orthogonal complement is positive definite,
so this is exactly an integral unit-paired maximal isotropic
frame. The characteristic polynomial and target measure are

```math
\chi_{\widetilde C}(z)=P(z)(z-1)^b,\qquad
b\in\{k-1,k\},\qquad
M(\chi_{\widetilde C})=\tau.
```

For $`k=2`$, the two possible signatures of the completed lattice
are $`(2d,2)`$ and $`(2d-1,2)`$, according to whether
$`F_0`$ is Lorentz or has a null radical. The original degree
$`2d`$ Salem factor is unchanged in both cases.

This applies the geometric construction behind the
[matrix completion criterion](matrix-cusp-completion.md#the-signature-condition-and-the-exact-target-spectrum),
with the initial pairing and inertia proved here also in the
nonsymmetric case.

## A two-channel alternative and the symmetric terminal case

Because $`B`$ is a signed matching, $`t^TBt`$ is a sum over
blocks of size one or two. If it is positive, at least one block
has positive contribution. Select only that subframe and perform
the transport for its principal block. Thus every certificate in
this note supplies one of these two alternatives:

1. An integral Lorentz isometry with strictly smaller house and
   a surviving Salem factor or reciprocal quadratic of strictly
   smaller degree.
2. An integral maximal unit-frame realization of the original
   $`P`$, of negative index at most two, with only fixed
   cyclotomic additions.

For the second alternative, the
[fixed-index unit-frame theorem](unit-cusp-gap.md#any-fixed-number-of-cusp-channels)
gives

```math
\tau\ge1+\min\{\gamma_1,\gamma_2\}\gt1.
```

The constants are independent of the original degree and lattice.
This is a terminal consequence of a certified transport, not a
claim that the certificate always exists or survives descent.

In particular, set $`\varepsilon=\min\{1,\gamma_1,\gamma_2\}`$.
If there are Salem numbers in $`(1,1+\varepsilon)`$, choose one
of minimum degree in that interval. None of its realizations
satisfying the hypotheses of this note can admit a certified signed
matching. The terminal alternative contradicts the fixed-index gap.
The other alternative would give a lower-degree Salem number in
the same interval. Its factor cannot be a reciprocal quadratic:
a positive expanding integral reciprocal quadratic has integer trace
at least three and expanding root at least
$`(3+\sqrt5)/2\gt2`$, whereas the descended house is less than two.
This conditional exclusion does not supply a qualifying realization
or a signed matching for an arbitrary Salem polynomial.

There is also a direct statement for a terminal full frame with
$`B=I`$, regardless of its size. In general
$`\iota V_0=-V_0B`$; when $`B=I`$ this makes every $`F_j`$
symmetric. The completed unit-frame model therefore has symmetric
compressed moments, by the block-resolvent argument in the matrix
completion note. The
[ten-channel theorem](unit-cusp-gap.md#ten-channels-witness-every-symmetric-expansion)
then gives $`\tau\ge1+\eta_{\rm sym}`$ independently of $`k`$.
No symmetry is asserted for a general mixed-sign matching.

## Review and scope

On 2026-11-29, the coordinating reviewer and `prove_five_flow`
independently checked the initial saved transport proof and README,
then both reviewed the saved terminal extension. Their reviews
passed the reflection and displacement signs, the unchanged
reverser, the factor-degree bound, the fixed-lattice calculation,
the nonsymmetric moment recurrence, the causal-vector inertia
argument including its radical boundary, and the exact integral
unit-frame completion. They also checked the two-channel
alternative, the minimum-degree corollary and its quadratic
exclusion, and the symmetric-terminal gap reference.
This is a supporting conditional reduction, with no priority or
general-realization claim. No numerical tests or Lean verification
were performed for the symbolic argument.
