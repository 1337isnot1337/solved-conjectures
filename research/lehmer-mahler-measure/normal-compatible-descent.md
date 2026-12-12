# Compression and total Mahler descent in arbitrary signature

**Supporting research reduction, 2026-11-29.** This extends the
[norm-one compression](periodic-cusp-completion.md#a-norm-one-crossing-vector-produces-a-smaller-pisot-number)
and positive-completion argument from a Salem pair to the full expanding
spectrum. Complex exterior roots and arbitrarily large negative index
are allowed. The metric compatibility below is a substantive hypothesis;
no universal passing arithmetic completion, or proof of Lehmer's
conjecture, is asserted.

The analytic mechanism is normal compression and multiplicative
eigenvalue comparison, in the classical differentiator and
weak-log-majorization framework.
[Pereira (2003)](https://doi.org/10.1016/S0022-247X(03)00465-7),
[Pereira (2007)](https://doi.org/10.1016/j.laa.2006.02.011).
We give the needed strict inequalities and their integral application
explicitly. The final arithmetic lower bound is
[Smyth's nonreciprocal theorem](https://doi.org/10.1112/blms/3.2.169).

## A compatible positive metric

Let $`\Lambda`$ be an integral lattice with nondegenerate symmetric
form $`J`$, and let $`C`$ be an isometry of this lattice. Let
$`a\in\Lambda`$ be cyclic over $`\mathbb Q`$. Suppose there is a
positive definite real inner product $`K`$ such that $`C`$ is normal
for $`K`$ and

```math
J(a,x)=K(a,x)\qquad\text{for every }x.
```

The metric $`K`$ need not be rational or integral. Normality and
cyclicity imply that $`C`$ has simple complex spectrum and that $`a`$
has a nonzero component in every eigenspace. Put $`Q=\chi_C`$ and
assume $`M(Q)\gt1`$. Since $`C`$ is an isometry, its determinant is
$`\pm1`$, so both expanding and contracting eigenvalues occur.

For a complex invariant subspace $`F`$ of an operator $`T`$ containing
exactly its generalized eigenspaces outside the unit circle, write
$`k=\dim F`$. Its volume expansion, measured with $`K`$, is

```math
\bigl|\det(T|_F)\bigr|=M(\chi_T).
```

For any $`k`$-plane, the volume expansion under the normal operator
$`C`$ is at most the product of its $`k`$ largest eigenvalue moduli.
This follows by diagonalizing $`C^*C`$ and taking its $`k`$th
exterior power. That product is at most $`M(Q)`$.
Let $`E_\gt,E_=,E_\lt`$ denote the spectral spaces of $`C`$ for
moduli greater than, equal to, and less than one. Equality with
$`M(Q)`$ requires

```math
E_\gt\subseteq F\subseteq E_\gt\oplus E_=.
```

Indeed, an optimal exterior vector must include every singular
direction with singular value greater than one and none with singular
value less than one. This remains true with repeated singular values.

## An integral unit vector forces a nonreciprocal compression

**Proposition.** Under these hypotheses, if $`J(a,a)=1`$, there is a
monic integral polynomial $`D`$ having a nonreciprocal irreducible
factor with nonzero constant term and

```math
\vartheta\le M(D)\lt M(Q),
\qquad \vartheta^3-\vartheta-1=0,\quad \vartheta\gt1.
```

Thus a compatible integral unit vector is impossible when
$`1\lt M(Q)\le\vartheta`$. Neither irreducibility of $`Q`$ nor a
bound on the negative index is needed.

**Proof.** The lattice splits integrally as
$`\mathbb Za\perp(\Lambda\cap a^\perp)`$. The projection
$`\Pi x=x-J(a,x)a`$ is also the $`K`$-orthogonal projection.
Consequently the compression
$`T=\Pi C|_{a^\perp}`$ is integral; set $`D=\chi_T`$.

Orthogonal projection cannot increase a volume. Applying the preceding
comparison to the outside invariant space $`F`$ of $`T`$ gives
$`M(D)\le M(Q)`$. If equality held, $`M(D)\gt1`$ and optimality would
force $`E_\gt\subseteq F\subseteq a^\perp`$. This contradicts the
nonzero expanding component of the cyclic vector $`a`$. Hence the
inequality is strict.

The ordinary normal spectral decomposition gives

```math
\frac{D(z)}{Q(z)}
=K\bigl(a,(z-C)^{-1}a\bigr)
=\sum_{\lambda\in\mathop{\rm spec}(C)}
       \frac{w_\lambda}{z-\lambda},
\qquad w_\lambda\gt0,\quad\sum_\lambda w_\lambda=1.
```

Here inner products are extended in the Hermitian convention for the
resolvent calculation. Every pole is simple with nonzero residue, so
$`\gcd(Q,D)=1`$.

Let $`R=\chi_{s_aC}`$, where $`s_a=I-2aJ(a,\cdot)`$ is reflection
in $`a`$, and put $`\epsilon=Q(0)\in\{1,-1\}`$. The determinant
lemma and reciprocity give

```math
zD=\frac{Q+R}{2},\qquad
Q^*=\epsilon Q,\qquad R^*=-\epsilon R,\qquad
Q=zD+\epsilon D^*.
```

The stars use the actual degrees, including degree $`\deg Q-1`$ for
$`D`$. If every nonzero-root irreducible factor of $`D`$ were
reciprocal up to sign, we could write
$`D=z^s B`$ with $`B^*=\eta B`$, $`\eta\in\{1,-1\}`$.
The last identity would become
$`Q=B(z^{s+1}+\epsilon\eta)`$. Coprimality forces $`B=1`$, making
$`Q`$ cyclotomic, contrary to $`M(Q)\gt1`$.
Smyth's theorem applies to a nonreciprocal factor of $`D`$ and gives
$`M(D)\ge\vartheta`$. This proves the proposition.

## Reflection decreases the entire expanding product

**Proposition.** With the same compatibility and cyclicity, allow any
positive squared norm $`J(a,a)=K(a,a)=c`$. Then

```math
M(\chi_{s_aC})\lt M(Q),
\qquad s_a x=x-\frac{2K(a,x)}c\,a.
```

The reflection need not be integral for this analytic inequality.
It is integral on the orbit lattice when $`c=2`$ and all orbit
pairings are integral.

**Proof.** The reflection is $`K`$-orthogonal, so $`s_aC`$ and
$`C`$ have the same singular values. Its outside invariant subspace
$`F`$ therefore gives $`M(\chi_{s_aC})\le M(Q)`$.
If equality held, optimality would give
$`E_\gt\subseteq F\subseteq E_\gt\oplus E_=`$.
Write $`a_\gt,a_\lt`$ for the nonzero corresponding components of
$`a`$, and choose $`v=C^{-1}a_\gt\in E_\gt`$.
The $`E_\lt`$ component of $`s_aCv`$ is

```math
-\frac{2\|a_\gt\|_K^2}{c}\,a_\lt\ne0.
```

This contradicts invariance of $`F`$ under $`s_aC`$.
The argument bounds the product of all outside moduli, not just the
spectral radius or the number of outside roots.

## A classical gap for a bounded-norm Salem mark

For an irreducible Salem characteristic polynomial, the compatible
mark already supplies the positive-residue input to
[Dobrowolski's discriminant argument, Lemma 1 and Theorem 1 (2008)](https://doi.org/10.4153/CMB-2008-007-9).
The published theorem is phrased for an integer symmetric trace
matrix. Its proof uses a monic integer interlacer and the resulting
discriminant bound; the following argument establishes that input
directly on our integral trace lattice. This is an application of that
classical argument to the present normalization problem, not a new
resolution of its integer symmetric special case.

Suppose that the preceding compatible model has Lorentz signature
$`(2d-1,1)`$, irreducible Salem characteristic polynomial

```math
P(z)=z^d p(z+z^{-1}),
```

and an integral cyclic mark $`a`$ with $`J(a,a)=2q`$, where
$`q\ge1`$ is an integer. Write $`\tau\gt1`$ for the Salem root.
For every prime $`\pi\gt4q`$,

```math
\tau\gt
\left(\frac{\pi}{4q}\right)^{1/(2(\pi+1))}.
\tag{1}
```

In particular, a compatible norm-two mark gives
$`\tau\gt(11/4)^{1/24}\gt1.043`$. No root-generation or orthogonal
basis hypothesis on the positive trace lattice is needed. The
irreducibility of the source characteristic polynomial is essential
to the proof given here: this statement does not silently include
arbitrary cyclotomic padding.

**The integral trace numerator.** Put $`S=C+C^{-1}`$ and
$`V=\mathbb Q[S]a`$. The trace polynomial $`p`$ is irreducible of
degree $`d`$, and $`a`$ is cyclic for $`S|_V`$. The restriction of
$`J`$ to $`V`$ is positive definite. Indeed, in the
$`K`$-orthogonal spectral decomposition the reciprocal real
expanding pair has the same $`S`$-eigenvalue; its projection of
$`a`$ has positive $`J`$-norm by compatibility. Each compact
conjugate pair contributes a positive line. Equivalently,
$`J=K`$ on $`V`$, since $`J(a,\cdot)=K(a,\cdot)`$ and $`S`$ is
selfadjoint for both forms.

Set $`\Lambda_{\rm tr}=\mathbb Z[S]a`$ and $`H=J/2`$ on this
space. This is an integral positive lattice. To check the division
by two, let $`g_j=J(a,C^j a)=g_{-j}\in\mathbb Z`$. In

```math
J(a,S^r a)=\sum_{j=0}^r {r\choose j}g_{r-2j},
```

the noncentral terms pair into even integers, and any central term
is a multiple of $`g_0=2q`$. Selfadjointness gives the same parity
for every pairing of two trace powers. The monic recurrence $`p(S)=0`$
makes $`\Lambda_{\rm tr}`$ a full finitely generated lattice
preserved by $`S`$.

Define

```math
b(y)=p(y)H\bigl(a,(y-S)^{-1}a\bigr).
```

The integral resolvent expansion and the monic polynomial $`p`$
show that $`b\in\mathbb Z[y]`$ has degree $`d-1`$ and leading
coefficient $`q`$. If $`\lambda_1,\ldots,\lambda_d`$ are the
distinct roots of $`p`$, positive spectral decomposition gives

```math
\frac{b(y)}{p(y)}
=\sum_{i=1}^d\frac{w_i}{y-\lambda_i},
\qquad w_i\gt0,\qquad \sum_i w_i=q.
```

Every weight is nonzero by cyclicity. Hence $`b`$ and $`p`$ are
coprime, and

```math
1\le\bigl|\mathop{\rm Res}(p,b)\bigr|
=|\mathop{\rm disc}(p)|\prod_i w_i
\le|\mathop{\rm disc}(p)|\left(\frac qd\right)^d.
\tag{2}
```

For $`q=1`$, this is precisely a monic integer strict interlacer:
the positive resolvent decreases from $`+\infty`$ to $`-\infty`$
between successive poles. It can also be obtained by splitting off
the unit vector $`a`$ integrally and compressing $`S`$ to its
orthogonal complement. The compression need not have a standard
Euclidean lattice; integrality of its characteristic polynomial is
sufficient.

**The fixed-prime determinant argument.** Let
$`P^{[\pi]}(z)=\prod_{P(\alpha)=0}(z-\alpha^\pi)`$. It is monic
integral. Its roots are distinct: Galois transitivity makes all
power fibers have the same size, whereas the unique expanding
root $`\tau^\pi`$ has only one preimage among the roots of $`P`$.
The polynomials $`P`$ and $`P^{[\pi]}`$ are coprime. Otherwise,
applying an automorphism that sends a proposed preimage to
$`\tau`$ would make $`\tau^\pi`$ a root of $`P`$, contrary to
maximality of $`\tau`$.

Frobenius gives $`P^{[\pi]}\equiv P\pmod\pi`$. Consequently their
nonzero resultant is divisible by $`\pi^{2d}`$. Also

```math
\frac{\mathop{\rm disc}(P^{[\pi]})}
     {\mathop{\rm disc}(P)}
=\prod_{i\lt j}
 \left(\frac{\alpha_i^\pi-\alpha_j^\pi}
 {\alpha_i-\alpha_j}\right)^2
\in\mathbb Z\setminus\{0\}.
```

This is a symmetric polynomial in the roots of $`P`$, with integer
coefficients. Finally the reciprocal trace identity gives

```math
|\mathop{\rm disc}(P)|
=|\mathop{\rm disc}(p)|^2\,|p(2)p(-2)|
\ge \left(\frac dq\right)^{2d}.
```

Use the Vandermonde matrix on the $`4d`$ roots of
$`P P^{[\pi]}`$. Its determinant has absolute value at least
$`|\mathop{\rm disc}(P)|\pi^{2d}`$. Hadamard's row bound gives

```math
(4d)^{2d}\tau^{(\pi+1)(4d-1)}
\ge \left|\det\mathcal V\right|
\ge \left(\frac dq\right)^{2d}\pi^{2d}.
```

Since $`2d/(4d-1)\gt1/2`$ and $`\pi/(4q)\gt1`$, this proves
(1). The argument therefore closes the bounded-norm compatible
Salem class once such an integral mark on the unpadded irreducible
model is available.

**Bounded active cyclotomic padding.** The same conclusion, with a
constant depending only on $`q`$ and $`b`$, holds if the compatible
Lorentz model has a positive finite-order complement, and the
characteristic polynomial of its active trace space is the separable
monic integer polynomial $`p(y)A(y)`$, where $`p`$ is the Salem
trace factor and $`A`$ has degree $`b`$ and all roots in
$`[-2,2]`$. Here the integral mark has $`J(a,a)=2q`$ as before.
Assume $`\tau\lt2`$ and set

```math
u=A(S)a,\qquad B=q(9/2)^{2b}.
```

The integral vector $`u`$ has zero projection to the cyclotomic
trace directions and a nonzero projection to every Salem trace
direction. Its $`C`$-cyclic space therefore has characteristic
polynomial $`P`$. Moreover, $`S`$ is selfadjoint for both metrics,
so compatibility of $`a`$ gives compatibility of $`u`$ on the
whole source space:
$`J(u,x)=K(u,x)`$. The restricted cyclic orbit lattice is integral
and Lorentz.

Since $`\|S\|_K=\tau+\tau^{-1}\lt5/2`$, each factor
$`S-\eta I`$ with $`\eta\in[-2,2]`$ has norm less than $`9/2`$.
The integral trace-lattice norm of $`u`$ consequently satisfies

```math
1\le q_u=J(u,u)/2
=H(u,u)\le q(9/2)^{2b}=B.
```

Apply (1) on its irreducible cyclic space. For every prime
$`\pi\gt4B`$ this gives the degree-independent bound

```math
\tau\gt\left(\frac{\pi}{4B}\right)^{1/(2(\pi+1))}.
```

Thus bounded active padding degree can be removed at a bounded
marked-norm cost. No iteration of reflections or increase in the
Salem root is required. The bound deteriorates with $`b`$; this
does not supply a uniform conclusion for unbounded cyclotomic
padding or construct a bounded-norm mark for arbitrary inputs.

### A bounded return period times geodesic length

This extraction allows arbitrarily many active cyclotomic trace
directions. Suppose the compatible Lorentz model is a
semisimple Salem source plus a positive finite-order complement,
and $`a`$ is an integral cyclic mark of squared norm $`2q`$.
Let $`N\ge1`$ be a period of the finite-order complement. Put
$`\ell=\log\tau`$, and assume

```math
N\ell\le L,\qquad
B_L=16q\max\{1,\sinh^4(L/2)\}.
```

Then the original Salem factor has an irreducible compatible
integral realization with marked squared norm $`2q_N`$, where
$`1\le q_N\le B_L`$. In particular, for every prime $`\pi\gt4B_L`$,

```math
\tau\gt
\left(\frac{\pi}{4B_L}\right)^{1/(2(\pi+1))}.
```

The constant depends only on $`q`$ and $`L`$, with no bound on
the auxiliary period or rank. Unlike the preceding degree estimate,
this statement does not require $`\tau\lt2`$.

To prove it, use the integral Chebyshev polynomials
$`\mathcal T_0=2`$, $`\mathcal T_1=y`$, and
$`\mathcal T_{j+1}=y\mathcal T_j-\mathcal T_{j-1}`$. They satisfy

```math
\mathcal T_N(C+C^{-1})=C^N+C^{-N}.
```

The integral vector

```math
u=\bigl(\mathcal T_N(S)-2I\bigr)a
  =(C^N+C^{-N}-2I)a
```

has zero finite-order component. None of the Salem eigencomponents
is killed: for a nonzero eigenvalue $`\alpha`$ the multiplier
$`\alpha^N+\alpha^{-N}-2`$ vanishes only when $`\alpha^N=1`$,
and an irreducible Salem polynomial has no root of unity.
Consequently the $`C`$-cyclic span of $`u`$ has characteristic
polynomial exactly $`P`$. The operator on this span is still
$`C`$, so the expanding root is exactly $`\tau`$.
Selfadjointness of $`S`$ for $`J`$ and $`K`$ transfers
compatibility to $`u`$ on the whole source. The inherited orbit
lattice is integral, and the trace-parity argument gives the
positive integer $`q_N=J(u,u)/2`$.

On every compact trace eigenvalue the filter has absolute value
at most four. On the expanding trace it has value

```math
\tau^N+\tau^{-N}-2
=4\sinh^2(N\ell/2).
```

The positive normal metric therefore gives

```math
q_N=\frac12K(u,u)
\le 16q\max\{1,\sinh^4(N\ell/2)\}
\le B_L.
```

The irreducible bounded-mark estimate proves the assertion. In the
Lorentz hyperbolic model of curvature $`-1`$, $`\ell`$ is the
geodesic translation length: the invariant boost plane has
eigenvalues $`\tau`$ and $`\tau^{-1}`$. Thus this construction
turns a bound on an arithmetic return period times that length
into a uniform gap. It does not establish that any correction
with bounded $`N\ell`$ exists for an arbitrary Salem input.

For irreducible characteristic polynomials with arbitrary complex
exterior roots, the [bounded compatible-mark argument](bounded-compatible-mark-gap.md)
replaces the Salem no-collision observation by a fixed-prime field
tower. It gives a uniform gap for every fixed marked norm, while
retaining the same integrality requirement.

## Canonical reciprocal inputs and positive finite-order additions

The compatibility has an explicit source for every monic irreducible
reciprocal noncyclotomic polynomial $`P`$ of degree $`n=2m`$.
In the number field $`E=\mathbb Q(\alpha)`$, let
$`\iota(\alpha)=\alpha^{-1}`$ and take

```math
\Lambda_0=\mathbb Z[\alpha],\quad Cx=\alpha x,\quad a=1,\quad
J(x,y)=\mathop{\rm Tr}_{E/\mathbb Q}(x\iota(y)).
```

This is a nondegenerate even integral form. Evenness follows from
$`J(x,x)=2\mathop{\rm Tr}_{E^\iota/\mathbb Q}(x\iota(x))`$.
Its negative index is the number of roots of $`P`$ outside the unit
circle, counted with multiplicity: a real reciprocal pair contributes
signature $`(1,1)`$, a complex exterior quartet contributes
$`(2,2)`$, and a unit-circle conjugate pair is positive definite.
In particular, no Lorentz signature is asserted.

Over the real vector space $`E\otimes_\mathbb Q\mathbb R`$, set

```math
K(x,y)=\sum_{\sigma:E\hookrightarrow\mathbb C}
        \mathop{\rm Re}\bigl(\sigma(x)\overline{\sigma(y)}\bigr).
```

It is positive definite, multiplication by $`\alpha`$ is normal, and
$`K(1,y)=\mathop{\rm Tr}(y)=J(1,y)`$. The marked vector has squared
norm $`n`$, and its moments are the integer power sums
$`g_j=\mathop{\rm Tr}(\alpha^j)`$.

These properties persist under a positive finite-order direct summand,
with the same positive form used for its $`J`$ and $`K`$, and under
a common positive scaling of both forms. They also persist on the
combined marked cyclic span. To check nondegeneracy there, its
$`J`$-radical would be $`C`$-invariant and contain a complex
eigenvector $`x`$. Orthogonality to the mark would imply
$`K(x,a)=J(x,a)=0`$, impossible for a nonzero vector in one of the
one-dimensional active eigenspaces of a cyclic normal operator.
Repeated inactive eigenvalues in the added summand cause no problem.

## Periodic root normalization below the plastic measure

The [positive root-padding criterion](periodic-cusp-completion.md#positive-finite-order-padding-of-a-crossing-root)
now applies to this larger class after replacing its Lorentz crossing
hypothesis by the compatibility above. More generally let a compatible
integral cyclic source have mark of squared norm $`2m`$ and
$`1\lt M(Q)\lt\vartheta`$. For each integer scale $`M\gt m`$, prescribe

```math
h=2-\frac{2m}{M}\lt2,\qquad
c_j\equiv-\frac{g_j}{M}\pmod{\mathbb Z},\qquad c_0=h.
```

**Corollary.** Every symmetric positive-definite sequence satisfying
these data is periodic. The existing return-pruned rational Toeplitz
tree therefore terminates and enumerates all completions for this
fixed scale. Every passing completion produces an even integral
norm-two orbit, with the same full noncyclotomic spectrum before
reflection and strictly smaller total Mahler measure after reflection.

**Proof.** The saved Cohen argument is independent of signature: at
mass less than two every completion is either a positive periodic
kernel $`p`$ or $`p+\delta_0`$.
In the second case realize $`p`$ by a positive finite-order orbit and
combine it with the source form divided by $`M`$. The combined mark
has squared norm

```math
\frac{2m}{M}+p_0
=\frac{2m}{M}+\left(2-\frac{2m}{M}-1\right)=1,
```

and every orbit pairing is integral. Its orbit lattice is finitely
generated: the source characteristic polynomial times a polynomial
$`z^N-1`$ is a monic unit annihilator. The active restriction is
nondegenerate and compatible, as proved above. All source expanding
eigenvalues remain active, while the added eigenvalues have modulus
one. Its Mahler measure is therefore $`M(Q)`$.
This contradicts the unit-vector proposition.
Periodicity and finite-tree termination follow exactly as in the
saved proof. A periodic completion instead gives squared norm two;
the reflection proposition proves the strict decrease.

Thus the [two-binomial modular certificate](periodic-cusp-completion.md#a-modular-certificate-using-two-binomial-factors),
including composite scales, overlap removal by the active least common
multiple, and its exact reflected polynomial, works for arbitrary
irreducible reciprocal inputs. Its cyclic rank bound remains
$`2n+1`$, and $`2n`$ when $`1\lt M(P)\lt\vartheta`$:
the budget-one case would already give a forbidden compatible unit
orbit before the optional fixed line.
Every successful norm-two normalization in this small-measure range
has an odd orbit pairing, since otherwise dividing the form by two
would give the same forbidden unit orbit.

There is still no existence theorem for a passing scale or mark.
Repeated positive additions can increase the degree, so strict
measure descent alone does not establish termination or a uniform
gap. Nor does a cyclotomic characteristic polynomial in higher index
imply finite order or supply a Lorentz unit cusp.

## Exact complex-exterior controls

Take $`P=z^4-z^3+3z^2-z+1`$. Its trace polynomial is
$`y^2-y+1`$, so its four roots consist of a nonreal outside conjugate
pair and its reciprocal pair. It has no unit-circle roots and is not
a polynomial in a nontrivial power of $`z`$.
The congruence $`P\equiv(z-1)(z^3-1)\pmod3`$ supplies just one active
fixed positive mark of squared norm two.
The normalized cyclic model has signature $`(3,2)`$, rank five, and

```math
\chi_{s_aC}=(z+1)(z^2-z+1)^2.
```

Its Mahler measure is one. The reflected operator is nevertheless
not of finite order: the exact replay checks
$`B^6\ne I`$ and $`(B^6-I)^2=0`$.

A separate unit-compression control uses
$`P=z^4+5z^3+10z^2+5z+1`$ and scale five.
Since $`P\equiv z^4+1\pmod5`$, a positive signed four-cycle with
unit mark gives a compatible integral unit orbit, without the
optional fixed line. Its compression has polynomial

```math
D=z^7+4z^6+6z^5+2z^4+z^3+3z^2+4z+1.
```

The [exact checker](verify_borcherds_descent.py) checks the cyclic
Gram forms, signatures, integral actions, characteristic identities,
and the nonsemisimple cyclotomic outcome. These finite checks do not
prove the general normal-compression inequalities or a universal
normalization.

Both source quartics are irreducible: neither has a rational root,
and monic integer quadratic factors would have constant terms both
one or both minus one. The first choice would make the corresponding
trace quadratic split over the reals; the second makes the cubic
and linear coefficients opposite, whereas here they are equal and
nonzero.

**Review and replay, 2026-11-29.** The root agent and the independent
five-flow agent reviewed the saved proof, including the strict volume
arguments, coprimality, reciprocal identity, canonical metric,
cyclic restriction, and arbitrary-signature periodicity application.
Both reviewers also checked the saved exact controls and navigation.
The author and root agent each ran the complete changed checker
successfully; the independent reviewer did not rerun it.
These receipts cover the stated
reduction and controls, not a universal existence claim.

**Discriminant application review, 2026-11-29.** The root agent and
the independent five-flow agent reviewed the saved bounded-norm Salem
section and bounded-active-padding corollary. They checked the
normalized integral trace lattice, positive resolvent residues,
discriminant and fixed-prime determinant bounds, the absence of
Salem power collisions, and the norm cost of the integral trace
filter. The primary-source comparison included Dobrowolski's
three-page paper. This symbolic addition required no new numerical
checks; the earlier checker receipts do not claim to verify it.

The same two reviewers also checked the saved return-period-times-length
extraction on 2026-11-29: the integral Chebyshev filter, exact Salem
cyclic spectrum, retained compatibility, even marked norm, and the
uniform filter bound all passed. This was a symbolic review, with
no additional numerical tests.
