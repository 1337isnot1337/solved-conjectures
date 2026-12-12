# A short vector forced in the normalized trace lattice

**Supporting research theorem, 2026-11-29.** Let a positive integral
lattice carry an integral selfadjoint operator with a cyclic unit
vector, one eigenvalue above two, and all other eigenvalues in
$`[-2,2]`$. If the orthogonal complement of all unit vectors has
no vector of squared norm two, then the expanding reciprocal root
satisfies

```math
\tau\ge\varphi^{1/4},\qquad \varphi=\frac{1+\sqrt5}{2}.
```

The argument permits eigenvalues two and minus two. It uses integral
moments to handle those eigenspaces rather than assuming them absent.
For a compatible Lorentz trace model below this threshold, it forces
a new short vector in the normalized lattice. It does not prove full
root generation or an integral reflection on the original Lorentz
lattice, and it does not settle the general Mahler gap.

## Statement and unit vectors

Let $`L`$ be a positive definite integral lattice, with inner product
$`\langle\cdot,\cdot\rangle`$. Let $`S L\subseteq L`$ be
selfadjoint. Suppose $`a\in L`$ has squared norm one and is cyclic:

```math
\mathbb Q[S]a=L\otimes\mathbb Q.
```

Assume the spectrum of $`S`$, counted with multiplicity, consists of
one $`\lambda\gt2`$ and eigenvalues in $`[-2,2]`$. Set

```math
\tau=\frac{\lambda+\sqrt{\lambda^2-4}}2.
```

Distinct unit-vector lines in an integral positive lattice are
orthogonal, since their inner product is an integer of absolute value
strictly less than one. Choose one vector on each line, with
$`e_1=a`$. Their span $`U`$ is a standard lattice, and integrality
of orthogonal projections gives an orthogonal lattice decomposition

```math
L=U\perp M,\qquad
U=\bigoplus_{i=1}^k\mathbb Ze_i\cong\mathbb Z^k,
\qquad M=L\cap U^\perp.
```

By construction, $`M`$ has no unit vector. If it also has no vector
of squared norm two, each of its nonzero vectors has squared norm at
least three. This includes $`M=0`$.

**Theorem.** Under these hypotheses, if $`M`$ has no vector of
squared norm two, then $`\tau\ge\varphi^{1/4}`$.

We prove the theorem by contradiction, assuming
$`1\lt\tau\lt\varphi^{1/4}`$ throughout the next three sections.
In particular,

```math
\|S\|^2=\lambda^2
\lt 2+\sqrt5
\lt \min\{5,13/3,3+\sqrt2\}.
```

Cyclicity and selfadjointness imply simple spectrum. They also imply
that no nonzero invariant real subspace can be orthogonal to $`a`$:
such a subspace would be orthogonal to every $`S^j a`$. An invariant
subspace containing $`a`$ must be the whole space.

## Integral moments and the endpoint eigenspaces

Write $`\mathcal T_j(y)=2T_j(y/2)`$ for the Chebyshev trace
polynomials, monic for $`j\ge1`$, with $`\mathcal T_0=2`$,
$`\mathcal T_1=y`$ and
$`\mathcal T_{j+1}=y\mathcal T_j-\mathcal T_{j-1}`$. For any unit
vector $`e\in L`$,

```math
g_j(e)=\langle e,\mathcal T_j(S)e\rangle\in\mathbb Z,
\qquad
g_j(e)\le\tau^j+\tau^{-j}.
```

Indeed, the spectral measure of a unit vector is a probability
measure; on $`[-2,2]`$ the values of $`\mathcal T_j`$ lie in
$`[-2,2]`$, and at $`\lambda`$ the value is
$`\tau^j+\tau^{-j}`$. Thus

```math
g_4(e)\lt\varphi+\varphi^{-1}=\sqrt5\lt3,
\qquad g_8(e)\lt\varphi^2+\varphi^{-2}=3.
```

Let $`s_2(e)=\|Se\|^2`$ and $`s_4(e)=\|S^2e\|^2`$.
These are integers, and $`s_2(e)\le4`$. If $`s_2(e)=4`$,
variance gives $`s_4(e)\ge16`$, with equality precisely when
$`S^2e=4e`$. If that equality failed, integrality would imply
$`s_4(e)\ge17`$, and hence

```math
g_4(e)=s_4(e)-4s_2(e)+2\ge3,
```

a contradiction. Consequently

```math
s_2(e)=4\quad\Longrightarrow\quad S^2e=4e.
```

For the cyclic mark itself, $`s_2(a)=4`$ is impossible: it would
restrict its entire cyclic space to the eigenvalues $`2,-2`$.
Thus $`s_2(a)\le3`$.

Decompose the unit columns as

```math
Se_i=A_i+v_i,\qquad A_i\in U,\quad v_i\in M.
```

The matrix with columns $`A_i`$ in the unit basis is integral
symmetric. Call a column active when $`v_i\ne0`$. Since
$`\|Se_i\|^2\le4`$ and nonzero vectors in $`M`$ have squared
norm at least three, an active column has one of these forms:

```math
\|v_i\|^2=4,\ A_i=0;\qquad
\|v_i\|^2=3,\ \|A_i\|^2=1;\qquad
\|v_i\|^2=3,\ A_i=0.
```

In the first case, $`S^2e_i=4e_i`$, so
$`\mathbb R e_i+\mathbb R v_i`$ is an invariant subspace with
eigenvalues $`2,-2`$. If $`a=e_i`$, it contains the cyclic mark
and cannot coexist with $`\lambda\gt2`$. Otherwise it is
orthogonal to $`a`$, again contradicting cyclicity. This case is
excluded.

In the second case, write $`A_i=\sigma e_j`$, where
$`\sigma\in\{1,-1\}`$. Again $`S^2e_i=4e_i`$. The mark
cannot be $`e_i`$, and it cannot be orthogonal to the invariant
plane spanned by $`e_i,Se_i`$. Therefore $`e_j=a`$.
There is at most one such active column: two corresponding unit
vectors would span the at-most-two-dimensional eigenspace sum for
$`2,-2`$, but the image of either would be orthogonal to both.
That image has squared norm four and cannot vanish.

Suppose this unique column exists, so $`Se_i=\sigma a+v_i`$.
Symmetry makes the $`e_i`$ coefficient of $`Sa`$ equal to
$`\sigma`$. Since $`s_2(a)\le3`$, the mark is inactive:
$`Sa\in U`$. Also

```math
Sv_i=4e_i-\sigma Sa\in U.
```

For any inactive column $`j`$, selfadjointness gives
$`\langle Sv_i,e_j\rangle=\langle v_i,Se_j\rangle=0`$.
For any other active column $`j`$, the preceding exclusions leave
only $`A_j=0`$, so the $`e_j`$ coefficient of $`Sa`$ is zero.
These observations, together with its $`e_i`$ coefficient, give

```math
Sa=\sigma e_i,\qquad
Se_i=\sigma a+v_i,\qquad
Sv_i=3e_i.
```

This is an invariant three-space containing $`a`$, with spectrum
$`0,2,-2`$, contrary to expansion and cyclicity. The second active
case is therefore excluded as well.

Every remaining active column has $`v_i^2=3`$ and $`A_i=0`$.
The span of inactive unit vectors is consequently invariant. If it
contains $`a`$, cyclicity forces $`L=U\cong\mathbb Z^k`$.
Otherwise it is orthogonal to $`a`$ and must vanish. Thus, outside
the standard-lattice case, all unit columns satisfy

```math
Se_i=v_i\in M,\qquad \|v_i\|^2=3.
```

## The norm-three columns

Let $`G=(\langle v_i,v_j\rangle)`$. It is positive semidefinite,
integral, has diagonal three, and
$`\lambda_{\max}(G)\le\|S\|^2\lt3+\sqrt2`$.
Every off-diagonal entry is therefore $`0,1`$ or $`-1`$: a larger
absolute value would give a two-coordinate principal eigenvalue at
least five.

The support graph of $`G-3I`$ is a disjoint union of cliques. Otherwise
it has an induced three-vertex path, whose signs can be switched to
positive ones and whose largest eigenvalue is $`\sqrt2`$. That
would give a principal eigenvalue $`3+\sqrt2`$ for $`G`$.
Every triangle has negative edge-sign product, since a positive
product gives a principal eigenvalue five. Switching signs within
each clique consequently puts its Gram block in the form

```math
G_B=4I_b-\mathbf1\mathbf1^T,
\qquad 1\le b\le4.
```

The upper size bound follows from positive semidefiniteness.
Switching a unit vector and its image together preserves all the
lattice and cyclicity statements.

If $`b\ge2`$, the unit component of $`Sv_i`$ for a vertex in this
block has squared norm $`9+(b-1)\ge10`$. Its total squared norm is
at most $`3\|S\|^2\lt13`$. Its component in $`M`$ must therefore
vanish. It follows that the span of the unit vectors in this block
and their images is invariant, with spectrum contained in
$`[-2,2]`$: its squared nonzero eigenvalues are those of $`G_B`$.
The possibly singular size-four Gram block causes no difficulty.
The marked unit is either in this invariant space or orthogonal to
it. Both alternatives contradict cyclic expansion.

Thus every block has size one, and

```math
\langle v_i,v_j\rangle=3\delta_{ij},\qquad
Sv_i=3e_i+w_i,\quad w_i\in M.
```

Now $`\|w_i\|^2\lt4`$, so it is zero or three. Zero would make
the span of $`e_i,v_i`$ an invariant space with spectrum
$`\sqrt3,-\sqrt3`$, giving the same cyclicity contradiction.
Consequently $`\|w_i\|^2=3`$ for every $`i`$.

For $`a=e_1`$ we have

```math
s_2(a)=3,\qquad
s_4(a)=\|3a+w_1\|^2=12,\qquad
g_4(a)=12-4\cdot3+2=2.
```

Put $`D=\mathcal T_4(S)`$. The projection of $`a`$ onto the
$`\lambda`$ eigenspace is nonzero, and
$`\mathcal T_4(\lambda)=\tau^4+\tau^{-4}\gt2`$.
Hence $`Da\ne2a`$. Strict variance and integrality yield
$`\|Da\|^2\ge5`$. But $`\mathcal T_4^2=\mathcal T_8+2`$, so

```math
g_8(a)=\|Da\|^2-2\ge3,
```

contradicting $`g_8(a)\lt3`$. This rules out the nonstandard case.

## The standard case and the constant

If $`L\cong\mathbb Z^k`$, the operator is an integer symmetric
matrix in an orthonormal lattice basis. Its reciprocal characteristic
polynomial

```math
z^k\chi_S(z+z^{-1})
```

has exactly one expanding pair and Mahler measure $`\tau`$.
[McKee–Smyth, Corollary 2](https://arxiv.org/pdf/0907.0371v1) gives
$`\tau\ge\tau_L`$, where $`\tau_L`$ is Lehmer's number.
This exceeds $`\varphi^{1/4}`$. For an exact comparison, the
Lehmer polynomial $`P_L`$ has its unique real root above one at
$`\tau_L`$, and

```math
P_L(7/6)=-\frac{13481789}{60466176}\lt0,
\qquad \varphi\lt\frac53\lt(7/6)^4.
```

Thus $`\tau_L\gt7/6\gt\varphi^{1/4}`$. The standard case
also contradicts the assumed upper bound, completing the theorem.

## Consequence for compatible Lorentz trace models

Take the [compatible Lorentz root model and its trace lattice](root-trace-lattice-gap.md#application-to-a-compatible-lorentz-root-orbit):

```math
S=C+C^{-1},\qquad
\Lambda_{\rm tr}=\mathbb Z[S]a,\qquad J(a,a)=2.
```

The normalized form $`H=J/2`$ makes this a positive integral
lattice with cyclic unit mark $`a`$; all trace pairings for $`J`$
are even. The trace operator has precisely the spectrum required
above. Therefore, if $`1\lt\tau\lt\varphi^{1/4}`$, there is
a vector $`r\in\Lambda_{\rm tr}`$ with

```math
H(r,r)=2,
\qquad H(r,e)=0
\quad\text{for every }e\in\Lambda_{\rm tr}
\text{ with }H(e,e)=1.
```

In the original form, $`J(r,r)=4`$ and $`r`$ is orthogonal to
every norm-two vector of the trace lattice. This is a forced new
short direction, not a conclusion that the trace lattice is generated
by its short vectors.

Because $`r=p(S)a`$ for an integral polynomial $`p`$, the full
metric compatibility also holds for $`r`$:

```math
J(r,x)=J(a,p(S)x)=K(a,p(S)x)=K(r,x).
```

If the trace minimal polynomial is irreducible, the nonzero vector
$`r`$ has nonzero projection to the expanding trace line. Its
Lorentz boost projection is then positive and its mirror crosses the
axis. With cyclotomic trace factors present, this projection must
be checked separately.

Even in the crossing case, reflection in $`r`$ is not automatically
integral on the full Lorentz orbit lattice. Its coefficient is

```math
\frac{2J(x,r)}{J(r,r)}=\frac{J(x,r)}2,
```

which may be half-integral for orbit vectors outside the positive
trace lattice. The theorem supplies the short vector; the arithmetic
reflection condition and a general realization for arbitrary
reciprocal inputs remain separate obligations.

## Attribution and verification scope

The only external gap theorem used here is the cited integer-symmetric
matrix result. The unit decomposition, endpoint analysis, signed
Gram argument and integral Chebyshev variance proof are given in full.
A bounded prior-overlap search on 2026-11-29 used cyclic unit-vector,
integral selfadjoint lattice, rootless-complement and spectral-gap
terminology and checked the cited primary integer-symmetric result.
The additional search coordinated with `prove_three_flow` did not
locate an exact prior statement of this complement theorem. This is
a bounded search, not a priority or exhaustive-literature claim.

On 2026-11-29, the coordinating agent and `prove_five_flow`
independently reviewed the complete saved proof and README. Both
reviews passed, including the endpoint eigenspaces, the exceptional
three-space, the signed Gram blocks and their possible singularity,
the final moment contradiction, and the conditional Lorentz
application. The coordinating agent also independently checked the
displayed exact comparison with Lehmer's number. There is no Lean
verification, new numerical search or new verifier for this symbolic
result.
