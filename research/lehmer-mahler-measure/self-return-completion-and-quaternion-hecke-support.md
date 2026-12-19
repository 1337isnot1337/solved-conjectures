# Self-return completion and quaternion Hecke support

This gives a finite-denominator consequence of an actual integral
self-return of a marked Salem axis. It also identifies an obstruction
to obtaining a class-number saving from that consequence alone: the
explicit integral returns in ER have identity quaternion completion.
The argument gives neither a bound for the diagonal return count nor
equidistribution among quaternion classes.

## 1. The actual return and its quaternion completion

Use one record of the [joint packet JP2–JP4](joint-binary-quaternion-packet.md#2-joint-axes-on-the-actual-compact-quotient).
In its rational coordinates the marked lattice is
$`I\perp M_i\subset E\perp B`$, where $`I`$ is the binary
$`O_E`$-ideal and $`M_i`$ is its auxiliary proper-genus lattice.
The quadratic form is $`N_E\perp N_B`$. Let $`\Gamma_i`$ be
its actual time-preserving integral special orthogonal group.
Write $`P`$ for the primary axis of the rational plane $`E`$.
Suppose $`\gamma\in\Gamma_i`$ and $`\gamma P\ne P`$ are
ultraparallel at distance $`\Delta`$. Write its rational blocks as

```math
 \gamma=\begin{pmatrix}A&V\\ U&W\end{pmatrix},
 \qquad A:E\longrightarrow E,\quad U:E\longrightarrow B,
 \quad V:B\longrightarrow E,
 \quad W:B\longrightarrow B.
 \tag{SH1}
```

Each block preserves the corresponding lattice inclusions. The
adjoint, denoted by a star, is for the original quadratic forms; the
half-polar or full-polar convention gives the same adjoint.
Whenever $`t=\det(1+A)\ne0`$, define

```math
                  h=W-U(1+A)^{-1}V.
 \tag{SH2}
```

Then

```math
 h\in\mathop{\mathrm{SO}}(B)(F),\qquad
 t\in O_F\setminus\{0\},\qquad
 tM_i\subset hM_i\subset t^{-1}M_i.
 \tag{SH3}
```

Here $`h`$ depends on the chosen return representative. It is not
asserted to be a canonical invariant or an injective encoding of a
geometric return.

## 2. Proof of the completion and denominator statements

Orthogonality gives

```math
 A^*A+U^*U=1,\qquad A^*V+U^*W=0,
 \qquad V^*V+W^*W=1.
```

Set $`T=1+A`$. Expanding SH2 using these three identities gives

```math
 h^*h
 =1-V^*V+V^*\bigl[
       AT^{-1}+T^{-*}A^*
       +T^{-*}(1-A^*A)T^{-1}\bigr]V=1.
```

The bracket is the identity because multiplying it on the left by
$`T^*`$ and on the right by $`T`$ yields
$`T^*A+A^*T+1-A^*A=T^*T`$.
For the determinant, let $`p_E`$ be the block projector onto $`E`$.
The Schur determinant identity and $`\gamma^{-1}=\gamma^*`$ give

```math
 \det(\gamma+p_E)
 =\det(1+A)\det h
 =\det\gamma\,\det(1+A^*)
 =\det(1+A).
```

Thus $`\det h=1`$.

Since $`A`$ is an endomorphism of the projective rank-two
$`O_F`$-lattice $`I`$, its trace and determinant are integral.
Moreover $`\mathop{\rm adj}(1+A)=\mathop{\rm tr}(1+A)1-(1+A)`$
preserves $`I`$. Multiplying SH2 by $`t`$ shows
$`thM_i\subset M_i`$. Apply the same construction to the integral
isometry $`\gamma^{-1}`$. Its completion is $`h^*=h^{-1}`$,
and its determinant $`\det(1+A^*)`$ is the same $`t`$.
Thus also $`th^{-1}M_i\subset M_i`$, proving SH3.
No self-duality of $`I`$ or $`M_i`$ is used in this argument.

Locally SH3 puts $`hM_i`$ in the finite set of lattices between
$`tM_i`$ and $`t^{-1}M_i`$. It is locally properly isometric to
$`M_i`$, and it belongs to the same global proper class because
$`h`$ is rational. This is a diagonal point of the finite quaternion
Hecke relation with this support. The statement does not identify
the number of its preimages among returns.

## 3. A nonzero denominator of controlled norm

Let $`\beta`$ be the primitive positive norm-one unit and
$`L=\log\beta`$. The source stabilizer contains its pure
translation, acting trivially on the quaternion complement.
Choose left and right powers of that translation so that both
perpendicular feet have signed parameters in $`[-L/2,L/2]`$
relative to their respective basepoints. This changes neither the
return double coset nor its length.

Among the three further right shifts by $`\beta^n`$,
$`n\in\{-1,0,1\}`$, at least one has $`\det(1+A\beta^n)\ne0`$.
Indeed, in primary light coordinates put
$`A=\left(\begin{smallmatrix}a&b\\ c&e\end{smallmatrix}\right)`$.
Then

```math
 \det(1+A\beta^n)=1+\det A+a e^{nL}+e e^{-nL}.
 \tag{SH4}
```

If this vanished at all three distinct values of $`e^{nL}`$, the
quadratic polynomial obtained after multiplication by $`e^{nL}`$
would vanish identically. Hence $`a=e=0`$ and $`\det A=-1`$,
so $`bc=1`$. This makes $`A`$ an isometry of the light-coordinate
form. Orthogonality would then give $`U^*U=0`$.
The primary quaternion form is positive definite, so $`U=0`$ at
that embedding and hence over $`F`$. Thus $`\gamma E=E`$,
contrary to the distinct-axis hypothesis.

For the selected shift, the exact elementary bound is

```math
                      |N_{F/\mathbb Q}t|
                         \le 4^d e^{2L+\Delta}.
 \tag{SH5}
```

To prove it, choose the common-perpendicular bases of the two real
Lorentz planes. Their compression has diagonal entries
$`\cosh\Delta`$ and $`\cos\varphi`$, where $`\varphi`$ is
the angle between the spacelike axis tangents after parallel
transport. Left and right rebasing multiply this compression by
Lorentz boosts. After the additional shift their total absolute
parameters are at most $`2L`$. Consequently, in a fixed orthonormal
timelike-spacelike frame,

```math
 \|A\|_{\rm Eucl}\le e^{2L}\cosh\Delta,
 \qquad |\det A|\le\cosh\Delta,
 \qquad |\det(1+A)|\le4e^{2L+\Delta}.
```

The determinant bound uses
$`\det(1+A)=1+\mathop{\rm tr}A+\det A`$ and
$`|\mathop{\rm tr}A|\le2\|A\|_{\rm Eucl}`$.
At every other real embedding the full space is positive definite.
The block $`A`$ is an orthogonal compression and has operator norm
at most one, so $`|\det(1+A)|\le4`$. Multiplying these bounds
proves SH5.

Thus, for a Salem generator of measure at most a fixed $`B_0`$
and a return of length at most $`T_0`$, the completion can be chosen
with $`|Nt|\le4^dB_0^2e^{T_0}`$. At a cutoff
$`T_0\le C\log D_F`$, this is a polynomial-discriminant bound,
using the elementary exponential lower bound on discriminants.
It contains no absolute-different factor. This controls the
finite Hecke support, not its diagonal trace or the number of
geometric returns mapping to it.

## 4. The identity completion occurs for actual returns

The integral reflection construction
[ER1 and ER5](explicit-returns-of-the-principal-salem-axis.md#an-arithmetic-upper-radius-for-any-individual-record)
provides actual nontrivial self-returns which have

```math
                              h=1_B.
 \tag{SH6}
```

For the principal construction, at the primary place let
$`e`$ be the timelike binary unit, $`v`$ its spacelike tangent,
and $`b`$ the quaternion unit direction. The return is a boost
of parameter $`2u>0`$ on $`\langle e,b\rangle`$, fixing
$`v`$ and the other three quaternion directions. Put
$`c=\cosh(2u)`$ and $`s=\sinh(2u)`$. On the affected blocks,
$`A=\mathop{\rm diag}(c,1)`$, the nonzero entries of $`U,V`$
are both $`s`$, and $`W`$ has eigenvalue $`c`$ on $`b`$.
The completion has eigenvalue

```math
                         c-\frac{s^2}{1+c}=1
```

on $`b`$, and is already the identity on its orthogonal complement.
Equality at the faithful primary embedding proves SH6 over $`F`$.
Its nonzero denominator is $`t=2(1+c)=4\cosh^2u`$.

The common-norm construction ER5 has exactly the same real block
form after normalizing its represented vectors. Its product of
reflections is integral even when their common norm is a nonunit.
Every record admits such a common represented square and a finite
congruence exponent, so every record admits an ER5 return with
identity completion. The resulting lengths need not be uniformly
small. No assertion about their occurrence below a given cutoff is
being made.

In particular, the identity point of a quaternion Hecke relation
is fixed on every proper class. Its probability mass over the genus
is one. Therefore a class-number reciprocal cannot be supplied just
by observing that a self-return gives a diagonal Hecke point.
One would have to bound the actual return fibers, including this
identity-completion sector at the specified cutoff.

The [integral Gram-pair average IG3 and IG11](integral-gram-pairs-in-the-quaternion-genus.md#1-proper-genus-fixed-gram-matrix-and-statement)
counts represented pairs after forgetting this completion condition.
SH3–SH6 neither improve that average by a class-number factor nor
turn the [self-return criterion CP10](common-perpendiculars-and-normal-directions.md#simultaneous-collars-from-self-returns-alone)
into a uniform count. They isolate finite arithmetic data that a
valid diagonal counting argument must retain.

## Review scope

This is a direct block-matrix and hyperbolic calculation using the
actual JP lattice decomposition, its pure translations, and the
previously reviewed integral ER returns. No external Hecke trace
formula or uniform counting theorem is invoked. The author read the
complete saved proof, and an independent reader checked all 231 lines
at SHA-256
`39f25f4e7ec322810fc2e02d84d10573064fe1d8cc38af15b6c9e1e0766459e1`,
including the determinant identity, both denominator inclusions,
the three-shift argument, the primary height bound and the actual
identity completions. Scoped Markdown, repair idempotence, all four
local targets, control-byte and terminal-newline checks passed.
No diagonal-count estimate is inferred.
