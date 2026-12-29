# A dyadic compact-type saving with arbitrary absolute ramification

Let $F_v$ be a dyadic local field, with residue size $q$, uniformizer
$\pi$, $e=v(2)$, and $\delta=v(\mathfrak d_{E/F})$. Use the actual
binary CT vector and a maximal quaternion order in the rank-six
source. Write $A_{e,v}$ for the evaluated scalar Rallis operator
at its unit-normalized seed. The following bounds hold for every
tempered source representation:

```math
 \|A_{e,v}\|\le
 \begin{cases}
 86q^{-e-(e\bmod2)},&\delta=0,
 \\ 86q^{-e+3\delta},&\delta>0 .
 \end{cases}                                                     \tag{KR1}
```

The quaternion algebra may be split or division. No local change
of the CT character is required. In particular, for the original
$B_0=(-3,-1)\otimes F$ source or the even-degree all-finite-split
source, put

```math
 S=\sum_{\substack{v\mid2,\ \delta_v=0\\e_v\text{ odd}}}f_v,
 \qquad q_v=2^{f_v}.
```

On bounded-Mahler families the actual global scalar operator obeys

```math
             \|\mathcal A_6\|
             \le2^{-d-S}\exp(o_B(d)).                            \tag{KR2}
```

This extends the [unramified-base compact calculation](dyadic-compact-type-rallis-gain.md)
to arbitrary dyadic ramification. It preserves the source, periods,
finite orthogonal frame and original scalar metric. It is an upper
bound for the Rallis operator, not a lower bound for multiplication
or inverse-weighted covariance.

For the permitted DF retuning, Section 6 further proves
$`\|\mathcal A_6\|\le2^{-(3d+S)/2}\exp(o_B(d))`$ by retaining the
seed's mass in each compact isotypic summand.

## 1. A congruence fixer for the unchanged vector

Work first with the relative additive character $\psi$ of conductor
$O=O_{F_v}$. The exact character transport and unitary dilation of
[QB6--QB10](quaternion-auxiliary-rallis-interface.md#6-a-rank-six-matrix-envelope-for-all-compact-types)
replace the local scalar integral by one of the same norm whose
seed is the unit-normalized scalar multiple

```math
       e'(x,y)\ \propto\ \phi_E(2x)1_{O_B}(y),
       \qquad \|e'\|_2=1.                                      \tag{KR3}
```

Here $S_E=O_{E_v}$ denotes the quadratic maximal order, including
the split algebra. The literal [CT5--CT7 modulus](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector)
implies that $\phi_E$ is periodic modulo
$\pi^{2e+\delta}S_E$: when $\delta=0$ the modulus is $4S_E$;
when $\delta>0$, $\pi^\delta S_E$ is contained in the relative
ramified prime. Its support is $S_E^\times$.

Thus the binary part of KR3 is periodic modulo
$\pi^{e+\delta}S_E$ and supported on $(1/2)S_E^\times$.
Its Fourier transform for the norm-polar pairing is supported on

```math
       \pi^{-e-\delta}\mathfrak D_{E/F}^{-1}S_E .
```

The norm of an element of this fractional ideal has valuation at
least $-2e-3\delta$, since
$N_{E/F}(\mathfrak D_{E/F})=\mathfrak d_{E/F}$.
Consequently the upper unipotents at depth $2e$ and the lower
unipotents at depth $2e+3\delta$ fix this binary vector. For a
diagonal unit in $1+\pi^{2e+3\delta}O$, both its Weil character
and the change in $\phi_E$ are trivial: the former has conductor
$\delta$, and the latter follows from the displayed additive
period.

The quaternion indicator is fixed by the principal subgroup
$K_1$ of $K=SL_2(O)$. In the split case it is fixed by all of $K$.
In the division case the polar exponents of a maximal order are
$0,0,1,1$; its polar dual has norm values of valuation at least
$-1$. Upper integral unipotents, lower unipotents at depth one
and diagonal units fix the indicator. Its diagonal Weil
character is trivial because the signed determinant of the
quaternion norm is a square. The principal-subgroup assertion
follows by the usual lower-diagonal-upper factorization.
[Maximal-order model QB7--QB8](quaternion-auxiliary-rallis-interface.md#7-two-polar-unit-directions-in-every-maximal-quaternion-order).

Put $K_j=\ker(SL_2(O)\to SL_2(O/\pi^j))$. The same factorization
therefore proves

```math
                 K_Ne'=e',\qquad N=2e+3\delta .                 \tag{KR4}
```

Since $K_N$ is normal in $K$, it fixes the whole cyclic compact
module $`C_{e'}=\mathop{\mathrm{span}}Ke'`$.

## 2. A primitive quadratic character inside each compact type

Set $m=e+3\delta$, so $N-m=e$ and $2m\ge N$. The group
$K_m/K_N$ is the additive group

```math
 \mathfrak{sl}_2(R),\qquad R=O/\pi^e,\qquad
 X=\begin{pmatrix}a&b\\c&a\end{pmatrix}.                         \tag{KR5}
```

Indeed multiplication has no quadratic term modulo $\pi^N$,
and the determinant condition is the trace-zero condition modulo
$\pi^e$. Surjectivity follows from lower, diagonal and upper
generators. The ring $R$ has characteristic two.
Using the primitive additive character
$\psi_e(t)=\psi(\pi^{-e}\widetilde t)$, every character of KR5
has the form

```math
 \chi_Q(X)=\psi_e(A b+B a+C c),
 \qquad Q(s,t)=As^2+Bst+Ct^2 .                                 \tag{KR6}
```

Conjugation by $K$ is the usual change of variables on these
quadratic forms over $R$, up to replacing the acting matrix by its
inverse. This can be checked on the two elementary shears,
the diagonal units and the Weyl matrix. For example one shear
sends $C$ to $C+Bu+Au^2$ and leaves $A,B$ unchanged.

Suppose $3\delta<e$. On the upper-root subgroup of $K_m/K_N$,
KR3 is multiplied, at a point $2x=z\in S_E^\times$, by

```math
 \psi(\pi^{m-2e}u_2^{-2}bN(z))
       =\psi_e(\pi^{3\delta}u_2^{-2}N(z)b),
 \qquad 2=u_2\pi^e .                                         \tag{KR7}
```

The quaternion factor contributes one. All the upper-root
characters in $e'$ therefore have $v(A)=3\delta$. Decomposing
under the entire abelian group does not change this support.
Projecting $e'$ onto an irreducible $K$-isotypic summand commutes
with this decomposition. Every irreducible constituent of
$C_{e'}$ consequently contains a character whose quadratic form
has coefficient ideal $\pi^jR$ for some $j\le3\delta$.

Divide that form by $\pi^j$ and work over
$R_\ell=O/\pi^\ell$, where $\ell=e-j\ge e-3\delta$. The form is
primitive. A change of basis makes its leading coefficient a
unit: if both diagonal coefficients are nonunits and the middle
coefficient is a unit, evaluate it at $(1,1)$. The orbit over
$R$ maps onto its orbit over $R_\ell$.

## 3. A uniform orbit bound over a characteristic-two local ring

Let $R_\ell$ be as above and let $Q$ have unit leading coefficient
$A$. A quadratic polynomial with unit leading coefficient has
at most

```math
                    2q^{\lfloor\ell/2\rfloor}                 \tag{KR8}
```

roots in $R_\ell$. To prove this, translate by a root and divide
by its leading coefficient. The differences of roots satisfy
$z(z+b)=0$. Write $s=v(b)$, capped at $\ell$. If $2s<\ell$,
the solutions lie in the two cosets of
$\pi^{\ell-s}R_\ell$ represented by $0$ and $-b$, and there
are $2q^s$ of them. If $2s\ge\ell$, the solutions are exactly
$\pi^{\lceil\ell/2\rceil}R_\ell$, of cardinality
$q^{\lfloor\ell/2\rfloor}$. This proves KR8.

An isometry of $Q$ in $SL_2(R_\ell)$ has first column $v$ with
$Q(v)=A$. Fixing its second coordinate and applying KR8 to the
first gives at most $`q^\ell\,2q^{\lfloor\ell/2\rfloor}`$ choices.
For each primitive first column choose one second column $w_0$
of determinant one. All others are $w_0+t v$. The condition
$Q(w_0+t v)=C$ is again a quadratic equation with unit leading
coefficient $Q(v)=A$, so KR8 bounds its solutions. Requiring the
remaining isometry equations can only reduce the count. Thus

```math
 \begin{aligned}
 |\mathop{\mathrm{Stab}}_{SL_2(R_\ell)}Q|
     &\le4q^{\ell+2\lfloor\ell/2\rfloor},
 \\ |\mathop{\mathrm{Orb}}Q|
     &\ge\frac{1-q^{-2}}4\,q^{2\lceil\ell/2\rceil}
      \ge\frac3{16}q^\ell .
 \end{aligned} \tag{KR9}
```

We used $|SL_2(R_\ell)|=q^{3\ell}(1-q^{-2})$.
Distinct characters of the normal abelian subgroup have
independent eigenspaces. Translating any one such eigenspace
inside an irreducible compact representation produces its entire
orbit. By Section 2 every constituent of $C_{e'}$ has dimension
at least $(3/16)q^{e-3\delta}$. If $3\delta\ge e$ this conclusion
is automatic from dimension at least one. When $\delta=0$ there
is no division of the form and $\ell=e$, so the stronger bound
in KR9 gives

```math
 \dim\tau\ge
 \begin{cases}
 (3/16)q^{e+(e\bmod2)},&\delta=0,
 \\ (3/16)q^{e-3\delta},&\delta>0 .
 \end{cases}                                                   \tag{KR10}
```

No irreducibility or multiplicity-free claim about the entire
cyclic module is used.

## 4. The full matrix shell sum and scalar compression

Take the full isometric coset module for
$L'=\pi^{e+\delta}S_E\perp O_B$. It contains KR3 and is
$K$-stable. Its binary polar exponents are nonnegative; call
them $a,b$. The four quaternion exponents are $0,0,0,0$
in the split case and $0,0,1,1$ in the division case.
For the Cartan shell indexed by $j\ge1$, the exact exponent
in [QB4--QB6](quaternion-auxiliary-rallis-interface.md#6-a-rank-six-matrix-envelope-for-all-compact-types)
is at most $-j$ in the split case and $1-j$ in the division
case. Hence the full matrix Rallis integral $Z_{L'}$ satisfies

```math
 \begin{aligned}
 \|Z_{L'}\|
 &\le1+(1+q^{-1})\sum_{j\ge1}(2j+1)q^{-j}\le17/2
       &&(B\text{ split}),
 \\ \|Z_{L'}\|
 &\le1+(1+q^{-1})\sum_{j\ge1}(2j+1)q^{1-j}\le16
       &&(B\text{ division}).
 \end{aligned} \tag{KR11}
```

Both maxima occur at $q=2$; the first inner sum there is five.
These bounds have no factor growing with $e$ or $\delta$.
They retain the isometric full coefficient module and all
tempered-source compact types.

The [compact projection inequality KC3--KC4](dyadic-compact-type-rallis-gain.md#1-compact-averaging-before-scalar-compression)
divides this matrix norm by the least constituent dimension of
the cyclic module. Combining KR10 and KR11 gives KR1, since
$16\cdot16/3<86$. The relative-character transport and unitary
dilation preserve the original evaluated scalar norm.

## 5. The global gain and the actual compact Gram

Multiplying KR1 over dyadic places gives the explicit factor

```math
 86^{b_2}\,2^{-d-S}R_{E,2}^{\,3},\qquad
 R_{E,2}=\prod_{v\mid2}q_v^{\delta_v}.                           \tag{KR12}
```

Here $\sum e_vf_v=d$. The previously proved estimates
$b_2=o_B(d)$ and $R_E=\exp(o_B(d))$ absorb the first and last
factors. Cancel the bad normalizing Euler factors before bounding
the other local terms, exactly as in
[QB9--QB12](quaternion-auxiliary-rallis-interface.md#9-the-complete-subexponential-scalar-bound).
Their product and the good Euler product are subexponential.
This proves KR2.

For an additional directional statement, let $G_v$ be the
positive compact-cell operator at the same transported local
seed:

```math
 G_v=J_{e'}^*P_KJ_{e'},\qquad
 P_K=\int_K\overline\pi(k)\otimes\rho_{L'}(k)\,dk .
```

The identity $Z_{L'}=P_KZ_{L'}P_K$ gives
$-16G_v\preceq A_{e,v}\preceq16G_v$. Pull this identity back
through the exact local transports; it defines a compact-cell
operator on the unchanged scalar representation, not a new
global determinant fiber. The different places commute.
Factoring by the positive square roots of the $G_v$, using
KR11 and the other-place scalar bounds, and retaining positivity
of the actual global Rallis operator gives

```math
 \mathcal A_6\preceq \exp(o_B(d))G_2,\qquad
 G_2=\prod_{v\mid2}G_v .                                       \tag{KR13}
```

This is understood on a common finite-level scalar space; extend
by zero if needed. For every actual period representative
$`z\in\mathop{\mathrm{ran}}\mathcal A_6`$ it follows that

```math
 \langle\mathcal A_6^\dagger z,z\rangle
 \ge\exp(-o_B(d))\langle G_2^\dagger z,z\rangle .                 \tag{KR14}
```

Indeed the operator inequality gives
$`\mathop{\mathrm{ran}}\mathcal A_6\subseteq\mathop{\mathrm{ran}}G_2`$.
Apply the variational formula for a positive pseudoinverse to
$\mathcal A_6\preceq cG_2$. This avoids assuming that the two
operators commute at the same place. The inequality retains the
exact compact eigenweights; their overlap with the actual period
source still requires a lower estimate.

For DF's $S=o(d)$ source, KR2 saves an additional factor $2^d$
in its established energy upper bound. The next section gives
a larger saving for that retuned source. Neither comparison
establishes a lower covariance.
[DF4 and the actual choice of source](dyadic-conductor-and-smaller-orthogonal-frame.md#3-realization-and-cost).
[Collar and inverse-weighted packet](integral-norm-plane-projections-and-explicit-collars.md#5-the-part-of-the-packet-in-a-small-rallis-eigenspace).

## 6. Retuned vectors and their compact-type weights

Use exactly the permitted local choices and periods of DF
Section 1. Write $n=e+r$ for its binary additive period.
Thus $r=0$ at relatively unramified places with even $e$,
$r=1$ at relatively unramified places with odd $e$, and
$0\le r\le\delta$ at relatively ramified places. After the
same unitary dilation, the binary vector is periodic modulo
$\pi^r S_E$. Its Fourier transform is supported on
$\pi^{-r}\mathfrak D_{E/F}^{-1}S_E$, whose norm values have
valuation at least $-2r-\delta$.

### 6.1. A shorter normal quotient with square-form labels

Suppose $\ell=e-r-\delta>0$. The retuned seed is fixed by
$K_{2e}$: upper depth $2e$, lower depth $2r+\delta$ and diagonal
depth $\max(n,\delta)$ all suffice. Put $m=e+r+\delta$.
The normal quotient $K_m/K_{2e}$ is
$\mathfrak{sl}_2(O/\pi^\ell)$, with the same character
description as KR6. Its lower unipotents fix the seed since
$m\ge2r+\delta$, and its diagonal subgroup fixes it since
$m\ge n,\delta$. The upper-root calculation therefore shows that
all its characters in the seed are precisely of the shape

```math
                  Q_A(s,t)=As^2,\qquad A\in R_\ell^\times .
                                                                    \tag{KR15}
```

Only some of these labels need occur. Their coefficient $A$
is the unit square $u_2^{-2}$ times the norm of a uniformly
distributed element of $S_E^\times$.

The orbit of $As^2$ consists of $A(us+vt)^2$ with $(u,v)$
primitive. In a characteristic-two local ring, equality of
squares is equivalent to equality modulo
$\pi^{\lceil\ell/2\rceil}$. Every primitive pair lifts to the
first row of an $SL_2$ matrix. Consequently the orbit has exactly
$q^{2\lceil\ell/2\rceil}(1-q^{-2})$ elements. Its intersection
with the labels in KR15 is exactly the unit square class of $A$.
The number of unit square classes in $R_\ell$ is
$q^{\lfloor\ell/2\rfloor}$: the kernel of squaring on units
is $1+\pi^{\lceil\ell/2\rceil}R_\ell$.

The squared modulus of the CT vector is constant on
$S_E^\times$. Normalized additive measure there equals
probability multiplicative Haar. Pushing it through the norm
therefore gives uniform probability on the unit norm image.
This image has index at most two in $O^\times$ and contains
every square. In the unramified and split cases its index is
one. These assertions are the quadratic norm criterion used
in CT; unramified unit norm surjectivity also follows by residue
norms and principal-unit lifting. They remain true in the
quotient modulo $\pi^\ell$.

An irreducible compact constituent contains one orbit of characters
of this normal abelian subgroup: the sum of the weight spaces
over each orbit is a compact-invariant subspace. Thus its isotypic projection
$e_\tau$ has squared norm at most
$2q^{-\lfloor\ell/2\rfloor}$, the total seed mass in that orbit.
The multiplicity-sensitive Schur calculation in KC3 now gives

```math
 \begin{aligned}
 \|G_v\|&
 \le\max_\tau\frac{\|e_\tau\|^2}{\dim\tau}
 \le\frac{2}{1-q^{-2}}\,
                 q^{-\ell-\lceil\ell/2\rceil},
 \\ \|A_{e,v}\|&
 \le\frac{128}{3}\,q^{-\ell-\lceil\ell/2\rceil}.
 \end{aligned}                                                       \tag{KR16}
```

There is no multiplication by the number of compact types.
For relatively ramified places, $\ell\ge e-2\delta$ gives
$`\|A_{e,v}\|\le43q^{-3e/2+3\delta}`$. If $\ell\le0$ then
$e\le2\delta$, and that same inequality follows from
$`\|A_{e,v}\|\le16`$ without using a character orbit.

### 6.2. Keeping the final level when the unramified exponent is odd

At $\delta=0$ and even $e$, KR16 applies with $\ell=e$, and
the norm image has index one. It gives
$`\|A_{e,v}\|\le(64/3)q^{-3e/2}`$.
For odd $e=2k+1\ge3$, use the larger quotient
$K_e/K_{2e}=\mathfrak{sl}_2(O/\pi^e)$ instead. Its lower
unipotents fix the seed since its Fourier norm depth is at most
two. Its diagonal subgroup acts by one fixed character, by the
multiplicative CT covariance. The additive period
$\pi^{e+1}S_E$ makes that character trivial at depth $e+1$.
The characters present in the seed therefore have the form

```math
 Q_A(s,t)=As^2+Bst,\qquad
 A\in R_e^\times,\qquad B\in\pi^{e-1}R_e\ \text{fixed}.                \tag{KR17}
```

The value $B=0$ is allowed. The $A$ distribution is uniform
on all units, as above.

If a unit $A'$ is represented as
$Au^2+Buv$, then $u$ is a unit and
$A'/A=u^2(1+(B/A)v/u)$ is a square. Indeed every element of
$1+\pi^{2k}R_e$ is a square modulo $\pi^{2k+1}$, by
surjectivity of squaring on the residue field. Conversely a
diagonal change of basis realizes every unit square ratio,
retaining $B$ and the zero last coefficient. Hence the
intersection of each orbit with KR17 is exactly one unit
square class, and its seed mass is $q^{-k}$.

The stabilizer estimate also sharpens. For the first column
$(u,v)$ fix $v$; its quadratic equation has unit leading
coefficient and linear coefficient of valuation at least $2k$.
Since $4k\ge2k+1$, KR8's proof bounds its roots by $q^k$,
without the factor two. For a fixed first column, the second
column's quadratic equation has linear coefficient exactly
$B$, because the determinant of the two columns is one.
It has the same root bound. Thus the stabilizer has at most
$q^{e+2k}$ elements and the orbit has at least
$(1-q^{-2})q^{e+1}$ elements. Weighted Schur compression gives

```math
        \|A_{e,v}\|
        \le\frac{64}{3}\,q^{-(3e+1)/2}
             \qquad(\delta=0,\ e\ge3\text{ odd}).                    \tag{KR18}
```

For $e=1$, the already proved KR1 is
$86q^{-2}$, with the same exponent $(3e+1)/2$.
The argument throughout allows division quaternion orders:
their indicator is fixed by all the normal subgroups used here.

### 6.3. The global retuned bound

For the retuned source the local bounds combine to

```math
 \|A_{e,v}\|\le
 \begin{cases}
 86q^{-(3e+(e\bmod2))/2},&\delta=0,
 \\ 86q^{-3e/2+3\delta},&\delta>0.
 \end{cases}
 \qquad
 \|\mathcal A_6\|\le2^{-(3d+S)/2}\exp(o_B(d)).                         \tag{KR19}
```

The product calculation is the same as KR12: before absorbing
subexponential terms it is
$86^{b_2}2^{-(3d+S)/2}R_{E,2}^3$. Every covariance and inverse
form here belongs to this actual DF source; equality with an
unretuned multiplication norm is neither needed nor asserted.

When $S=o(d)$, the DF4 fixed-radius cost base consequently
becomes $`3/(16\pi^3\,2^{3/2})`$. With the proved AX collar it
becomes $`3/(16\pi^3\sqrt5\,2^{3/2})`$. These are improved
energy upper comparisons using the same retuned source and
frame. An actual inverse-weighted covariance lower bound
remains necessary.

## Written-proof scope

The argument is a direct finite-ring stabilizer count, normal
compact-subgroup decomposition and the already reviewed matrix
Rallis envelope. The CT source, QB character transport, polar
exponents and compact scalarization were reopened for this
derivation. The author read the entire saved proof and its exact
mechanical display repairs. Scoped Markdown, repair idempotence,
all eight local dependency targets, controls and the final newline
were checked. Two independent readers passed the complete saved
KR1--KR14 proof and its source interfaces at SHA-256
52bb924a6ea22f8d858518732447b233dbd9698a3c3bb904b97dba006630428f.
The author read the entire appended Section 6 and its exact
display repairs. Two independent readers checked KR15--KR19 at SHA-256
6cedb5d58b75b9d31948225ba76b7f666cad2427397ce7567cb0cf0ea0681b8d,
including the square-class mass, the odd-exponent stabilizer count and
the resulting global comparison.
No multiplication or inverse-weighted covariance lower
bound, new geometric frame estimate, or new external theorem
audit is asserted.
