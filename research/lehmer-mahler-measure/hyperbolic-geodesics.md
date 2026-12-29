# Hyperbolic geometry, tensor sections, and the remaining gap

**Partial research, 2026-11-29.** Hyperbolic geometry gives a precise
reformulation of the Salem-number part of [issue #359](https://github.com/1337isnot1337/solved-conjectures/issues/359).
It does not currently finish the unrestricted Mahler gap. This note
records the useful transfer, fixes the length normalization, and proves
a uniform gap under the explicit integral cusp condition
$`-\langle b,Cb\rangle=-\langle b,C^2b\rangle=1`$.
The proof transfers a bounded power to a standard Coxeter representation
and applies McMullen's spectral theorem. It does not establish that an
arbitrary Salem isometry has such a cusp. The existing
[separated-polynomial estimate](README.md) is unchanged.

The later [cyclotomic root-section argument](cyclotomic-root-sections.md)
strengthens the lower bound for this same cusp class from
$`\lambda_{\mathrm{Lehmer}}^{1/12}`$ to the sharp value
$`\lambda_{\mathrm{Lehmer}}`$. It constructs integer symmetric
marked realizations and controls all imprimitive substitutions.
It also proves uniform gaps for cusp pairings $`(1,3,5)`$ and
$`(1,2,2)`$, the latter through a bounded path attachment.
The Coxeter proof below remains an independent, weaker transfer.

The bounded source check found the Salem/short-geodesic correspondence
in Emery, Ratcliffe and Tschantz, the comparison with volume bounds in
Belolipetsky, and the arithmetic-group formulations of Pham–Thilmany
and Frączyk–Pham. These are existing dependencies, not new discoveries
of this repository.
[Emery–Ratcliffe–Tschantz, Theorem 1.1 and §1.2](https://arxiv.org/html/1506.03727v3),
[Belolipetsky](https://arxiv.org/abs/1106.1834),
[Pham–Thilmany](https://arxiv.org/abs/2005.13726),
[Frączyk–Pham](https://arxiv.org/abs/2207.02332).

## Which length corresponds to which algebraic number

If a lift of a hyperbolic element of $`\mathrm{PSL}_2(\mathbb R)`$
has eigenvalues $`\mu,\mu^{-1}`$ with $`\mu>1`$, its translation
length in curvature $`-1`$ is

```math
\ell=2\log\mu
     =2\mathop{\mathrm{arcosh}}(|\mathop{\mathrm{tr}}\gamma|/2).
```

In the Lorentz representation of that same isometry the expanding
eigenvalue is $`\Lambda=\mu^2`$, so $`\ell=\log\Lambda`$.
An arithmetic construction starting with a Salem number $`\lambda`$
may use either of these eigenvalue conventions. One must identify the
representation before replacing a Mahler logarithm by a geodesic length.

The precise simplest-type correspondence in Emery–Ratcliffe–Tschantz
uses $`\lambda=e^\ell`$ in even dimension, or for the square-generated
subgroup in any dimension. Its converse realizes every Salem number
with $`\ell=\log\lambda`$, over a suitable totally real field.
In odd dimension their unrestricted statement instead uses
$`\lambda=e^{2\ell}`$ with a square-rootability condition.
These qualifications prevent treating all arithmetic geodesics as one
unqualified eigenvalue formula.

A Salem number has exactly one conjugate pair off the unit circle.
The classical arithmetic-surface short-geodesic conjecture is equivalent
to a gap for these numbers. It is a special case of the unrestricted
Mahler question, whose reciprocal irreducibles may have many exterior
roots. The stronger known group-theoretic equivalences still ask for
uniform discreteness; they do not prove it. In particular, a constant
allowed to depend on a Lie group cannot silently be made uniform while
rank or dimension grows.

## An exact integral matrix connecting the two approaches

The following is a coefficient-level implementation of the established
companion-matrix construction in the proof of
[Emery–Ratcliffe–Tschantz, Theorem 6.3](https://arxiv.org/html/1506.03727v3#S6).
It supplies explicit objects for testing new inequalities; it is not a
new geometric correspondence.

Let $`P`$ be a squarefree monic reciprocal integer polynomial of even
degree $`D`$ and constant coefficient one. Let $`C`$ be multiplication
by $`x`$ on $`E=\mathbb Q[x]/(P)`$. The involution $`x\mapsto x^{-1}`$
is well defined; denote it by $`*`$. Define

```math
b(u,v)=\mathop{\mathrm{Tr}}_{E/\mathbb Q}(uv^*),
\qquad
H_{ij}=s_{i-j}=\sum_{P(\alpha)=0}\alpha^{i-j}
\quad(0\le i,j\lt D).
```

Reciprocity gives $`s_{-r}=s_r`$. Newton's identities make these power
sums integers. In the power basis, $`H`$ is symmetric and integral, and

```math
C^T H C=H.
```

This follows directly from $`b(xu,xv)=b(u,v)`$. Squarefreeness makes
the trace pairing nondegenerate.

If $`k`$ roots of $`P`$ lie outside the unit circle, counted with
multiplicity, the signature of $`H`$ is $`(D-k,k)`$. Indeed, a real
reciprocal pair contributes signature $`(1,1)`$; a nonreal quadruple
off the unit circle contributes $`(2,2)`$; a conjugate pair on the
unit circle contributes $`(2,0)`$; and a root $`1`$ or $`-1`$
contributes one positive direction. These descriptions follow by
writing the trace form in the real and complex embedding coordinates.

For a Salem polynomial, $`k=1`$ and $`H`$ is Lorentzian. The companion
matrix acts on the associated hyperbolic space $`\mathbb H^{D-1}`$,
with translation length $`\log\lambda`$. On a null eigenbasis
$`u_+,u_-`$, with eigenvalues $`\lambda,\lambda^{-1}`$, the axis is
parametrized by a normalized version of
$`e^t u_++e^{-t}u_-`$. Applying $`C`$ changes $`t`$ to
$`t+\log\lambda`$, proving the length assertion. Its integral
orthogonal group is the corresponding arithmetic setting.

For general reciprocal $`P`$, the same construction has index $`k`$,
not necessarily one. The Mahler logarithm is the sum of the positive
logarithms of the moduli of eigenvalues. A reduction to a single
hyperbolic axis that preserves this quantity and the required arithmetic
properties has not been supplied.

This issue is visible in the exact tensor control $`Q(x^L)`$ from
[tensor-sections.md](tensor-sections.md): its measure is constant, but
$`k=L`$ and the trace form has signature $`(3L,L)`$. Selecting the
maximal exterior grade recovers the measure as a spectral radius; it
does not automatically recover an integral Lorentzian representation.

## Test of an arithmetic noncollapsing argument

Let $`\mu>1`$ be a Salem number, put $`t=\mu+\mu^{-1}`$, and
let $`d=[\mathbb Q(t):\mathbb Q]`$. Apart from $`t>2`$, the
conjugates $`t_2,\ldots,t_d`$ lie in $`(-2,2)`$. Because
$`t-2`$ is a nonzero algebraic integer,

```math
1\le |N(t-2)|=(t-2)\prod_{j=2}^d(2-t_j)
             \le (t-2)4^{d-1}.
```

In the two-dimensional lift convention $`\ell=2\log\mu`$,
$`t-2=4\sinh^2(\ell/4)`$. Hence the calculation gives

```math
\ell\ge4\mathop{\mathrm{arsinh}}(2^{-d}).
```

For the Lorentz convention with expanding eigenvalue $`\mu`$, the
length is half as large and the resulting bound is
$`\ell\ge2\mathop{\mathrm{arsinh}}(2^{-d})`$.
Both bounds tend to zero with $`d`$. This proves a useful bound when the
trace-field degree is bounded and identifies exactly where this norm
argument loses uniformity. It is weaker than existing sophisticated
degree-dependent bounds and is not offered as a new gap theorem.

The potentially useful quantity is the actual conjugate product

```math
\frac{\prod_{j=2}^d(2-t_j)}{|N(t-2)|}
=\frac1{t-2}.
```

A universal upper bound for this ratio would finish the Salem gap.
Bounding each factor by four gives only the displayed exponential
dependence on degree. Describing the ratio geometrically does not yet
bound it.

Discreteness of one lattice gives a positive systole for that fixed
orbifold. It does not give a common positive systole across all the
varying arithmetic lattices. Bounded-volume finiteness does not close
the gap either: a hypothetical sequence of shorter arithmetic geodesics
could have unbounded volume. This is the uniformity distinction in
[Belolipetsky's discussion](https://arxiv.org/abs/1106.1834).

Ordinary collar geometry also does not prohibit a short geodesic. For
an embedded simple closed geodesic of length $`\ell`$ on a hyperbolic
surface, the standard collar half-width is
$`w=\mathop{\mathrm{arsinh}}(1/\sinh(\ell/2))`$.
The collar statement is recalled in
[Bridgeman–Brock–Bromberg, Theorem 2.1](https://msp.org/gt/2023/27-8/gt-v27-n8-p04-p.pdf).
The metric $`dr^2+\cosh^2(r)\,ds^2`$ gives collar area

```math
2\ell\sinh w=\frac{2\ell}{\sinh(\ell/2)}\longrightarrow4
\quad\text{as }\ell\longrightarrow0.
```

Thus the diverging width alone does not force diverging area, let alone
a contradiction. Nonarithmetic compact hyperbolic manifolds with
arbitrarily short geodesics exist in every dimension; any successful
argument here must use arithmetic beyond general negative curvature.
[Belolipetsky–Thomson](https://msp.org/agt/2011/11-3/agt-v11-n3-p10-p.pdf).

## A possible bridge to a known rigid class

For a reciprocal polynomial write $`P(x)=x^d R(x+x^{-1})`$.
If the trace polynomial $`R`$ is the characteristic polynomial of an
integer symmetric matrix, the associated Mahler gap is already covered
by McKee–Smyth. This is a useful sufficient class, not a general theorem
about all trace polynomials.
[McKee–Smyth](https://arxiv.org/abs/0907.0371).

Salez proves that every totally real algebraic integer occurs as an
eigenvalue of a finite tree. That does not supply the missing bridge:
the tree's characteristic polynomial may contain additional factors,
and its reciprocal transform may have much larger Mahler measure.
Selecting the target eigenspace need not preserve an integral
orthonormal basis or the integer symmetric matrix hypotheses.
[Salez](https://arxiv.org/abs/1302.4423v2).

The following construction controls the extra spectrum for an explicit
cusp class. It gives a positive-lattice self-adjoint operator, which need
not be an integer symmetric matrix in an orthonormal basis. The
[orbit-correlation argument](unit-cusp-gap.md) now proves an absolute
gap under this single cusp condition. A second, more restrictive
condition gives the sharp Lehmer constant through the root-section
proof, as well as the earlier Coxeter transfer below.
The existence of a unit-paired cusp is not established for arbitrary
Salem isometries. Even completing the Salem route would leave the
transition from arbitrary reciprocal irreducibles to that class
to be justified.

## An integral cusp and a positive-lattice trace operator

Let $`L`$ be an integral lattice of signature $`(n+1,1)`$, with
bilinear pairing $`\langle\ ,\ \rangle`$. Let $`C\in O(L)`$
preserve a component of the timelike cone. Suppose an integral null
vector $`b`$ satisfies

```math
-\langle b,Cb\rangle=1.
```

Set $`e=b`$ and $`f=Cb`$. The plane $`U=\mathbb Ze+\mathbb Zf`$
has Gram matrix $`\left(\begin{smallmatrix}0&-1\\-1&0\end{smallmatrix}\right)`$.
It is unimodular, so $`L=U\mathbin{\perp}K`$ integrally, with $`K`$
positive definite. In particular the orthogonal projections are integral:
the $`U`$ component of $`v\in L`$ is
$`-\langle v,f\rangle e-\langle v,e\rangle f`$.
No evenness or unimodularity assumption on all of $`L`$ is needed.

For a vector $`a`$ of norm two write
$`r_a(v)=v-\langle v,a\rangle a`$.
The reflection $`r=r_{e-f}`$ interchanges $`e,f`$ and fixes $`K`$.
The isometry $`rC`$ fixes $`e`$. Consequently there are
$`R\in O(K)`$ and $`t\in K`$ such that, writing
$`q=\langle t,t\rangle/2`$ and $`t^*(v)=\langle t,v\rangle`$,

```math
C=rP_tR
=\begin{pmatrix}
0&1&0
\\1&q&t^*R
\\0&t&R
\end{pmatrix},
\qquad
P_t(e)=e,\quad
P_t(f)=f+t+qe,\quad
P_t(v)=v+\langle t,v\rangle e\quad(v\in K).
```

Here and below $`R`$ extends as the identity on $`U`$.
To obtain this form, write $`rC(f)=f+t+qe`$; its zero norm forces
$`2q=t^2`$, and its pairing with $`rC(v)`$ fixes the coefficient
of $`e`$. The $`K`$ component is an integral isometry $`R`$.
The group $`O(K)`$ is finite because $`K`$ is positive definite,
so $`R`$ has finite order. Integrality gives $`q\in\mathbb Z`$,
and the matrix shows

```math
q=-\langle b,C^2b\rangle.
```

Put $`S=R+R^{-1}`$ and define the self-adjoint operator

```math
H=S+\tfrac12 t\otimes t,
\qquad (t\otimes t)(v)=\langle t,v\rangle t
```

on the positive inner-product space $`K\otimes\mathbb R`$.
For $`\chi_A(z)=\det(zI-A)`$ and $`y=z+z^{-1}`$, the following
identities hold as rational functions, hence after clearing denominators:

```math
\chi_C(z)
=\chi_R(z)(z^2-1)
\left(1-\tfrac12\langle t,(yI-S)^{-1}t\rangle\right),
\qquad
z^n\det(yI-S)=\chi_R(z)^2,
```

```math
z^n\det((z+z^{-1})I-H)
=\chi_C(z)\frac{\chi_R(z)}{z^2-1}.
```

Indeed, the block determinant for $`C`$ first gives
$`\chi_R(z)[z^2-1-z(q+\langle t,R(zI-R)^{-1}t\rangle)]`$.
Since $`R^{-1}`$ is the positive-metric adjoint of $`R`$,

```math
q+\langle t,R(zI-R)^{-1}t\rangle
=\frac{z-z^{-1}}2\langle t,(yI-S)^{-1}t\rangle.
```

This can be checked on each rotation plane and each real eigenspace of
$`R`$. The second determinant identity follows by pairing the spectra
of $`R`$ and $`R^{-1}`$; the rank-one determinant lemma gives the third.

If $`n`$ is even and $`\det C=1`$, then $`\det R=-1`$.
An even-dimensional real orthogonal matrix of determinant minus one
has both $`1`$ and $`-1`$ as eigenvalues. Thus
$`\chi_R(z)/(z^2-1)`$ is a product of cyclotomic polynomials.
The last identity shows that the reciprocal transform of $`\chi_H`$
has exactly the original noncyclotomic spectrum and only cyclotomic
extras. It also implies $`\chi_H\in\mathbb Z[y]`$: successively
subtract the leading multiples of $`z^n(z+z^{-1})^j`$ from the
integral reciprocal polynomial. This does not assert that $`H`$
itself has integer entries in an orthonormal basis.

If $`C`$ has expanding eigenvalue $`\tau>1`$, its eigenvector has
nonzero $`f`$ coordinate, since otherwise $`\tau`$ would belong to
the spectrum of $`R`$. The block equations give

```math
\tau-\tau^{-1}
=q+\langle t,R(\tau I-R)^{-1}t\rangle,
\qquad
\langle t,((\tau+\tau^{-1})I-S)^{-1}t\rangle=2.
```

Hence $`\lambda=\tau+\tau^{-1}>2`$ is the unique eigenvalue of
$`H`$ above two: $`S`$ has spectrum in $`[-2,2]`$ and the perturbation
is positive of rank one. The Rayleigh quotient at $`t`$ yields
$`\lambda\ge q-2`$. In particular $`\lambda\lt3`$ forces
$`q\le4`$. The [general unit-cusp proof](unit-cusp-gap.md) turns
this bounded displacement into an absolute Mahler gap: the integral
orbit correlation has Fourier algebra norm at most eight, hence
bounded coset complexity, and denominator clearing preserves the
original expanding eigenvalue. It requires no further cusp pairing
or orbit-correlation divisibility.

## A uniform gap when two cusp pairings equal one

The theorem below records the Coxeter proof. The
[root-section theorem](cyclotomic-root-sections.md) now gives the
sharp bound $`\tau\ge\lambda_{\mathrm{Lehmer}}`$ under exactly
these hypotheses, with equality attained by the control below.

**Theorem.** Under the integral Lorentz hypotheses above, suppose

```math
-\langle b,Cb\rangle=-\langle b,C^2b\rangle=1.
```

Then either $`\rho(C)=1`$, or its expanding eigenvalue $`\tau=\rho(C)>1`$
satisfies

```math
\tau\ge\lambda_{\mathrm{Lehmer}}^{1/12},
\qquad
\ell(C)=\log\tau\ge\frac{\log\lambda_{\mathrm{Lehmer}}}{12}.
```

Here $`\lambda_{\mathrm{Lehmer}}`$ is the largest real root of
$`z^{10}+z^9-z^7-z^6-z^5-z^4-z^3+z+1`$.
The proof uses the existing theorem that every element of a Coxeter
group in its **standard geometric representation** has spectral radius
one or at least $`\lambda_{\mathrm{Lehmer}}`$.
[McMullen, Theorem 1.1 and §3](https://people.math.harvard.edu/~ctm/papers/home/text/papers/cox/cox.pdf).
The cusp criterion and the preservation of expanding spectrum are
proved below; membership in a group generated by arbitrary reflections
would not suffice for this application.

**Orbit lattice.** The second pairing condition gives $`t^2=2`$.
Let $`K_0=\sum_{j\in\mathbb Z}\mathbb ZR^jt`$. Its norm-two vectors
form a finite simply-laced root system spanning $`K_0`$: reflection in
any such vector preserves the integral lattice and its norm. The finite
simply-laced classification makes $`K_0`$ an orthogonal sum of ADE root
lattices. This uses the standard finite root-system classification,
also recalled in [McMullen, §6](https://people.math.harvard.edu/~ctm/papers/home/text/papers/cox/cox.pdf).

Let $`m`$ be the number of irreducible components. The action of $`R`$
on them is transitive: $`t`$ belongs to one component and its orbit
spans every component. The components are therefore isomorphic and
cyclically permuted. The orthogonal complement of $`K_0\otimes\mathbb R`$
in $`K\otimes\mathbb R`$ is invariant, and $`C`$ acts there as the
finite-order operator $`R`$. Thus every expanding eigenvalue occurs on
$`U\oplus(K_0\otimes\mathbb R)`$.

**At most four components.** Suppose $`m\le4`$. The quotient of the
automorphism group of an irreducible ADE root system by its Weyl group
is its Dynkin diagram automorphism group. To see the quotient, move
the image of a chosen Weyl chamber back to that chamber using a Weyl
element; the resulting map permutes its simple roots. The ADE diagrams
have automorphism groups trivial, of order two, or $`S_3`$ in type
$`D_4`$. Every single diagram automorphism therefore has order at most
three. The restrictions of $`R^m`$ to the different components are
conjugate through $`R`$, so one $`d\in\{1,2,3\}`$ works for all of them:

```math
R^{md}\in\prod_{j=1}^m W(K_j).
```

This bounds the power needed to enter the Weyl group, not the order of
$`R`$. For the rest of this case restrict all operators to
$`U\oplus(K_0\otimes\mathbb R)`$.

Choose finite simple roots $`\alpha_{j,i}`$ in each component, with
highest root $`\theta_j`$. Adjoin the vectors

```math
a_j=e-\theta_j\quad(1\le j\le m),
\qquad \beta=f-e.
```

Their Gram matrix has diagonal two and off-diagonal entries zero or
minus one, except for the affine $`A_1`$ pair, whose entry is minus
two. Specifically $`\langle\beta,a_j\rangle=-1`$,
$`\langle\beta,\alpha_{j,i}\rangle=0`$, and
$`\langle a_j,a_h\rangle=0`$ for $`j\ne h`$.
This is exactly a standard Coxeter Gram matrix: the corresponding
edge labels are $`2,3,\infty`$, respectively.

Take the vector space with these roots as **formal independent basis
vectors**, equipped with this Gram matrix, and map it to
$`U\oplus(K_0\otimes\mathbb R)`$ by the displayed vectors. The map is
surjective. Its kernel is the $`(m-1)`$-dimensional space generated by

```math
(a_j+\theta_j)-(a_1+\theta_1)\quad(2\le j\le m).
```

The target form is nondegenerate, so this kernel is exactly the radical
of the formal Gram form. Every simple reflection fixes the radical
pointwise. Consequently the characteristic polynomial of a lifted
word is its quotient characteristic polynomial times $`(z-1)^{m-1}`$.
In particular passage to this quotient preserves spectral radius.

Let $`W`$ denote the image of this standard Coxeter representation.
Finite Weyl groups are transitive on the roots of each irreducible
simply-laced component. Thus $`r_t\in W`$, and $`r_{e+t}\in W`$
is conjugate to an affine generator. Direct substitution gives

```math
P_t=r_{e+t}r_t,
\qquad C=r_{e-f}r_{e+t}r_tR=wR\quad(w\in W).
```

The operator $`R`$ normalizes $`W`$: it fixes $`\beta`$, permutes the
finite root reflections, and sends each affine root reflection to one
conjugate under a finite Weyl group to an affine generator. With
$`h=md\le12`$,

```math
C^h=\left(\prod_{j=0}^{h-1}R^jwR^{-j}\right)R^h\in W.
```

A lift of $`C^h`$ to the standard representation has spectral radius
$`\tau^h`$ by the radical calculation. McMullen's theorem gives
$`\tau^h\ge\lambda_{\mathrm{Lehmer}}`$, proving the asserted bound
in this case. This step uses a bounded power; normalization of a
reflection group by $`C`$ alone would not establish membership.

**At least five components.** Suppose $`m\ge5`$ and put
$`\ell=\log\tau>0`$. Expanding the resolvent above gives

```math
2\sinh\ell
=1+\sum_{j\ge1}\langle t,R^jt\rangle e^{-j\ell}.
```

The summands vanish unless $`m\mid j`$, since the components are
orthogonal. On the component containing $`t`$, the orthogonal operator
$`R^m`$ has a symmetric spectral probability measure $`\mu`$ at
$`t/\sqrt2`$. For $`r=e^{-m\ell}`$ the Poisson-kernel identity gives

```math
2\sinh\ell
=\int\frac{1-r^2}{1-2r\cos\theta+r^2}\,d\mu(\theta)
\ge\frac{1-r}{1+r}
=\tanh(m\ell/2)
\ge\tanh(5\ell/2).
```

For $`1\lt\tau\le5/4`$ the last inequality is impossible. Indeed,

```math
(\tau^2-1)(\tau^5+1)-\tau(\tau^5-1)
=(\tau-1)(\tau^6-\tau^4-\tau^3-\tau^2+1)\lt0.
```

To check the sign, $`\tau^4-\tau^2-1`$ is increasing for
$`\tau\ge1`$ and equals $`-31/256`$ at $`5/4`$. Therefore
$`\tau^6-\tau^4-\tau^2=\tau^2(\tau^4-\tau^2-1)\lt0`$,
while $`1-\tau^3\le0`$. Dividing the displayed inequality by the
positive $`\tau(\tau^5+1)`$ gives
$`2\sinh\ell\lt\tanh(5\ell/2)`$, the contradiction.
Thus $`\tau>5/4>\lambda_{\mathrm{Lehmer}}^{1/12}`$.
The known Salem root $`\lambda_{\mathrm{Lehmer}}`$ is below $`5/4`$;
its polynomial is negative at one and positive at $`5/4`$.
This completes the proof.

## Exact Lehmer control and scope

The class is nonempty and contains the classical Lehmer example. Let
$`K`$ be the $`E_8`$ root lattice with Gram matrix two on the diagonal,
minus one on the edges

```text
(0,1), (0,2), (2,3), (0,4), (4,5), (5,6), (6,7),
```

and zero elsewhere. In this basis its highest root is
$`\theta=(6,3,4,2,5,4,3,2)^T`$. Put
$`c=r_{\alpha_0}\cdots r_{\alpha_7}`$,
$`t=-\theta`$, and $`R=r_\theta c`$. The block construction gives

```math
C=r_{e-f}r_{e-\theta}c,
\qquad
\chi_C(z)=z^{10}+z^9-z^7-z^6-z^5-z^4-z^3+z+1,
```

```math
\chi_R(z)=(z^2-1)(z^2+z+1)(z^4+z^3+z^2+z+1),
```

```math
\chi_H(y)=(y+1)(y^2+y-1)
(y^5+y^4-5y^3-5y^2+4y+3).
```

The checker verifies these identities, the integral Lorentz form,
both cusp pairings, and the determinant-one cyclic orbit basis of
$`t`$. This is the established overextended $`E_8`$ Coxeter realization
of Lehmer's number, reproduced as a control, not a newly discovered
Salem number. [McMullen, §7](https://people.math.harvard.edu/~ctm/papers/home/text/papers/cox/cox.pdf).

The new use here is an explicit sufficient cusp criterion with a
degree-independent gap, assembled from the known Coxeter spectral
theorem and the lattice argument above. No priority claim is made.
A bounded overlap check on November 29 also read the indexed text of
[Myo Oo and collaborators' November 7 preprint](https://www.academia.edu/180490557/On_Lehmers_Conjecture_and_the_E10_Lattice_Loxodromic_Isometries_Lorentzian_Manifolds_and_the_Universal_Mahler_Gap).
Its dimension-independent Lorentzian systole statement is labelled
Conjecture 5.2; the accessible text did not supply the two-pairing
criterion proved here. Its computational results and claims are not
dependencies of this proof.

The outstanding step is structural: no argument has been given that
a Salem isometry with sufficiently small translation length admits
an integral null vector satisfying the two pairings, even after a
bounded-cost change of arithmetic realization. A general reciprocal
polynomial also need not be Salem. These restrictions prevent treating
the theorem as a resolution of issue #359.

**Independent review, 2026-11-29.** The coordinating agent and the
separate three-flow agent independently audited the complete written
cusp argument. Both checked the integral splitting, block determinant,
positive trace operator, ADE orbit lattice, bounded Weyl-group power,
standard Coxeter Gram matrix, radical quotient, and Poisson-kernel
estimate with the exact $`5/4`$ inequality. Both independently
reconstructed the $`E_8`$ control and its characteristic polynomials.
No mathematical correction was requested. These receipts concern the
restricted theorem and exact identities, not the existence of a cusp
for every Salem isometry or any claim of priority.

## Exact checks and status

Run

```sh
python3 research/lehmer-mahler-measure/verify_tensor_geometry.py
```

The checker verifies $`C^THC=H`$ and the signature of $`H`$ using
integer arithmetic and rational congruence elimination. It includes
Lehmer's degree-ten polynomial, the quartic control, substitutions of
that control, and cyclotomic controls. It also checks the polynomial
trace transformations and the tensor/resultant identities used in the
companion note. The cusp construction is checked on the explicit
$`E_8`$ control above. These computations check exact identities; the
uniform restricted gap follows from the written argument and the cited
Coxeter theorem. No floating-point root classification, unrestricted
noncollapsing theorem, Lean proof, or resolution of the general problem
is claimed.
