# Positive periodic completion and integral root normalization

**Research reduction, November 29, 2026.** This gives exact finite searches
for positive orbit completions under the stated periodicity hypotheses.
The cusp completion supplies the geometric hypothesis of the
[unit-cusp gap theorem](unit-cusp-gap.md). The later root-normalization
construction supplies an integral crossing reflection and one spectral
descent. Neither proves that every Salem input admits a passing choice.
Root normalization allows correction mass below two without prescribing
displacement. Below the smallest Pisot number, all such corrections
for a fixed source and scale are periodic and can be enumerated finitely.

## Inputs and the periodicity theorem

Fix a symmetric rational sequence $`r:\mathbb Z\to\mathbb Q`$ of period
$`N\ge1`$, a rational mass $`h\ge0`$, and a rational displacement
$`0\le\delta\lt1`$. A completion is a real positive-definite sequence
$`c:\mathbb Z\to\mathbb R`$ satisfying

```math
c_{-j}=c_j,\qquad c_0=h,\qquad c_1=h-\delta,
\qquad c_j-r_j\in\mathbb Z\quad(j\in\mathbb Z).
```

Positive definiteness means that every finite Toeplitz matrix
$`(c_{j-i})_{0\le i,j\le n}`$ is positive semidefinite. In particular
$`|c_j|\le h`$, so every coordinate belongs to the finite rational alphabet
$`(r_j+\mathbb Z)\cap[-h,h]`$.

**Periodicity theorem.** Every completion is periodic. For fixed
$`(r,h,\delta)`$ there are only finitely many completions, and an exact
algorithm enumerates all of them and terminates, whether or not any exist.

**Proof of periodicity.** By the Herglotz representation theorem, $`c`$
is the Fourier transform of a finite positive measure $`\mu`$ on the
circle. A periodic sequence is the Fourier transform of a measure with
finite support at roots of unity. Thus $`f=c-r`$ is a bounded,
integer-valued Fourier--Stieltjes transform.

For each value $`a`$ in the finite range of $`f`$, the indicator of
$`\{j:f_j=a\}`$ is a polynomial in $`f`$, by Lagrange interpolation.
Fourier--Stieltjes transforms form a unital algebra, so this indicator is
itself a Fourier--Stieltjes transform. Cohen's idempotent theorem says
that its support belongs to the coset ring of $`\mathbb Z`$. Every coset
of a subgroup of $`\mathbb Z`$ is either an arithmetic progression or a
singleton. Consequently

```math
f=a+p,
```

where $`a`$ is integer-valued and periodic, and $`p`$ is integer-valued
and finitely supported. The decomposition into a periodic sequence and
a finitely supported sequence is unique, because their intersection is
zero. Since $`f`$ is real and even, both parts are real and even.

The representing measure for $`r+a`$ is a finite signed atomic measure
at roots of unity. The representing measure for $`p`$ has the real
trigonometric-polynomial density

```math
P(\theta)=\sum_{j\in\mathbb Z}p_j e^{-ij\theta}
```

relative to normalized Haar measure. These two measures are mutually
singular. Since their sum $`\mu`$ is positive, both are positive. In
particular $`P\ge0`$. The contribution of this density to displacement is

```math
\int (1-\cos\theta)P(\theta)\,\frac{d\theta}{2\pi}
=p_0-p_1\in\mathbb Z_{\ge0}.
```

If $`P`$ is nonzero this integral is strictly positive, and hence is at
least one. The atomic contribution to displacement is nonnegative.
Therefore $`\delta\lt1`$ forces $`P=0`$. Thus $`c=r+a`$ is periodic.
The threshold is necessary: $`c_j=1_{j=0}`$ has integral residues,
mass and displacement one, is positive definite, and is not periodic.

## A terminating finite tree and exact dual certificates

Build a tree of prefixes $`c_0,\ldots,c_n`$. Fix $`c_0=h`$ and
$`c_1=h-\delta`$, checking their residue and positivity conditions.
At each subsequent coordinate enumerate the finite alphabet
$`(r_n+\mathbb Z)\cap[-h,h]`$, and discard a prefix if its rational
Toeplitz matrix is not positive semidefinite.

If a surviving prefix has $`c_p=h`$ for some $`p>0`$, every positive-
definite extension is $`p`$-periodic. Indeed, in its Gram realization
$`\|x_p-x_0\|^2=2(h-c_p)=0`$, and shift invariance implies
$`c_{j+p}=c_j`$ for every $`j`$. Test this uniquely determined periodic
continuation: check its residues through $`\mathop{\rm lcm}(p,N)`$,
and check the rational $`p\times p`$ circulant Gram matrix. Record it
if these tests pass, and terminate that branch in either case.

All computations are exact rational calculations. If the remaining
finitely branching tree were infinite, König's lemma would give an
infinite branch. Its coordinates define a positive-definite completion,
but it has no positive index $`p`$ with $`c_p=h`$, so it is not periodic.
This contradicts the periodicity theorem. Hence the whole tree is
finite, and it enumerates every completion.

For a rejected instance the finite exhausted tree is an exact dual
certificate. At a positivity leaf a rational negative quadratic vector
can be supplied, using exact symmetric elimination. The other leaves
record a residue mismatch or failure of the unique periodic continuation.
No guessed period cutoff or positive-definite extension oracle is used.
The proof gives termination, not a practical complexity estimate.

## Explicit period bound when the mass is below one

If $`0\le h\lt1`$, every completion has a period $`mN`$ with

```math
1\le m\le\left\lfloor\frac1{1-h}\right\rfloor.
```

Realize the periodic completion by a finite-order orthogonal operator
$`R`$ and a vector $`u`$ with $`c_j=\langle u,R^j u\rangle`$.
Let $`m`$ be the number of distinct vectors in the orbit
$`u,R^N u,R^{2N}u,\ldots`$. For two distinct orbit points, their squared
norm is $`h`$ and

```math
h-\langle R^{aN}u,R^{bN}u\rangle
\in\mathbb Z_{>0}\cap(0,2h].
```

Since $`2h\lt2`$, this integer is one. Their Gram matrix is therefore
$`I_m+(h-1)J_m`$. Its all-ones eigenvalue is
$`1-m(1-h)`$, proving the bound. Also $`R^{mN}u=u`$, so $`mN`$ is a
period; it need not be the least period. If $`h=0`$, only the zero
sequence is possible. At $`h=1/2`$ the bound permits two orbit points;
for $`h\lt1/2`$ it forces period $`N`$.

An exact sharp control within the strict displacement range is
$`h=\delta=3/4`$, with residue $`r_j=3/4`$ at even $`j`$ and zero at odd
$`j`$. There are exactly four completions, indexed by $`m=1,2,3,4`$:

```math
c_{2j}=\begin{cases}3/4,&m\mid j,\\-1/4,&m\nmid j,\end{cases}
\qquad c_{2j+1}=0.
```

Their least periods are $`2m`$. Their even-orbit Gram matrices are
$`I_m-J_m/4\ge0`$; odd translates form an orthogonal copy. Conversely,
the finite alphabets and the preceding simplex argument force exactly
these possibilities. The case $`m=4`$ attains the period bound.

There is also an explicit descent criterion independent of mass. For every
completion,

```math
0\le h-c_N
=\frac12\|(I-R^N)u\|^2
\le N^2\frac12\|(I-R)u\|^2=N^2\delta.
```

The difference $`h-c_N`$ is an integer, because the residues have period
$`N`$. Therefore, if $`N^2\delta\lt1`$, it vanishes and every completion
is already $`N`$-periodic. The norm inequality follows by telescoping
$`I-R^N=(I+R+\cdots+R^{N-1})(I-R)`$ and using orthogonality of $`R`$.
For $`N\ge2`$ the same conclusion holds at $`N^2\delta=1`$.
Equality in the norm inequality with $`\delta>0`$ would require
$`w=(I-R)u\ne0`$ to satisfy $`Rw=w`$. But the range of $`I-R`$
is perpendicular to the fixed space of an orthogonal operator.
Thus the inequality is strict when needed. When $`\delta=0`$,
the sequence is constant.

## An odd period multiplier below displacement one half

There is a second explicit bound which does not require rationality or
the preceding Cohen-based periodicity argument. Let $`c`$ be any real
symmetric positive-definite sequence such that

```math
c_{j+N}-c_j\in\mathbb Z\quad(j\in\mathbb Z),\qquad
0\le\delta=c_0-c_1\lt\frac12.
```

Then $`c`$ has a period $`mN`$, where

```math
m\text{ is odd},\qquad
1\le m\le\left\lfloor\frac1{1-2\delta}\right\rfloor.
```

More precisely, $`m`$ is the order of the $`N`$-step shift on its cyclic
Gram vector. In particular $`\delta\lt1/3`$ forces period $`N`$,
independently of the mass and of $`N`$. If $`N`$ is odd, period $`N`$
already follows throughout the range $`\delta\lt1/2`$.

**First obtain a finite orbit.** Use the real Hilbert-space Gram
realization $`c_j=\langle u,R^ju\rangle`$, with $`R`$ orthogonal, and put
$`w=(I-R)u`$ and $`\nu=\|w\|^2=2\delta\lt1`$. The correlations of
$`w`$ are $`2c_j-c_{j-1}-c_{j+1}`$, so their differences at indices
separated by $`N`$ are integers. Two distinct vectors in the orbit
$`w,R^Nw,R^{2N}w,\ldots`$ therefore have inner product $`\nu-1`$:
the positive integer $`\nu-\langle R^{aN}w,R^{bN}w\rangle`$ is at
most $`2\nu\lt2`$. Any $`s`$ distinct orbit vectors have Gram matrix
$`I_s+(\nu-1)J_s`$. Positivity gives $`s\le1/(1-\nu)`$, so the orbit
is finite, of size $`m`$ within the stated bound.

Now $`R^{mN}w=w`$. The vector $`x=R^{mN}u-u`$ is fixed by $`R`$,
because $`(I-R)x=0`$. It is also perpendicular to every fixed vector,
by orthogonality of $`R`$, and hence vanishes. Conversely, any return of
$`u`$ gives a return of $`w`$. Thus their $`N`$-step orbit sizes agree.
We may restrict to the finite-dimensional cyclic span of $`u`$, on
which $`R^{mN}=I`$. If $`m=1`$ there is nothing further to prove.

**An even lattice and its active simplex.** Assume $`m>1`$ and set

```math
v=u-R^Nu,\qquad L=\sum_{j\in\mathbb Z}\mathbb Z R^jv.
```

This is an even positive integral lattice in its real span. Indeed,

```math
\langle R^iv,R^jv\rangle
=2c_{j-i}-c_{j-i+N}-c_{j-i-N}\in\mathbb Z,
\qquad \|v\|^2=2(c_0-c_N)\in2\mathbb Z.
```

The orbit generating $`L`$ is finite; every nonzero lattice vector has
positive even squared norm, so its integer span is discrete. Moreover
$`\langle u,R^jv\rangle=c_j-c_{j+N}\in\mathbb Z`$. The orthogonal
projections of $`u`$ and $`w`$ onto the span of $`L`$ consequently lie
in its dual lattice. Projection commutes with $`R`$, so it preserves
the relation $`w=(I-R)u`$ used below.

Call a norm-two vector of $`L`$ a root, and let $`W`$ be generated by
the root reflections $`x\mapsto x-\langle x,\alpha\rangle\alpha`$.
There are finitely many roots; these reflections preserve $`L`$ and
permute its roots, so $`W`$ is finite on the root span and fixes its
orthogonal complement. The orbit $`Ww`$ lies in $`w+L`$ and all its
vectors have squared norm $`\nu\lt1`$. Any nonzero difference of two
orbit vectors has positive even squared norm strictly below four,
and hence has squared norm two. Thus $`Ww`$ is a regular simplex.
Write $`k`$ for its number of vertices and $`E`$ for their difference
span. It is nontrivial: $`R^Nw-w\in L`$ is a root with inner product
$`-1`$ against $`w`$, and its reflection sends $`w`$ to $`R^Nw`$.

Reflection in a difference of two simplex vertices interchanges those
vertices and fixes all the others. Conversely, if any root reflection
moves a simplex vertex, the difference from its image is a nonzero
multiple of that root and belongs to $`E`$. Equality of the two squared
norms forces the root to be, up to sign, that vertex difference. Every
other root is perpendicular to all simplex vertices. Consequently
$`E`$ is one root component, with exactly the roots of $`A_{k-1}`$,
and $`w`$ is orthogonal to every other root component. In the usual
coordinates on $`\sum x_i=0`$, its projection onto $`E`$ is

```math
w_E=\omega_a=e_a-\frac1k\mathbf{1},\qquad
Q_E=\{x\in\mathbb Z^k:\textstyle\sum_i x_i=0\},\qquad
P_E=\{x:\textstyle\sum_i x_i=0,\ x_i-x_j\in\mathbb Z\}.
```

Here $`Q_E`$ is the root lattice and $`P_E`$ its dual. This simplex
argument proves the needed root-component description directly;
no classification of root systems is required.

**The multiplier is odd.** The operator $`R`$ permutes the root
components of $`L`$. Let $`\ell`$ be the length of the component cycle
containing $`E`$, and put $`S=R^\ell|_E`$. Projecting
$`w=(I-R)u`$ around this cycle, using the zero projections of $`w`$
on its other components, gives

```math
(I-S)u_E=\omega_a,\qquad u_E\in P_E.
```

An orthogonal permutation of the roots $`e_i-e_j`$ is a coordinate
permutation or its negative, as follows directly from their pairwise
inner products. Coordinate permutations act trivially on
$`P_E/Q_E\cong\mathbb Z/k\mathbb Z`$, while negation acts by minus
one; the class of $`\omega_a`$ generates this quotient. The last
equation therefore forces

```math
S=-\pi,\qquad 2[u_E]=[\omega_a],\qquad k\text{ odd},
```

where $`\pi`$ is a coordinate permutation. In particular $`k\ge3`$.
Let $`t`$ be the length of the $`\pi`$-cycle containing the marked
coordinate $`a`$. The real equation $`(I+\pi)u_E=\omega_a`$ forces
$`t`$ to be odd. If it were even, the alternating sum of coordinates
around that cycle would annihilate the left side but equal $`1`$ or
$`-1`$ on the right.

Each nonzero difference $`R^{jN}w-w`$ is a root of $`L`$, since
$`R^{jN}u-u\in L`$ and $`I-R`$ preserves $`L`$. Its inner product
with $`w`$ is $`-1`$, so it belongs to $`E`$. It follows that
$`R^NE=E`$: otherwise the difference $`R^Nw-w`$ would have nonzero
projections onto two orthogonal root components. Thus $`\ell\mid N`$.
Put $`q=N/\ell`$. Since $`S^q\omega_a-\omega_a\in Q_E`$, its class
in $`P_E/Q_E`$ gives $`((-1)^q-1)[\omega_a]=0`$. The odd integer
$`k\ge3`$ forces $`q`$ even. Thus the case $`m>1`$ also requires
$`N`$ even. Moreover $`R^N`$ acts on the marked simplex
orbit as $`\pi^q`$, and fixes the component of $`w`$ perpendicular to
$`E`$. Therefore

```math
m=\frac{t}{\gcd(t,q)},
```

which is odd. This completes the proof.

**Sharp family and endpoint.** Every odd $`m\ge3`$ attains the bound.
In the space $`\sum_{i=0}^{m-1}x_i=0`$, let
$`(\sigma x)_i=x_{i-1\bmod m}`$ and set

```math
R=-\sigma,\qquad
u_i=\frac{(-1)^i}{2}-\frac1{2m},\qquad
c_j=\langle u,R^ju\rangle.
```

The vector $`u`$ lies in the weight lattice of $`A_{m-1}`$, and direct
calculation gives

```math
(I-R)u=e_0-\frac1m\mathbf{1},\qquad
h=\|u\|^2=\frac{m^2-1}{4m},\qquad
\delta=\frac{m-1}{2m},\qquad
u-R^2u=e_0-e_1.
```

Thus $`c_{j+2}-c_j\in\mathbb Z`$; its residues have period exactly two
because $`\delta\notin\mathbb Z`$. The least period of the orbit of
$`(I-R)u`$, and hence of $`c`$, is $`2m`$: an odd power negates a
simplex vertex, and an even power returns it only when divisible by
$`m`$. The bound is attained with residue period $`N=2`$. The case
$`m=3`$ shows that $`\delta\lt1/3`$ cannot be replaced by
$`\delta\le1/3`$ in the original-period conclusion. The case
$`m=1`$ is the trivial zero sequence, with least period one.

Strictness at one half is also necessary. The positive-definite sequence

```math
c_j=\frac12\cos\frac{\pi j}{2}
\quad\text{has repeating block }(1/2,0,-1/2,0).
```

It has $`N=2`$ integer differences and $`\delta=1/2`$, but its least
period is four, so the multiplier is even.
For an odd residue period at the same endpoint, take
$`c_j=\cos(\pi j/3)`$. Its residues have repeating block
$`(0,1/2,1/2)`$, while $`\delta=1/2`$ and its least period is six.
Thus the odd-$`N`$ conclusion also fails at the endpoint.

For the rational completion problem with $`\delta\lt1/2`$, the
prescribed-period tests below are therefore complete when run at the
finitely many periods $`mN`$ with $`m`$ odd and
$`m\le\lfloor1/(1-2\delta)\rfloor`$. Repeat the residue data at each
such period and remove duplicate completions. When $`\delta\lt1/3`$,
or when $`N`$ is odd and $`\delta\lt1/2`$, the single test at $`N`$
decides existence and enumerates all completions.
These conclusions apply only to the stated displacement range; the
earlier terminating tree handles the full range $`\delta\lt1`$.

## Exact finite test at a prescribed period

For a fixed period $`N\ge2`$, take exact symmetric rational representatives
$`r_0,\ldots,r_{N-1}`$. Write

```math
(Lx)_j=2x_j-x_{j-1}-x_{j+1},\qquad j\in\mathbb Z/N\mathbb Z.
```

For $`N=2`$, both neighbours are the same vertex and both terms are
retained. A fixed-mass completion of period dividing $`N`$ exists if
and only if the following finite test succeeds.

First require

```math
h-r_0\in\mathbb Z,\qquad
\delta-r_0+r_1\in\mathbb Z.
```

Enumerate symmetric rational vectors $`b`$ with

```math
b_0=2\delta,\qquad
b_j\in\bigl((Lr)_j+\mathbb Z\bigr)\cap[-2\delta,2\delta],
\qquad\sum_{j=0}^{N-1}b_j=0.
```

There are at most $`4^{\lfloor N/2\rfloor}`$ candidates: $`b_0`$ is
fixed, and each other independent coordinate lies in an interval of
length strictly below four. Keep a candidate exactly when its nonzero
Fourier coefficients

```math
\widehat b_\ell=\frac1N\sum_{j=0}^{N-1}b_j e^{-2\pi i j\ell/N}
\quad(1\le\ell\lt N)
```

are nonnegative and

```math
\mu(b):=-\sum_{j=0}^{N-1}\frac{j(N-j)}{2N}\,b_j\le h.
```

Fourier nonnegativity can equivalently be tested by rational positive
semidefiniteness of the circulant matrix with first row $`b`$.

**Proof.** If $`c`$ exists, set $`b=Lc`$. These are the Gram
coefficients of the displacement orbit $`u-Ru`$. Thus $`b`$ is positive
definite, $`b_0=2\delta`$, $`|b_j|\le2\delta`$, and its zero Fourier
coefficient vanishes.

Conversely, put $`z=b-Lr`$. This is a symmetric integer vector of sum zero,
and $`z_0=2(\delta-r_0+r_1)`$ is even. The image of the integer cycle
Laplacian consists exactly of integer vectors satisfying

```math
\sum_jz_j=0,\qquad\sum_j jz_j\equiv0\pmod N.
```

To see this directly, write $`d_j=n_j-n_{j-1}`$, so
$`d_{j+1}=d_j-z_j`$. Periodicity of $`d`$ requires the first condition;
the condition $`\sum_jd_j=0`$ chooses an integer initial $`d_0`$
precisely under the second. For a symmetric vector of sum zero,
$`\sum_jjz_j=-Nz_0/2`$. Hence the second condition is automatic here.
There is an integer $`n`$ with $`Ln=z`$. Its reflection differs from it
by a constant and agrees at index zero, so $`n`$ is symmetric. Adding a
constant arranges $`c=r+n`$ with $`c_0=h`$.

It remains to check positivity of this unique fixed-mass solution.
Use the unnormalized cyclic convolution
$`(g*b)_j=\sum_{a=0}^{N-1}g_{j-a}b_a`$.
Put $`g_j=j(N-j)/(2N)`$. Direct calculation, including $`N=2`$, gives
$`Lg=N^{-1}\mathbf{1}-e_0`$. Thus the mean-zero solution of $`Lc=b`$ is
$`-g*b`$, whose value at zero is $`\mu(b)`$. Its nonzero Fourier
coefficients are

```math
\frac{\widehat b_\ell}{2-2\cos(2\pi\ell/N)}.
```

These are nonnegative exactly under the Fourier tests. The constant
Fourier coefficient of the fixed-mass solution is $`h-\mu(b)`$, which
proves the last test. This also proves that $`\mu(b)`$ is the exact
minimum mass for this displacement Gram sequence.

If mass is not prescribed, choose any $`h\in r_0+\mathbb Z`$ at least
$`\mu(b)`$. This constant-mode adjustment costs no displacement, but it
is unavailable in the fixed-mass geometric application. For period one,
the test is simply $`\delta=0`$, $`h\ge0`$, and $`h-r_0\in\mathbb Z`$.

## Target-preserving Lorentz reconstruction

Let $`L`$ be an integral Lorentz lattice, $`C\in\mathop{\rm GL}(L)`$ an
isometry with irreducible Salem characteristic polynomial $`P`$, and
$`v\in L\otimes\mathbb Q`$ a timelike vector. Put

```math
f_j=\langle v,C^jv\rangle,\qquad
h=-f_0>0,\qquad s=f_0-f_1,\qquad\delta=1-s,
```

and assume $`0\lt s\le1`$. The residues $`r_j\equiv-f_j\pmod{\mathbb Z}`$
are symmetric and periodic. Indeed, if $`v=w/q`$ with $`w\in L`$, any period
of $`C`$ modulo $`q^2`$ is a residue period. The finite group is available
because $`C`$ is an integral automorphism. The input congruences hold:
$`h\equiv r_0`$ and $`\delta\equiv r_0-r_1`$ modulo integers.

Every completion constructs an integral even Lorentz lattice with an
isometry $`\widetilde C`$, a primitive isotropic vector $`e`$, and

```math
\langle e,\widetilde C e\rangle=-1,
\qquad \chi_{\widetilde C}=P\,Q,
```

where $`Q`$ is a product of cyclotomic polynomials. Thus both the Mahler
measure and largest expanding eigenvalue remain the original Salem
number.

To construct it, realize the rational PSD circulant $`c`$ on
$`\mathbb Q^M/\mathop{\rm rad}(c)`$, with its positive-definite rational
form, a shift $`R`$ satisfying $`R^M=I`$, and a vector $`u`$ such that
$`\langle u,R^ju\rangle=c_j`$. In the orthogonal sum with $`L\otimes\mathbb Q`$,
put $`e_j=(C^jv,R^ju)`$ and take their integer span $`\Lambda`$ for all
$`j\in\mathbb Z`$. Its pairings $`f_{j-i}+c_{j-i}`$ are integers and
its generators have squared norm zero. It is therefore even integral.

The operator $`C\oplus R`$ has a monic integral characteristic polynomial
with constant term $`\pm1`$. Cayley--Hamilton expresses every positive
and negative orbit vector as an integer combination of a fixed finite
set. Thus $`\Lambda`$ is finitely generated and, since the ambient
coordinates are rational, discrete. It is preserved in both directions.

The vectors $`e_0,e_1`$ have Gram matrix
$`\left(\begin{smallmatrix}0&-1\\-1&0\end{smallmatrix}\right)`$.
Their hyperbolic plane is nondegenerate and has negative index one.
The ambient space also has negative index one, so its orthogonal
complement is positive definite. Consequently the real span of
$`\Lambda`$ is nondegenerate of negative index one: no further radical
quotient is needed. The pairing also makes $`e_0`$ primitive. Moreover
$`e_0`$ and $`e_1`$ lie in the same component of the null cone, so
$`\widetilde C`$ preserves a timelike-cone component as required by
the gap theorem.

Projection of this span onto the original Salem space is onto, because
$`v\ne0`$ and $`P`$ is irreducible. The projection kernel lies in the
positive auxiliary space and has finite-order action. Characteristic
polynomials multiply across this invariant exact sequence, proving the
stated cyclotomic-extra identity. In particular the existing unit-cusp
gap theorem applies whenever this fixed-orbit decision succeeds.

Conversely, a positive finite-order auxiliary orbit that makes
$`(v,u)`$ null with unit pairing supplies exactly such a completion.
Thus the decision theorem is exact for this prescribed geometric
completion problem, not merely a sufficient numerical screen.

## Exact geometric control with mass above one

The degree-ten polynomial

```math
P(z)=z^{10}-z^9-z^5-z+1
```

is the Salem factor in the existing eleven-cycle unit-cusp control.
It is irreducible modulo two. Projecting that control onto its Salem
primary space gives a rational timelike vector whose first ten orbit
pairings are

```math
(f_0,\ldots,f_9)
=\frac15(-28,-32,-38,-47,-58,-72,-93,-122,-163,-217).
```

The rational Toeplitz Gram matrix on the first ten orbit vectors has
determinant $`-529/5`$ and signature $`(9,1)`$. The companion operator
of $`P`$ preserves this form. To put the rational Gram matrix $`J`$
on an integral invariant lattice, use $`5\mathbb Z^{10}`$, with basis
Gram $`25J`$, and take $`v=(1/5)e_0`$ in that lattice basis.
This preserves the displayed orbit pairings; scaling the form alone
would change them. The input mass and displacement are

```math
h=\frac{28}{5},\qquad s=\frac45,\qquad\delta=\frac15.
```

The negative orbit residues have period two. The positive completion

```math
c_j=\frac{11}{2}+\frac1{10}(-1)^j
```

has the required mass and displacement. Since
$`N^2\delta=4/5\lt1`$, every completion for these inputs has period two;
its fixed first two coefficients therefore make this completion unique.

The first twelve completed orbit pairings are

```math
(0,-1,-2,-4,-6,-9,-13,-19,-27,-38,-53,-73).
```

Their integral Toeplitz Gram matrix has determinant $`-5819`$ and
signature $`(11,1)`$. The completed shift is an exact isometry with
characteristic polynomial $`P(z)(z^2-1)`$. Thus this control exercises
the rational input, fixed mass above one, positive auxiliary quotient,
unit hyperbolic pairing, and exact cyclotomic-extra spectral identity.
The finite calculation checks the construction; it does not establish
universal existence of completions.

## A constructive zero-displacement branch

The existing [CC inverse construction](unit-cusp-gap.md) gives a direct
sufficient test from a Salem trace polynomial. This is an application of
that construction, not a new gap theorem or a universal normalization.
Let $`P(z)=z^d p(z+z^{-1})`$ be irreducible Salem, and suppose a monic
$`a\in\mathbb Z[y]`$ of degree $`d-1`$ strictly interlaces $`p`$ and satisfies
$`a(2)\ge0`$. The roots of $`a`$ then lie in $`(-2,2]`$: all but the
largest are between consecutive unit-trace roots, while the largest lies
between the final unit-trace root and the expanding trace root. The sign
of $`a(2)`$ places this last root at or below two.

Put

```math
b(y)=(y+2)a(y)-p(y),\qquad
F(y)=\frac{b(y)}{(y+2)a(y)},\qquad
\widehat a(z)=z^{d-1}a(z+z^{-1}).
```

The reciprocal polynomial $`\widehat a`$ is monic integral and has every
root on the unit circle, so it is a product of cyclotomic polynomials.
At a root $`\beta`$ of $`a`$, strict interlacing gives
$`-p(\beta)/a'(\beta)>0`$. Consequently the residues of $`F`$ are

```math
\frac{-p(\beta)}{(\beta+2)a'(\beta)}>0,
\qquad \frac{-p(-2)}{a(-2)}>0
```

at $`\beta`$ and $`-2`$, respectively. Since $`F`$ tends to zero at
infinity, these residues are its complete partial-fraction expansion.
In particular $`\deg b=d-1`$ and its leading coefficient is a positive
integer: it equals the sum of the residues.

Define the integer polynomials

```math
D_0(z)=(z+1)\widehat a(z),\qquad
N_0(z)=(z-1)z^{d-1}b(z+z^{-1}).
```

Their quotient is

```math
\frac{N_0(z)}{D_0(z)}=(z-z^{-1})F(z+z^{-1}).
```

Each positive-residue summand on the right is a positive multiple of
$`(z+\zeta)/(z-\zeta)`$ at a real unit endpoint, or a positive sum of
the two conjugate such terms. The circle cotangent formula therefore
gives simple alternating zeros and poles. Thus, after cancellation,
$`N/D=N_0/D_0`$ is a CC-interlacing quotient with monic denominator.
This is the same positive-residue criterion used in the
[McKee--Smyth interlacing framework](https://arxiv.org/abs/1008.0731).

There is no common factor when $`a(2)>0`$. When $`a(2)=0`$, the sole
common factor is $`z-1`$: its multiplicities in $`D_0,N_0`$ are two and
one. Indeed $`b(2)=-p(2)\ne0`$; at every other denominator root the
strict-interlacing residues are nonzero. Direct substitution gives

```math
(z^2-1)D_0(z)-zN_0(z)=(z-1)P(z).
```

The saved CC inverse now constructs an integral Lorentz unit-cusp model
whose characteristic polynomial is exactly $`(z-1)P(z)`$ if
$`a(2)>0`$, and exactly $`P(z)`$ if $`a(2)=0`$. In particular the Salem
number is preserved, with at most one additional fixed direction.

In fact the polynomial condition is exact for this type of addition:
there exists an integral Lorentz unit-cusp model with characteristic
polynomial $`P(z)(z-1)^m`$ for some $`m\ge0`$ if and only if such an
interlacer $`a`$ exists. Here $`m`$ is existential; requiring no extra
factor gives the sharper condition $`a(2)=0`$.

There is also a geometric explanation which does not require
$`P(1)=-1`$. Let $`C`$ be an integral Lorentz isometry with irreducible
Salem characteristic polynomial, and let $`r`$ be a norm-two lattice
vector. Suppose the rational vector $`v=(I-C)^{-1}r`$ is timelike or null.
For $`f_j=\langle v,C^jv\rangle`$ and
$`g_j=\langle r,C^jr\rangle`$ one has

```math
f_0-f_1=1,\qquad
g_j=2f_j-f_{j-1}-f_{j+1}\in\mathbb Z.
```

Induction on first differences shows $`f_j-f_0\in\mathbb Z`$ for every
integer $`j`$. Hence the constant sequence $`c_j=-f_0\ge0`$ is a positive
completion with displacement zero. The orbit construction above gives
an even integral unit cusp, despite $`v`$ possibly not lying in the
original lattice. Its characteristic polynomial is $`P`$ in the null
case and $`(z-1)P`$ in the timelike case. In the latter case the fixed
auxiliary direction belongs to the orbit span because $`P(1)\ne0`$.

To connect this with the polynomial test, use the positive residues of
$`a/p`$ to define the cyclic Gram sequence

```math
g_j=\sum_{p(\lambda_i)=0}
\frac{a(\lambda_i)}{p'(\lambda_i)}L_j(\lambda_i),\qquad
L_0=2,\quad L_1=y,\quad L_{j+1}=yL_j-L_{j-1}.
```

The Laurent expansion of $`a/p`$ at infinity has integer coefficients,
so every $`g_j`$ is integral and $`g_0=2`$. The resulting Gram form on
$`\mathbb Q[z]/P`$ is nondegenerate Lorentz: unit-root blocks are positive
and the real reciprocal pair has signature $`(1,1)`$. Multiplication by
$`z`$ is an integral isometry on the cyclic integer lattice. Its cyclic
vector is $`r`$, and the resolvent identity gives

```math
\langle (I-C)^{-1}r,(I-C)^{-1}r\rangle
=\frac{2a(2)}{p(2)}\le0,
```

since $`p(2)<0`$. This proves directly that the sufficient polynomial
test is a zero-displacement instance of the geometric completion.

For the converse, decompose a unit-cusp model with characteristic
polynomial $`P(z)(z-1)^m`$ into its rational Salem space and fixed
positive space, and write its null vector as $`e=v+u`$ accordingly.
The fixed space is positive and semisimple: the real expanding plane
already uses the unique negative direction, and its orthogonal
complement is positive definite. Thus $`v^2=-u^2\le0`$, and
$`r=e-Ce`$ lies in the Salem space, has squared norm two, and has
integral cyclic Gram entries. It is cyclic there by irreducibility.
Let $`C_S`$ denote the restriction to that space and put

```math
a(y)=\frac{p(y)}2
\langle r,(y-C_S-C_S^{-1})^{-1}r\rangle.
```

Every trace-space projection of $`r`$ has positive squared norm.
The rotation spaces are positive, while the hyperbolic projection
has squared norm $`(2-\lambda)v_{\rm hyp}^2>0`$, where
$`\lambda>2`$ is the expanding trace. Nonzero projections follow
from cyclicity. Therefore $`a/p`$ has positive residues summing to
one, making $`a`$ monic of degree $`d-1`$ and strictly interlacing.
Its coefficients are integers: each moment
$`\langle r,(C_S+C_S^{-1})^j r\rangle/2`$ is integral, by pairing
inverse powers in the binomial expansion and using $`r^2=2`$ for
the central term. Multiplication of this integral Laurent series
by monic $`p`$ gives the asserted integral numerator.
Finally $`v^2=2a(2)/p(2)\le0`$ forces $`a(2)\ge0`$; if $`m=0`$,
then $`v=e`$ is null and $`a(2)=0`$. This proves necessity.

For fixed $`p`$ the criterion is finite: a monic polynomial of degree
$`d-1`$ with roots in $`[-2,2]`$ has the coefficient of
$`y^{d-1-j}`$ bounded in absolute value by $`\binom{d-1}{j}2^j`$.
Enumerate the integer
coefficients within these bounds and test strict interlacing and
$`a(2)\ge0`$ exactly. This decides existence with fixed auxiliary
directions across all lattices; it does not decide existence with
arbitrary nonconstant finite-order additions.

For a control with $`P(1)=-2`$, take
$`p(y)=y^3-y^2-4y+2`$, so
$`P(z)=z^6-z^5-z^4-z^2-z+1`$. Its trace roots lie in
$`(-2,0),(0,1),(2,5/2)`$, as the signs at the five endpoints show.
The rational-root test makes $`p`$ irreducible; the negative conjugates of
$`\lambda^2-4`$ make it nonsquare, so $`P`$ is irreducible Salem.
Both $`a_+(y)=y(y-1)`$ and $`a_0(y)=y(y-2)`$ strictly interlace it.
For the first choice,
$`D=(z+1)\Phi_4\Phi_6`$ and $`N=2(z-1)\Phi_5`$, with output
$`(z-1)P`$. For the second, cancellation gives
$`D=z^4-1`$ and $`N=z^4+1`$, with output $`P`$.

## Positive finite-order padding of a crossing root

This section uses the Lorentz sign convention with one negative
direction. Let $`C`$ preserve an integral Lorentz lattice and a time cone,
with expanding eigenvalue $`\tau\gt1`$. Let $`a`$ be an integral vector
such that

```math
(a,a)=2m,\qquad m\in\mathbb Z_{\gt0},
```

and its mirror crosses the boost axis transversely. Equivalently, the
projection of $`a`$ to the real expanding and contracting plane has
positive squared norm. Put $`g_j=(a,C^ja)`$. Fix an integer $`M\gt m`$
and define

```math
h=2-\frac{2m}{M}\in(0,2),\qquad
r_j\equiv-\frac{g_j}{M}\pmod{\mathbb Z}.
```

Choose symmetric rational representatives $`r_j`$. They have an
effective period: the action of $`C`$ on the original lattice modulo
$`M`$ has finite order. Here a completion means a symmetric
positive-definite sequence $`c`$ with $`c_0=h`$ and
$`c_j-r_j\in\mathbb Z`$. Its first moment is not prescribed.

**Normalization criterion.** A periodic completion exists if and only
if there is a positive finite-order auxiliary orbit $`(R,u)`$ such that

```math
(u,u)=2(M-m),\qquad
g_j+(u,R^ju)\in M\mathbb Z\quad(j\in\mathbb Z).
```

In that event, the orbit of $`w=(a,u)`$, with the orthogonal sum form
divided by $`M`$, generates an even integral Lorentz lattice and
$`(w,w)=2`$. Its isometry has expanding eigenvalue exactly $`\tau`$;
its noncyclotomic factor is unchanged and any added factors are
cyclotomic. The mirror of $`w`$ still crosses the boost axis.

Indeed, an auxiliary orbit gives $`c_j=(u,R^ju)/M`$. Conversely, realize
a completion of period $`p`$ by the rational circulant Gram matrix
$`(Mc_{j-i})_{0\le i,j\lt p}`$ and quotient its radical. Its entries
are integers and its diagonal is the even integer $`2(M-m)`$.
The cyclic shift induces a finite-order isometry. In the normalized
sum the orbit Gram entries are $`g_j/M+c_j\in\mathbb Z`$, with
diagonal two. The cyclic span is nondegenerate: its boost plane is
Lorentz and the remaining active directions are positive definite.
It is a discrete lattice because it is rational and is generated by
finitely many orbit vectors; a monic unit polynomial for $`C\oplus R`$
expresses every positive and negative iterate integrally. The positive
auxiliary space does not change the boost projection.

Thus this criterion supplies an integral root to which the
[arithmetic reflection descent](matrix-cusp-completion.md#a-bounded-wall-search-with-an-exact-arithmetic-descent-test)
applies. It does not assume that a fixed source form already has an
integral crossing reflection. A rational crossing vector from that
wall search can be brought into the present setting by taking its
rational cyclic orbit lattice and multiplying the form by a positive
integer to make it even integral. This changes neither the crossing
nor the expanding eigenvalue.

A passing padding gives one strict spectral descent, or a terminal
unit-cusp construction if the reflected isometry has spectral radius
one. Repeated padding can increase the degree. Thus the bounded-degree
termination argument for descent inside one fixed lattice does not
prove that repeated searches and new positive summands must terminate.

### The only possible nonperiodic part below mass two

For any rational periodic residues and any mass $`0\le h\lt2`$, the
Cohen argument at the start of this note gives

```math
c=p+b,
```

where $`p`$ is periodic and positive definite, and $`b`$ is the Fourier
sequence of a nonnegative trigonometric polynomial with integer
coefficients. In particular $`b_0`$ is an integer in $`[0,h]`$.
If $`b_0=0`$, then $`b=0`$. If $`b_0=1`$, strictness in the triangle
inequality for a nonzero absolutely continuous positive measure gives
$`|b_j|\lt1`$ for every $`j\ne0`$. These coefficients are integers,
so $`b_j=0`$ for $`j\ne0`$. Consequently every completion has exactly
one of the forms

```math
c=p\quad\text{or}\quad c=p+\delta_0,
\qquad \delta_0(j)=1_{j=0}.
```

Replacing $`\delta_0`$ by the constant sequence one preserves positivity,
mass, and all residues. Therefore existence of any completion is
equivalent to existence of a periodic one, throughout $`h\lt2`$.
This gives an exact existence decision without a displacement bound.
In parallel, exhaust the finite-alphabet Toeplitz tree level by level
and enumerate the finite circulant tests at periods $`1,2,\ldots`$.
If no completion exists, König's lemma forces an empty tree level.
If one exists, a periodic witness exists and the second search finds it.
Each test is rational and finite. This decides the normalization
criterion for every fixed $`M\gt m`$, but does not enumerate all
nonperiodic completions or give a period bound.

### A norm-one crossing vector produces a smaller Pisot number

The [compatible normal-compression extension](normal-compatible-descent.md)
controls total Mahler measure in arbitrary signature, including complex
exterior roots. It extends the fixed-scale periodicity and modular
padding results below under an explicit positive-metric compatibility
hypothesis, satisfied by the canonical trace model of every
irreducible reciprocal input. The Lorentz statement here retains its
stronger conclusion that the compressed outside root is a Pisot number.

The stronger conclusion for small $`\tau`$ uses the following
compression argument. Suppose $`a`$ is now an integral vector of
squared norm one whose mirror crosses the axis of an integral Lorentz
isometry $`C`$ with expanding eigenvalue $`\tau`$.
Restrict to the rational $`a`$-cyclic span. This restriction is
nondegenerate Lorentz, and its orbit lattice $`\Lambda`$ splits as

```math
\Lambda=\mathbb Za\perp(\Lambda\cap a^\perp).
```

Write $`a^*(x)=(a,x)`$, $`\Pi=I-aa^*`$, and let
$`D=\Pi C|_{a^\perp}`$. It is integral on
$`\Lambda\cap a^\perp`$; the reflection is $`s_a=I-2aa^*`$.
After complexification with the Hermitian
extension of the form, it satisfies the defect identity

```math
(Dx,Dx)=(x,x)-|(a,Cx)|^2.
```

Let $`E`$ be the sum of its generalized eigenspaces outside the unit
circle. For $`x\in E`$, backward iteration tends to zero, and telescoping
the defect identity gives

```math
(x,x)=-\sum_{j\ge1}|(a,CD^{-j}x)|^2\le0.
```

The ambient negative index is one, so $`\dim E\le1`$. Also $`D`$ has
no unit-circle eigenvalue. Such an eigenvector $`x`$ would have zero
defect, so $`Cx=\zeta x`$ and $`x\perp a`$. It would then be orthogonal
to every $`C^ja`$, contradicting the cyclicity and nondegeneracy of
the restricted space.

It remains to locate an outside eigenvalue. Put
$`Q=\chi_C`$, $`Q_{\rm ref}=\chi_{s_aC}`$, and
$`\lambda=\tau+\tau^{-1}`$. The determinant lemma gives

```math
z\chi_D(z)=\frac{Q(z)+Q_{\rm ref}(z)}2,\qquad
\frac{z\chi_D(z)}{Q(z)}
=\frac12+\frac{z-z^{-1}}2 H(z+z^{-1}),
```

where the real spectral decomposition has the form

```math
H(y)=\frac{\beta}{y-\lambda}
       +\sum_{t\in[-2,2]}\frac{w_t}{y-t},
\qquad
\beta\gt0,\quad w_t\ge0,\quad
\beta+\sum_t w_t=1.
```

The positive boost residue $`\beta`$ follows from the crossing
hypothesis. On $`1\lt z\lt\tau`$ the quotient is continuous. At
$`z=1^+`$ its limit is $`1/2`$ if $`w_2=0`$, and is positive infinity
otherwise. At $`z=\tau^-`$ its limit is negative infinity. Hence $`D`$
has a real eigenvalue $`\theta\in(1,\tau)`$. The preceding argument
shows it is the only eigenvalue outside the unit circle, is simple,
and all other eigenvalues have modulus strictly below one. Since
$`D`$ is integral, $`\theta`$ is a Pisot number.

This is used here as a lattice form of the classical
Pisot/interlacing mechanism, with the cyclicity and integrality
hypotheses proved explicitly. The smallest Pisot number is the real
root $`\vartheta`$ of $`z^3-z-1`$; see, for example,
[McKee--Smyth, Proposition 9.1 and Section 5.2, version 2](https://arxiv.org/pdf/1008.0731v2).
No new smallest-Pisot or standalone interlacing theorem is claimed.

### Complete finite enumeration for a small Salem source

Suppose now $`1\lt\tau\lt\vartheta`$ in the root-normalization problem.
Every completion is periodic, for every fixed integer $`M\gt m`$.
Indeed, if $`c=p+\delta_0`$, use the positive periodic sequence $`p`$
instead. The source plus this auxiliary orbit, again divided by $`M`$,
has integral orbit pairings and the generating vector has squared norm

```math
\frac{2m}{M}+p_0
=\frac{2m}{M}+h-1=1.
```

Its cyclic span is Lorentz, its mirror still crosses the boost axis,
and its expanding eigenvalue remains $`\tau`$. The compression lemma
would give a Pisot number $`1\lt\theta\lt\tau\lt\vartheta`$, a
contradiction.

Consequently the return-pruned tree described earlier terminates and
enumerates all completions for each $`M\gt m`$. Start at $`c_0=h`$
and enumerate the entire allowed alphabet at $`c_1`$ as well; no
displacement is fixed. An infinite pruned tree would yield a
nonperiodic completion, which has just been excluded. There are
therefore only finitely many completions at each fixed $`M`$,
including when $`h\ge1`$. This does not provide a uniform period
cutoff or prove that some $`M`$ must pass.
Every successful normalization in this small-house range has an odd
orbit pairing: if all were even, dividing its form by two would give
the forbidden integral norm-one crossing vector.

The [root-normalization replay](verify_borcherds_descent.py) includes
a positive stabilization of the quartic fixed-form obstruction in the
linked descent note. With its source vector $`a=e_0`$, one has
$`m=2`$. Take $`M=3`$ and a positive auxiliary orbit of period four
with moments

```math
(u,R^ju)=(-1)^j+\cos(\pi j/2).
```

The normalized correction is
$`c=(2/3,-1/3,0,-1/3)`$, repeated periodically. The resulting even
integral root lattice has rank seven and signature $`(6,1)`$;
composing its isometry with reflection in the root gives characteristic
polynomial $`z^7-1`$.
This example lies above $`\vartheta`$: it checks the general finite
padding construction, not the small-house periodicity implication.
The small-house rejection controls use the degree-ten Lehmer Coxeter
source and a fixed norm-two vector: $`M=2`$ and $`M=3`$ both reject
all completions. The latter has mass $`4/3`$ and exercises the
unprescribed-displacement search above mass one. These are
fixed-vector, fixed-$`M`$ rejections; the source already has a
norm-two vector before padding.

On 2026-11-29 the coordinating agent and a parallel reviewer checked
the saved padding argument, norm-one compression, and implementation.
The mathematical review passed. The coordinating agent ran both exact
replays successfully: the quartic search has one completion after seven
tested prefixes; the Lehmer controls reject after 51 and 201 prefixes,
respectively, without reaching a resource guard. A separate identity-kernel
control checks that an unproved termination hypothesis cannot be replaced
by a search cutoff. These are checks of the stated construction and
controls, without Lean verification or a universal existence claim.

### A modular certificate using two binomial factors

There is an explicit sufficient condition for a passing scale that
does not require a completion search. Let $`P`$ be a Salem polynomial
of degree $`n=2m`$. Use the canonical trace form
$`(x,y)=\mathop{\rm Tr}_{\mathbb Q(\tau)/\mathbb Q}(x\overline y)`$,
where $`\overline\tau=\tau^{-1}`$, on $`\mathbb Z[\tau]`$.
Multiplication by $`\tau`$ is an integral Lorentz isometry, and the
marked vector $`a=1`$ has norm $`n`$ and moments
$`g_j=\mathop{\rm Tr}(\tau^j)`$. Its boost projection has squared
norm two, so its mirror crosses the axis. This is the trace form,
not an arbitrary invariant form such as the E10 root form.

Suppose an integer $`M\gt n/2`$ satisfies

```math
P(z)\equiv\prod_i B_i(z)^{e_i}\pmod M,\qquad
B_i(z)=z^{d_i}-\varepsilon_i,\qquad
d_i,e_i\ge1,\quad \varepsilon_i\in\{1,-1\},
```

with $`\sum_i e_i d_i=n`$ and

```math
b=\sum_i\left\lceil\frac{e_i d_i}{M}\right\rceil\le2.
```

There are at most two factors in this list. Define nonnegative integers

```math
c_i=M\left\lceil\frac{e_i d_i}{M}\right\rceil-e_i d_i,
\qquad c_0=M(2-b).
```

For each $`c_i\gt0`$, take a signed cycle of length $`d_i`$ with
$`R_i^{d_i}=\varepsilon_i I`$, Gram matrix $`c_iI`$, and marked
first coordinate. Its moment sequence is $`c_i\rho_i(j)`$, where

```math
\rho_i(j)=
\begin{cases}
\varepsilon_i^{\,j/d_i},&d_i\mid j,
\\ 0,&d_i\nmid j.
\end{cases}
```

If $`c_0\gt0`$, also take a fixed positive vector of squared norm
$`c_0`$. Newton's power-sum identities over $`\mathbb Z/M\mathbb Z`$
give

```math
g_j\equiv\sum_i e_i d_i\rho_i(j)\pmod M.
```

These identities use no division, so $`M`$ need not be prime.
The auxiliary moments $`c_0+\sum_i c_i\rho_i(j)`$ cancel $`g_j`$
modulo $`M`$, and

```math
n+c_0+\sum_i c_i=2M.
```

The normalization criterion therefore produces an even integral
crossing root orbit with the original expanding eigenvalue $`\tau`$.
This is a positive construction for every input satisfying the stated
congruence and budget, not a test of positivity left to be completed.

The full characteristic polynomial is also explicit. Let $`A`$ be the
monic least common multiple of the active $`B_i`$ and, if $`c_0\gt0`$,
of $`z-1`$. Repeated or overlapping factors must be handled by this
least common multiple. Every active root of unity has positive marked
spectral weight, and $`P`$ has no root of unity. Thus the exact
characteristic polynomial on the marked cyclic span is $`P A`$.
The reflected characteristic polynomial is

```math
\mathcal R(z)=P(z)A(z)+\frac1M\left[
 A(z)\bigl(zP'(z)-nP(z)\bigr)
 +P(z)\sum_{i:c_i\gt0}c_i\varepsilon_i\frac{A(z)}{B_i(z)}
 +P(z)c_0\frac{A(z)}{z-1}
\right],
```

where the last term is omitted if $`c_0=0`$. To obtain this formula,
use the moment expansions

```math
\sum_{j\ge1}g_jz^{-j}=\frac{zP'(z)}{P(z)}-n,\qquad
\sum_{j\ge1}\rho_i(j)z^{-j}
=\frac{\varepsilon_i}{z^{d_i}-\varepsilon_i},
```

and the norm-two reflection determinant identity. The previously
proved integral cyclic lattice shows that the entire polynomial
$`\mathcal R`$ is monic integral. Its degree is
$`n+\deg A\le2n+1`$. If $`b=1`$, omitting the final fixed vector
already gives an integral norm-one crossing orbit; hence this case
cannot occur for $`\tau\lt\vartheta`$. In that range any certificate
has $`b=2`$, $`c_0=0`$, and degree at most $`2n`$.
This bounds one construction, not an indefinite sequence of padded
descents, and it does not assert that $`\mathcal R`$ is cyclotomic.

For a fixed $`P`$, even the search for this certificate has finitely
many scales. There are finitely many one- or two-binomial products
$`B=\prod_iB_i^{e_i}`$ of degree $`n`$. Since $`P`$ is not
cyclotomic, $`P-B\ne0`$. Every eligible $`M`$ divides the nonzero
greatest common divisor of the coefficients of $`P-B`$.
Enumerating these divisors and checking the budget decides this
particular certificate class. It does not decide all possible
positive corrections across scales.

The earlier quartic control is exactly the instance
$`P\equiv(z+1)^2(z^2+1)\pmod3`$ with $`c_1=c_2=1`$.
A second exact control uses

```math
P=z^4-5z^3-5z+1
\equiv(z-1)(z^3-1)\pmod4.
```

Its trace polynomial $`y^2-5y-2`$ has one root above two and one
in $`(-2,2)`$. Their discriminant is $`33`$, so both traces are
irrational. The quartic has no rational root; any rational quadratic
factor would have to contain either the real reciprocal pair or the
complex conjugate pair, each with irrational trace. Thus it is an
irreducible Salem polynomial. The positive additions have norms three and one;
the shared fixed eigenvalue gives $`A=z^3-1`$, not the degree-four
product. The cyclic rank is seven, and the formula gives

```math
\mathcal R=(z+1)
(z^6-4z^5+z^4-6z^3+z^2-4z+1).
```

The degree-six factor has irreducible trace polynomial
$`y^3-4y^2-2y+2`$, with two roots in $`(-2,2)`$ and one above two,
so it is a Salem polynomial. This control therefore increases the
Salem degree from four to six while strictly decreasing its expanding
root, illustrating why repeated padding does not retain a degree bound.

The same source at $`M=5`$ satisfies $`P\equiv z^4+1\pmod5`$,
so $`b=1`$. It checks the optional fixed vector and the rank-nine
bound $`2n+1`$. Both sources are above the plastic number;
these controls do not establish new coverage below it.

On 2026-11-29 the coordinating agent and a parallel reviewer checked
the saved modular criterion, complete reflected formula, finite scale
search, and exact implementation. Both mathematical reviews passed.
The extended replay passed, including the composite-modulus overlap,
optional fixed line, and strict descent with degree increase from four
to six. This is a supporting construction with explicit hypotheses,
without a universal normalization or priority claim.

## Scaling and the remaining existence question

The necessary mass bound is $`h\ge\delta/2`$, either by
$`|c_1|\le c_0`$ or by the Fourier formula for $`\mu(b)`$. For a fixed
timelike direction $`w`$ with $`h_w=-\langle w,w\rangle>0`$ and
$`s_w=\langle w,(I-C)w\rangle>0`$, scaling $`v=t w`$ gives

```math
h=t^2h_w,\qquad s=t^2s_w,\qquad\delta=1-t^2s_w.
```

The basic displacement and mass inequalities allow the nonempty interval

```math
\frac1{2h_w+s_w}\le t^2\le\frac1{s_w}.
```

It contains rational choices of $`t`$ with strict inequalities. This does
not prove the Fourier positivity or exact mass tests. Likewise, the
periodicity theorem proves termination across periods for each fixed
orbit, not the existence of a passing orbit. There is no assertion here
that every Salem number admits unit-cusp normalization, nor a proof of
the unrestricted Lehmer conjecture.

## Dependency and audit scope

The [standalone exact replay](verify_periodic_cusp_completion.py) uses
only Python's standard library:

```bash
python3 research/lehmer-mahler-measure/verify_periodic_cusp_completion.py
```

It implements the return-pruned tree, compares the fixed-period
Laplacian criterion against direct rational circulant positivity, and
checks the integral quadratic and degree-ten Salem reconstructions.
It also checks both causal-interlacer branches, including their positive
residues, exact cancellation, rational causal vector, integral null-orbit
Gram matrix and complete characteristic polynomial. In the
$`P(1)=-2`$ control the root Gram determinants are both $`-64`$;
the completed determinants are $`-128`$ and $`-16`$ for the positive
and zero mass cases, respectively.
The sharp period example has precisely the four stated completions.
A second example with $`h=5/4`$, $`\delta=1/2`$, and residue sequence
$`(1/4,3/4,3/4,1/4,3/4,3/4)`$ has four completions, with least periods
$`3,6,6,12`$. It exercises the theorem above the mass-one threshold.

The rejection controls include a failure invisible to the first
three-by-three Toeplitz test. For $`h=1/2`$, $`\delta=3/4`$, and
$`r=(1/2,3/4,3/4,3/4)`$, the alphabets force
$`c_1=c_2=c_3=-1/4`$. The three-by-three matrix is positive
semidefinite, but the four-by-four matrix has all-ones eigenvalue
$`-1/4`$. Thus this input has no completion at any period.

The general implementation has no period cutoff. Optional resource
guards raise an error if reached; they never report an unfinished
search as exhaustive. All twelve recorded inputs exhaust their trees.
These calculations check the construction and its exceptional cases;
the written argument proves termination for arbitrary admissible input.

The non-elementary dependency is the Cohen--Helson--Rudin idempotent
theorem, stated as Theorem 1.1 in
[Green--Sanders, *A quantitative version of the idempotent theorem in
harmonic analysis*, Annals 168 (2008)](https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n3-p09.pdf).
The statement there applies to locally compact abelian groups; here the
group is the circle and its dual is the discrete group of integers.
It credits [Cohen, Amer. J. Math. 82 (1960), 191--212](https://doi.org/10.2307/2372731)
and the earlier circle case of Helson. The original DOI did not yield its
full text in this session; the exact dependency was checked in the
primary Green--Sanders paper. Herglotz representation and the elementary
integer cycle-Laplacian calculation are used as stated above.

The coordinating agent and two parallel agents independently reviewed
the periodicity and termination arguments, the fixed-period reconstruction,
the period bound, and the geometric preservation of the target spectrum.
One reviewer also read the complete saved draft. These are written-proof
reviews, without Lean verification or external refereeing. This is a
supporting reduction toward the open conjecture, with no priority claim
for the classical dependencies.
The subsequent causal-interlacer branch was reviewed separately by the
coordinating agent and two parallel agents. It applies the existing
positive-residue interlacing construction; it is not presented as a
new interlacing theorem.
The subsequent odd-multiplier argument was checked in memory by the
coordinating agent and two parallel agents before this writeup. Its
periodicity and sharp-family proofs are elementary and do not use the
Cohen-based argument. This is a written-proof review, without Lean
verification or external refereeing.
The coordinating agent and a parallel reviewer also read the final saved
odd-multiplier proof and the bounded-period implementation. The exact
replay agrees with the independent Toeplitz tree for the sharp multipliers
three, five and seven, checks the odd-residue-period shortcut, and verifies
both strict endpoint examples. These finite controls check the formulas
and implementation; the written argument establishes the general theorem.
