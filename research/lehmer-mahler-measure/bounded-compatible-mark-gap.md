# A gap from a bounded compatible integral mark

This is supporting research for the full Lehmer target in
[issue 359](https://github.com/1337isnot1337/solved-conjectures/issues/359).
It applies the classical discriminant and prime-power determinant method
of [Dobrowolski (2008), Lemma 1 and Theorem 1](https://doi.org/10.4153/CMB-2008-007-9)
to the compatible normal models constructed in
[the normal-compression note](normal-compatible-descent.md).
The related positive complex-weight formulation also appears in
[Yatsyna's 2016 thesis, Corollary 4.2.34](https://pure.royalholloway.ac.uk/ws/portalfiles/portal/27772597/RHULThesis.pdf).
The argument below includes complex exterior conjugates and removes
prime-power collisions by a field-tower reduction. No bound on dimension
or on the negative index of an auxiliary indefinite form is imposed.
It does require an irreducible characteristic polynomial and a bounded
integral marked functional. Those hypotheses are not established for
arbitrary small-measure inputs.

## The integral marked functional

Let $`\Lambda`$ be a lattice, let $`C\in\mathrm{GL}(\Lambda)`$, and
suppose its characteristic polynomial $`P`$ is irreducible over
$`\mathbb Q`$ and noncyclotomic. Let $`K`$ be a positive definite real
inner product for which $`C`$ is normal. Assume there is a nonzero
$`a\in\Lambda`$ such that

```math
K(a,\Lambda)\subseteq\mathbb Z,
\qquad K(a,a)=c.
```

Thus $`c`$ is a positive integer. The metric need not be integral away
from its marked row. Irreducibility makes $`a`$ cyclic over
$`\mathbb Q`$.

**Theorem.** For every prime $`p\gt2c`$,

```math
M(P)\gt
\left(\frac{p}{2c}\right)^{1/(p(p+1))}.
```

In particular, a squared-norm-two compatible mark gives

```math
M(P)\gt\left(\frac74\right)^{1/56}\gt1.01.
```

An integral indefinite isometry model with
$`J(a,x)=K(a,x)`$ satisfies the marked-functional hypothesis immediately.
Its signature can be arbitrary. This is a statement about the product
of every expanding modulus, not only the spectral radius.

## Positive residues give a large discriminant

Write $`n=\deg P`$ and let $`\alpha_1,\ldots,\alpha_n`$ be its roots.
The integral functional $`\ell=K(a,\cdot)`$ gives the integer polynomial

```math
h(z)=\ell\bigl(\mathop{\rm adj}(zI-C)a\bigr),
\qquad \deg h=n-1,
\qquad \text{leading coefficient of }h=c.
```

Complexifying with the Hermitian convention, normality gives

```math
\frac{h(z)}{P(z)}
=K\bigl(a,(z-C)^{-1}a\bigr)
=\sum_{i=1}^{n}\frac{w_i}{z-\alpha_i},
\qquad w_i\gt0,
\qquad \sum_{i=1}^{n}w_i=c.
```

Every weight is positive because the cyclic vector has a nonzero
projection onto every simple eigenspace. Consequently
$`h(\alpha_i)=w_iP'(\alpha_i)`$, and the nonzero integer resultant
satisfies

```math
1\le\bigl|\mathop{\rm Res}(P,h)\bigr|
=|\mathop{\rm Disc}(P)|\prod_{i=1}^{n}w_i
\le |\mathop{\rm Disc}(P)|\left(\frac cn\right)^n.
```

Hence

```math
|\mathop{\rm Disc}(P)|\ge\left(\frac nc\right)^n.
```

This is the positive-residue step in Dobrowolski's interlacing proof.
Here positivity comes from normality and the marked functional; the
roots themselves need not be real.

## The determinant estimate when powers do not collide

First assume that the numbers $`\alpha_i^p`$ are pairwise distinct.
Let

```math
P_p(z)=\prod_{i=1}^{n}(z-\alpha_i^p).
```

This is a monic integer polynomial, and
$`P_p\equiv P\pmod p`$ by Frobenius applied to the elementary symmetric
functions of the roots. It is coprime to $`P`$: otherwise irreducibility
and equal degrees would imply $`P_p=P`$, whereas
$`M(P_p)=M(P)^p\ne M(P)`$. Here $`M(P)\gt1`$ follows from Kronecker's
theorem and noncyclotomic irreducibility.

Writing $`P_p=P+pR`$ shows that its resultant with $`P`$ is a nonzero
integer multiple of $`p^n`$. Moreover,

```math
\frac{\mathop{\rm Disc}(P_p)}{\mathop{\rm Disc}(P)}
=\prod_{i\lt j}
\left(\frac{\alpha_i^p-\alpha_j^p}{\alpha_i-\alpha_j}\right)^2
```

is a nonzero rational algebraic integer, hence a nonzero integer.
The algebraic integrality follows by writing each quotient as a sum of
monomials; rationality follows from its symmetry under permutation of
the roots. Therefore the Vandermonde matrix $`V`$ on the $`2n`$ nodes
$`\alpha_i,\alpha_i^p`$ satisfies

```math
|\det V|
=\sqrt{|\mathop{\rm Disc}(P)\mathop{\rm Disc}(P_p)|}
  |\mathop{\rm Res}(P,P_p)|
\ge\left(\frac nc\right)^n p^n.
```

Each row with node $`z`$ has Euclidean norm at most
$`\sqrt{2n}\max(1,|z|)^{2n-1}`$. Hadamard's inequality gives

```math
|\det V|\le(2n)^nM(P)^{(2n-1)(p+1)}.
```

Combining these bounds, and using $`p/(2c)\gt1`$, proves

```math
M(P)\ge
\left(\frac{p}{2c}\right)^{n/((2n-1)(p+1))}
\gt\left(\frac{p}{2c}\right)^{1/(2(p+1))}.
```

## Removing collisions with a bounded loss

Fix the same prime $`p`$, and start with one root $`\alpha`$ of $`P`$.
Put $`E_j=\mathbb Q(\alpha^{p^j})`$ and
$`d_j=[E_{j-1}:E_j]`$. Stop at the first $`r\ge0`$ for which

```math
[E_r:E_{r+1}]=1.
```

Such an index exists: while the degrees change, they strictly decrease.
Equality at this step means that the conjugates of
$`\beta=\alpha^{p^r}`$ have pairwise distinct $`p`$th powers.

For every preceding step, $`2\le d_j\le p`$. We claim that at most
one of these indices has $`d_j\lt p`$. To prove this, set
$`u=\alpha^{p^{j-1}}`$, $`E=\mathbb Q(u)`$, $`F=\mathbb Q(u^p)`$,
and $`d=[E:F]`$. If $`1\lt d\lt p`$, the conjugates of $`u`$ over
$`F`$ are among the numbers $`u\zeta_p^t`$, so

```math
N_{E/F}(u)=u^d\zeta_p^t
```

for some integer $`t`$. Choose integers $`v,w`$ with $`vd+wp=1`$.
Then

```math
b=N_{E/F}(u)^v(u^p)^w\in F,
\qquad b^p=u^p.
```

Thus $`u/b`$ is a $`p`$th root of unity. It is nontrivial, since
$`u\notin F`$. As $`p`$ is prime, this proves

```math
E=F(\zeta_p),\qquad \zeta_p\in E,\qquad \zeta_p\notin F.
```

All later fields lie inside $`F`$, so none contains $`\zeta_p`$.
Another nontrivial degree drop smaller than $`p`$ is therefore
impossible. Every other preceding drop equals $`p`$.

Let $`Q`$ be the minimal polynomial of $`\beta`$ and
$`D=[E_0:E_r]=\prod_{j=1}^{r}d_j`$. Each conjugate of $`\beta`$
occurs exactly $`D`$ times in the multiset of powers of the conjugates
of $`\alpha`$. Consequently

```math
M(Q)=M(P)^{p^r/D},
\qquad \frac{p^r}{D}\le\frac p2.
```

The last inequality is also valid when $`r=0`$. It is precisely the
fact that there is at most one exceptional drop, of degree at least
two; all degree-$`p`$ drops preserve Mahler measure.

The marked hypothesis survives this reduction. Take the rational
cyclic space

```math
W=\mathop{\rm span}_{\mathbb Q}
   \{(C^{p^r})^j a:j\in\mathbb Z\},
\qquad \Lambda_W=\Lambda\cap W.
```

Then $`\Lambda_W`$ is a full lattice in $`W`$, invariant under
$`C^{p^r}`$ and its inverse, and contains $`a`$. The restricted
operator has characteristic polynomial $`Q`$: identify the original
rational cyclic space with $`\mathbb Q(\alpha)`$, sending $`a`$ to
$`1`$, and $`W`$ with its subfield $`\mathbb Q(\beta)`$.
The restriction is normal for the restriction of $`K`$. Indeed an
invariant subspace of a finite-dimensional normal operator is
reducing, as follows directly from its orthogonal spectral
decomposition. Finally $`K(a,\Lambda_W)\subseteq\mathbb Z`$ and
$`K(a,a)=c`$ are unchanged.

Apply the collision-free estimate to $`Q`$. It gives

```math
M(P)^{p/2}\ge M(Q)
\gt\left(\frac{p}{2c}\right)^{1/(2(p+1))},
```

which proves the theorem.

## The argument also permits bounded complex residue variation

Positivity is sufficient for a bounded sum of absolute residues, but
that latter condition is enough for the determinant argument. This
gives an arithmetic extension without a compatible positive metric.

**Proposition.** Let $`P`$ be a monic irreducible noncyclotomic unit
polynomial of degree $`n`$. Suppose $`h\in\mathbb Z[z]`$ has degree
$`n-1`$, with nonzero leading coefficient $`c`$, and put

```math
T=\sum_{P(\alpha)=0}\left|\frac{h(\alpha)}{P'(\alpha)}\right|.
```

Then for every prime $`p\gt2T`$,

```math
M(P)\gt\left(\frac{p}{2T}\right)^{1/(p(p+1))}.
```

The residues can be nonreal and need not have the same sign. Their
sum is $`c\ne0`$, so $`T\ge|c|\ge1`$.

**Proof.** Irreducibility makes every residue nonzero. Taking absolute
values in the resultant identity and applying arithmetic-geometric
means gives

```math
|\mathop{\rm Disc}(P)|\ge(n/T)^n.
```

The collision-free determinant argument therefore applies with
$`T`$ replacing $`c`$. It remains to justify this input after the
same fixed-prime field reduction.

The Laurent coefficients of $`h/P`$ are integers. They define an
integral functional $`\ell`$ on $`\Lambda=\mathbb Z[\alpha]`$ by
$`\ell(\alpha^j)=m_j`$, with $`\ell(1)=c`$. The monic recurrence
ensures this definition for all $`j\ge0`$. For
$`\beta=\alpha^{p^r}`$, restrict this functional to
$`\Lambda\cap\mathbb Q(\beta)`$. The integer adjugate construction
for multiplication by $`\beta`$ gives an integer resolvent numerator
$`h_Q`$ for the irreducible minimal polynomial $`Q`$ of $`\beta`$.
Its leading coefficient is still $`c\ne0`$.

The new residue at a root $`\gamma`$ of $`Q`$ is

```math
u_\gamma
=\sum_{\alpha_i^{p^r}=\gamma}\frac{h(\alpha_i)}{P'(\alpha_i)}.
```

These identities follow either by the spectral decomposition or by
expanding the resolvent in the moments
$`\ell(\alpha^{p^r j})`$. Consequently

```math
\sum_{Q(\gamma)=0}|u_\gamma|\le T.
```

None of these residues vanishes. Indeed $`h_Q`$ is a nonzero
rational polynomial of degree $`\deg Q-1`$ and $`Q`$ is
irreducible. Thus its resultant is a nonzero integer, and the
discriminant bound for $`Q`$ holds with the same upper bound
$`T`$. Apply the collision-free determinant estimate to $`Q`$
and the already proved loss $`M(Q)\le M(P)^{p/2}`$. This proves
the proposition.

Thus a uniform bound for the absolute residue sum of an integer
numerator with nonzero leading coefficient would suffice for a full
Mahler gap. Such a numerator is not constructed uniformly here.
Unlike the positive marked-realization criterion below, this target
allows complex weights throughout the reduction.

## Maximal-order integrality removes the power loss

There is a stronger bound when the functional is integral on the full
ring of integers. This identifies an exact arithmetic condition under
which field-norm descent never increases Mahler measure.

**Proposition.** Let $`\alpha`$ be a noncyclotomic algebraic unit,
$`E=\mathbb Q(\alpha)`$, and let
$`\ell:\mathcal O_E\longrightarrow\mathbb Z`$ be a linear functional
with $`c=\ell(1)\ne0`$. Extend it rationally to $`E`$ and write

```math
\ell(x)=\mathop{\rm Tr}_{E/\mathbb Q}(\gamma x),
\qquad
T=\sum_{\sigma:E\hookrightarrow\mathbb C}|\sigma(\gamma)|.
```

Thus $`\gamma`$ belongs to the codifferent of $`\mathcal O_E`$.
For the minimal polynomial $`P`$ of $`\alpha`$ and every prime
$`p\gt2T`$,

```math
M(P)\gt\left(\frac{p}{2T}\right)^{1/(2(p+1))}.
```

The trace representation is unique by nondegeneracy of the field trace.
Its embedding values are exactly the residues of the integral
numerator for $`\ell((z-\alpha)^{-1})`$. In particular
$`T\ge|c|\ge1`$. The proposition allows nonreal or signed residues.

**Proof.** At any stage let $`u`$ generate the current field $`E`$,
put $`F=\mathbb Q(u^p)`$, and write $`d=[E:F]`$. If $`d=1`$,
the conjugates of $`u`$ have distinct $`p`$th powers, so the
collision-free determinant estimate applies.

If $`d\gt1`$, set $`\beta=N_{E/F}(u)`$ and
$`G=\mathbb Q(\beta)\subseteq F`$. Every $`F`$-conjugate of
$`u`$ is $`u`$ times a $`p`$th root of unity. Hence

```math
\beta=u^d\zeta,\qquad \zeta^p=1.
```

The norm is an algebraic unit, and the displayed identity makes it
noncyclotomic. Write
$`h_{\rm W}(u)=\log M(u)/[\mathbb Q(u):\mathbb Q]`$ for the
absolute logarithmic Weil height. Multiplication by a root of unity
does not change height, so

```math
h_{\rm W}(\beta)=d\,h_{\rm W}(u),
\qquad [G:\mathbb Q]\le\frac{[E:\mathbb Q]}d,
\qquad 1\lt M(\beta)\le M(u).
```

Replace $`u`$ by $`\beta`$ and $`E`$ by $`G`$. The field degree
strictly decreases. It is not necessary that $`\beta`$ generate
all of $`F`$.

The functional descends without a denominator cost. Indeed
$`\mathcal O_G\subseteq\mathcal O_E`$, so its restriction is integral
and still takes the value $`c\ne0`$ at $`1`$. In trace notation its
codifferent element becomes
$`\gamma_G=\mathop{\rm Tr}_{E/G}(\gamma)`$. For each embedding
$`\sigma:G\hookrightarrow\mathbb C`$,

```math
\sigma(\gamma_G)=
\sum_{\widetilde\sigma|_G=\sigma}\widetilde\sigma(\gamma),
\qquad
\sum_{\sigma}|\sigma(\gamma_G)|\le T.
```

The grouped weights cannot vanish: $`\gamma_G\ne0`$ because its
rational trace is $`c`$, and every field embedding is injective.
Multiplication by the new unit preserves $`\mathcal O_G`$; the
integer adjugate construction therefore gives its integral resolvent
numerator, again with leading coefficient $`c`$.

After finitely many degree drops the powers are distinct. The terminal
measure is at most $`M(P)`$, its residue variation is at most $`T`$,
and the collision-free bound proves the proposition.

The hypothesis cannot be replaced silently by integrality only on
$`\mathbb Z[u]`$. An exact diagnostic uses $`p=3`$. For an integer
$`t\ge3`$, let $`b\gt1`$ satisfy $`b^2-tb+1=0`$ and put
$`u=b\zeta_3`$. Then $`F=\mathbb Q(b)=\mathbb Q(u^3)`$ is real
quadratic, $`E=F(\zeta_3)=\mathbb Q(u)`$, and

```math
P_u(z)=z^4+t z^3+(t^2-1)z^2+t z+1,
\qquad
b=\frac{u^3+t}{t^2-1}.
```

In the basis $`1,b,\zeta_3,b\zeta_3`$, one has
$`u=b\zeta_3`$,
$`u^2=(1-tb)(1+\zeta_3)`$, and
$`u^3=(t^2-1)b-t`$. Thus an integer combination of
$`1,u,u^2,u^3`$ lies in $`F`$ only if its $`u`$ and $`u^2`$
coefficients vanish. Consequently

```math
\mathbb Z[u]\cap F
=\mathbb Z[u^3]
=\mathbb Z+(t^2-1)\mathbb Z b,
\qquad
[\mathbb Z[b]:\mathbb Z[u]\cap F]=t^2-1.
```

For example, the integer coefficient functional with
$`\ell(1)=\ell(u^3)=1`$ and $`\ell(u)=\ell(u^2)=0`$ satisfies
$`\ell(b)=1/(t-1)`$. The norm replacement is
$`\beta=N_{E/F}(u)=b^2=tb-1`$, and it too satisfies
$`\ell(\beta)=1/(t-1)`$. Thus the functional is not integral on
$`\mathbb Z[\beta]`$, and the required denominator is unbounded
even with $`p=3`$ fixed. Here $`M(P_u)=b^2`$ is large. This example
only distinguishes the two order hypotheses; it does not obstruct
an improvement restricted to hypothetical small-measure inputs.
Nor does the maximal-order proposition construct a uniformly bounded
codifferent certificate.

The same arithmetic descent sharpens the existence target even without
a functional. Fix any proposed threshold $`B\gt1`$. If algebraic units
with $`1\lt M(\alpha)\lt B`$ exist, choose one of least degree.
Then $`\deg(\alpha^m)=\deg\alpha`$ for **every** integer
$`m\ge1`$. Indeed, if $`F=\mathbb Q(\alpha^m)`$ were a proper
subfield of $`E=\mathbb Q(\alpha)`$, with $`d=[E:F]\gt1`$, its
norm would satisfy

```math
\beta=N_{E/F}(\alpha)=\alpha^d\zeta,
\qquad \zeta^m=1,
\qquad 1\lt M(\beta)\le M(\alpha),
\qquad \deg\beta\le\frac{\deg\alpha}{d}\lt\deg\alpha.
```

The same height calculation proves these inequalities, contradicting
least degree. Equivalently, no quotient of distinct conjugates of
$`\alpha`$ is a root of unity. This is the torsion-free condition
used in the classical reduction of
[Fili and Miner, Sections 3.1–3.2, Lemma 3.3 and Proposition 3.11](https://web.ma.utexas.edu/users/zminer/norms.pdf).
The elementary norm argument here states its consequence for units
of least degree below a prescribed threshold.

More generally, the norm of this least-degree $`\alpha`$ to **any**
proper subfield must be a root of unity. Such a norm has smaller
degree and Mahler measure at most $`M(\alpha)`$, using the triangle
inequality for the logarithmic height of a product; if it were
noncyclotomic it would again contradict least degree. This is the
proper-subfield norm restriction in the same paper's Section 3.3.

Thus the full-problem certificate search can be restricted to this
core class. If a uniformly bounded residue certificate is constructed
afresh there, integrality on $`\mathbb Z[\alpha]`$ suffices for the
collision-free estimate; no transfer of that functional to a smaller
field or to a maximal order is required.

### A classical filter for CM subfields of the trace field

The reciprocal core has a further classical exclusion. Let $`P\in\mathbb Z[z]`$ be
monic, irreducible, reciprocal and noncyclotomic, let $`\alpha`$ be
one of its roots, and put
$`E=\mathbb Q(\alpha)`$, $`t=\alpha+\alpha^{-1}`$ and
$`F=\mathbb Q(t)`$. The nontrivial reciprocal involution gives
$`[E:F]=2`$. Suppose that the trace field $`F`$ contains a
**CM subfield $`K`$**, and set $`k=[K:\mathbb Q]`$. Then

```math
M(P)\ge\left(\frac{1+\sqrt{17}}4\right)^k
\ge\frac{9+\sqrt{17}}8.
```

This is the second case of
[Schinzel (1973), Theorem 2, equation (2), pages 385–386](https://matwbn.icm.edu.pl/ksiazki/aa/aa24/aa2445.pdf),
applied over $`K`$ to the minimal polynomial $`A`$ of $`\alpha`$.
Reciprocal inversion fixes $`K\subseteq F`$, so $`A`$ is monic
reciprocal with constant coefficient $`1`$ and coefficients in
$`\mathcal O_K`$. Its content ideal is therefore $`\mathcal O_K`$.
Let $`j`$ be CM conjugation and $`K^+`$ its fixed field. If
$`\overline A=A`$, then $`A\in K^+[z]`$, contradicting

```math
[K^+(\alpha):K^+]=[E:K^+]=2[E:K]=2\deg A.
```

Thus $`z^{\deg A}\overline A(1/z)\ne A(z)`$, which is
Schinzel's conjugate-reciprocity hypothesis. The unit leading,
constant and content ideals satisfy his second case's ideal
condition. The product of $`A^\sigma`$ over all embeddings of
$`K`$ is exactly $`P`$, so the product of their Mahler measures
is $`M(P)`$; also $`k\ge2`$.

In particular, if $`F`$ itself is CM, take $`K=F`$ and
$`A(z)=z^2-tz+1`$. No CM assumption on the root field $`E`$ is
used. Below the displayed constant the remaining trace fields
contain no CM subfield. This still includes totally real trace
fields and does not exclude mixed-signature or totally imaginary
non-CM trace fields without such a subfield.

### A relative-discriminant bound with nonreal trace fibres

A relative discriminant gives a further reduction when nonreal trace
embeddings occur in every fibre over a totally real subfield. Keep
the reciprocal irreducible unit polynomial $`P`$ and fields $`E,F`$
above. Let $`K\subseteq F`$ be totally real, and write

```math
e=[F:K],\qquad D=[K:\mathbb Q],\qquad
d=[F:\mathbb Q]=eD,\qquad
L=\log M(P),\qquad v=\frac Ld.
```

Let $`A\in\mathcal O_K[y]`$ be the monic minimal polynomial of
$`t=\alpha+\alpha^{-1}`$ over $`K`$. Assume that **for every**
embedding $`\sigma:K\hookrightarrow\mathbb R`$, the polynomial
$`A^\sigma`$ has at least one nonreal conjugate pair. In particular
$`e\ge2`$. Then

```math
v\exp\bigl(e(e-1)v\bigr)\ge a_e,
\qquad
a_e=\frac{\sqrt3}{e^2}(4e)^{-e/2}.
```

Equivalently, if $`c_e`$ is the unique positive solution of
$`c_e\exp(e(e-1)c_e)=a_e`$, then

```math
\log M(P)\ge d c_e\ge e c_e\gt0.
```

This is a uniform gap when the relative degree $`e`$ is bounded.
The total degree and the totally real base field may vary. The
fibrewise assumption is essential to this argument: the existence
of a single nonreal embedding somewhere in $`F`$ does not supply
one pair over every embedding of $`K`$.

If $`F`$ is totally imaginary, every fibre consists of nonreal
conjugate pairs, and the stronger estimate is

```math
v\exp\bigl(2(e-1)v\bigr)\ge\frac{\sqrt3}{8e^2},
\qquad
\log M(P)\gt\frac{d}{8e^2}\ge\frac1{8e}.
```

**Proof.** Index the $`d`$ embeddings of $`F`$ by their trace
values $`t_i`$. Each has two extensions to $`E`$, with reciprocal
values of $`\alpha`$. Choose the value $`\alpha_i`$ of modulus at
least one and put $`u_i=\log|\alpha_i|`$. The contribution of
these two roots to $`\log M(P)`$ is exactly $`u_i`$, so

```math
u_i\ge0,\qquad \sum_{i=1}^{d}u_i=L.
```

If $`t_i`$ is nonreal, then $`u_i\gt0`$; the conjugate trace
value has the same $`u_i`$. No conjugation automorphism of $`F`$
is assumed.

The nonzero relative polynomial discriminant
$`\Delta=\mathop{\rm Disc}(A)`$ is an algebraic integer in
$`K`$. Consequently

```math
1\le\bigl|N_{K/\mathbb Q}(\Delta)\bigr|
=\prod_{\sigma:K\hookrightarrow\mathbb R}
  \bigl|\mathop{\rm Disc}(A^\sigma)\bigr|.
```

For each fibre use the monic polynomial basis
$`C_0(y)=1`$ and $`C_j(y)=2T_j(y/2)`$ for $`1\le j\lt e`$,
where $`T_j`$ is the usual Chebyshev polynomial. Thus
$`C_j(\alpha+\alpha^{-1})=\alpha^j+\alpha^{-j}`$ for
$`j\ge1`$. Its evaluation matrix has the same determinant as
the monomial Vandermonde matrix. For its row
$`\mathbf r(t_i)=(1,C_1(t_i),\ldots,C_{e-1}(t_i))`$,

```math
\|\mathbf r(t_i)\|_2
\le2\sqrt e\,\exp\bigl((e-1)u_i\bigr).
```

For a nonreal pair write $`\alpha_i=\exp(u_i+i\theta_i)`$.
The $`j`$th coordinate of
$`\mathbf r(t_i)-\mathbf r(\overline{t_i})`$ is
$`4i\sinh(ju_i)\sin(j\theta_i)`$ for $`j\ge1`$, and its
zeroth coordinate is zero. Using
$`\sinh(ju_i)\le ju_i\exp(ju_i)`$ and
$`\sum_{j=1}^{e-1}j^2\le e^3/3`$ gives

```math
\|\mathbf r(t_i)-\mathbf r(\overline{t_i})\|_2
\le\frac4{\sqrt3}\,e^{3/2}u_i
       \exp\bigl((e-1)u_i\bigr).
```

Replace one row of each chosen pair by this difference. The
determinant is unchanged, and its row bound gains the factor
$`(2e/\sqrt3)u_i`$ relative to the common bound above.

Choose one pair in every fibre. There are $`D`$ chosen pairs,
and their selected $`u_i`$ sum to at most $`L/2`$. Hadamard's
inequality and arithmetic-geometric mean therefore yield

```math
1\le\sqrt{\bigl|N_{K/\mathbb Q}(\Delta)\bigr|}
\le(2\sqrt e)^d\exp\bigl((e-1)L\bigr)
   \left(\frac{2e}{\sqrt3}\right)^D
   \left(\frac{L}{2D}\right)^D.
```

Taking the $`D`$th root and substituting $`L=dv=eDv`$ gives
the first assertion. The function
$`v\exp(e(e-1)v)`$ is strictly increasing for $`v\gt0`$,
which proves the stated formulation with $`c_e`$.

If $`F`$ is totally imaginary, choose all $`d/2`$ pairs instead.
Their selected $`u_i`$ sum to $`L/2`$, so the same argument gives

```math
1\le(2\sqrt e)^d\exp\bigl((e-1)L\bigr)
   \left(\frac{2e}{\sqrt3}\right)^{d/2}
   \left(\frac Ld\right)^{d/2}.
```

Raising this inequality to the power $`2/d`$ proves the stronger
implicit bound. If $`v\le1/(8e^2)`$, then

```math
v\exp\bigl(2(e-1)v\bigr)
\le\frac1{8e^2}\exp\left(\frac{e-1}{4e^2}\right)
\le\frac{\exp(1/16)}{8e^2}
\lt\frac{\sqrt3}{8e^2},
```

a contradiction. This proves the explicit strict estimate.

The bounded source comparison includes
[Pottmeyer (2016), Theorem 1.1 and Section 2](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.961.pdf),
which gives effective height gaps for elements with a conjugate off
the unit circle in each fixed finite extension of the field of
totally real numbers. In its nonreal case the proof
uses the real-embedding ratio of an associated normal hull. That
result is not used here as an assertion of a bound depending only
on $`e`$; the displayed relative bounds follow from the explicit
discriminant calculation. The totally imaginary quadratic case
already belongs to the preceding classical CM filter. These are
supporting estimates, with no priority claim. They do not cover
arbitrary mixed-signature fibres or unbounded relative degree,
and do not construct a uniformly bounded residue certificate for
the remaining full Lehmer core.

### A quadratic trace extension with one nonreal fibre

There is an exact Salem reduction for one relative-degree-two case
outside the preceding fibrewise bound. Let $`P\in\mathbb Z[z]`$
be monic, irreducible, reciprocal and noncyclotomic. Put
$`E=\mathbb Q(\alpha)`$ and $`F=\mathbb Q(\alpha+\alpha^{-1})`$.
Suppose $`F`$ contains a totally real field $`K`$ with
$`[F:K]=2`$, and write

```math
p_K(y)=y^2-a y+b\in\mathcal O_K[y]
```

for the minimal polynomial of $`\alpha+\alpha^{-1}`$ over
$`K`$. Assume that exactly one embedding
$`\sigma_0:K\hookrightarrow\mathbb R`$ gives a nonreal pair
of roots of $`p_K^{\sigma_0}`$, and that **both roots of every
other $`p_K^\sigma`$ lie in $`(-2,2)`$**. Thus $`F`$ has one
complex place; it is an almost totally real quadratic extension
of $`K`$ with the additional compact-interval condition.

Choose $`\alpha`$ above the exceptional fibre with
$`|\alpha|\gt1`$. Then

```math
\lambda=\alpha\overline\alpha=|\alpha|^2=M(P)
```

is a Salem number or a reciprocal quadratic unit, and
$`\deg\lambda\le\deg P`$.

**Proof.** The degree of $`E/K`$ is four, and the relative
minimal polynomial of $`\alpha`$ is

```math
Q_K(z)=z^2p_K(z+z^{-1})
=z^4-a z^3+(b+2)z^2-a z+1.
```

For any embedding of $`K`$, write its four roots as
$`u,u^{-1},v,v^{-1}`$, grouped by their two trace values.
Their four cross-pair products are the roots of

```math
R_K(z)=z^4-b z^3+(a^2-2b-2)z^2-b z+1.
```

Indeed the two product traces
$`s_+=uv+(uv)^{-1}`$ and $`s_-=u/v+v/u`$ satisfy

```math
s_++s_-=b,\qquad s_+s_-=a^2-2b-4,
\qquad
R_K(z)=(z^2-s_+z+1)(z^2-s_-z+1).
```

This is the reciprocal-quartic pair-product identity recorded in
[Zaïmi (2020), Section 3, equation (3.2), pages 881–882](https://www.numdam.org/item/10.5802/jtnb.1145.pdf),
here used over $`K`$ with the indicated archimedean fibres.

At $`\sigma_0`$ choose $`u=\alpha`$ and
$`v=\overline\alpha`$. The four products are
$`\lambda,\lambda^{-1},\alpha/\overline\alpha,
\overline\alpha/\alpha`$. The last two have modulus one.
At every other embedding of $`K`$, both reciprocal pairs of
$`Q_K^\sigma`$ lie on the unit circle, so all four products do
as well. Consequently the monic integer unit polynomial

```math
\mathcal R(z)=
\prod_{\sigma:K\hookrightarrow\mathbb R}R_K^\sigma(z)
\in\mathbb Z[z]
```

has exactly one expanding root, namely the simple positive root
$`\lambda`$, and exactly one contracting root $`\lambda^{-1}`$.
Its remaining roots have modulus one. Its coefficients are
integers because the product is rational and has algebraic-integer
coefficients. The minimal polynomial of $`\lambda`$ divides
$`\mathcal R`$ and has unit constant coefficient. It must
therefore contain $`\lambda^{-1}`$: otherwise the product of
the moduli of its roots would be $`\lambda\gt1`$. This proves
the Salem-or-quadratic assertion and the degree bound. Finally,
$`P`$ itself has just the two expanding roots
$`\alpha,\overline\alpha`$, proving $`M(P)=\lambda`$.

This attributed specialization transfers a Salem gap to the stated
quadratic trace-extension class with no loss in Mahler measure.
In the quadratic alternative the integer trace
$`\lambda+\lambda^{-1}\ge3`$ gives
$`\lambda\ge(3+\sqrt5)/2`$; the transferred lower bound is
the smaller of this constant and the Salem bound.
It does not prove a Salem gap. An arbitrary trace field with one
nonreal conjugate pair need not have such a totally real subfield
of index two, so the general complex-trace case remains open.

### A classical two-height filter on the least-degree core

The higher-dimensional height theorem gives another classical filter,
without a restriction on the trace field's archimedean signature.
Fix a threshold
$`B\gt1`$ for which a noncyclotomic algebraic unit of measure below
$`B`$ exists, and choose such a unit of **least degree**. Suppose its
minimal polynomial $`P`$ is reciprocal, choose a root $`\alpha`$,
and put

```math
E=\mathbb Q(\alpha),\qquad
F=\mathbb Q(\alpha+\alpha^{-1}),\qquad
n=[E:\mathbb Q],\qquad L=\log M(P).
```

Let $`K`$ be any **proper subfield** of $`F`$, and let $`e=[F:K]`$. Then
$`e\ge2`$, and an absolute constant $`c_{\rm AD}\gt0`$ gives

```math
L^2\ge
\frac{c_{\rm AD}\,n}
{(2e-2)\bigl(\log(3(2e-2)n)\bigr)^{212}}.
```

The source is
[Amoroso–David (1999), Theorem 1.6, page 148](https://iris.unito.it/retrieve/handle/2318/1944852/1212098/Lehmerndim-reprint.pdf).
For two multiplicatively independent algebraic numbers $`u,v`$ and
$`N=[\mathbb Q(u,v):\mathbb Q]`$, it states
$`h(u)h(v)\ge c_{\rm AD}/(N(\log(3N))^{212})`$.
Here $`h`$ is absolute logarithmic height; the exponent is
$`2\kappa(2)=212`$, where
$`\kappa(s)=(s+1)((s+1)!)^s-s`$.
The same dependency and its use for conjugate eigenvalues appear in
[Frączyk–Pham, Theorem 2.8 and Proposition 3.4](https://arxiv.org/pdf/2207.02332).

The least-degree reduction above excludes a root-of-unity quotient
between distinct conjugates of $`\alpha`$. Consequently $`\alpha`$
and any conjugate $`\beta\notin\{\alpha,\alpha^{-1}\}`$ are
multiplicatively independent. Indeed, a nontrivial relation
$`\alpha^r\beta^s=1`$ has $`r,s\ne0`$, and equality of their
positive heights gives $`|r|=|s|`$. Thus either
$`\beta/\alpha`$ or $`\beta/\alpha^{-1}`$ is a root of unity.
Since reciprocity makes $`\alpha^{-1}`$ another conjugate, both
possibilities contradict the choice of $`\beta`$. This is where
the least-degree hypothesis is used.

Reciprocal inversion fixes $`K\subset F`$. Thus the minimal
polynomial of $`\alpha`$ over $`K`$, of degree $`2e`$, has the
two distinct roots $`\alpha,\alpha^{-1}\in E`$. Choose any of
its other roots $`\beta`$, which exists since $`e\ge2`$.
Removing the two reciprocal roots leaves a polynomial over $`E`$
of degree $`2e-2`$ still vanishing at $`\beta`$. Therefore

```math
N=[\mathbb Q(\alpha,\beta):\mathbb Q]
\le(2e-2)n,
\qquad h(\alpha)=h(\beta)=\frac Ln.
```

Substitution into Amoroso–David proves the displayed bound. In
particular it is uniform in $`n`$ for fixed $`e`$. More explicitly,
minimizing $`x/(\log x)^{212}`$ for $`x\gt1`$ gives

```math
L\ge\frac{c_0}{2e-2},\qquad
c_0=\sqrt{\frac{c_{\rm AD}}3}
       \left(\frac{\exp(1)}{212}\right)^{106}\gt0.
```

Hence along any hypothetical sequence of least-degree reciprocal cores
with $`M(P)\to1`$, the relative degrees over all proper trace
subfields must tend to infinity. This includes Salem cores and
trace fields with nonreal embeddings. It does not
assert a gap for every raw bounded-$`e`$ input: the norm descent to
a least-degree unit need not preserve that relative-degree condition.
It leaves unbounded relative degree unresolved. This is a specialization
of an existing height theorem, not an additional certificate-existence
assertion.

## A trace-zero certificate on the least-degree core

On this core the numerator need not have a nonzero leading moment.
Let $`P`$ be a monic irreducible noncyclotomic unit polynomial of
degree $`n`$, and let $`p`$ be a prime for which its roots have
pairwise distinct $`p`$th powers. For **any** nonzero
$`h\in\mathbb Z[z]`$ of degree less than $`n`$, put

```math
T_h(P)=\sum_{P(\alpha)=0}
\left|\frac{h(\alpha)}{P'(\alpha)}\right|.
```

If $`p\gt2T_h(P)`$, then

```math
M(P)\gt
\left(\frac{p}{2T_h(P)}\right)^{1/(2(p+1))}.
```

Indeed irreducibility and $`0\ne h`$ imply
$`\mathop{\rm Res}(P,h)\ne0`$. Writing
$`w_\alpha=h(\alpha)/P'(\alpha)`$ gives

```math
1\le|\mathop{\rm Res}(P,h)|
=|\mathop{\rm Disc}(P)|\prod_\alpha|w_\alpha|
\le|\mathop{\rm Disc}(P)|
  \left(\frac{T_h(P)}n\right)^n.
```

Thus $`|\mathop{\rm Disc}(P)|\ge(n/T_h(P))^n`$, exactly the
input used in the
[collision-free determinant estimate](#the-determinant-estimate-when-powers-do-not-collide).
That estimate proves the displayed bound. It never uses
$`\sum_\alpha w_\alpha\ne0`$ when no field restriction is performed.
The earlier nonzero leading-coefficient hypothesis ensured survival
under restriction to smaller power fields; it is unnecessary here.
In particular, a nonzero integral geometric functional with zero value
at $`1`$ is eligible if its residue variation can be bounded.

There is now a fixed numerator requiring no search: $`h=1`$.
For this choice the resultant is exactly one, and the target is the
explicit inverse-derivative sum

```math
T_1(P)=\sum_{P(\alpha)=0}\frac1{|P'(\alpha)|}.
```

A degree-independent bound $`T_1(P)\le C`$ on the relevant
least-degree small-measure core would supply a prime $`p\gt2C`$
and the uniform lower bound
$`M(P)\gt(p/(2C))^{1/(2(p+1))}`$. More generally one may choose
any nonzero integer numerator, including a trace-zero one.
No such uniform inverse-derivative bound is proved here.
Close-root constructions whose Mahler measures stay above a proposed
near-one range do not settle this target within that range.
This identifies a concrete arithmetic estimate still needed for the
full problem, rather than asserting that the geometric construction
already supplies it.

## Shifted restrictions allow a zero leading moment

Outside the least-degree core, a shifted restriction can keep a
trace-zero functional nonzero. The resulting estimates are slightly
weaker than the preceding nonzero-trace bounds, which remain available
under their original hypotheses.

**Proposition.** Let $`P`$ be a monic irreducible noncyclotomic unit
polynomial and let $`0\ne h\in\mathbb Z[z]`$ have degree less than
$`\deg P`$. Put $`T=T_h(P)`$ as above. For every prime $`p\gt2T`$,

```math
M(P)\gt\left(\frac p{2T}\right)^{4/(p(4p+5))}.
```

If instead $`T`$ is the absolute embedding sum of the trace coefficient
of any nonzero integral functional on $`\mathcal O_{\mathbb Q(\alpha)}`$,
where $`P(\alpha)=0`$, then

```math
M(P)\gt\left(\frac p{2T}\right)^{2/(4p+5)}.
```

Neither statement requires the functional to be nonzero at $`1`$.
The second still requires maximal-order integrality; the order
diagnostic above continues to distinguish that condition from
integrality on $`\mathbb Z[\alpha]`$.

**The shared terminal estimate.** Suppose the terminal unit $`\beta`$
has minimal polynomial $`Q`$ of degree $`N`$, with distinct $`p`$th
powers, and an integral nonzero resolvent numerator whose residue
variation is at most $`T\sqrt{M(Q)}`$. The nonzero resultant and the
collision-free determinant estimate give

```math
|\mathop{\rm Disc}(Q)|
\ge\left(\frac{N}{T\sqrt{M(Q)}}\right)^N,
\qquad
(2N)^N M(Q)^{(2N-1)(p+1)}
\ge p^N|\mathop{\rm Disc}(Q)|.
```

Consequently

```math
M(Q)^{(2N-1)(p+1)+N/2}\ge\left(\frac p{2T}\right)^N,
\qquad
M(Q)\gt\left(\frac p{2T}\right)^{2/(4p+5)}.
```

The strict inequality uses $`p/(2T)\gt1`$ and
$`(2N-1)(p+1)/N+1/2\lt2p+5/2`$. In particular, one does not
need to assume $`p\gt2T\sqrt{M(Q)}`$.

**Monogenic orders.** Start with the nonzero integral functional
$`\ell_0`$ on $`O_0=\mathbb Z[\alpha]`$ defined by $`h/P`$.
Use the fixed-prime tower already proved above, writing
$`u_j=\alpha^{p^j}`$, $`O_j=\mathbb Z[u_j]`$, and stopping at
$`\beta=u_r=\alpha^q`$, where $`q=p^r`$. At each proper field drop,

```math
O_j=\sum_{e=0}^{p-1}u_j^e O_{j+1}.
```

Thus some $`e_j\in\{0,\ldots,p-1\}`$ makes
$`\ell_{j+1}(x)=\ell_j(u_j^{e_j}x)`$ a nonzero integral functional
on $`O_{j+1}`$. Composing these choices gives
$`\ell_r(x)=\ell_0(\alpha^Kx)`$ for an integer $`K`$.
The terminal $`\beta`$ is a unit in $`O_r`$, since its minimal
polynomial is monic with constant term $`\pm1`$. Precomposing
$`\ell_r`$ with multiplication by $`\beta^t`$, for any integer
$`t`$, preserves integrality and nonzeroness. Choose $`t`$ so that
the new exponent satisfies $`|K|\le q/2`$.

Put $`D=[\mathbb Q(\alpha):\mathbb Q(\beta)]`$. Every embedding
of the terminal field has $`D`$ extensions, and all corresponding
values of $`\alpha`$ have the same modulus. Both $`\alpha`$ and
$`\alpha^{-1}`$ have Mahler measure $`M(P)`$. Therefore

```math
\max_\sigma\max\{|\sigma(\alpha)|,|\sigma(\alpha)|^{-1}\}
\le M(P)^{1/D}.
```

The new residues are the sums, over these fibres, of the original
residues multiplied by $`\sigma(\alpha)^K`$. Their total variation
is at most

```math
T M(P)^{|K|/D}
\le T M(P)^{q/(2D)}=T\sqrt{M(Q)}.
```

The terminal functional is nonzero. Hence its integral numerator
is nonzero, and irreducibility of $`Q`$ makes all its residues
nonzero even if its leading moment vanishes. The shared estimate
applies. The previous field-tower calculation gives
$`M(Q)=M(P)^{q/D}`$ with $`q/D\le p/2`$, proving the first bound.

**Maximal orders.** Use the preceding norm descent, but shift before
each restriction. At a proper drop let
$`F_j=\mathbb Q(u_j^p)`$, $`d_j=[E_j:F_j]\gt1`$, and

```math
u_{j+1}=N_{E_j/F_j}(u_j)=u_j^{d_j}\zeta_j,
\qquad \zeta_j^p=1,
\qquad E_{j+1}=\mathbb Q(u_{j+1})\subseteq F_j.
```

The powers $`u_j^e`$ for $`0\le e\lt[E_j:E_{j+1}]`$ span
$`E_j`$ over $`E_{j+1}`$. Since $`\mathcal O_{E_{j+1}}`$
spans its field over $`\mathbb Q`$, a nonzero $`\ell_j`$ has a
nonzero restriction of $`x\mapsto\ell_j(u_j^{e_j}x)`$ for some
such exponent. This restriction is integral: $`u_j`$ is a unit
in $`\mathcal O_{E_j}`$. Only field spanning is used here, not an
assertion that these powers form an integral module basis.

At the terminal stage write

```math
\beta=\xi\alpha^m,\qquad
m=\prod_j d_j,\qquad
D=[E_0:E_r]\ge m,
\qquad M(Q)=M(P)^{m/D}\le M(P).
```

Every torsion factor $`\zeta_j`$, and hence $`\xi`$, belongs
to $`E_0`$. The composed functional has the form
$`x\mapsto\ell_0(\eta\alpha^Kx)`$, with $`\eta`$ a torsion
unit of $`E_0`$. Precompose by a power of the terminal unit
$`\beta`$ to arrange $`|K|\le m/2`$; this changes $`\eta`$
only by another torsion factor and retains integrality and
nonzeroness. In every terminal embedding fibre,
$`|\sigma(\alpha)|^m=|\sigma(\beta)|`$. The same fibre estimate
therefore gives variation at most

```math
T M(P)^{m/(2D)}=T\sqrt{M(Q)}.
```

Field degree strictly decreases at every step, so the process ends.
The shared terminal estimate and $`M(Q)\le M(P)`$ prove the
second bound. This removes the nonzero-leading-moment requirement
at a controlled cost; it does not construct a uniformly bounded
residue certificate for arbitrary inputs.

## Reciprocal balancing and the Salem geodesic

Reciprocal symmetry gives a better fixed numerator without an
arithmetic search. Let $`P`$ be monic, irreducible, noncyclotomic and
reciprocal of degree $`2d`$. Among all monomial numerators
$`h=z^k`$ with $`0\le k\lt2d`$, the choice
$`h=z^{d-1}`$ minimizes the total absolute residue sum. Write its value
as $`T_{\rm mid}(P)`$. It is eligible for the preceding core argument,
even though its leading moment is zero.

Indeed reciprocal differentiation at a root gives

```math
P'(\alpha^{-1})=-\alpha^{2-2d}P'(\alpha).
```

For each reciprocal pair, choose $`\alpha`$ with
$`r=|\alpha|\ge1`$. Its contribution for $`h=z^k`$ is

```math
\frac{r^k+r^{2d-2-k}}{|P'(\alpha)|}
\ge\frac{2r^{d-1}}{|P'(\alpha)|}.
```

Equality holds at $`k=d-1`$. Unit-circle pairs contribute the
same amount for every $`k`$. This proves the minimization, including
complex exterior conjugates; it asserts no optimality among all
integer polynomial numerators.

Writing $`P(z)=z^d p(z+z^{-1})`$ also gives the exact residue formula

```math
\frac{\alpha^{d-1}}{P'(\alpha)}
=\frac1{(\alpha-\alpha^{-1})p'(\alpha+\alpha^{-1})}.
```

Now suppose $`P`$ is Salem, with expanding root $`\tau`$.
Put $`\ell=\log\tau`$ and $`\lambda=\tau+\tau^{-1}`$, and write
the other roots of $`p`$ as $`x_1,\ldots,x_{d-1}\in(-2,2)`$.
Then

```math
T_{\rm mid}(P)
=\frac{2}{\sqrt{\lambda^2-4}\,p'(\lambda)}
 +2\sum_{j=1}^{d-1}
   \frac1{\sqrt{4-x_j^2}\,|p'(x_j)|}.
```

The first term is uniformly controlled by the geodesic length.
Since $`p(2)`$ is a nonzero integer and every $`x_j\lt2`$,

```math
p'(\lambda)=\prod_j(\lambda-x_j)
\ge\prod_j(2-x_j)
=\frac{|p(2)|}{\lambda-2}.
```

Consequently the total contribution from the expanding and contracting
roots satisfies

```math
\frac{2}{\sqrt{\lambda^2-4}\,p'(\lambda)}
\le\frac{2\tanh(\ell/2)}{|p(2)|}
\le2\tanh(\ell/2).
```

Thus this part of the fixed certificate tends to zero with the
curvature-minus-one translation length $`\ell`$. The remaining
arithmetic task is to bound the displayed unit-circle sum, or to
replace the central monomial by another integer numerator that
controls it. No degree-independent bound for that compact contribution
or for the total variation is proved here.

There is also an integral endpoint cancellation. For $`d\ge2`$, the
two-term numerator $`h=z^d-z^{d-2}`$ has residues $`1/p'(x)`$ at
both roots lying over a trace root $`x`$. Consequently

```math
T_h(P)=2\sum_{p(x)=0}\frac1{|p'(x)|},
\qquad
\frac{2}{p'(\lambda)}
\le\frac{2(\lambda-2)}{|p(2)|}
=\frac{4(\cosh\ell-1)}{|p(2)|}.
```

More generally, for any nonzero $`Q\in\mathbb Z[y]`$ with
$`\deg Q\le d-2`$, the expression

```math
h(z)=z^{d-1}(z-z^{-1})Q(z+z^{-1})
```

is an integer polynomial of degree at most $`2d-2`$, with residue
$`Q(x)/p'(x)`$ at each root over $`x`$. Its total variation is
$`2\sum_x|Q(x)/p'(x)|`$. This permits signed trace-zero
codifferent certificates for the monogenic trace order; unlike the
earlier interlacer argument, it
requires neither a monic degree-$`d-1`$ numerator nor positive
residues. The fixed choice $`Q=1`$ therefore leaves the unweighted
inverse-derivative sum over the compact trace roots as a further
concrete target. No uniform bound for it is asserted.

### Relative trace retains all reciprocal certificates

The trace-polynomial search captures every integer numerator up to
bounded factors, even when the trace roots are complex. Continue with
an irreducible reciprocal $`P(z)=z^d p(z+z^{-1})`$, and put
$`\mu=M(P)`$. For every nonzero integer $`h`$ of degree below
$`2d`$, there is a nonzero $`Q\in\mathbb Z[y]`$ of degree below
$`d`$ such that

```math
\sum_{p(x)=0}\left|\frac{Q(x)}{p'(x)}\right|
\le \cosh(\log\mu)\,T_h(P).
```

For Salem inputs with $`\tau\le1+\sqrt2`$, the factor
$`\cosh(\log\mu)`$ can be replaced by $`1`$. Conversely, every
such trace numerator lifts to an integer numerator for $`P`$ with
exactly twice its total variation.

To prove this, set
$`E=\mathbb Q(\alpha)`$, $`x=\alpha+\alpha^{-1}`$,
$`F=\mathbb Q(x)`$, $`\mathcal O=\mathbb Z[\alpha]`$ and
$`\mathcal R=\mathbb Z[x]`$. The inverse involution $`\iota`$
has fixed field $`F`$, and

```math
[E:F]=2,\qquad
\mathcal O=\mathcal R\oplus\alpha\mathcal R.
```

Indeed $`\alpha^2-x\alpha+1=0`$ reduces every integral power to
this form, and the two summands are linearly independent over
$`F`$. Write $`\mathcal O^\vee`$ and $`\mathcal R^\vee`$ for
the respective trace-dual orders. Monogenic duality gives
$`\mathcal O^\vee=P'(\alpha)^{-1}\mathcal O`$ and
$`\mathcal R^\vee=p'(x)^{-1}\mathcal R`$: the identity
$`\mathop{\rm Tr}(g(\alpha)/P'(\alpha))`$ equal to the
coefficient of degree $`2d-1`$ in $`g\bmod P`$ makes the
power-basis pairing unimodular after reversing one basis.

For $`w=h(\alpha)/P'(\alpha)\ne0`$, both

```math
v_0=\mathop{\rm Tr}_{E/F}(w),\qquad
v_1=\mathop{\rm Tr}_{E/F}(\alpha w)
```

belong to $`\mathcal R^\vee`$, by trace transitivity and
$`\mathcal R+\alpha\mathcal R\subseteq\mathcal O`$. If
$`v_0\ne0`$, choose $`v=v_0`$. The triangle inequality on each
pair of embeddings over $`F`$ bounds its total absolute value by
$`T_h(P)`$. If $`v_0=0`$, then $`\iota(w)=-w`$ and
$`v=v_1=(\alpha-\alpha^{-1})w\ne0`$. On a reciprocal pair the
ratio of its contribution to the original contribution is
$`|\alpha-\alpha^{-1}|/2`$. With $`r=|\alpha|\ge1`$,

```math
\frac{|\alpha-\alpha^{-1}|}{2}
\le\frac{r+r^{-1}}2
\le\frac{\mu+\mu^{-1}}2.
```

For a Salem polynomial the ratio is at most $`1`$ on every
unit-circle pair and is $`\sinh(\log\tau)\le1`$ on the boost
pair in the stated range. Write the resulting nonzero
$`v\in\mathcal R^\vee`$ as $`Q(x)/p'(x)`$, with
$`Q\in\mathbb Z[y]`$ and $`\deg Q\lt d`$.
These arguments prove the asserted bounds without a positivity or
nonzero-trace requirement.

For the reverse construction let $`c`$ be the coefficient of
$`y^{d-1}`$ in $`Q`$, possibly zero. Define

```math
h(z)=z^{d-1}(z-z^{-1})Q(z+z^{-1})+\frac{cP(z)}z.
```

The only possible negative-power term in the first summand is
$`-cz^{-1}`$, cancelled by the second. Thus $`h`$ is an integer
polynomial of degree at most $`2d-1`$. The added term vanishes at
every root of $`P`$, so both residues over $`x`$ are
$`Q(x)/p'(x)`$, proving the exact factor two. Equivalently,
$`\mathcal R^\vee\subseteq\mathcal O^\vee`$, since for
$`v\in\mathcal R^\vee`$ and $`r,s\in\mathcal R`$,
$`\mathop{\rm Tr}_{E/\mathbb Q}(v(r+\alpha s))
=\mathop{\rm Tr}_{F/\mathbb Q}(v(2r+xs))`$ is integral.

Consequently a degree-independent bound for arbitrary reciprocal
residue certificates on a bounded-measure class is equivalent, up to
these fixed factors, to such a bound for integer trace numerators.
This reduction does not supply the bound. For the fixed Salem choice
$`Q=1`$, the preceding boost estimate leaves the compact trace-residue
sum to control.

The trace itself can also be removed at bounded cost when $`d\ge2`$.
For a nonzero $`v\in\mathcal R^\vee`$, put

```math
U=\sum_{\sigma:F\hookrightarrow\mathbb C}|\sigma(v)|,
\qquad c=\mathop{\rm Tr}_{F/\mathbb Q}(v)\in\mathbb Z,
\qquad m=\mathop{\rm Tr}_{F/\mathbb Q}(xv)\in\mathbb Z.
```

If $`c=0`$, set $`u=v`$, retaining variation $`U`$.
Otherwise set $`u=(cx-m)v`$.
The trace-dual order is an $`\mathcal R`$-module, so
$`u\in\mathcal R^\vee`$. Also $`u\ne0`$ because $`x`$ has
degree at least two, and $`\mathop{\rm Tr}(u)=cm-mc=0`$.
Every trace embedding satisfies $`|\sigma(x)|\le R_0`$, where
$`R_0=\mu+\mu^{-1}`$. Thus $`|c|\le U`$, $`|m|\le R_0U`$,
and in the $`c\ne0`$ case

```math
\sum_\sigma|\sigma(u)|
\le (|c|R_0+|m|)U
\le 2R_0U^2.
```

The output variation is therefore at most
$`\max\{U,2R_0U^2\}`$ in either case.
Writing $`u=Q(x)/p'(x)`$, the zero trace means that the coefficient
of $`y^{d-1}`$ in $`Q`$ vanishes. Hence $`\deg Q\le d-2`$.
Combining this with relative trace shows that, on a reciprocal class
of bounded measure, seeking bounded residue variation is equivalent
up to fixed bounds to seeking it with a nonzero trace-zero integer
numerator $`Q`$.

For Salem inputs this isolates the compact roots completely. Define

```math
V_{\rm compact}(Q)=
\sum_{j=1}^{d-1}\left|\frac{Q(x_j)}{p'(x_j)}\right|.
```

Since the trace is zero,
$`Q(\lambda)/p'(\lambda)=-\sum_j Q(x_j)/p'(x_j)`$.
The full trace variation is therefore at most
$`2V_{\rm compact}(Q)`$, and the lifted numerator for $`P`$ has
variation at most $`4V_{\rm compact}(Q)`$. Consequently the existence
of bounded general residue certificates on a bounded-measure Salem
class is equivalent, up to fixed bounds, to finding some nonzero
$`Q\in\mathbb Z[y]`$ with $`\deg Q\le d-2`$ and bounded
$`V_{\rm compact}(Q)`$. Neither direction asserts that such a
uniform bound exists.
If $`V_{\rm compact}(Q)\le C`$, the collision-free estimate gives
$`\tau\gt(\pi/(8C))^{1/(2(\pi+1))}`$ for every prime
$`\pi\gt8C`$, using the
[degree preservation of Salem powers](normal-compatible-descent.md#a-classical-gap-for-a-bounded-norm-salem-mark).

## An exact arithmetic certificate for the marked realization

For a fixed irreducible monic unit polynomial $`P`$, the marked
realization of squared norm $`c`$ exists if and only if there is a
polynomial $`h\in\mathbb Z[z]`$ of degree $`n-1`$, with leading
coefficient $`c`$, such that

```math
\frac{h(\alpha)}{P'(\alpha)}\in\mathbb R_{\gt0}
\qquad\text{for every root }\alpha\text{ of }P.
```

Necessity was proved by the resolvent argument. For sufficiency take
$`\Lambda=\mathbb Z[\alpha]`$, let $`C`$ be multiplication by
$`\alpha`$, and take $`a=1`$. Use these positive residues as the
spectral weights of a real positive inner product $`K`$. Conjugate
roots have equal weights, so the complex spectral description defines
a real inner product, and multiplication by $`\alpha`$ is normal.
The weights sum to $`c`$ by the leading term of $`h/P`$.

Expanding the rational function at infinity gives

```math
\frac{h(z)}{P(z)}
=\sum_{j\ge0}\frac{m_j}{z^{j+1}},
\qquad m_j=\sum_i\frac{h(\alpha_i)}{P'(\alpha_i)}\alpha_i^j
=K(a,C^j a).
```

Every $`m_j`$ is an integer because $`P`$ is monic and both
polynomials have integer coefficients. Thus $`K(a,\Lambda)`$ is
integral. The unit constant term makes $`C`$ a lattice automorphism.
This proves sufficiency.

For fixed $`P`$ and $`c`$ the certificate search is finite. Indeed
$`h=\sum_i w_iP(z)/(z-\alpha_i)`$ with $`w_i\gt0`$ and
$`\sum_iw_i=c`$, so its coefficient vector lies in a bounded convex
set. Its intersection with the integer coefficient lattice is finite.
This criterion formulates the remaining realization step directly in
terms of the input polynomial; it supplies no universal bound on
$`c`$.

For reciprocal $`P`$ the same certificate also builds a compatible
integral indefinite isometry, at a factor-two marked-norm cost. In
$`E=\mathbb Q(\alpha)`$ put $`\iota(\alpha)=\alpha^{-1}`$,
$`w=h(\alpha)/P'(\alpha)`$, and $`v=w+\iota(w)`$. The positive
residue condition says that every embedding of $`w`$ is real and
positive. Also $`\mathop{\rm Tr}(w\mathbb Z[\alpha])\subseteq\mathbb Z`$
by the integer moments. The order $`\mathbb Z[\alpha]`$ is preserved
by $`\iota`$, so the same trace integrality holds for $`v`$.
Consequently

```math
J(x,y)=\mathop{\rm Tr}_{E/\mathbb Q}(v x\iota(y)),
\qquad
K(x,y)=\sum_{\sigma:E\hookrightarrow\mathbb C}
 \sigma(v)\mathop{\rm Re}\bigl(\sigma(x)\overline{\sigma(y)}\bigr)
```

give an integral nondegenerate symmetric form $`J`$ and a positive
form $`K`$. Multiplication by $`\alpha`$ preserves $`J`$ and is
normal for $`K`$; moreover $`J(1,x)=K(1,x)`$ and
$`J(1,1)=2c`$. Symmetry and compatibility use
$`\iota(v)=v`$. This construction links the certificate back to the
indefinite geometric models without imposing a signature bound.

## What remains to make this a full Lehmer proof

The canonical compatible construction for an arbitrary irreducible
reciprocal polynomial of degree $`n`$ has marked squared norm $`n`$.
The theorem gives a uniform gap when that norm is bounded independently
of degree; it does not bound the canonical norm. Positive cyclotomic
padding may produce a norm-two mark, but its characteristic polynomial
is then reducible. Projecting onto a noncyclotomic factor need not
preserve the integral marked functional. Thus neither padding nor
rational spectral projection alone supplies the hypotheses above.

The next arithmetic target is to preserve an irreducible expanding
factor while producing a compatible integral marked row of bounded
norm. This remains an existence problem. The theorem removes any
additional analytic obstruction coming solely from complex exterior
roots, arbitrary negative index, or prime-power collisions once that
bounded marked realization exists.

## Verification and attribution

This note gives a written argument using the classical
discriminant/resultant method. It makes no claim of a new resolution
of the classical integer-symmetric-matrix case, or of the original
Lehmer conjecture. There is no Lean verification or numerical proof.
Independent mathematical review on 2026-11-29 checked the integral
numerator, positive residues, discriminant and resultant divisibility,
the field-norm argument, the unique exceptional degree drop, and the
normal integral restriction. It also checked the distinction between
an irreducible marked model and arbitrary cyclotomic padding, the
finite polynomial certificate and reciprocal reconstruction, and the
extension to complex residues using the restricted integer functional.
The
primary-source comparison covered Dobrowolski's three-page paper and
Yatsyna's thesis Section 4.2.1; no priority claim is made. Rendering
checks are recorded separately after checking the final source.

**Maximal-order refinement review, 2026-11-29.** The root agent and
the independent five-flow agent reviewed the saved refinement, its
README scope, and the exact order diagnostic. They checked the direct
field-norm replacement and its height and degree inequalities, restriction of the
integer functional to each full ring of integers, the grouped nonzero
residues and variation bound, and termination by decreasing field
degree. They also checked the degree-four polynomial, order
intersection and unbounded functional denominator in the large-measure
example, including the nonintegral value on the norm replacement itself.
Both reviewers checked the saved least-degree reduction for every
positive power and its proper-subfield norm condition, with the
Fili–Miner attribution checked against the cited paper. These were
symbolic reviews; no numerical tests were needed.

**Trace-zero core review, 2026-11-29.** The root agent and the
independent three-flow agent reviewed the saved subsection and README
sentence. They checked the nonzero resultant for every nonzero
integer numerator of degree below $`n`$, the absolute-value
arithmetic-geometric mean inequality, the reused collision-free
exponent, and the absence of a trace restriction. They also checked
the least-degree scope and the exact resultant for $`h=1`$.
The inverse-derivative bound is a remaining target, not a verified
estimate. This addition required no numerical tests.

**Shifted-restriction review, 2026-11-29.** The root agent and the
independent five-flow agent reviewed the saved subsection and README
link. They checked both spanning arguments, selection of nonzero
shifted restrictions, centering by positive or negative powers of a
unit, and the location of every torsion multiplier in the original
field. They also checked the equal-modulus embedding fibres, the
variation bound $`T\sqrt{M(Q)}`$, both measure comparisons, and the
strict final exponents, including the zero-drop and $`p=2`$ cases.
The earlier stronger estimates remain separate. These were symbolic
reviews; no numerical tests were needed, and no uniform certificate
existence is asserted.

**Reciprocal-certificate review, 2026-11-29.** The root agent and
the independent three-flow agent reviewed the saved reciprocal
subsection, endpoint-cancellation paragraph, and README sentence.
They checked the reciprocal derivative, complex reciprocal pairing,
monomial minimization, trace-polynomial residue formula, both
geodesic-length bounds, and all factors of two. They also checked
the nonnegative exponent range and degree of the filtered integer
numerator, its zero trace, and the monogenic-order scope. No bound
on the remaining compact variation is claimed. These were symbolic
reviews; no numerical tests were needed for the proofs.

**Relative-trace review, 2026-11-29.** The root agent and the
independent three-flow agent reviewed the saved reduction and README
scope. They checked the quadratic field and order decomposition,
monogenic trace-dual integrality, both relative-trace choices, the
complex reciprocal-pair bound and its Salem improvement, and the
polynomial lift with its exact factor two. The final review also
checked the separate zero-trace branch, the bound
$`\max\{U,2R_0U^2\}`$, nonvanishing of the trace-removing operation,
and the compact-variation equivalence and explicit prime-dependent
consequence. These were symbolic reviews, with no numerical tests;
no uniform certificate-existence bound is claimed.

**Relative-discriminant review, 2026-11-29.** The root agent and
the independent three-flow agent reviewed the saved proof. They
checked the reciprocal embedding identity, norm integrality of the
relative polynomial discriminant, the monic Chebyshev basis and
both row-norm bounds, and the one-pair and all-pairs Hadamard and
arithmetic-geometric mean estimates. Both constants and the explicit
strict bound were checked. The independent reviewer also checked
the saved README summary and its single-nonreal-pair limitation,
and read Pottmeyer's primary Theorem 1.1 and Section 2 to verify
the bounded source comparison. These were written mathematical
reviews; no numerical tests were needed. The full Lehmer gap and
uniform residue-certificate existence remain open.

**Quadratic trace-extension review, 2026-11-29.** The root agent
and the independent five-flow agent reviewed the saved specialization
and README summary, and both read Zaïmi's cited equation (3.2).
They checked the relative degree, cross-pair traces and polynomial
coefficients, integral norm polynomial, unique expanding and
contracting roots, and the unit minimal-polynomial argument. The
exact preservation of Mahler measure, degree bound, quadratic
lower bound, and additional fibre and interval hypotheses passed.
No numerical tests were needed for this attributed algebraic
reduction; it does not establish a Salem or full Lehmer gap.

**Classical two-height filter review, 2026-11-29.** The root agent
and the independent five-flow agent reviewed the final saved filter
and README summary, including its extension to arbitrary proper
trace subfields. Both inspected Amoroso–David's original Theorem 1.6
on printed page 148. They checked multiplicative independence from
equal heights and the torsion-free core condition, the compositum
degree bound, the exponent $`212`$, substitution into the height
inequality, and the global minimum defining $`c_0`$. The review
also checked the least-degree quantifier, Salem-inclusive scope,
and absence of a relative-degree-preservation claim for arbitrary
norm descent. These were symbolic/source reviews; no numerical
tests were needed. Unbounded relative degree and universal
certificate existence remain unresolved.
