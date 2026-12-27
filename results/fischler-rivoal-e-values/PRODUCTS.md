# A product estimate on the algebraic sets of exceptional approximations

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/3111>.
OpenAI Codex developed this argument for Cinna Davis's project.

This note extends the separated-scale argument of
[Barez, Proposition 3 and §5](https://hexagonmath.org/pdf/2612.05926v1#page=3)
to points subject to polynomial relations. In his argument for
simultaneous approximation to a number and its square, a separate
parameterization handles points on a conic. For higher dimensions we
need to work on each exceptional variety itself.

Our input on real approximation is the following property of a
subfield $`L\subseteq\mathbb R`$. For any $`k\ge2`$, any
$`A\in\mathrm{GL}_k(L)`$ and any real $`\beta_1,\ldots,\beta_k`$
of negative sum, one fixed proper rational linear subspace contains
all vectors $`y\in\mathbb Z^k`$ with

```math
|(Ay)_j|\le\exp(\beta_j T)\qquad(1\le j\le k)
\tag{1}
```

for some sufficiently large $`T`$. Thus the threshold and subspace
may depend on the listed data, and are independent of $`T`$.
[Barez, Theorem 9](https://hexagonmath.org/pdf/2612.05926v1#page=9)
states this for the fraction field of rational broad $`E`$-values.
Applications to that field assume the preprint theorem.

## 1. The criterion

Fix a finite real extension $`K/L`$. Write $`r\ge2`$ and fix a
basis $`\ell_1,\ldots,\ell_r`$ of the linear forms in $`r`$ variables
over $`K`$. We consider pairs $`(h,x)`$ with $`h`$ a positive integer
and $`0\ne x\in\mathbb Z^r`$. Suppose every pair in a given family
satisfies

```math
|\ell_j(x)|\le C\exp(a_j h)\qquad(1\le j\le r),
\tag{2}
```

where $`C\ge1`$ is fixed. The allowed weight vector $`a`$ can vary
with the pair in a bounded set $`\mathcal A\subset\mathbb R^r`$.
Write $`[x]`$ for the projective point represented by $`x`$.

Let $`W\subseteq\mathbb P^{r-1}_{\mathbb C}`$ be an irreducible
projective variety with Zariski dense rational points. It is defined
over $`\mathbb Q`$. Indeed, in each degree the equations vanishing
on it are the common kernel of evaluations at rational points, so
they have a rational basis. Let $`R`$ be its homogeneous coordinate
ring over $`\mathbb Q`$, and $`H_t=\dim_{\mathbb Q} R_t`$ its
dimension in degree $`t`$. We use the following condition.

**Mean weight condition.** There are $`c\gt0`$ and $`t_0\ge1`$ such
that for every integer $`t\ge t_0`$ and every $`a\in\mathcal A`$,
there is a basis of $`R_t\otimes K`$ consisting of monomials
$`\prod_j\ell_j^{u_j}`$, $`\sum_j u_j=t`$, with

```math
\frac{1}{H_t}\sum_{\text{basis}}\sum_j a_j u_j\le -ct .
\tag{3}
```

The basis need not be the same for different weights.

**Product lemma.** Suppose $`W`$ has positive dimension and satisfies
(3). There are $`m\ge2`$ and $`R_*\gt1`$ such that for each fixed
$`B\gt1`$ there exist a proper closed subset $`Z_B\subsetneq W`$
and a threshold $`H_0(B)`$ with the following property. For any $`m`$
pairs in the family with $`[x_i]\in W`$ and

```math
h_1\ge H_0(B),\qquad h_{i+1}\ge R_*h_i,\qquad h_m\le B h_1,
\tag{4}
```

some $`[x_i]`$ belongs to $`Z_B`$.

We first give the geometric facts used in the proof. They allow the
box argument to work in the coordinate ring of $`W`$ without losing
the polynomial it produces to the defining equations of $`W`$.

## 2. Projection, derivatives and norms

Let $`s=\dim W`$. Choose rational linear forms $`Y_0,\ldots,Y_s`$
giving a finite homogeneous normalization of $`R`$ over
$`S=\mathbb Q[Y_0,\ldots,Y_s]`$. To recall the construction, among
any dependent linear generators choose a nonzero homogeneous
relation. By a rational invertible linear change make the coefficient
of a pure power of the last generator nonzero. This is possible over
the infinite field $`\mathbb Q`$. The last generator is now integral
over the others. Repeating until the remaining generators are
algebraically independent gives the assertion. The number left is
the transcendence degree of the cone, namely $`s+1`$. All coordinates
are integral over $`S`$. Consequently the linear projection
$`\pi:W\to\mathbb P^s`$ is defined everywhere, since a homogeneous
integral equation for each coordinate forces it to vanish when all
the $`Y_j`$ vanish. The image is dense by algebraic independence.

Write $`F=\mathrm{Frac}(R)`$ and
$`F_0=\mathrm{Frac}(S)`$, and let $`\Delta=[F:F_0]`$.
On a nonempty open set of the target cone the projection has
$`\Delta`$ distinct analytic inverse branches locally. To see this,
take a primitive element for $`F/F_0`$ that is a rational linear
combination of the original coordinates. The extension is separable,
and choosing the coefficients to separate every two embeddings only
excludes finitely many proper linear conditions. Its monic minimal
polynomial has coefficients in $`S`$ by integrality and the integral
closure of a polynomial ring. Express each original coordinate in
the power basis over $`F_0`$. On inverting the denominators and the
discriminant we obtain a presentation by that one monic equation.
Each simple root gives a local inverse by the implicit function
theorem. The open set can be taken invariant under nonzero scalar
multiplication. Indeed the primitive element has degree one. Scaling
the coordinates and using uniqueness of the minimal polynomial and
the power basis shows their coefficients are homogeneous rational
functions, for which one can use homogeneous numerators and
denominators. In degree one extensions the same description is
immediate.

Let $`D_j`$ be differentiation with respect to $`Y_j`$, extended
uniquely to $`F`$ by separability. It agrees on each inverse branch
with the indicated coordinate derivative, and takes homogeneous
functions of degree $`u`$ to degree $`u-1`$. These derivations
commute by uniqueness of extension. Fix a nonzero homogeneous
$`g\in R`$ of degree $`e`$ with an integer polynomial representative
such that each $`gD_j X_k`$ has an integer polynomial representative
of degree $`e`$ in the original coordinates. Such a common
denominator exists by homogeneity and clearing rational constants.
We exclude from $`W`$ the zeros of $`g`$ and the inverse image of the
complement of the chosen open set. These are fixed proper closed
exceptions.

For a multi-index $`\nu`$ of length $`l=|\nu|`$ we have

```math
g^{2l}D^\nu P\in R
\tag{5}
```

with an integral representative whenever $`P`$ has one. Indeed, if
$`D^\nu P=g^{-2l}U`$, the numerator at the next step is
$`g(gD_jU)-2lU(gD_jg)`$. Each $`gD_j`$ preserves the image of
the integral polynomial ring by the product rule. For homogeneous
$`P`$ of degree $`t`$ the numerator has degree $`t+(2e-1)l`$
when nonzero. These formulas also hold after extending the constants.

In particular suppose $`P`$ is a product of $`t`$ of our linear forms.
Expanding (5) by the product rule first, each term keeps all but at
most $`l`$ factors unchanged. The remaining polynomial coefficient
has degree at most $`2el`$. In fact, if $`v\le l`$ factors are
differentiated, split $`g^{2l}`$ among them according to their
derivative orders and use (5) on each. The resulting degree is
$`v+(2e-1)l`$. For fixed $`t,\nu`$ all coefficients are fixed.

For products of $`m`$ cones, the corresponding coordinate ring is
$`R^{\otimes m}`$ over $`\mathbb Q`$. It is a domain. For instance
the product of irreducible complex varieties is irreducible, and
rational coordinate functions embed after extending scalars. Equivalently
one can use density of rational points, specializing one block at
a time to keep each of two nonzero polynomials nonzero. The ring is
finite over the polynomial ring in the $`m`$ blocks of $`Y`$
coordinates, with generic rank $`M=\Delta^m`$ by the power bases just
described.

For any nonzero $`P\in R^{\otimes m}`$ of multidegree
$`(t_1,\ldots,t_m)`$ the field norm down to the rational function
field in the $`Y`$ variables is a nonzero polynomial $`N(P)`$ with
multidegree $`(Mt_1,\ldots,Mt_m)`$. Integrality puts the norm in the
polynomial ring, and scaling each block gives the degrees. Over the
chosen open set the norm is the product of $`P`$ evaluated on all
$`M`$ local inverse branches. In particular, if on one branch all
derivatives indexed by

```math
\sum_{i=1}^m |\nu_i|/t_i\le1
\tag{6}
```

vanish at a tuple, then the corresponding ordinary derivatives of
$`N(P)`$ vanish at its projection. Every product-rule term uses a
derivative on that one branch still satisfying (6).

## 3. Many small rows

Take $`C_1\ge1`$ bounding all the absolute weights. From the
invertibility of the forms and (2), we have
$`\|x\|_\infty\ll\exp(C_1 h)`$. Decrease $`c`$ if needed so
$`0\lt c\le1`$. Choose a fixed small $`\eta\gt0`$ with
$`\eta\le1`$ and $`\eta C_1\le c/8`$.
Choose $`m`$ sufficiently large in terms of the preceding data as
specified below. The separation ratio $`R_*`$ will depend on $`m`$ and
$`W`$.

Given $`B\gt1`$ and heights in (4), put $`T=A B h_1`$ with a fixed
integer $`A\ge\max(t_0,1/\eta)`$ and

```math
t_i=\lceil T/h_i\rceil.
```

Thus $`t_i\ge t_0`$ and $`1\le t_i h_i/T\le1+\eta`$. For fixed $`B`$
there are only finitely many possible degree tuples. In each block
choose a monomial basis as in (3) using the weights $`a_{ij}`$ of
that pair. The tensor product has dimension $`k=\prod_i H_{t_i}`$.
It has two bases we will use, the products of these chosen monomials
and the products $`F_1,\ldots,F_k`$ of fixed ordinary coordinate
monomial bases. The latter are rational and integral. We have
$`k\ge2`$ since $`s\ge1`$.

For a random element of the chosen product basis, taken uniformly,
let $`w_i=\sum_j a_{ij}u_{ij}/t_i`$ in block $`i`$. The $`w_i`$ are
independent, of absolute value at most $`C_1`$ and mean at most
$`-c`$. Therefore the fraction with
$`\sum_i w_i\gt -cm/2`$ is at most

```math
\gamma=\frac{4C_1^2}{c^2m}
\tag{7}
```

by Chebyshev's inequality. Call those products bad. There are
finitely many choices of bases and bad subsets for fixed $`B`$ even
when the weights vary continuously. Fix each such choice separately.

Take rows $`b\in L^k`$ such that $`\sum b_j F_j`$ has zero coefficient
on every bad product when expanded over $`K`$. Each restriction costs
at most $`[K:L]`$ equations over $`L`$, by expansion in an $`L`$-basis
of $`K`$. Thus these good rows have dimension
$`l\ge(1-[K:L]\gamma)k`$. Complete a basis of them to an invertible
matrix over $`L`$ with the good rows first. Choose it once for each
of the finitely many possibilities.

For every $`\nu`$ satisfying (6), consider the column vector in
$`\mathbb Z^k`$ obtained by evaluating at the tuple the polynomials

```math
\left(\prod_i g(X_i)^{2|\nu_i|}\right)D^\nu F_j,\qquad 1\le j\le k .
\tag{8}
```

Here $`X_i`$ denotes a whole coordinate block. We have used (5).
A good row applied to (8) uses the same operation on a fixed
combination of good products, since differentiation respects equality
in the function field.

Before differentiation the logarithmic upper bound on a good
product, apart from constants depending on $`B`$ and fixed data, is

```math
\sum_i t_i h_i w_i
\le T(-cm/2+\eta C_1m)\le -3cmT/8 .
```

For any product it is at most $`2C_1mT`$. After differentiation and
clearing denominators, the factor count following (5) adds at most

```math
(2e+1)C_1\sum_i |\nu_i|h_i\le 2(2e+1)C_1T
```

to these bounds, up to fixed constants. We bound the surviving
factors directly, so no division by their values occurs. The
constants in this argument are uniform in the actual weights and
tuple for fixed $`B`$. Indeed the degrees, derivatives, chosen
products and changes of basis range over finite sets.

Choose $`m`$ large enough that $`2(2e+1)C_1\le cm/16`$ and

```math
(1-[K:L]\gamma)c/4\gt 4C_1[K:L]\gamma.
```

Then for all sufficiently large $`T`$, the first $`l`$ rows are
bounded by $`\exp(-cmT/4)`$ and the others by $`\exp(4C_1mT)`$.
The sum of these exponents is negative. By (1) there is one fixed
nonzero rational row killing all the columns (8). The same row works
for every derivative because the matrix and exponents are the same.
Hence some fixed nonzero rational combination $`P`$ of the ordinary
basis products has all derivatives in (6) vanishing on the chosen
branch. We have used that every $`g(x_i)`$ is nonzero. Only finitely
many such $`P`$ occur for fixed $`B`$.

## 4. The exceptional sets

We apply [Evertse, Theorem 1, pp. 218–219](https://matwbn.icm.edu.pl/ksiazki/aa/aa73/aa7332.pdf#page=4),
an explicit version of Faltings' product theorem, over $`\mathbb C`$.
For the nonzero polynomial $`N(P)`$ on $`(\mathbb P^s)^m`$ define
$`Z(u)`$ by vanishing of all partial derivatives of normalized order
$`\sum_i|\nu_i|/(Mt_i)\le u`$. These are closed conditions by
multihomogeneity. By (6) the projected tuple belongs to $`Z(1/M)`$.

Put $`D=ms`$, $`\epsilon_0=1/(2M(D+1))`$ and choose

```math
R_*\gt 2(mD/\epsilon_0)^D.
```

Then $`t_i/t_{i+1}\ge R_*/2`$, as required by Evertse with
block degrees $`Mt_i`$. Starting with an irreducible component
through the projected tuple at $`u=1/M`$, successively take
containing components at $`u=1/M-j\epsilon_0`$ for
$`j=1,\ldots,D+1`$. These levels are nonnegative. Two consecutive
components coincide since the ambient dimension is $`D`$.
Evertse's theorem makes the common component a product of closed
subvarieties of the individual factors. It is proper since $`N(P)`$
is nonzero and the component lies in its zero set. At least one
factor is therefore proper in $`\mathbb P^s`$. Its preimage is proper
in $`W`$ by dominance of the projection.

For fixed $`B`$ the product components, their factors and their
preimages have only finitely many possibilities. Take their union
over proper factors only and add the exceptions from §2. The result
is a proper closed $`Z_B`$ by irreducibility. This proves the lemma.

## 5. Removing the exceptional varieties

Define the upper logarithmic density of positive integers $`h`$ in
a set $`S`$ by

```math
\overline d_{\log}(S)
=\limsup_{Y\to\infty}\frac{1}{\log Y}
   \sum_{\substack{h\le Y\\h\in S}}\frac1h .
```

Suppose for every irreducible projective variety $`W`$ with dense
rational points that contains members $`[x]`$ of the family for
arbitrarily large $`h`$, the dimension is positive and (3) holds,
with constants allowed to depend on $`W`$. Then the set of all
$`h`$ occurring in the family has upper logarithmic density zero.

Indeed, assume otherwise and choose a closed subset of smallest
dimension accounting for positive upper logarithmic density. Choose
an irreducible component with that property. It has dense rational
points by minimality, since the closure of its rational points would
otherwise have strictly smaller dimension. Call this component $`W`$.
For each fixed $`B\gt1`$, the scales accounted for by $`Z_B`$ have
zero upper logarithmic density, again by minimality.

In any interval $`[H,BH)`$ with $`H\ge H_0(B)`$ the remaining scales
are covered by at most $`m-1`$ intervals of the form $`[a,R_*a)`$.
Start each interval at the least uncovered scale. If we needed
$`m`$ intervals, the starting points would contradict the product
lemma. Each interval contributes at most $`\log R_*+1`$ to the
harmonic sum. Using the intervals $`[B^j,B^{j+1})`$ bounds the upper
logarithmic density from $`W`$ by

```math
\frac{(m-1)(\log R_*+1)}{\log B}.
```

Since $`m,R_*`$ are independent of $`B`$, this contradicts positive
upper density by taking $`B`$ arbitrarily large. This conclusion
permits isolated exceptional heights, however far apart.

## Review record

On 27 December 2026 a separate OpenAI Codex session reviewed
SHA-256
`d13806e04edfe3380c306f44fbd4a7fb73164c3d0650747ff0df9d140d41dc88`.
It checked the finite projection, the norm and its vanishing orders,
the cleared derivatives, the dimension and exponent estimates,
uniformity for fixed $`B`$, the application of Evertse's Theorem 1
and the minimal-dimension argument. It found no gap assuming (1)
and Evertse's theorem. Only the typesetting of the fraction-field
notation has changed in the proof. This was a written review.
It did not verify the box theorem, the hypotheses for particular
applications or priority.
