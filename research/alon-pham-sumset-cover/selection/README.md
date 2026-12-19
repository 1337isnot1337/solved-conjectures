# How many sums can quadratic choices shatter?

[Issue 1376](https://github.com/1337isnot1337/solved-conjectures/issues/1376) · [Original reduction](../README.md) · [Affine case](../WALSH.md) · [Weighted incidence lemma](incidence.md) · [Checks and scope](audit.md)

**Partial result, 12 December 2026.** The [Alon–Pham covering
conjecture](https://web.math.princeton.edu/~nalon/PDFS/randomss6.pdf#page=19)
asks for a small family of large subsets of sumsets. The
[earlier reduction](../README.md) would prove the conjecture from
a nearly linear bound for a shattering problem with **unrestricted** witnesses.
We bound shattering for two broad classes of choices. In the binary
table problem we allow arbitrary quadratic dependence on the
requested pattern, with no bound on the ranks of the individual
quadratic forms. We also give a weighted argument for choices
certified by affine flats. In both cases there is a subpolynomial
loss. The unrestricted conjecture remains open.

Use base-two logs and write

```math
 B(m)=2^{\sqrt{\log(2m)\log\log(4m)}}.
```

Thus $`B(m)^C=m^{o(1)}`$ for every fixed $`C`$. In particular this
loss is $`t^{o(1)}`$ if $`m`$ is bounded by a fixed power of $`t`$
as $`t\to\infty`$.

## 1. Quadratic table theorem

Let $`U`$ be a finite abelian group of size $`m`$, and $`W`$ a
finite binary vector space of any dimension. A table is a function
$`f:U\to W`$. For each requested pattern $`x\in\mathbb F_2^d`$
choose a table $`f_x`$. Suppose that for fixed distinct tests
$`(u_i,w_i)\in U\times W`$ and $`t\ge1`$ the counts

```math
 R_i(x)=|\{v\in U:f_x(v)+f_x(u_i-v)=w_i\}|
```

are zero when $`x_i=0`$ and at least $`m/t`$ when $`x_i=1`$.
If every bit of each $`f_x(v)`$ is a polynomial of degree at most
two in $`x`$ over the binary field, then

```math
 d\le t B(m)^{O(1)}.
 \tag{1}
```

There is no restriction on how the polynomials vary with $`v`$.
The [affine bound](../WALSH.md) has a better logarithmic loss for
linear and affine choices. Its more general estimate can lose an
exponential factor on quadratics. For example a sum of $`a`$ products
of disjoint pairs of bits gives a sign with Walsh norm $`2^a`$,
as follows by multiplying the two-bit transforms.

### Bounding a graph of quadratic phases

We first prove a bound for an arbitrary list of quadratic polynomials
$`Q_v:\mathbb F_2^d\to\mathbb F_2`$ indexed by $`m`$ slots. For each
$`i`$ let $`P_i`$ be any involution of the slots, allowing fixed points.
Suppose $`d\le m^2`$. We claim, with uniform $`x`$,

```math
 \sum_{i=1}^d\sum_v
 \left|\mathbb E_x(-1)^{x_i+Q_v(x)+Q_{P_i(v)}(x)}\right|
 \ \le\ m B(m)^{O(1)}.
 \tag{2}
```

For a quadratic $`Q`$ let its rank be that of the bilinear form
$`Q(x+y)+Q(x)+Q(y)+Q(0)`$. Its sign has Walsh support in an affine
space of that dimension, and all nonzero coefficients have absolute
value $`2^{-\mathrm{rank}(Q)/2}`$. To see this, square the Walsh
coefficient at $`\xi`$, using the two arguments $`x,x+y`$.
Averaging over $`x`$ kills everything except $`y`$ in the radical
of the polar form. There $`Q(y)+Q(0)`$ is linear. Hence the square
is the radical's relative size if $`\xi`$ restricts to that form,
and zero otherwise.

Make an edge of color $`i`$ for each unordered pair of the
involution, retaining it if the term in (2) is at least
$`(2m)^{-3}`$. The dropped terms together cost at most one.
A retained edge $`vw`$ has
$`\mathrm{rank}(Q_v+Q_w)\le6\log(2m)`$. This includes the loop
convention, though fixed points actually contribute zero.

Here is a local bound. Take any set of slots lying within graph
distance $`L=\lceil\log(2m)\rceil`$ of one root $`z`$ in the retained
graph. Replace every polynomial there by $`Q_v+Q_z`$. All internal
edge terms are unchanged. Summing polar forms along paths shows
that the new individual ranks are at most $`6L\log(2m)`$. At each
vertex take the **linear span** of the resulting sign's Walsh
support, of dimension at most $`1+6L\log(2m)`$. On each retained
edge the two endpoint spaces sum to a space containing $`e_i`$,
since the product has a nonzero coefficient there and the
coefficients of a product are given by convolution.

Apply the [weighted incidence lemma](incidence.md) with unit
capacities and unit weights. Each color is a matching. The number
of internal retained edges is at most the size of the set times
$`B(m)^{O(1)}`$. One may pad with isolated zero-capacity vertices
to use $`m`$ as the size parameter in that lemma.

Finally start from any remaining vertex and take successive balls
in the remaining graph. Some radius $`j\lt L`$ has the next ball
at most twice as large as the current one, since otherwise there
would be more than $`m`$ vertices. All remaining edges touching
the current ball lie in the next ball. Charge these edges by the
local bound and delete the current ball. Repeating gives at most
$`m B(m)^{O(1)}`$ retained edges. Each contributes at most twice to
(2), proving the claim.

### From phases to counts

The all-ones pattern gives $`d\le m^2`$ since each test is attained
by at least one ordered pair and a pair determines its test.
Expand each equality by character orthogonality in $`W`$.
For each $`\lambda\in W^*`$, apply (2) with
$`Q_v(x)=\lambda(f_x(v))`$ and $`P_i(v)=u_i-v`$. Thus

```math
 \frac{dm}{2t}
 \le \sum_i\mathbb E_x (-1)^{1+x_i}R_i(x)
 \le \frac{1}{|W|}\sum_{\lambda\in W^*}
           m B(m)^{O(1)}
 = m B(m)^{O(1)} .
```

This proves (1). In fact the same proof works for a gap of $`m/t`$
between the two conditional **mean** counts, provided $`d\le m^2`$.

## 2. Choices certified by affine flats

Now consider the original sum problem on any finite abelian group
of order $`n`$. For each $`x\in\mathbb F_2^d`$ select an $`s`$-set
$`A_x`$, where $`s\ge1`$. Suppose $`d`$ distinct sums $`g_i`$ have
zero ordered representations when $`x_i=0`$ and at least $`s/t`$
when $`x_i=1`$.

Assume that for each group element $`a`$, the set of patterns with
$`a\in A_x`$ is a union of affine flats of codimension at most $`r`$.
Let $`N`$ be the total number of these flats, counting across the
different group elements. If $`r\le\log^{O(1)}(2N)`$ then

```math
 d\le t B(N)^{O(1)}.
 \tag{3}
```

There is also a version independent of the number of certificates.
If membership for each $`a`$ depends on at most $`\log^{O(1)}(2n)`$
fixed linear observations of $`x`$ followed by an arbitrary Boolean
function, we can use $`N=n`$ in (3). The observations can depend
on $`a`$.

**Proof.** Give a vertex to each pair of element and certifying
flat. At each pattern $`x`$ and each selected element choose just
one containing certificate by any fixed rule. Give a vertex capacity
equal to the probability it is chosen. The capacities sum to $`s`$.
Use as its linear subspace the annihilator of the direction space
of its flat, with dimension at most $`r`$.

For color $`i`$, join the chosen certificates for unordered pairs
of elements summing to $`g_i`$ at the current pattern, allowing
loops. Give each possible colored edge weight equal to its
probability of occurring. Its endpoints' flats have a nonempty
intersection contained in $`x_i=1`$, because both elements are
present throughout that intersection. Hence the coordinate vector
$`e_i`$ annihilates the intersection of their direction spaces
and belongs to the sum of the two assigned subspaces. This is the
only step that needs exact absence.

At each pattern any element has at most one partner for a fixed
sum. Thus each vertex satisfies the required capacity bound per
color. The total edge weight is at least $`ds/(4t)`$, by averaging
the ordered counts and allowing for two orientations. The weighted
lemma proves (3).

For the fixed-observation version, take one vertex per group
element with subspace spanned by its linear observations. At a
pattern containing both elements, fixing all their observations
again forces $`x_i=1`$. This gives the same containment and proof
with $`n`$ vertices.

Neither argument supplies a rule selecting witnesses of the
required complexity when an arbitrary shattering exists.
