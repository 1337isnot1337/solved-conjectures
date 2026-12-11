# Which configurations work with standard pivots?

The [linear bound](linear.md) gives a smaller size requirement for
general labellings. The point here is control over the operation
at each triangle. For standard pivots it gives an exact test.

## Theorem

Let $`m\ge1`$ and let $`b`$ be the least integer with $`9^b\ge 2m+1`$.
Take **any** triangular cactus with $`n`$ triangles and a vertex incident
with $`n-m`$ triangles. Put

```math
 K=\frac{3\cdot9^{b+m}-1}{2}.
```

Rosa's predicted labelling exists for $`n=K`$ and for every
$`n\ge3K+1`$. It is graceful for $`n\equiv0,1\pmod4`$ and near graceful
for $`n\equiv2,3\pmod4`$.

In particular one can fix any finite triangular cactus and any vertex
of it, then attach arbitrarily many extra triangles at that vertex.
All sufficiently large orders work, including both near-graceful
residue classes. The bound is exponential in the number of triangles
away from the chosen vertex. It gives no such conclusion for general
cacti with few triangles at every vertex.

The construction uses the two base triples of
[Dyer, Payne, Shalaby and Wicks](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf)
and also translations by a previous label. Such translations go beyond
the pivot rules, as in [Alkasasbeh, Dyer and Shalaby, p. 23](https://arxiv.org/pdf/2006.16396v2#page=23).
The new step here is to reserve a pair at the preceding scale. Its
other base triple frees exactly the label needed at a low attachment.

## 1. A Skolem sequence with prescribed pairs

First construct a Skolem sequence of order $`K`$. Index its positions
from the right. Thus a position of distance $`d`$ means the position
$`2K+1-d`$ in ordinary numbering, for $`1\le d\le2K`$. Put

```math
 H(d)=n+2K+1-d .
```

A pair of distances $`A>B`$ gives index $`i=A-B`$ and the base triple
$`\{0,H(A),H(B)\}`$. Replacing this by $`\{0,i,H(B)\}`$ gives the
same differences $`i,H(A),H(B)`$.

For each $`\ell=1,3,9,\ldots,9^{b+m}`$ take a permutation $`\pi`$ of
$`0,\ldots,\ell-1`$ for which the displacements $`u-\pi(u)`$ run through
the centred interval $`[-(\ell-1)/2,(\ell-1)/2]`$ once. Match

```math
 A=2\ell+u,\quad B=\ell+\pi(u),\quad i=\ell+u-\pi(u).
\tag{1}
```

This covers exactly the distances $`\ell,\ldots,3\ell-1`$ and the
indices $`(\ell+1)/2,\ldots,(3\ell-1)/2`$. Both intervals concatenate
without gaps, so we obtain all $`2K`$ positions and all $`K`$ indices.

For a power of nine we may prescribe a single fixed point $`d`$ of
$`\pi`$ anywhere from $`0`$ to $`\ell-1`$. For length nine the following
rows give the images in order. For the other four fixed points
conjugate by $`x\mapsto 8-x`$.

| Fixed point | Images |
| --- | --- |
| 0 | 0, 2, 1, 6, 8, 7, 3, 5, 4 |
| 1 | 2, 1, 0, 6, 8, 4, 7, 3, 5 |
| 2 | 1, 0, 2, 6, 8, 7, 4, 3, 5 |
| 3 | 1, 0, 5, 3, 8, 7, 2, 4, 6 |
| 4 | 1, 3, 0, 7, 4, 8, 2, 6, 5 |

Use a separate permutation on each base-nine digit, fixing the
corresponding digit of $`d`$. The differences are the balanced
base-nine expansions with digits $`-4,\ldots,4`$. These run through the
required interval without repetition, by reduction modulo nine and
induction. At $`\ell=1`$ use the identity. At any other power of three
where no fixed point is needed one can use the ternary digit
permutation with images $`0,2,1`$, by the same argument.

## 2. Start the occupied vanes

Call the chosen vertex the hub and label it $`0`$. The $`n-m`$ triangles
through it are the vanes. Orient the incidence tree away from the hub.
A vane with any descendants is occupied. There are at most $`m`$ occupied
vanes. Each of the remaining $`m`$ triangles attaches at a single
previous vertex and introduces two new vertices. Order these
triangles with each parent before its children.

Use distinct ordinary base triples $`\{0,H(A),H(B)\}`$ for the occupied
vanes from the scales $`\ell<9^b`$. There are $`(9^b-1)/2\ge m`$ such
pairs. Delay the empty vanes until the end.

For step $`j=1,\ldots,m`$ set $`\ell=9^{b+j}`$. Use the scale $`\ell`$ for
the new triangle and reserve $`\ell/3`$ for a possible auxiliary pair.
Before the step all previously assigned high labels $`H(d)`$ have
$`d<\ell/3`$. All previously assigned positive low labels are smaller
than $`\ell/6`$. These facts hold at the start. The updates below
assign distances below $`3\ell`$ and positive low labels below
$`3\ell/2`$, which gives precisely the bounds for the next step.
All high labels exceed $`n`$ and all low labels are at most $`K`$.

## 3. Two attachment operations

**At $`H(d)`$.** Fix $`d`$ in (1) at scale $`\ell`$, so
$`A=2\ell+d`$, $`B=\ell+d`$, $`i=\ell`$. Translate its first base triple
by $`\ell`$. The result is

```math
 \{\ell,H(\ell+d),H(d)\}.
```

The old label $`H(d)`$ is the attachment. The other two labels are
fresh. This is an ordinary pivot. The high label $`H(2\ell+d)`$ is
left unused. No auxiliary pair is needed.

**At a positive low label $`L`$.** Put $`R=\ell-L`$. Since
$`0\lt L<\ell/6`$, we have $`2\ell/3\le R\le\ell-1`$. In the reserved
scale $`\ell/3`$ the value $`R`$ occurs exactly once as the larger
distance $`A`$ of a pair. Denote its partner by $`B_*`$ and its index
by $`i_*=R-B_*`$. For this pair use the alternative base triple

```math
 \{0,i_*,H(B_*)\}
```

as an empty vane. This frees the high label $`H(R)`$. Now fix $`0`$ at
scale $`\ell`$, so that $`A=2\ell`$, $`B=\ell`$, $`i=\ell`$. Translate its
alternative base triple by $`L`$ to obtain

```math
 \{L,L+\ell,H(R)\},
```

since $`H(\ell)+L=H(R)`$. The two new low labels obey

```math
 \ell/6\lt i_*<\ell/2,\qquad \ell\lt L+\ell<3\ell/2 .
```

They are distinct and larger than every previous low label. The two
new high labels $`H(B_*)`$ and $`H(R)`$ come from the same previously
untouched pair, and are different. The current pair's two original
high positions will never be needed. Either new vertex of the
attached triangle may receive further children.

These steps prove the induction and preserve injectivity. In
particular, a new high label, as opposed to a repeated attachment
label, always comes from a position of a pair being consumed at that
step. Thus no unused pair has lost a high label. All unused pairs
can now supply ordinary empty vanes. Precisely $`m`$ pairs have supplied
non-hub triangles, and the other $`K-m`$ have supplied vanes. There
are enough empty vanes for all the auxiliary pairs because we assign
only distinct pairs among those $`K-m`$.

## 4. Complete the range of orders

For $`n=K`$ we are done. Every operation preserves the differences and
$`K\equiv1\pmod4`$. For $`n\ge3K+1`$ let $`t=n-K`$, $`D=K+1`$. Append a
Langford sequence of defect $`D`$ on $`t`$ pairs to the existing Skolem
sequence. We use the existence theorem of
[Simpson (1983)](https://www.sciencedirect.com/science/article/pii/0012365X83900080)
as stated in [Dyer et al., Theorem 2.2](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=7).

Here $`D`$ is even and $`t\ge2D-1`$. For $`n\equiv0,1\pmod4`$ one has
$`t\equiv3,0\pmod4`$, so an ordinary Langford sequence exists. For
$`n\equiv2,3\pmod4`$ one has $`t\equiv1,2\pmod4`$, and the numerical
condition $`t(t-2D+1)+2\ge0`$ for the hooked sequence also holds.
This adds the indices $`K+1,\ldots,n`$. Use each appended pair
$`(a_i,b_i)`$ in the combined numbering as an empty vane with labels
$`\{0,n+a_i,n+b_i\}`$. Its high labels exceed $`n+2K`$.

The indices give the differences $`1,\ldots,n`$. The positions give
$`n+1,\ldots,3n`$ in the ordinary case, with $`3n`$ replaced by $`3n+1`$
in the hooked case. All labels are in the allowed range. This proves
the theorem.

## 5. When ordinary pivots suffice

Consider just the standard first form $`\{0,n+a_i,n+b_i\}`$ and
its translate by $`i`$. For a fixed configuration the following
criterion is necessary and sufficient at all sufficiently large
orders. No position for label zero need be specified.

> Every pendant triangle has a vertex in no other triangle.

For $`n\ge\max(24,4m)`$ the [large hub argument](proof.md)
forces the hub to be zero. With this assignment necessity holds
at every order because the label $`i`$ of a pivot
cannot occur on any other triple in this version. For sufficiency,
in each pendant triangle give the low label to a vertex in no other
triangle. Such a vertex must be one of the two introduced vertices.
All attachments are now at high labels, so step 3 uses only ordinary
pivots. This criterion concerns the standard form. The
[upper bound on coverage](proof.md) allows both base forms.
