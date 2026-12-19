# The logarithmic Ramsey estimate at growing degeneracy

Let $`H`$ be a $`d`$-degenerate graph on $`n\ge2`$ vertices,
$`d\ge1`$, with maximum degree $`\Delta`$. Put
$`h=\lceil\log(d+1)\rceil`$, $`L=\log(2n)`$ and
$`X=\log(2\Delta+2)`$. All logarithms are binary.

**Theorem.** The following bounds hold with absolute constants.

```math
r(H,H)\le n\,2^{O(dh^2+h(dL^2)^{1/3})}, \tag{A}
```

```math
r(H,H)\le n\,2^{O(dh^4+h^2\sqrt{dX})}. \tag{B}
```

These estimates complement the [uniform bound](README.md) which has
no dependence on $`L`$ or $`X`$ in the exponent. They use parts of
its argument. Here none of the vertices require the core lemma.

## Significance

[Conlon, Fox and Sudakov, Conjecture 2.16, p. 66](https://people.math.ethz.ch/~sudakovb/ramsey-survey.pdf#page=19)
ask for $`\log r(H,H)=\Theta(d(H)+\log n)`$ where $`d(H)`$
denotes the degeneracy. See also [arXiv v3, p. 14](https://arxiv.org/pdf/1501.02474v3#page=14).
The lower bound follows from $`r(H,H)\ge n`$ and a random colouring.
Indeed for positive degeneracy take a subgraph of minimum degree
$`d(H)`$ on $`a`$ vertices. A uniform independent edge colouring
on $`m\le2^{d(H)/2-1}`$ vertices has expected number of labelled
monochromatic copies of this subgraph at most
$`2m^a 2^{-a d(H)/2}\le 2^{1-a}<1`$.

Taking $`d=\max(1,d(H))`$ in (A) gives the conjectured order
whenever $`L\ge d h^3`$. Moreover,

```math
d h^3=o(\log n)\quad\Longrightarrow\quad r(H,H)=n^{1+o(1)}.
```

Indeed, the second contribution to the exponent in (A), divided by
$`L`$, is of order $`(d h^3/L)^{1/3}`$. In particular the last
conclusion holds for $`d=o(\log n/(\log\log n)^3)`$.
This leaves open the general logarithmic estimate, including the
case of unrestricted graphs of degeneracy comparable to $`\log n`$.
It also leaves open the stronger linear coefficient problem of Sudakov.

[Fox and Sudakov](https://people.math.ethz.ch/~sudakovb/2remarks-burr-erdos.pdf)
prove a square-root dependence on the logarithm of a more general
ordering parameter in Theorem 2.1, with an exponential dependence
on the number of colours in a proper colouring. Theorem 3.1 gives
$`r(H,H)\le n\,2^{O(d h^2+hX)}`$ when using the maximum degree.
Our bound (B) gives a square-root dependence on $`X`$ with polynomial
dependence on $`d`$. We use the actual maximum degree in (B).

## Common steps

Use the [sparse-cut lemma and layer construction](README.md#1-a-host-with-both-colours-available)
with new parameters below. As there, take $`d`$ sufficiently large,
increasing the constants to cover smaller $`d`$ by monotonicity.
Put $`q=d+1`$, $`p=d^{-8}`$, $`D=4d`$. For either of the
values of $`T`$ below, take

```math
N=n2^{100Th},\qquad \epsilon=2^{-10T}.
```

Start with any two-colouring of $`K_N`$. On a current working
set of size $`w`$, the sparse-cut lemma with
$`m_0=w(\epsilon/2)^{2h}`$ gives a bi-dense set $`S'`$
of size at least $`m_0`$ in both colours, or a cleaned family
of $`q`$ disjoint sets of size at least $`m_0/2`$.
In the family case there is a colour in which each vertex
misses at most a $`1/(16D)`$ fraction of each other set.
Here we use the cleaning argument with the new $`D`$.

### Preparing one group

In a bi-dense set $`S'`$ of size $`M`$, start with all of $`S'`$
available. At each step split the available set as equally as
possible into $`B`$ and $`Y`$. Use one or both graph colours as
specified later. A restriction in a colour of density at least
$`\rho`$ between $`B`$ and the current $`Y`$ replaces $`Y`$
by the common neighbours in it of $`b`$ independent uniform samples
from $`B`$. For a positive parameter $`Z`$ suppose

```math
(D+1)2^{-Tb+1000dZ}<\rho^b/2 .
```

We can retain a fraction at least $`(\rho/2)^b`$ of $`Y`$ while
achieving, for the retained set $`U`$ and every $`0\le r\le D`$,

```math
\#\{y\in U^r:|\Gamma(y;B)|<2^{-T}|B|\}
\le 2^{-1000dZ}M^r. \tag{C}
```

Indeed the expected fraction retained is at least $`\rho^b`$ by
convexity and each offending tuple survives with probability at
most $`2^{-Tb}`$. Apply Markov's inequality to the counts as in
[Section 2](README.md#2-preparing-the-layers-in-both-colours).
For two colours restrict successively, keeping the same $`B`$.
The final $`U`$ becomes the available set for the next step.
In either application we verify that the cost of all splits and
restrictions in the group is at most a factor $`2^T`$. Thus
every $`B`$ and every intermediate working set has size at least
$`2^{-T}M`$. These bounds hold inductively, using the estimates on
group sizes below to allow a factor of four per split.

### Using the prepared sets

A selected step supplies $`B_j,U_j`$ for target layer $`j`$.
Write $`M_j`$ for the size of the bi-dense host of that group.
The steps follow increasing layer index. All selected steps obey
(C) in a common colour. Their $`B_j`$ are disjoint, and each
$`U_j`$ contains every later $`B_i`$ and any terminal family.
We embed in reverse layer order. Each ordinary target layer has
maximum degree at most $`2^T`$ and each vertex has fewer than
$`4d`$ neighbours in all deeper layers combined.

For $`v`$ in layer $`j`$ maintain the list of images of its
neighbours already placed in deeper layers. For a list $`x`$ of
length $`r\le D`$, set

```math
P_j(x)=\sum_{\ell=0}^{D-r} M_j^{-\ell}
\#\{z\in U_j^\ell:|\Gamma((x,z);B_j)|<2^{-T}|B_j|\}.
```

Initially $`P_j(\varnothing)\le(D+1)2^{-1000dZ}`$.
Also $`\sum_{a\in U_j}P_j(x,a)\le M_j P_j(x)`$ when
$`r<D`$. Require every addition to multiply the score by at most
$`2^{200Z}`$. This excludes at most $`M_j2^{-200Z}`$ choices
per unembedded neighbour in a strictly shallower layer. The final
score is less than one since $`200D=800d`$. Therefore the list
has at least $`2^{-T}|B_j|`$ common neighbours in $`B_j`$.

Within each layer use a degeneracy order. Each placement must
retain a $`p/2`$ fraction of every unembedded neighbour's current
candidate set in that layer. As $`d\log(2/p)\le T`$, there are always
at least $`(p/2)^d2^{-T}|B_j|\ge2^{-3T}M_j`$ candidates before
excluding used images. As in [Section 7](README.md#7-completing-the-embedding),
the internal conditions exclude at most $`4\cdot2^T\epsilon M_j`$
by bi-density. Indeed, a set of at least $`4\epsilon M_j`$
vertices of low degree into a candidate set would give a violating
pair on removing $`\lceil\epsilon M_j\rceil`$ of them from that
candidate set and using these vertices as the other side.
The three costs of internal conditions, scores and previously used
images will sum to less than $`2^{-3T}M_j`$. Any terminal family
is used first by a separate greedy step.

## Proof of (A)

Take

```math
\begin{gathered}
T=\lceil 10^8(dh+(dL^2)^{1/3})\rceil,\quad
Z=L+T,\quad b=\lceil 10^4 d Z/T\rceil,\quad
J=\lceil 2L/T\rceil.
\end{gathered}
```

Use just one group with $`w=N`$. A cleaned family embeds $`H`$
directly. Assign its sets according to a proper $`q`$-colouring
of $`H`$ and use a degeneracy order. Each of at most $`d`$
earlier neighbours removes at most a $`1/(16D)`$ fraction of
the relevant set, and each set has more than $`2n`$ vertices.

Otherwise $`M=|S'|\ge2^{50Th}n`$. Prepare $`2J`$ steps. At
each step use just the denser colour between the two halves, so
$`\rho=1/2`$. The condition for (C) follows from
$`Tb\ge10^4 dZ`$ and $`b=o(dZ)`$ uniformly as $`d`$ grows.
The logarithm of the total cost is at most

```math
2J(2+2b)\le 10^5 d(1+L/T)^2\le T ,
```

using $`T\ge10^8d`$ and $`T^3\ge10^{24}dL^2`$.
At least $`J`$ steps have the same colour. Select $`J`$
of them, keeping their order.

Peel $`H`$ for $`J`$ rounds as in [Section 3](README.md#3-preparing-the-target),
closing the vertices of current degree above $`2^T`$ under the
$`4d`$ rule in each remaining graph. Use the vertices left outside
the closure as that round's layer. This gives the stated bounds
on internal degree and deeper neighbours. At most a
$`4d/2^T\le2^{-T/2}`$ fraction survives each round. Since
$`n2^{-JT/2}<1`$, all vertices receive a layer.

Use the common embedding procedure. All $`M_j=M`$. At each placement
the score conditions cost at most $`nM2^{-200Z}`$ choices, and
there are at most $`n`$ used images. Together with the internal
conditions these cost less than $`2^{-3T}M`$, as required.
This proves (A).

## Proof of (B)

Here the number of groups can be arbitrarily large with $`d`$
and $`\Delta`$ fixed. We first bound the number of layers any
edge can span. This will let us pay for the score conditions using
only local ratios of host sizes.

Take

```math
\begin{gathered}
T=\lceil10^{16}(dh^3+h\sqrt{dX})\rceil,\qquad
K=\lceil 8X/T\rceil,\qquad Z=X+Th,
\\ b=\lceil 10^4 d Z/T\rceil,\qquad g=10^7 h.
\end{gathered}
```

### Layers with bounded edge span

For a set $`S`$ of target vertices let $`F(S)`$ consist of all
vertices of $`H`$ with more than $`2^T`$ neighbours in $`S`$.
They may be outside $`S`$. Counting incidences in the induced
graph on $`S\cup F(S)`$ gives

```math
2^T|F(S)|\le 2d(|S|+|F(S)|),\qquad
|F(S)|\le 4d2^{-T}|S|.
```

Write $`N_H(S)`$ for the union of the open neighbourhoods of
the vertices in $`S`$. Let $`\mathrm{cl}`$ denote closure in
$`H`$ by adjoining vertices with at least $`4d`$ neighbours
already present. It is monotone in the initial set and increases
size by a factor of at most two, as in Section 3 of the main proof.

Fix $`S_0=V(H)`$ and initialize $`S_j=\varnothing`$ for every
$`j\ge1`$. Make the following updates simultaneously for all
$`j\ge1`$ until stable.

```math
S'_j=\mathrm{cl}\left(F(S_{j-1})\cup N_H(S_{j+K})\right).
```

The sets remain nested in decreasing order of index, by monotonicity.
At each fixed index they increase under iteration. Only finitely many
are nonempty after any finite number of steps. Put
$`Q=\sum_{j\ge0}2^{jT/2}|S_j|`$. The updated value satisfies

```math
Q'\le n+\left(8d2^{-T/2}+2\Delta 2^{-KT/2}\right)Q
\le n+Q/2 .
```

Here $`KT\ge8X`$ and $`2\Delta\le 2^X`$.
Thus $`Q\le2n`$ at all times, so all indices above
$`2\log(2n)/T`$ stay empty. Monotonicity on the remaining finite
set of indices proves termination.

At the fixed point define layer $`j`$ to be $`S_{j-1}\setminus S_j`$.
Its vertices have at most $`2^T`$ neighbours in $`S_{j-1}`$,
fewer than $`4d`$ neighbours in $`S_j`$, and no neighbour
in $`S_{j+K}`$. In particular an edge joins layers whose
indices differ by at most $`K`$.

### Preparing and using the groups

Prepare successive groups of $`g`$ layers, with a possibly shorter
last group, ending when the remaining target is empty. At the start
of each group apply the sparse-cut lemma to the current working set,
initially the full host. In the family case stop. Otherwise prepare
one step per layer, in both colours with $`\rho=p`$. Use the last
remaining set as the working set for the next group.

The bound for (C) holds since $`Tb\ge10^4 dZ`$ and
$`b\log(1/p)=o(dZ)`$ uniformly. Within a group the cost satisfies

```math
g(2+2b\log(2/p))\le T .
```

To see this, use $`b\le 2\cdot10^4 d(X/T+h)`$ and
$`\log(2/p)\le9h`$. The left side is at most
$`10^{13}(dXh^2/T+dh^3)`$, which is smaller than $`T`$
by its definition. Thus every restriction can use bi-density.
Including extraction and any cleaning, the cost per group is at most
$`2^{25Th}`$.

For a group starting after $`u`$ layers all sets produced in the
group have size at least

```math
N2^{-25Th(u/g+1)}\ge 2^{50Th}n2^{-uT/4}.
```

Since the target remainder $`S_u`$ is nonempty and
$`|S_u|\le 2n2^{-uT/2}`$, this justifies all size requirements
inductively. In particular the total number of target vertices
available from the start of that group is negligible compared to
$`2^{-3T}`$ times its host size.

In the family case embed $`H[S_u]`$ first, in the colour of the
family, using a proper $`q`$-colouring and a degeneracy order.
After this use all prepared ordinary layers in reverse order. If no
family was obtained, use either colour for the ordinary layers.

To check the scores, let the current host size $`m`$ denote the
size of the bi-dense set for the current layer, or the cleaned
family set assigned to the current vertex. For each shallower
layer $`j`$ whose list is being extended, the separation by at
most $`K`$ layers gives

```math
M_j/m\le 2^{25Th(2+K/g)}\le 2^{100Z}.
```

Indeed at most $`2+K/g`$ groups, including the end groups, can
intervene. For the family use the first index $`u+1`$ of the
remainder in this comparison. The last inequality uses
$`K\le1+8X/T`$ and $`g=10^7 h`$.

The score conditions at a placement therefore cost at most
$`\Delta 2^{-100Z}m`$. In a family set, at most $`d`$ earlier
neighbours in the remainder together exclude at most $`m/64`$
choices, and fewer than $`m/4`$ images there have been used.
In an ordinary layer, used images in the same set number at most
$`2n2^{-uT/2}`$, with $`u`$ taken at the start of that layer's
group. These and the score and internal costs together are smaller
than $`2^{-3T}m`$. All placements are possible. This proves (B).
