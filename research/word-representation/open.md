# Opening the tour without the extra copy

Here is a further step on [Kitaev's question](README.md#primary-statements). It addresses graphs outside the [perfect fractional matching theorem](fractional.md).

**Theorem.** Let $`G`$ be a word-representable graph of order $`n\ge4`$. Suppose some semi-transitive orientation has an antichain $`A`$ in its reachability order. Put $`S=N(A)`$ with $`s=|S|\ge2`$, and $`T=V\setminus(A\cup S)`$ with $`t=|T|`$. If $`T`$ has a partition into edges and odd cycles and $`|A|\gt s`$, then

```math
 R(G)\le\lfloor n/2\rfloor .
```

In particular the independent-set surplus can be just one, and the remainder can be disconnected. The [previous estimate](neighborhood.md) could require a surplus of four. The proof places the full visits in an open list and uses both of its end positions when inserting a new visit.

## Costs and a normalization

Assume $`T`$ nonempty for now. We prove first that if a nonempty subset $`L\subseteq T`$ has a tour of cost $`r`$ in the usual costs of the **whole** graph, we can handle $`S`$ and $`L`$ at a cost of $`s+r`$. Give a singleton tour cost one. For $`L=T`$ this is a representation bound. For a smaller set we will insert more visits before making the word.

Use the [antichain shift](neighborhood.md#choosing-the-costs-at-the-antichain) so that $`A`$ consists of sources in the sense of the cost matrix. In particular $`c(a,w)=0`$ for $`a\in A`$ and $`w\in N(a)`$. Write $`c`$ for these shifted costs. Recall that a [permitted matrix](fractional.md#costs-and-exchanges) has diagonal zero, nonnegative integer entries, triangle inequalities and opposite sums one on edges, two on nonedges. We will use further changes preserving all tour costs on $`S\cup T`$.

On $`S\cup T`$ set

```math
 m_v=\min_{w\in S}c(v,w),\qquad
 d(v,z)=c(v,z)-m_v+m_z .
```

Then $`m_v=0`$ on $`S`$. The triangle inequality gives $`m_v\le c(v,z)+m_z`$, so $`d`$ is permitted on this set and **each** member of $`T`$ has cost zero to some member of $`S`$.

For each $`a\in A`$, any two members of $`W=N(a)`$ have cost at most one between them in $`d`$, by the original path via $`a`$. Also every vertex between two members of $`W`$ in the zero-cost order belongs to $`W`$. Indeed if $`d(w,v)=d(v,w')=0`$ with $`w,w'\in W`$, then $`m_v=0`$ and $`c(w,v)=c(v,w')=0`$. Thus $`c(a,v)=0`$ and $`c(v,a)\le1`$, proving adjacency.

We can therefore restore each $`a`$ as a source by the [extension at the end of the odd-tour proof](fractional.md#changing-the-costs), using $`W`$ and the order on $`S\cup T`$. Give distinct sources mutual costs one. Triangles with at least two sources satisfy the inequality since the source-to-outside values are zero or one and the reverse values one or two. Finally use the [neighborhood adjustment](neighborhood.md#choosing-the-costs-at-the-antichain), calling the resulting matrix $`D`$. Thus for $`v\in S\cup T`$ nonadjacent to $`a`$, we have $`D(v,a)=1`$ if $`v`$ is below some neighbor of $`a`$, and $`D(v,a)=2`$ otherwise.

## Open lists

Use a full visit $`P_i,M_i`$ for each member of $`S`$, and just a first visit $`P_i`$ for each member of $`T`$, where

```math
 P_i(z)=D(i,z),\qquad M_i(z)=2-D(z,i).
```

As in the [neighborhood proof](neighborhood.md#the-route), the shift needed at a step of a list is

```math
 C(i,j)=d(i,j)+[i\in S,\ ij\in E(G)] .
```

Start at equality zero. An open list of internal cost $`B`$ can end at equality $`B+2`$, since the first visit needs no shift and all entries before translation are at most two. With every member of $`S\cup T`$ included it gives a representing word. For clarity, full visits handle all nonedges incident to $`S`$, first visits handle those inside $`T`$, and the neighborhood adjustment gives the [cross comparisons](neighborhood.md#which-pairs-are-witnessed) by ordering the moving neighbors in $`T`$ before those in $`A`$ at each full visit. Nothing there needs a specific order on the list. For the pairs within $`A`$ start with a permutation of $`A`$ reversing the order of their last copies. Every such permutation fits below the first row, and at least two copies occur. Interpolate by the [unit-increment lemma](width.md#stronger-inequalities-on-counts).

Cut the tour of $`L`$ at any positive-cost step with tail $`v`$. Immediately after its last letter $`v`$, append a member $`w`$ of $`S`$ with $`d(v,w)=0`$. This gives internal cost at most $`r-1`$.

Suppose we already have $`p`$ members of $`S`$ on the list, the length is $`l`$, and $`B\le r+p-2`$. Insert a further member of $`S`$. The sum of the increases over the $`l+1`$ insertion positions is at most

```math
 2l+p-B.
```

Indeed we count both directed costs to every old member and subtract each old step once. Opposite sums for $`C`$ are at most two against $`T`$ and at most three against $`S`$. When $`B=r+p-2`$ the sum is strictly below $`2(l+1)`$ since $`r\ge1`$, giving an increase of at most one. Otherwise the sum is strictly below $`3(l+1)`$ and an increase of two is affordable. This proves by induction the promised internal cost at most $`s+r-2`$.

## Adding matching edges

If the partition of $`T`$ contains odd cycles, join them by the [triple rule](fractional.md#combining-odd-tours) until one or two remain, and use a single exchange in the latter case. This gives a tour on their union $`L`$ costing at most $`\lfloor |L|/2\rfloor`$. Otherwise use one matched edge for $`L`$. Start the open list as above. With $`b`$ members of $`T`$ and all $`s`$ members of $`S`$ now in the list, maintain

```math
 B\le s+\lceil b/2\rceil-2 .
```

Insert the ends of a remaining matched edge together in either order. With $`l=s+b`$, the sum of increases over the $`2(l+1)`$ choices is at most

```math
 4l+(l+1)-2B .
```

Each of the two new letters has both directed costs counted once against each old member, with opposite sums at most two. The two internal edge costs sum to one at each insertion position. At equality in the bound for $`B`$ we have $`2B\gt l-3`$ since $`s\ge2`$. The mean increase is then strictly below two. With slack it is always strictly below three, so the bound is preserved.

The final word has at most $`s+\lceil t/2\rceil\le\lfloor n/2\rfloor`$ copies. If $`T`$ is empty, the [one-copy improvement](half.md) gives the conclusion since the [assignment cost](assignment.md#what-the-assignment-counts) is at least $`|A|`$. This completes the proof.

## Scope

This is a partial result for [issue 1451](https://github.com/1337isnot1337/solved-conjectures/issues/1451), continuing the [source audit](AUDIT.md) and [perfect fractional matching argument](fractional.md). If a nonempty independent set $`X`$ maximizes $`|X|-|N(X)|\gt0`$, its remainder has the required partition by [Hall's theorem](last.md#from-the-independent-set-estimate-to-the-theorem). We have not shown how to make such a set an antichain in general. The antichain hypothesis concerns the entire reachability order, and independence alone does not give it. Written proof without independent review or Lean verification.


The [open-list checker](check_open.py) builds words for fixed-seed semi-transitive inputs with $`2\le s\le5`$, $`|A|=s+1`$ and $`2\le t\le9`$, using a matched pair or triangle for the initial tour. It checks every triangle inequality and opposite sum after normalization, the budgets, every letter multiplicity and every two-letter projection. On homelab under Python 3.12 with assertions enabled, 1,071 words passed, of which 469 used the entire floor budget. Three examples required a normalization shift of two.
