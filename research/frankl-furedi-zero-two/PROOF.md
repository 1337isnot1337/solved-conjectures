# A lower bound for the zero-or-two problem

**Theorem.** For all integers $`n\ge r+1`$ and $`r\ge2`$, there is an
$`r`$-uniform hypergraph on $`n`$ vertices with at least

```math
\frac{1}{204800}\,r^{-11/4}\binom nr
```

edges in which every $`r+1`$ vertices span either zero or two edges.

[Frankl and Füredi, Problem 1, p. 328](https://users.renyi.hu/`furedi/PUBS3/furedi_028_frankl_exact-3-graphs.pdf#page=6)
ask for the maximum. The theorem improves the order of the lower bound
in [Jain, Luo and Mubayi, Theorem 2](https://arxiv.org/pdf/2606.20367v1#page=2)
from $`r^{-3}`$ to $`r^{-11/4}`$. The upper bound on limiting density
is $`1/r`$. The asymptotic order remains open.

## Plan

Select some $`(r-1)`$-sets, called centers. An $`r`$-set is an edge if it
contains an odd number of centers. This is the coboundary over the
two-element field. It guarantees even parity on every $`(r+1)`$-set,
since each center there is counted twice.

The upper-shadow construction in Jain, Luo and Mubayi puts at most
one center on any $`r+1`$ labels before blowing up. We keep their
two power sums but allow repeated labels. One parent may now have
several centers. The central point is to control which centers coexist.
For a doubled label we color pairs by chain graphs. A second check,
on the colors of all the pairs at once, ensures that within a parent
only one choice of pair colors can occur.

## Coloring pairs

Let $`L\ge1`$ and label each vertex in a class by a cell
$`(i,j)\in [L]^2`$. Pairs in the same cell are left uncolored. For
different cells use two disjoint lists of colors, $`A_i`$ and $`B_j`$.

* For $`i<i'`$ and $`j\le j'`$ color the pair
  $`\{(i,j),(i',j')\}`$ by $`A_i`$.
* For $`j<j'`$ and $`i\ge i'`$ color it by $`B_j`$.

The cells can be interchanged to apply a rule. Exactly one rule applies
to each unordered pair of distinct cells. In color $`A_i`$ one side
has first coordinate $`i`$ and the other has larger first coordinate.
The neighborhoods on the first side are nested by the second
coordinate. In color $`B_j`$ one side has second coordinate $`j`$ and
the other has larger second coordinate. Its neighborhoods are nested
by the first coordinate. Repeating a cell just repeats a vertex with
the same neighborhood.

Consequently each color is bipartite and has no induced matching of
two edges. Indeed, of two disjoint edges, the endpoint on the first
side with the larger neighborhood also sees the other edge's second
endpoint. We use two consequences for any one color.

1. On three vertices, at most two pairs have that color.
2. On four vertices, either zero or two triples contain an odd number
   of pairs of that color. The number of these triples is even by
   double counting. If it were four, each triple would contain exactly
   one such pair by the first property. Hence there would be exactly
   two such pairs in total. They would have to be disjoint, giving
   the forbidden induced matching.

## Two checks on centers

Put

```math
m=\lceil 4r^{3/2}\rceil,\qquad L=\lceil r^{1/4}\rceil.
```

Take a prime $`m<p<2m`$ by Bertrand's postulate and let $`q`$ be the
least power of two at least $`2L`$. Assign each vertex a class in
$`[m]`$ and a cell in $`[L]^2`$. A set of $`r-1`$ vertices is eligible
if no class occurs more than twice, at most $`\sqrt r`$ classes occur
twice, and the vertices of each repeated class have different cells.

**First check.** For a candidate whose class counts are
$`c=(c_1,\ldots,c_m)`$, prescribe the two values

```math
\left(\sum_i i c_i,\ \sum_i i^2 c_i\right)\quad\text{in }\mathbb F_p^2.
```

All candidates passing this check inside any fixed $`(r+1)`$-set
$`S`$ have the same count vector. Subtract the two values from the
corresponding sums for $`S`$. The result gives the sum $`s`$ and sum
of squares $`t`$ of the two deleted class labels. They are the roots
with multiplicity of $`X^2-sX+(s^2-t)/2`$ over $`\mathbb F_p`$.
Here $`p`$ is odd and the labels are distinct field elements. This
argument allows both deletions to be in the same class.

**Second check.** Embed the $`2L`$ colors in $`\mathbb F_q`$. For
each eligible count vector $`c`$ separately, list the doubled classes
in increasing order. There are $`b\le\sqrt r\le q^2`$ of them. Choose
distinct $`(u_j,v_j)\in\mathbb F_q^2`$ for $`1\le j\le b`$, and write
$`z_j`$ for the color of the pair in the $`j`$-th doubled class.
Prescribe the value of

```math
\sum_{j=1}^b z_j(1,u_j,v_j)\quad\text{in }\mathbb F_q^3.
```

Distinct columns are linearly independent in pairs since their first
coordinate is one. Thus two color lists passing this check for the same
$`c`$ either agree or differ in at least three places. Two candidates
of the same count vector inside $`S`$ can vary only in the at most
two classes with deletions. So they must agree in **every** pair color
if both pass.

Use as centers all eligible sets meeting the prescribed checks.
Consequently, if a parent $`S`$ contains any center, the count vector
and all its pair colors are fixed within $`S`$. Conversely every subset
of $`S`$ realizing that count vector with those colors is a center.
The color requirement already ensures distinct cells within every
doubled class.

## Counting the edges on a parent

Fix $`S`$ with a center. Form an ordinary graph on $`S`$ with an edge
$`xy`$ whenever $`S\setminus\{x,y\}`$ is a center. The degree of
$`x`$ is the number of centers in $`S\setminus\{x\}`$. Hence the
number of hyperedges on $`S`$ is the number of odd-degree vertices
of this graph.

**Deletions in different classes.** The graph is complete bipartite
between the allowed deletions in the two classes, with all other
vertices isolated. The choices are independent because the count
vector and all required colors are fixed. In either class the number
of choices is at most two. Leaving zero or one vertex gives one or two
choices, and leaving a pair gives at most two by the three-vertex
color property. The three possibilities up to interchange are
$`K_{1,1}, K_{1,2}, K_{2,2}`$, with respectively two, two and zero
odd-degree vertices.

**Both deletions in one class.** All other vertices are isolated.
Leaving zero or one vertex in that class gives respectively a single
edge or a triangle in the deletion graph. If a pair must remain,
there are four vertices in the class. The degree of any one of these
vertices equals the number of pairs of the required color in the
other three. The four-vertex color property gives zero or two odd
degrees.

A parent with no center has no hyperedges. This proves the required
local condition for all labelings and all prescribed values.

## Density

Now give each vertex an independent uniform class and cell. Choose
the first prescribed value uniformly in $`\mathbb F_p^2`$ and the
second uniformly in $`\mathbb F_q^3`$ for each eligible count vector,
independently of each other and of the labels. For a fixed set of
$`r-1`$ vertices the probability of a triple in one class is at most

```math
\binom{r-1}{3}m^{-2}\le 1/96.
```

The expected number of same-class pairs is
$`\binom{r-1}{2}/m\le\sqrt r/8`$, so the probability of more than
$`\sqrt r`$ doubled classes is at most $`1/8`$. Finally the probability
of two vertices with the same class and cell is at most
$`\binom{r-1}{2}/(mL^2)\le1/8`$. Thus eligibility has probability at
least $`1/2`$. Each eligible set is a center with probability
$`1/(p^2q^3)`$, including when the second sum is empty.

For a given $`r`$-set and a specified vertex in it, the other $`r-1`$
vertices form a center and the specified vertex has a class unused by
them with probability at least

```math
\frac{1}{2p^2q^3}\left(1-\frac{r-1}{m}\right)
\ \ge\ \frac{1}{4p^2q^3}.
```

On this event there is exactly one center in the $`r`$-set. Indeed
a different deletion would change the first power sum since the
specified class is unique. These events for the $`r`$ possible
vertices are therefore disjoint and each implies a hyperedge.
The expected density is at least $`r/(4p^2q^3)`$. Using
$`p<10r^{3/2}`$ and $`q<8r^{1/4}`$ proves the theorem by averaging.
