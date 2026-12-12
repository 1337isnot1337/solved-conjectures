# Gyárfás–Sumner for arbitrary set-defined graph classes

## Statement

Fix a positive integer $`d`$. A graph is **set-defined in dimension
$`d`$** if its vertices can be represented by distinct tuples of $`d`$
labels, with adjacency between different vertices determined by the
matrix of cross-equalities. In other words, for vertices $`x,y`$ the
only input to a common Boolean test is the set

```math
R(x,y)=\{(i,j):x_i=y_j\}.
```

One may take the test to be symmetric under transposition. For a directed
test use its disjunction with the transposed test to obtain the underlying
simple graph. Repetitions within a tuple are allowed.

**Theorem.** For every finite forest $`F`$ there exists a constant
$`C(d,F)`$ such that every finite set-defined graph $`G`$ in dimension
$`d`$ with no induced copy of $`F`$ satisfies

```math
\chi(G)\le C(d,F)\,\omega(G)^{2^d-1}.
```

The bound is uniform in the test, the label set and the chosen tuple
family. In particular every hereditary set-defined class either is
polynomially $`\chi`$-bounded or contains every forest. This answers
the question immediately after [Conjecture 1.12 of Adenwalla, Braunfeld,
Hons, Sylvester and Zamaraev](https://arxiv.org/pdf/2607.23754v2#page=8).
See the [source comparison and audit](AUDIT.md) for the scope.

The point of the argument is that labels copied from a parent can force
additional labels in a child. We keep track of **all** such functional
dependencies in the current vertex set. A minimality choice then makes
any unwanted edge reveal a specific label of a parent. We can forbid
these revelations using a bounded list at each step of a tree embedding.

## Separate the diagonal edge patterns

This step is the discrete-pattern reduction of [Adenwalla et al.,
Section 3.6, Lemmas 4.7–4.11 and Theorem 4.12](https://arxiv.org/abs/2607.23754v2),
given here directly for exact equality patterns. Their functional
constraints will also enter the induction below.

The empty graph is immediate. It suffices to consider an excluded tree
$`T`$ on $`t\ge2`$ vertices. Indeed, any nonempty forest is an induced
subgraph of a tree, by joining successive components by paths of length
two with new interior vertices. A singleton can be extended to an edge.
Fix a root and let $`h`$ be the height in edges.

Write $`w=\omega(G)\ge1`$. Partition the vertices by their internal
equality partition of the $`d`$ positions. There are at most $`d^d`$
parts. Within a part retain one coordinate per block, always the first.
The shortened tuples are distinct, have no repeated label and have a
common length $`r\le d`$. Their cross-equalities recover the original
ones, so within this part adjacency still has a common test. Write
$`[r]=\{1,\ldots,r\}`$. Every pattern $`R(x,y)`$ is now a partial
matching between two copies of $`[r]`$.

Call a pattern diagonal if it consists of the pairs $`(i,i)`$ for
$`i\in S`$, where $`S\subseteq [r]`$ may be empty. Fix such a pattern
giving edges. We have $`S\ne [r]`$ since distinct vertices cannot agree
everywhere. Group vertices by their tuple on $`S`$. In each group take
a maximal family whose label sets outside $`S`$ are pairwise disjoint.
The members form a clique. Indeed, none of the remaining labels can
equal one of the common labels, so their pairwise pattern is exactly
the prescribed diagonal.

The union of their remaining label sets has size at most $`rw`$ and
meets every remaining label set by maximality. Number this union
separately in each group. Color a vertex by one position outside $`S`$
holding a label in the union and the number of that label. Two vertices
in the same group and color have another equality outside $`S`$. Vertices
in different groups could not have the prescribed pattern to begin with.
Thus $`r^2w`$ colors suffice to avoid this pattern within every part.

Taking tuples of these colors for all diagonal edge patterns uses at
most $`(d^2w)^{2^d-1}`$ colors. It remains to bound the chromatic number
of each resulting part in terms of $`d,T`$ alone. From now on, **no
edge in the part has a diagonal pattern**.

## A decreasing integer for vertex restrictions

For a nonempty subset $`X`$ of this part and $`S\subseteq [r]`$, define

```math
D_X(S)=\{j\in[r]:\ \forall x,y\in X,\quad
 x|_S=y|_S\ \Longrightarrow\ x_j=y_j\}.
```

Write coordinates of a restriction in increasing order unless a different
order is specified. This is a closure operator. It is extensive and
monotone. Agreement on $`S`$ already gives agreement on $`D_X(S)`$,
which proves idempotence. On restricting $`X`$ to a smaller set, a
closure can only grow.

Let $`\mathcal E_X`$ be the patterns realized by ordered adjacent pairs
in $`X`$, including both orders of each pair. Put

```math
m(X)=|\mathcal E_X|+\sum_{S\subseteq[r]}(r-|D_X(S)|)
\ \le\ 2^{d^2}+d\,2^d.
```

Passing to an induced subgraph cannot increase this number. Losing
a pattern or gaining even one determined coordinate decreases it.

We will show that if $`X`$ has an edge, then either it contains an
induced $`T`$ or it partitions into boundedly many sets of strictly
smaller $`m`$. Here and throughout, the bound is independent of $`w`$.

## Choose a pattern

Fix $`X`$ with an edge and abbreviate $`D=D_X`$. For a pattern $`R`$
let its target be the set of second indices occurring in it. Choose
$`R\in\mathcal E_X`$ for which the closure of its target has the least
cardinality. List its pairs as

```math
(a_1,b_1),\ldots,(a_s,b_s),
\qquad b_1\lt\cdots\lt b_s.
```

Set $`B=\{b_1,\ldots,b_s\}`$, $`Q=D(B)`$ and

```math
\alpha(x)=(x_{a_1},\ldots,x_{a_s}),\qquad
\beta(x)=(x_{b_1},\ldots,x_{b_s}).
```

On an ordered edge of pattern $`R`$ from $`x`$ to $`y`$ we have
$`\alpha(x)=\beta(y)`$. For each $`x`$, the tuples $`\alpha(x)`$
and $`\beta(x)`$ differ, since $`R`$ is not diagonal and labels
within $`x`$ are distinct.

If every $`a_i`$ belongs to $`Q`$, then $`\alpha(x)`$ is a
function of $`\beta(x)`$. Draw the arcs
$`\beta(x)\to\alpha(x)`$ on the set of tuple values that occur.
This loopless digraph has outdegree at most one. Its underlying
graph is 3-colorable, since every nonempty induced subgraph has at
most as many edges as vertices and thus a vertex of degree at most
two. Give each $`x`$ the color of $`\beta(x)`$. This removes $`R`$
in each color, as required.

Otherwise fix $`p`$ with $`a_p\notin Q`$. This leaves at least one
label outside $`Q`$ available to be chosen fresh. We need two
consequences of the definitions.

**Fixed labels.** For every tuple $`u`$ in $`\beta(X)`$, write $`F_j(u)`$ for the
common label at position $`j\in Q`$ among vertices with
$`\beta(x)=u`$. If $`x`$ has any outgoing edge of pattern $`R`$,
then in the fiber $`\beta(y)=\alpha(x)`$ the equalities between
$`x`$ and the positions of $`y`$ in $`Q`$ are fixed, and are
exactly the pairs of $`R`$. This follows by comparison with the
endpoint of that edge. In particular, any other member of the fiber
with all labels outside $`Q`$ absent from $`x`$ gives the same edge.

**Reconstruction.** Suppose $`y`$ has a neighbor in $`X`$ and every label it shares
with that neighbor occurs in $`y`$ at positions in $`Q`$. If $`S`$
is that set of positions in $`y`$, then

```math
 D(S)\subseteq D(Q)=Q,\qquad |D(S)|\ge |Q|.
```

The second inequality uses the pattern of the edge **toward**
$`y`$ and the minimality choice. Thus $`D(S)=Q`$. For every
$`S\subseteq Q`$ with $`D(S)=Q`$, fix the resulting function

```math
 g_S(y|_S)=y_{b_p}\qquad (y\in X).
```

Only values on restrictions actually occurring in $`X`$ are needed.
In particular the shared labels in the preceding situation
determine $`y_{b_p}`$.

## Grow a tree or refine the partition

Take

```math
M=1+2dt+(1+2dt)^d .
```

For $`Z\subseteq X`$ call a tuple value $`u`$ **rich in $`Z`$** if
the fiber $`\{y\in Z:\beta(y)=u\}`$ contains $`M`$ members with
pairwise disjoint sets of labels outside $`Q`$. Define $`Z_0=X`$.
In $`Z_{i+1}`$ retain just those $`x\in Z_i`$ having an outgoing
edge of pattern $`R`$ in $`Z_i`$ and with $`\alpha(x)`$ rich in
$`Z_i`$. All functions and coordinate sets are still those of $`X`$.

**If $`Z_h`$ is empty**, consider any layer $`Z_i\setminus Z_{i+1}`$,
$`0\le i\lt h`$. Among its vertices with $`\beta(y)`$ rich in $`Z_i`$,
the pattern $`R`$ cannot occur on an ordered edge. In fact, its source
would have been retained in $`Z_{i+1}`$.

For each remaining value $`u=\beta(y)`$ take in its fiber in $`Z_i`$
a maximal family with pairwise disjoint sets of labels outside $`Q`$.
There are at most $`M-1`$ members. Their outside labels, at most
$`d(M-1)`$ in number, meet the outside set of every vertex of the
fiber by maximality and nonemptiness. Number these covering labels
separately for each $`u`$. Partition the remaining layer vertices
by a position $`j\notin Q`$ holding a covering label and the index of
that label on the list for $`\beta(y)`$. Within a part, $`\beta(y)`$
now determines $`y_j`$. Thus $`D(B)`$ strictly grows on restriction.
In total at most $`h(1+d^2(M-1))`$ parts of smaller measure suffice.

**If $`Z_h`$ is nonempty**, we will construct an induced copy of
$`T`$. Choose a root image there. Add the other vertices in any order
with parents before children, choosing the image of a depth-$`i`$
vertex in $`Z_{h-i}`$. We identify placed vertices with their images.

At each step form a set $`E`$ of labels. For every already placed
$`x`$ include all its labels, and whenever $`\alpha(x)\in\beta(X)`$
also include

```math
\{F_j(\alpha(x)):j\in Q\}.
```

These additional labels anticipate all the labels in $`Q`$ on
**any future child** of $`x`$. Form a larger forbidden set

```math
E^+=E\ \cup
\bigcup_{\substack{S\subseteq Q\\D(S)=Q}}
\{g_S(z):z\in E^{|S|},\ z\text{ in the domain of }g_S\}.
```

There are at most $`2dt`$ labels in $`E`$. The added sets have total
size at most $`\sum_{S\subseteq Q}|E|^{|S|}=(1+|E|)^{|Q|}`$.
Thus $`|E^+|\lt M`$.

For the next vertex $`y`$ with parent $`x`$, choose in the required
layer set $`Z_{h-i}`$ a member of the fiber
$`\beta(y)=\alpha(x)`$ whose labels outside $`Q`$ avoid $`E^+`$.
The parent has an outgoing edge of pattern $`R`$ in that set and
the fiber is rich there. Each forbidden label rules out at most one
of the $`M`$ disjoint alternatives. Therefore the choice is possible.
It gives exactly pattern $`R`$ on the parent edge by the fixed-label
observation. The label $`y_{a_p}`$ is fresh, so all placed vertices
are distinct.

## Exclude all other edges

Let $`y`$ be a child of $`x`$. Suppose $`y`$ is adjacent to a vertex
$`u\ne x`$ placed earlier than $`y`$. Every shared label is at a
position of $`y`$ in $`Q`$, by freshness. By reconstruction, for the
set $`S`$ of those positions we have

```math
x_{a_p}=y_{b_p}=g_S(y|_S).
```

**If $`u`$ was placed before $`x`$**, the input to this function
uses only labels of $`u`$, all present in $`E`$ at the selection
of $`x`$. Thus $`x_{a_p}`$ was forbidden then. This is impossible.

**If $`u`$ was placed after $`x`$**, all shared labels were already
anticipated at the selection of $`u`$, as they belong to the fixed
labels $`F_j(\alpha(x))`$ for $`j\in Q`$. Hence all their positions
in $`u`$ also lie in $`Q`$. Let $`v`$ be the parent of $`u`$, which
exists since $`u`$ is not the root. Reconstruction in the opposite
direction gives

```math
v_{a_p}=u_{b_p}=g_{S'}(u|_{S'})
```

for the set $`S'`$ of shared positions in $`u`$.

If $`v=x`$, then $`u,y`$ agree in every position of $`Q`$.
All their shared labels have positions in $`Q`$ on both sides.
Distinctness within each tuple forces a diagonal pattern, impossible
on an edge.

If $`v`$ was placed before $`x`$, all shared labels are among
$`F_j(\alpha(v))`$ for $`j\in Q`$ and hence were in $`E`$ when
$`x`$ was chosen. The first reconstruction again forbids $`x_{a_p}`$.
If $`x`$ was placed before $`v`$, the second reconstruction instead
forbids $`v_{a_p}`$ using the labels anticipated from $`x`$.
This exhausts the possibilities. We have an induced tree.

## Bound

Set $`L=\max(3,h(1+d^2(M-1)))`$. In the absence of an induced $`T`$,
induction on $`m(X)`$ gives a coloring of $`X`$ with at most
$`L^{m(X)}`$ colors, using disjoint palettes for the smaller parts.
Edgeless sets need only one color. Combining this with the initial
partitions proves the stated bound, for example with

```math
 C(d,F)=d^d(d^2)^{2^d-1} L^{\,2^{d^2}+d\,2^d}.
```

No estimate in the tree construction uses the number of vertices or
the sizes of the coordinate fibers.
