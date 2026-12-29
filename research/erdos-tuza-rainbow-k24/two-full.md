# Two full twin classes force rainbow copies of $K_{2,4}$

[Mikita Aharodni](https://github.com/qqhgdkktu) with OpenAI Codex, 29 December 2026

This is a partial result on [Erdős–Tuza 811 in eight colors](https://github.com/1337isnot1337/solved-conjectures/issues/3074).
The question is [Erdős and Tuza, Problem 1](https://doi.org/10.1016/S0167-5060(08)70377-7),
with the balance convention in [Axenovich and Clemen, Question 1.1](https://arxiv.org/pdf/2209.13867#page=2).
[Lopez's classification and supplements](https://github.com/Javilop/erdos-811-bicliques/tree/08cff0ce5cff7bdc1be22a1a384b7f1fee1ff564)
leave this biclique open. Our argument builds on the [five-class proof of OpenAI Codex and Cinna Davis](https://github.com/1337isnot1337/solved-conjectures/blob/07c9cd155fb7265276ac1a6ab9ad186dc87de626/research/erdos-tuza-rainbow-k24/five-full.md).
[Davis's December 27 comment](https://github.com/1337isnot1337/solved-conjectures/issues/3074#issuecomment-8112029566)
already proposed an iterated supported-permutation test and reported a
four-class experiment. Here we first obtain a common split of the colors
at each pair of poles. We then group outside vertices by the two splits
they use and impose compatibility between all groups of positive mass.

A *twin class* has monochromatic internal edges, and each outside vertex
sends just one color into it. That color can depend on the outside vertex.
The two vertices on the small side of a $K_{2,4}$ are its *poles*,
and the other four are its *columns*. We require all eight cross edges
to have different colors.

**Theorem.** Let $d$ tend to infinity through even positive integers.
In an eight-coloring of $K_{8d+1}$ let every vertex have degree $d$ in
each color. Suppose changing $o(d^2)$ edges produces two disjoint twin
classes of size $d+o(d)$ each. Then the original coloring contains
$\Omega(d^6)$ rainbow copies of $K_{2,4}$.

In particular, this holds if $o(d^2)$ changes give a partition into
**at most fourteen** twin classes of arbitrary sizes. The argument
does not establish the unrestricted eight-color assertion.

## A split of the colors

Let $M$ be an eight-by-eight doubly stochastic matrix with zero diagonal.
On its index set draw an undirected edge $uv$ if $M_{uv}>0$ or $M_{vu}>0$.
Suppose this graph has no perfect matching.

**Lemma.** Some three-element set $T$ has no edges to its complement.
Every positive entry belongs to a permutation of positive entries
preserving this same split.

**Proof.** The positive entries contain a permutation by Hall's theorem,
since each row and column has sum one. Every positive entry occurs in some
such permutation. Indeed, subtract the smallest entry on a supported
permutation from all its entries and repeat on the residual matrix.
The row and column sums stay equal and at least one entry disappears at
each step, so the procedure ends at the zero matrix.

Take one such permutation. It has no fixed points. If all cycles were
even, alternate edges would give a perfect matching. The only remaining
cycle lengths are $3+5$ and $3+3+2$. In the first case any edge between
the cycles gives a perfect matching by pairing the remaining vertices
along the two paths. In the second case there is likewise no edge between
the triangles. If each triangle has a neighbor among the two vertices
of the 2-cycle, the two triangles cannot use distinct neighbors, since
that would give a perfect matching. Thus both could only touch the same
vertex of the 2-cycle. The other vertex would then have just that vertex
as neighbor, forcing both directed entries between them to equal one,
which excludes either triangle touching them. So some triangle is isolated
from the rest. In both cases every supported permutation respects the
resulting split. $\square$

## The two full classes

Suppose along a subsequence there are $o(d^6)$ rainbow copies. One changed
edge affects $O(d^4)$ possible copies. Work henceforth in the changed
graph, which still has $o(d^6)$ copies. The sum of absolute deviations of
all color degrees from $d$ is $o(d^2)$.

Use colors $`C=\{0,\ldots,7\}`$. Write $V_0,V_1$ for the two full classes
and $L$ for their symmetric color table, using internal colors on its
diagonal. Let $L_i$ denote row $i$ and $R(p)$ the colors absent from a
word $p$. Each outside vertex has a word $a=(a_0,a_1)$ giving its colors
to the two classes. Pass to a subsequence fixing $L$ and giving limits
to the numbers of vertices of each word divided by $d$. Let $A$ be the
set of words with positive limit.

* Each $L_i$ and each $a\in A$ is injective, since any repetition
  would give a degree of at least $2d-o(d)$ at $\Omega(d)$ vertices.
* For every $a\in A$ we have $a_i\in R(L_i)$. A color already supplied
  by a full class cannot also receive $\Omega(d)$ incidences per vertex
  of $V_i$ from that word. For each $r\in R(L_i)$ the outside vertices
  with letter $r$ at $i$ number $d+o(d)$. Indeed each color degree
  is identical throughout $V_i$, hence is $d+o(d)$ by the error bound.

For the poles in $V_0,V_1$ form a matrix by placing weight one at
$(L_{0j},L_{1j})$ for each $j=0,1$ and the limiting mass of each
$a\in A$ at $(a_0,a_1)$. This matrix is doubly stochastic by the
preceding properties. Its diagonal is zero by symmetry and injectivity.
A perfect matching in the undirected support would give $\Omega(d^6)$
copies, choosing both poles and a column for each matched pair from
its corresponding full class or outside word. Each choice has
$\Omega(d)$ possibilities even excluding previously chosen vertices.
Thus the lemma supplies one split $T$ for the whole matrix.

For two injective words $p,q$ differing in each position, a *completion*
is a bijection from $R(p)$ to $R(q)$, written as six ordered pairs.
Together with $p_j\mapsto q_j$ it gives a permutation of $C$. We use
only completions giving a fixed-point-free permutation that preserves
the specified triple. Equivalently, that triple is a 3-cycle. The
lemma shows that $A$ is a nonempty union of completions for $L_0,L_1$
with the same $T$. Indeed the two prescribed entries of weight one are
forced in every supported permutation.

## One vertex must support all its columns

For an outside vertex $x$, let $h_i(x)$ count outside vertices $z\ne x$
whose edge to $x$ has the same color as their edges to $V_i$. Then
$\sum_x h_i(x)=o(d^2)$. Indeed, each $z$ already sends that color to
$|V_i|=d+o(d)$ vertices, so its contribution is at most its absolute
degree error in that color plus $\bigl|d-|V_i|\bigr|$.

We may restrict attention to typical outside vertices $x$ whose word
belongs to $A$, with total absolute color-degree error $o(d)$, both
$h_i(x)=o(d)$ and only $o(d^5)$ rainbow copies with $x$ as a pole.
These bounds hold uniformly after discarding $o(d)$ vertices. To see
this, divide the error and the two counts $h_i(x)$ by $d$ and the
copy count by $d^5$. The sum of these normalized quantities over
all outside vertices is $o(d)$. Discard vertices where their sum
exceeds a threshold tending to zero sufficiently slowly, and discard
the words outside $A$.

For a typical $x$ of word $a$ and each $i=0,1$, consider the matrix
$M_i(x)$ counting columns $z\ne x$, divided by $d$. The first color is
$L_{ij}$ for $z\in V_j$, or $b_i$ for an outside vertex $z$ of word
$b$. The second color is the color of $xz$. A pole later chosen in
$V_i$ costs at most one column.

Along any sequence of typical vertices take a subsequence on which
the word is fixed and **both** matrices converge. Their limits are
doubly stochastic by the color degrees in $V_i$ and at $x$. Each
contains weight one at both $(L_{ij},a_j)$, off the diagonal since
$L_{ij}=L_{ji}\ne a_j$. The outside contribution to the diagonal has
total weight $h_i(x)/d=o(1)$.

Neither limiting support has a perfect matching. Otherwise, each of
four matched pairs supplies $\Omega(d)$ columns for that same $x$.
Choosing an arbitrary second pole in $V_i$ and distinct columns would
give $\Omega(d^5)$ copies with pole $x$, a contradiction.

For every typical $x$ and each $i$ choose a triple $S_i(x)$ minimizing
the total weight of $M_i(x)$ crossing its split in either direction.
The minimum is $o(1)$ uniformly. Otherwise a sequence with minimum
bounded below would have a limiting matrix contradicting the lemma.
In particular $S_i(x)$ respects the prescribed pairs $(L_{ij},a_j)$
for large $d$. Both splits apply at the same vertex. This step avoids
combining columns that may occur at different vertices of one word.

## Positive profiles

Group the typical vertices by profile $P=(a,S_0,S_1)$. Pass to one
further subsequence giving limits to all profile sizes divided by $d$
and all ordered edge counts between profiles in each color divided by
$d^2$. There are finitely many of these limits. Use only profiles of
positive mass $w_P$. Their words are precisely $A$.

For profiles $P$ of word $a$ and $Q$ of word $b$, let $e(P,Q,c)$ be
the limiting ordered edge mass in color $c$. The following properties
hold.

1. For **every** pair $P,Q$, including $P=Q$, the sum over colors is
   $w_Pw_Q>0$, as omission of the diagonal costs $O(d)$ ordered pairs.
   Also $e(P,Q,c)=e(Q,P,c)$.
2. A positive $e(P,Q,c)$ requires $c\in R(a)\cap R(b)$, since each
   letter of either word already receives $d+o(d)$ edges at its
   endpoint from a full class. For each $i$, the pair $(b_i,c)$ must
   respect $S_i$ of $P$, since crossing incidences total $o(d^2)$.
   The analogous condition holds at $Q$.
3. For each $P$ and $i$, average $M_i(x)$ over vertices of $P$ and
   take its limit. This gives a doubly stochastic matrix with the
   prescribed entries $(L_{ij},a_j)$ of weight one. Its remaining
   entries sum $e(P,Q,c)/w_P$ at cells $(b_i,c)$ over profiles $Q$
   of word $b$. Omitted vertices of total size $o(d)$ contribute
   zero in the limit. The matrix has zero diagonal and respects
   $S_i$ of $P$. By the permutation decomposition in the lemma,
   every positive remaining cell extends to a completion for $L_i,a$
   respecting $S_i$ and using only positive remaining cells. This
   assertion only needs the split already obtained at individual
   vertices.
4. Every color in $R(a)$ occurs on some positive edge mass out of
   $P$, by the column sums in property 3.

## Finite exhaustion

Run `python3 two_full.py` using [the standard-library checker](two_full.py).
Here is the complete enumeration.

**Normalization.** Name the first row $01$. Symmetry and injectivity
give second row $10$ or, on renaming an unused color, $12$. With row
$10$ the prescribed 2-cycle cannot meet the invariant triple $T$, so
take $`T=\{2,3,4\}`$. With row $12$ the prescribed path $0\to1\to2$ is
either inside $T$ or outside it. Thus we can take $`T=\{0,1,2\}`$ or
$`T=\{5,6,7\}`$. Only colors absent from the table were renamed.

**Word sets.** For any prescribed pair of rows, `groups` tries all
$6!$ bijections of the missing sets. It skips fixed points and groups
the rest by every 3-cycle, detected once at its smallest element.
For the two full rows and the chosen $T$, start with the empty set
and for each completion adjoin its union with every set so far.
Remove the empty set at the end. This enumerates every possible $A$.
All resulting sets are checked.

**Profiles.** For each $a\in A$ take all pairs of triples available
for $L_0,a$ and $L_1,a$. For each resulting profile $P$ and word
$b\in A$, start a list $D(P,b)$ of possible colors to that word.
Use colors in $R(a)\cap R(b)$ such that $(b_i,c)$ occurs in a
completion in the specified group for both $i$.

First require for each word $a$ some profile of word $a$ with nonempty
lists to every word in $A$. Call such a word set $A$ covered. Iterate
the following deletions on the covered sets.

* Remove a profile if any list is empty, including the list to its
  own word. Reject $A$ if a word lacks profiles.
* Delete $c$ from $D(P,b)$ if no remaining profile $Q$ of word $b$
  has $c\in D(Q,a)$.
* For $P$ and $i$, form the available cells $(b_i,c)$ from all
  $c\in D(P,b)$. Delete $c$ from $D(P,b)$ if for either $i$ its
  cell belongs to no completion in the specified group using only
  those available cells.

By properties 1–3 none of these rules can remove the first positive
profile or the first color of a positive edge mass. The lists only
shrink, so the iteration stops.

**Simultaneous choices.** Call profiles $P,Q$ compatible when
$D(P,b)\cap D(Q,a)$ is nonempty. Choose one profile per word, trying
every option compatible with all earlier choices. The two sides of
an edge must agree on its color, so positive profiles are pairwise
compatible. For every completed selection $K$ the checker verifies
that the profiles compatible with **every** member of $K$ are exactly
$K$ itself. Thus if its members were positive, no other profile could
be positive. For each completed selection and each of
its members $P$ of word $a$, the checker finds exactly five colors in
the union of $D(P,b)\cap D(Q,a)$ over all members $Q$ of word $b$
in the selection, with $b$ ranging over $A$. This contradicts the
requirement that $P$ see all six colors in $R(a)$ from property 4.

| Rows | Triple | Completions | Word sets | Covered | After deletion | Selections | Five colors |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 01, 10 | 234 | 4 | 9 | 9 | 4 | 12 | 72 |
| 01, 12 | 012 | 44 | 64,515 | 12,510 | 24 | 0 | 0 |
| 01, 12 | 567 | 6 | 21 | 19 | 0 | 0 | 0 |

The last column counts profiles with multiplicity across selections.
No selection survives all tests. This proves the theorem.

For the partition consequence, pass to a subsequence fixing its table
and all limiting class sizes divided by $d$. In the row of any
positive-size class, the weights grouped by each of the eight colors
sum to one, by the degree-error estimate. The internal color loses
only one neighbor per vertex. With at most fourteen positive weights,
at least two of the eight groups are singletons after zero weights
are removed. Each such singleton has weight one. Those two classes
satisfy the theorem.

## Why testing only one full class has a limit

Consider the following symmetric Latin square as a limiting table with
unit weight on each row. Number rows and columns from zero.

```text
0 1 2 3 4 5 6 7
1 0 3 4 2 6 7 5
2 3 0 5 7 1 4 6
3 4 5 0 6 7 1 2
4 2 7 6 0 3 5 1
5 6 1 7 3 0 2 4
6 7 4 1 5 2 0 3
7 5 6 2 1 4 3 0
```

Every other row compared with row 0 gives a permutation of cycle
type $2+3+3$. Thus all those pairs admit the required split and
have no perfect matching. But rows 1 and 2 at columns $0,1,6,7$
give the pairs $(1,2),(0,3),(7,4),(5,6)$, a perfect matching.
This example only shows a limitation of tests using a single
distinguished row. The eight-color question without the twin-class hypothesis remains open here.
