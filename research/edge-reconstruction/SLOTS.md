# Private neighbors of the alternating path

[ProofAtlas 407](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w045049-edge-reconstruction-conjecture)
· [Issue 2444](https://github.com/1337isnot1337/solved-conjectures/issues/2444)
· [Notation and dichotomy](CORE.md)

Here we analyze the option $q=0$ in a hypothetical equal-deck pair.
This means that every vertex with a low neighbor has exactly $d$
nonlow neighbors. The condition holds in both types. By the
[dichotomy](CORE.md) we have a four-vertex set $U$ on which
all path orders occur with signs given by parity, the exterior fixed.
Each vertex of $U$ has $d-1$ external neighbors.

**Conclusion.** In some labelled copy there is a set $V$ of size
$k=4$ or $5$ inducing a four-vertex path, with a universal fifth
vertex in the second case. All orders of these positions occur,
changing type on odd permutations. Outside $V$ each position has
exactly $p=d+3-k$ private neighbors, all of degree $d+1$, with
$p\ge1$. Together these $kp$ neighbors and the low vertices
outside $V$ form an independent set $R$. For any one position we can make
all $p$ of its current private neighbors low simultaneously by
changing just its external attachments. In particular
$|L|\ge p+2$.

## The possible fifth vertex

Consider a vertex outside $U$ adjacent to at least one position.
Its degree $d+t$ is fixed and $t>0$. Its number of low neighbors
is always either zero or $t$. Any pair in $U$ can be the low
endpoints. A vertex seeing two or three positions would therefore
have two different positive counts, which is impossible. One
seeing just one position has counts zero and one, so $t=1$.
One seeing all four has $t\ge2$ and belongs to $T$.

If there is a vertex $x$ seeing all four, reduce its low neighbors
to just the two path endpoints. At each step move a low attachment
outside $U$ by the [move rule](CORE.md#what-stays-fixed-in-a-move).
The receiver has current degree at least $d+2$, so it lies outside
$U$. The four-path rule still applies. In this copy $x$ has
degree $d+2$. Write the path as $abce$.

Delete $ax$. The other completion joins $a$ to a current
degree-$`d+1`$ vertex. If it is outside $U$, the original path
survives with its two middle vertices still single. But $x$
now sees exactly three of the four positions, already excluded.
The only remaining partner is $c$. The result has path $abxe$
and universal vertex $c$. This swaps $x,c$ and reverses type.
Permutations of the path and this swap generate all permutations
of the five positions, since a path position can always be moved
to the third place before an exchange. Every step retains degree
$d+2$ for the universal vertex. No second vertex could have seen
all four path positions initially. It would have belonged to $T$
with at least two low neighbors throughout the preliminary moves,
so [could not be adjacent](README.md#an-edge-in-the-second-layer) to $x$
and would see exactly three positions after the swap.

Take $V=U$ when there is no universal vertex and include $x$
otherwise. In the five-position case, an exterior vertex meeting
two or three positions would meet two or three of some path.
One meeting four or five would be a second universal neighbor for
some path. Thus all external neighbors are private and have
degree $d+1$ by putting their position on the path. Each position
has $p$ of them. If $p=0$, interchanging two path labels extends
to an odd symmetry of the exterior, impossible.

## Cancelling the cycle completion

Put one position first in a path $abce$ and delete its edge $au$
to a private neighbor $u$. Any completion must restore $a$ using
$u$, an exterior low vertex, or the other low endpoint $e$.
The first two options preserve the path. In the second, $u$ has
become low but no longer meets $V$. The receiving vertex was low
and missed $V$, since all external neighbors had degree $d+1$.
Thus in either option a supported completion still satisfies the
four-path rule.

Compare with the same deletion for the path $aecb$. The two
signed equations have exactly the same exterior options. Their
contributions negate one another term by term, including zeros
by applying the path rule in either direction. The last option
in each equation closes the **same** four-cycle, with the same
deleted edge $au$. Adding the equations gives twice the weight
of this cycle completion equal to zero. Consequently there is
always an opposite-type completion replacing $u$ with a previously
unused exterior low vertex. The argument works at any position
by the parity rule, including one initially universal.

## An independent set with prescribed vacancies

Fix the set $R$ from the statement. Vertices of $R$ unused by
the positions are low. No used vertex $u$ can be adjacent to an
unused one, since its position can be made low, giving $u$ two
low neighbors. Nor can used $u,v$ be adjacent. Move the incidence
off $u$ by the cycle cancellation. The switch retains the
alternating configuration, and $v$ would now see the unused $u$.
This proves independence.

To check the permutation rule after a switch when $k=5$, the
universal vertex still has degree $d+2$ and sees the entire path.
The same swap proof applies. Thus one can always return to any
fixed ordering, with the sign changed by its permutation parity.

Keep all positions but one fixed, and vary the $p$ attachments of
this position on the available vertices of $R$. Use the signed
weight of each completion for a fixed order with this position
first. The sum over all extensions of any $p-1$ specified
attachments is zero by the cycle cancellation. If none is
supported the equation holds trivially. Otherwise the other
private neighbors and all unused vertices are exactly those
described above. Indeed every vertex of $R$ has $d$ neighbors
outside $V$, and the number of attachments at each position is
fixed. Summing shows the same vanishing with any smaller number
of prescribed attachments.

For the currently used set $P$ of $p$ attachments, sum the weights
over all sets disjoint from $P$. Inclusion and exclusion leaves
only $(-1)^p$ times the current nonzero weight.
Hence there is a supported completion using none of $P$.
It needs $p$ previously unused vertices in $R$. Exactly two low
vertices lie inside $V$, so $|L|-2\ge p$ as claimed. This proof
does not assert that every arbitrary set of $p$ vertices can
be made low.

These restrictions still allow a large pool of private neighbors.
The case $q>0$ has the separate [symmetry bounds](CORE.md#symmetry-bound).
Written and self-checked on 14 December 2026. No independent
review, priority claim or Lean verification.
