# No split within a minimal side holding two marks

Assume a minimum-order failure $K$ of the matching assertion in
[issue 502](https://github.com/1337isnot1337/solved-conjectures/issues/502).
From the one-mark argument every cyclic four-edge cut misses the
three marks and separates one of them from the other two. A path,
cycle or system of paths in a piece must meet every edge of the
piece and contain its internal marks.

**Theorem.** If $K$ has cyclic four-edge cuts, let $B$ be a side
inclusion-minimal among all sides containing two marks. Then $B$
has at least eight vertices. Its four ports are independent. No
two edges in $B$ separate the ports into pairs.

## Two small types

For any side with one mark use the one-mark theorem. The only
possibilities with just one pairing through the mark are a square
and two vertices joined by the mark and two paths of length three.
Call these the exceptional pieces. Label their ports $a,b,c,d$.
In the square put them in cyclic order with $ab$ marked. In the
other type write the two longer paths as $u,a,b,v$ and $u,c,d,v$,
with $uv$ marked. The unique pairing in each is $ab,cd$.

In either type $ad,bc$ admit full paths, visiting every port. In
the square these are the long ways round. In the other type use
$a,b,v,u,c,d$ and $b,a,u,v,d,c$. In the square $ac,bd$ admit
paths through $b,a$ respectively. In the other type each of
$ac,bd$ can visit either of the remaining ports separately.
For $ac$ use $a,b,v,u,c$ or $a,u,v,d,c$, and for $bd$ use
$b,a,u,v,d$ or $b,v,u,c,d$. Thus every pair across the grouping
$ab,cd$ is possible, and the full options include a bijection
between these two groups.

The side $B$ cannot itself be a square. If it were, its two marks
would be opposite edges. They give a pairing. Any different pairing
on the other side would finish a cycle, so that side is exceptional
with exactly the same pairing. Join the endpoints of an unmarked
square edge by the long way round through both marks. The other
side supplies a path between these ports, since they are across its
unique pairing. All links are covered since the square is full.

## A ring of three pieces

Suppose a split exists, that is, two edges of $B$ separate its
ports into pairs. Its two parts both have intrinsic boundary four,
as in the unmarked-side proof. At least one has order at least
four. Each part of order at least four is a cyclic four-edge cut
side, so it has a mark and its boundary is unmarked. Every splitting
edge thus misses the marks. Neither part can contain two marks by
the choice of $B$. Hence the three pieces, including $K-B$, have
one mark each and are joined cyclically by two links between each
two pieces. A two-vertex piece, if present, is the edge between them
and is marked. It has one link to each neighbour at each of its
vertices.

First assume all three pieces have order at least four. The two
neighbours divide the ports of each piece into two groups. A
pairing across joins each port to one in the other group. A
pairing within joins the ports of each group to each other.
Every piece has at least one pairing.

With one pairing within and two pairings across, all six links
give a single cycle. Thus if precisely one piece lacks a pairing
across we are done. If at least two lack a pairing across, those
two are exceptional with their unique pairings within. Use a
path across the third piece visiting both ports of its group facing
the second piece, by statement 2 for one marked edge in the
unmarked-side proof. Use a full path across the first exceptional
piece meeting the link chosen by the third piece. The second
exceptional piece can join any two prescribed ports across. The
three paths give a cycle, with the unused links covered by the
first and third pieces.

Suppose now that all three allow a pairing across. If any allows
one within we are done. If two different pairings across are
possible at one piece we are also done. Following the two strands
round the ring gives a permutation of two points, and changing
that pairing changes the permutation. Use the transposition to
give a single cycle. Thus all three pieces must be exceptional with
fixed pairings across.

Omit both links at any one interface. At the two pieces incident
with it join their pairs of ports facing the third piece. There
use the pairing across. This gives a cycle if the two omitted
links are covered. The paths in the small types above show that
each end can cover at least one of the two. If one end can choose
either port to visit we can cover both. Thus failure at this
interface requires both pieces to be squares with opposite ports
in each group, and the two ports touched by the internal marks at
the omitted interface must be joined to each other. Indeed in
such a square joining the two ports of one group through the mark
visits the marked port of the opposite group.

If this happens at every interface, use at each interface the
link between the two ports not touched by the marks. In each
square these two unmarked ports are adjacent. Join them by the
long way around, covering the whole square and using the mark.
This also gives a cycle.

## One piece of order two

Write $L,R$ for the other two pieces, and $p,q$ for their direct
links. A path through the marked two-vertex piece connects either
of its links on $L$ to the link on $R$ at the opposite vertex.
Label the two possible passages $1,2$.

For each of $L,R$ make a table with rows $p,q$ and columns $1,2$.
An entry is available when the piece admits a path from the row
link to its link for the indicated passage, through its own mark.
Call it strong when it can visit the other row link end as well.
Each table has at least two strong entries. For a piece of order
at least six this follows from the two-required-visits result in
the one-mark theorem. With one row link end as the intermediate
port there are at least two endpoint pairs, at most one not involving
the other row link. This gives a strong entry in each row. On
a square the assertion follows from the paths given above. Indeed
a square also has a full path for $cd$. At least two of the
available entries are strong for each grouping.

A common available entry which is strong on at least one side
gives a cycle using that row link and the specified passage.
The unused direct link is covered by the strong entry, and both
vertices in the small piece are visited. Thus the strong entries
of either table must be missing in the other. Since there are at
least two strong entries in each table, both have exactly two
available entries, both strong, and the available sets are
complementary. Neither piece can be a square since a square allows
at least three of the four entries.

In each of $L,R$, two endpoint pairs therefore cannot be joined
even by a path with no extra visit specified. The one-mark theorem
supplies at least eight intermediate visits among the six pairs
of ports. Consequently all four remaining pairs admit either
intermediate visit. In particular $L$ admits a path between $p,q$.
Also $R$ admits a pairing across, since an exceptional piece with
pairing within allows all four entries. Use that pairing, the path
in $L$ and the whole two-vertex edge between its two links to $R$.
The two links from the small piece to $L$ are covered on the
small piece. This finishes the contradiction.

Finally if any two ports of $B$ were adjacent they would give a
split upon deleting their other two incident edges. Thus the ports
are independent and require at least three other vertices to supply
their eight incidences. The order is even, so it is at least eight.
