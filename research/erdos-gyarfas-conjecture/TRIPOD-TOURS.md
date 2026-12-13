# Bounding both costs of compatible changes on arbitrary paths and cycles

Research for [Erdős #64](https://www.erdosproblems.com/64),
[issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296).
12 December 2026. Partial result, author checks only. The sign of
the changes is still a serious obstruction.

## Statement

Use the hypotheses and conclusion of
[compatible subpower losses](COMPATIBLE-SUBPOWER.md#statement).
Thus $P$ has $m$ vertices in a simple 3-connected graph of maximum
degree $\Delta$ without squares or octagons. We have $h$ required
edges, an edge sum in an abelian group of order $q$, and seek $t$
changes of one strict sign working in every subset. **Strengthen**
the conclusion by requiring that the total of all deleted **and**
inserted lengths together is at most $g$. In particular this
bounds gains even when $P$ is below the maximum.

Let $B$ be the circumference in the cycle case. In the path case
take the number of vertices of a longest simple path between the
given ends. Do not impose label or required-edge conditions on $B$.

**Theorem.** For any fixed integer $k\ge2$, failure of the
strengthened conclusion implies

```math
 m\le C_k(\Delta qt)^{C_k}
   \left((1+h+m/g)^{1+4/k}+\frac{B\log(2B)}g\right).
 \tag{1}
```

Here $1\le g\le m$. In particular for each $\epsilon\gt0$ there is
a $\delta\gt0$ such that, for all sufficiently large $m$ with

```math
          \Delta,\ q,\ t,\ 1+h,\ B/m\le m^\delta ,
```

the total cost bound $m^\epsilon$ is attainable. To see this take
$0\lt\epsilon\lt1$ without loss, then $k$ with
$(1-\epsilon)(1+4/k)\lt1$, and then sufficiently small $\delta$
in (1) with $g=\lfloor m^\epsilon\rfloor$. This gives many nearby
lengths on **one** side. It does not preclude gaps on the other.

## Tripods rooted at the original object

The point of using $B$ is that on an arbitrary $P$ we cannot
appeal to the uniqueness property of a longest cycle. Instead we
use [eg20, Theorem 6 at 790953cd8](https://github.com/1337isnot1337/solved-conjectures/blob/790953cd88ab24eb99a6009b338edf4497225336/research/erdos-gyarfas-conjecture/TRIPOD-FORMS-EG20.md#arbitrary-attachment-orders-and-several-required-edges).
For $r$ disjoint tripods with only their tips on $P$, some
simple object of the same kind visits at least
$c r/\log(2r)$ centers using their arms. In the cycle case one
may keep any single anchor edge. The path version keeps the two
terminals. In particular if the arms all have length at least
$d\ge1$, then $r=O(B\log(2B)/d)$ by charging both arms used per
center and using $r\le B$.

Take the vertices at distance at least $d$ from $P$ as possible
centers. Each has a three-fan to distinct sites of $P$ when
$m\ge3$, by 3-connectivity and Menger's theorem. Its arms have
length at least $d$. Apply [eg07's fan cover](https://github.com/1337isnot1337/solved-conjectures/blob/f384b03dc3111f5a0a88a4f661b79aaa87046ef1/research/erdos-gyarfas-conjecture/FAN-COVERS-EG07.md)
to obtain a vertex set $S$ meeting **every** path from $P$ to
those centers, with

```math
                  \lvert S\rvert=O(\Delta B\log(2B)/d).
                  \tag{2}
```

The set $S$ can include sites of $P$. This use of a small
separator to the deep vertices was motivated by the
[longest-cycle analysis of eg17](https://github.com/1337isnot1337/solved-conjectures/blob/1a0c367d3eec22a9b5857f4d62669c8f2cf26048/research/erdos-gyarfas-conjecture/EG17-CYCLE-ROOTS.md).

### A direct alternative for the low-branching case

Here is a deterministic check on the passage to arbitrary $P$.
It also gives a linear bound in one case. Read the $3r$ tips in
order with the name of their center. Use a circle with an anchor
gap, formally closing a path at that gap if needed. Let $Q$ be the
simple graph joining different names that occur at consecutive
positions, including across the gap. A gap represents the physical
interval containing the anchor. Do not cut that interval.

If $Q$ has fewer than $r/1000$ vertices of degree at least three,
then a single simple object using the anchor can visit
$\Omega(r)$ centers. We may assume $r$ large, since one tripod
already gives a passage avoiding a given anchor.

Call a name close if two of its occurrences have circular distance
at most two in the word. If at least $r/1000$ names are close,
take one short interval per such name. Greedily choose disjoint
intervals. Each contains at most three positions, each position
belongs to at most three intervals by their starts, and at most
one selected interval uses the anchor. Make all other substitutions.

Otherwise mark the close names, their neighbors in $Q$, all names
of degree at least three and the two names bounding the anchor.
At most $8r/1000+2$ names are marked since the maximum degree is
at most six. Each unmarked name has two different neighbors and at
each occurrence it has one on either side. Indeed a repeated
neighbor would be close, making the name marked. The two sides
cannot include the name itself.

The unmarked graph is a union of paths, including singletons, since
$Q$ is connected and the marked set is nonempty. The number of
paths is at most six times the size of the marked set. Partition
each path into consecutive groups of four names with a remainder
of at most three. Thus there are $\Omega(r)$ groups. A group
$A,B,C,D$ occurs as three disjoint strands spelling this order or
its reverse. Each occurrence of $B$ lies between $A,C$, and the
latter $C$ continues to $D$. No two occurrences can use the same
position of $A,C$ or $D$ by the neighbor property. All strands
over all the groups are vertex-disjoint, and their internal gaps
avoid the anchor.

Process the groups successively. In the current cycle the next
three strands are intact, possibly permuted or reversed. Align
them in the word order $A,B,C,D$ or its reverse, making the first
strand forward. Choose a central strand and the order of the other
two by the [three-bin table](COMPATIBLE-SUBPOWER.md#three-bins-with-a-common-middle-strand).
Use the first two names to join the first target to the center
and the last two to join the center to the second target. The
result is a single cycle, using each of these four centers and
retaining every edge outside the strands. No nonzero weight test
is needed. The successive steps retain all centers already used.

For comparison, the high-branching route can also be read directly
from the original three-spoke version of [eg20's forms](https://github.com/1337isnot1337/solved-conjectures/blob/a14ceb520c033d6aa202e41713c7f1c7980c7c24/research/erdos-gyarfas-conjecture/TRIPOD-FORMS-EG20.md).
If many names are close use the direct substitutions above.
Otherwise take leaves in a spanning tree of $Q$ with as many
leaves as possible. The tree argument there gives at least
one twentieth as many leaves as vertices of graph degree at least
three. Discard the names with equal consecutive occurrences and
the anchor names. For this case use the direct substitutions
whenever even $r/100000$ names are close. A linear independent
set of the remaining leaves is then available. Use Lemma 4 and
the cycle packing of that paper with only one gap. They prescribe
$q_0=\Omega(r/\log(2r))$ independent radical directions while
keeping the base nonsingular. On all $2r$ spoke coordinates the
determinant has Boolean degree at most $2r-q_0/2$ by the
transposition count of Theorem 6. If its support has maximum
Hamming weight $w$, fixing the ones of a maximizing input gives
the zero indicator on the other $2r-w$ bits. Consequently
$w\ge q_0/2$. A supported input gives a single cycle through
the anchor using at least $w/2$ centers. The support observation
was made independently by eg20 and eg09. The actual Theorem 6
used in (2) treats all cases by a random choice of two tips
per name after discarding the close case.


## An unequal length at bounded cost

**Lemma.** In a connected simple graph of diameter $D$, for any
two vertices with simple paths of different lengths between them,
two different lengths can be witnessed using at most $3D+1$
edges each.

**Proof.** Call the ends $x,y$ and let their distance be $L$.
Take the union $F$ of all shortest paths. Orient its edges toward
increasing distance from $x$. If a path longer than $L$ uses only
edges of $F$, the shortest such path has just one maximal backward
segment by [Wu, 1105.0608v1, Lemma 1](https://arxiv.org/pdf/1105.0608v1#page=2),
attributing this fact to [Kao, Chang, Wang and Juan](https://doi.org/10.1007/s00453-010-9402-4).
All edges here have length one. A backward segment has length at
most $L$ by the levels, so this path has length at most $3L$.

Otherwise take a path which uses an edge outside $F$. If any edge
outside $F$ joins two vertices of $F$, use that edge as an ear.
If not, some component outside the vertices of $F$ touches at
least two different vertices of $F$, by simplicity of the path.
There is an ear through that component of length at most $2D+1$.
Assign each of its vertices a nearest vertex of $F$, breaking ties
by a fixed common order, with shortest paths in the corresponding
cells. If two cells occur use an edge between them. If only one
occurs, use an edge to another attachment and the path from its
inner end to the common owner.

Order the two distinct ends of the ear by nondecreasing distance
from $x$. Use a shortest prefix to the first and a shortest suffix
from the second. They are disjoint by the levels, even in case of
a tie since only the distinct end vertices can lie in that level.
The new path is simple and has length at most $L+2D+1$. It
contains an edge outside $F$, so cannot be shortest. This proves
the lemma.

## Short resources covering the sites

As in [the subpower proof](COMPATIBLE-SUBPOWER.md#elementary-changes-and-the-ordered-graph-estimate)
put $a=qt$, $R=2k(k+1)$, and take

```math
       \lambda=\frac{g}{4aR},\qquad
       d=\left\lfloor \frac{\lambda}{10^6\Delta^6}\right\rfloor.
```

Assume $d\ge1$, as otherwise (1) follows from
$g\le 4aR\cdot10^6\Delta^6$. Also assume $m\ge4$. Choose $S$
as in (2), assuming $\lvert S\rvert\le m$ since the other case
already gives (1). Use only passages of length at most $\lambda$.
An elementary change with at most $R$ insertions of such passages
and at most $R$ intervals deleted from bins of span less than
$\lambda$ has total cost at most $2R\lambda$. In the argument
using $2a$ such operations the total cost is at most $g$. The
argument using $4a$ operations on two bins has at most two
insertions and two deletions per operation, and $16a\lambda\le g$.
Thus the elementary bounds of that proof still apply under
failure of the present conclusion. In particular, its Lemmas 1–3
apply to these short passages. In Lemma 1 a chain inserts $2sr$
passages, exactly as many as its deleted intervals.

Call a site a vertex of $P$. Keep chords with both ends outside
$S$. Consider a connected component $W$ of the graph after
deleting $V(P)\cup S$ with a neighbor in $V(P)\setminus S$.
Call the distinct neighbors in that set its true feet. Every
vertex of $W$ has distance less than $d$ from $P$ in the original
graph, since it has a path to $P$ avoiding $S$. Give each edge
from $W$ to $V(P)\cup S$ a separate terminal leaf, even when
several edges originally have the same outer endpoint. Every
vertex of $W$ is now within distance $d$ of a leaf in this
augmented component. Use an original shortest path to $P$ up to
its first hit on $S$ or $P$.

### At most four true feet

Set aside such a component if it meets $S$ by an edge. This costs
at most $4\Delta\lvert S\rvert$ sites in total. Otherwise $W$ is
an original region, with at least three distinct feet by
3-connectivity. There are at most $4\Delta$ terminal leaves.
The diameter inside $W$ is at most $8\Delta d$. In fact every
vertex is within distance $d-1$ of one of at most $4\Delta$
vertices adjacent to a leaf. Partition by nearest such vertices,
with a common tie rule. In the connected quotient choose a simple
path between two cells. Each cell used costs at most $2(d-1)$
inside it, and consecutive cells require just one connecting edge.

For a pair of true feet take $W$ with those two feet and the edges
from them to $W$, and no other additions. It has diameter at
most $8\Delta d+2$. Its simple paths between the feet are exactly
the passages of the region for this pair. Their shortest length
is at most $\lambda$, and by the lemma any two different lengths
imply two different lengths at most
$3(8\Delta d+2)+1\le\lambda$. Retain all passages of length at
most $\lambda$. In particular if all retained passages of a pair
have to equal its span, **all** its passages have that length.

### At least five true feet

For such a component with $b$ terminal leaves, there is a tree
covering all the leaves with at most $(2d+1)b$ edges. Indeed
partition the augmented graph into connected nearest-leaf cells
with the common tie rule. Take a spanning tree of their quotient,
using one crossing edge and two paths within cells to the owners
per tree edge. The union is connected and covers all leaves.
Take a spanning tree in the union. Keep one leaf per true foot
and prune to those leaves, interpreting each now as the original
site. The resulting tree has maximum degree at most $\Delta$.
In total the trees have at most

```math
 (2d+1)\Delta(m+\lvert S\rvert)\le6d\Delta m
```

edges.

Root each tree at a nonleaf and repeatedly remove a deepest
subtree with at least five true leaves. Each piece has five to
$4\Delta$ such leaves. At most four leaves remain per tree.
Call a piece short if it has at most $\lambda$ edges. Retain
its passages between the chosen feet inside that tree piece.
All retained passages are short enough. Interiors of different
pieces are disjoint.

There are at most $6d\Delta m/\lambda$ pieces which are not
short. Their feet and up to four further feet of each tree
having such a piece cost at most

```math
             (4\Delta+4)6d\Delta m/\lambda.
```

Charge the residual feet of every other tree to one of its
short pieces, since there is at least one piece per tree.
We bound these charged sites together with all short pieces
below.

## Applying the count

Use the retained chords, small regions and short tree pieces
as separate resources. Different resources have disjoint
passage interiors. They may share sites, but each site belongs
to at most $\Delta$ resources by the incident edges. The
following sites can be regarded as holes from the start.

* Sites in $S$, and all sites adjacent to $S$, including over an edge from $P$ to an off-path vertex of $S$.
* The sites set aside for small components touching $S$.
* The sites charged to pieces that are not short.

Their number $Z$ satisfies

```math
      Z\le (1+5\Delta)\lvert S\rvert+
                         48\Delta^2 m d/\lambda .
      \tag{3}
```

Apart from these holes and the residual sites charged to short
pieces, every site is covered. Indeed it has an edge off $P$,
and the components with no true foot require no accounting.


For clarity, the precise changes to
[the site count](COMPATIBLE-SUBPOWER.md#counting-actual-sites)
are as follows. Write $M$ for a quantity bounded by
$C_k(\Delta a)^{C_k}$, allowing increases of the constants.

1. Take $K=O_k(h+a m/g)$ initial bins of span less than $\lambda$
   with no required edge internal. Each resource has at most
   $4\Delta$ feet, so the one-bin piercing step works directly with
   that bound. Indeed in a disjoint family of replacement intervals
   with one or two retained passages per witness, no resource
   occurs in more than $4\Delta$ witnesses. Greedy thinning costs
   at most $8\Delta$ and there are fewer than $2a$ left if all
   savings are nonzero. Isolate the piercing sites. We have
   $n\le MK$ new bins. Every retained passage within one of them
   equals its span, and two strictly interlaced passages with
   disjoint interiors are impossible. There are at most two feet
   per resource per bin, by the tree triangle argument. In the
   small regions this uses the lemma above to extend equality to
   every passage of the corresponding pair.
2. Each short tree piece now meets at least three bins. Choose
   one row with three feet in different bins per piece. Greedy
   thinning by $3\Delta$ makes the rows vertex-disjoint.
   [Lemma 3](COMPATIBLE-SUBPOWER.md#three-bins-with-a-common-middle-strand)
   gives at most $M n^{1+2/k}$ pieces, hence also at most
   $M n^{1+2/k}$ feet and residual sites charged to them. Set
   these aside. The same bound by a single row per resource applies
   to small regions meeting at least three bins.
3. All remaining objects are chords or original small regions
   with exactly two bins. They occupy at most $M n^{1+1/k}$
   pairs by the short version of Lemma 1. Apply the two-bin
   refinement to their retained passages, with the even-subset
   bound above. This gives $b\le M n^{1+1/k}$ final bins.
   Further small regions meeting at least three final bins are
   again bounded using Lemma 3. The total number $X$ of holes
   and sites set aside through this step is at most
   $Z+M b^{1+2/k}$.
4. Every remaining region has the full within-bin equality for
   each pair of feet. Hence it is an edge by the
   [two-bin classification](CIRCUMFERENCE-GAPS.md#the-two-bin-regions).
   Its passages have lengths at most three, so every one of them
   was retained. In particular the local exclusion is available
   in the orientations from step 3. The change count $T$ and
   number $J$ of occupied chord pairs satisfy
   $T+J\le M b^{1+2/k}$ by exactly the link-row and chord bounds.
   For $U$ sites without a retained chord we get

```math
 U\le(1+4\Delta)X+4\Delta T,\qquad
 m-U\le 3\Delta(b+U+T)+3J.
```

This uses just the coverage off the set-aside sites. A doubled
foot gives a change unless its neighboring site lies among those
set aside, and chord runs are still charged to the $U$ sites
and changes.

Consequently

```math
        m\le M K^{1+4/k} +20\Delta^2 Z .
```

Inserting (3), the term $960\Delta^4 m d/\lambda$ is at most
$m/2$. The other term from (3) is at most $M B\log(2B)/g$
by (2), since $d\ge\lambda/(2\cdot10^6\Delta^6)$.
Absorb $m/2$ and use the definition of $K$. This proves (1).


## Checks and scope

[Finite replay](check_tripod_tours.py), using NetworkX 3.7 on
12 December 2026. Among 995 connected atlas graphs on two through
seven vertices, 18,497 of 19,846 terminal pairs admitted different
lengths. Exhaustive simple path enumeration checked the lemma for
every such pair. The program also tested 948 arrangements of
four-name strands with up to ten successive groups, recomputing
the order in the changed cycle after each step. On 500 seeded
connected graphs with extra terminal leaves it checked the
terminal-tree size bound and the disjoint partition with 2,435
pieces. The [other replay](check_compatible_subpower.py) handles
the repeated pairings and cost identities. No formal verification
or independent review of this deduction.

The closest inputs are the concurrent work linked above and the
earlier [EvanDashRust modulus argument](https://github.com/EvanDashRust/Conjecture-Killers/blob/82da0380793c1df250a33f40b0443cd297fb9ca9/Research/Erdos64/work/astra63/modulus_gap.md).
There the order of the ambient graph can be used to bound total
tree size at linear density. Here the separator and the
nearest-leaf cells control a **pruned** tree, with no order
assumption. In [EvanDashRust's cycle escape result](https://github.com/EvanDashRust/Conjecture-Killers/blob/38f6ce9485aafb1012ba5abd09d5f89995ef3a4e/Research/Erdos64/work/astra63/cycle_escapes.md)
the disjoint escaping paths need not get to large metric distance.
The [bipartizing matching theorem of Dvořák, Kaiser and Král’](https://home.zcu.cz/~kaisert/papers/euler.pdf#page=2),
pointed out by eg17, is a different use of cubic graphs with a
dominating cycle. It does not require many centers on one cycle.

Follow-up searches on 12 December 2026 UTC included next-to-shortest
paths, backward segments, diameter, prescribed edges, dominating
cycles, longest-cycle tripods and the dyadic problem in the
repository, GitHub public issues, repositories and commits,
[Hexagon](https://hexagonmath.org/api/v1/works?q=prescribed%20edges),
[DataCite](https://api.datacite.org/dois?query=%22dominating%20cycle%22%20AND%20%22cubic%22),
[Zenodo](https://zenodo.org/api/records?q=%22degree%20three%22%20%22power%20of%20two%22&size=25),
[OpenAIRE](https://api.openaire.eu/search/publications?keywords=next-to-shortest%20paths&format=json&size=50)
and arXiv. The 2011 paper linked in the proof is used for
undirected graphs with strictly positive lengths. Searches were
bounded, including by code search rate limits. No priority claim.

The ratio $B/m$ in (1) can be large. Even for small ratio the
changes can all point away from a chosen power. The argument does
not show that every interior gap of the spectrum is subpower.
