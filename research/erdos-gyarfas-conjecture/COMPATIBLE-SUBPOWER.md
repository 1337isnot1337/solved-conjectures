# Subpower losses with edge labels and protected edges

Partial result for [Erdős #64](https://www.erdosproblems.com/64),
[tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/296),
12 December 2026. Research draft. This is a statement about the
spectrum near a prescribed path or cycle. The step to an exact power
of two remains open.

## Statement

Let $G$ be a finite simple 3-connected graph of maximum degree
$\Delta$ with no 4- or 8-cycle. Let $P$ be **any** simple cycle or
simple path between distinct terminals. Write $m$ for its number
of vertices and $l$ for its length. Require any $h$ edges of $P$ to
be retained. Assign arbitrary labels in a finite abelian group of
order $q$ to the edges of $G$. The sum of edge labels is independent
of direction.

For integers $t\ge1$ and $1\le g\le m$, consider the following
conclusion. There are $t$ changes to $P$, each deleting some of
its edges and inserting some edges outside it. The deleted sets
are pairwise disjoint, the inserted sets are pairwise disjoint and
every subset of the changes, performed by taking the respective
unions, gives a simple object of the same kind, with the same
terminals in the path case, retaining all required edges and the
same total label. Each change has nonzero integer saving, meaning
deleted length minus inserted length. The savings have one sign
and **the total deleted length** is at most $g$.

**Theorem.** For each integer $k\ge2$ there is a constant $C_k$
such that failure of this conclusion implies

```math
       m\le C_k(\Delta q t)^{C_k}
             (1+h+m/g)^{1+4/k}.
       \tag{1}
```

In particular fix any real $\epsilon\gt0$. If
$\Delta,q,t,1+h$ are all at most $m^{\eta}$ for a sufficiently
small $\eta=\eta(\epsilon)\gt0$, we get the conclusion with
$g=\lfloor m^\epsilon\rfloor$ for large $m$ (use $g=m$ if
$\epsilon\gt1$). Indeed take $0\lt\epsilon\lt1$ without loss
of generality, first take $k$ with
$(1-\epsilon)(1+4/k)\lt1$ and then take $\eta$ small in (1).

If $P$ is longest under the constraints, all these savings are
positive. For example use the cyclic group of order $q$ and label
every edge by one. This gives $t$ compatible shortenings preserving
length modulo $q$, of total size at most $g$. For arbitrary $P$,
increases in length can be large. In either case the prefix sums
give $t$ distinct other lengths.

## Inputs and outline

Use the [compatible residue argument](CIRCUMFERENCE-RESIDUES.md)
and the [classification of two-bin regions](CIRCUMFERENCE-GAPS.md#the-two-bin-regions).
These build on [EvanDashRust's fixed-modulus argument](https://github.com/EvanDashRust/Conjecture-Killers/blob/82da0380793c1df250a33f40b0443cd297fb9ca9/Research/Erdos64/work/astra63/modulus_gap.md)
and [chord count](https://github.com/EvanDashRust/Conjecture-Killers/blob/48ad6f32419996a8e29cbb0af6085706c614ac37/Research/Erdos64/work/astra63/chord_gap.md).

A major input is [eg07's ordered-graph proof, 2dba9332b](https://github.com/1337isnot1337/solved-conjectures/blob/2dba9332b6e55f2ec2a1721164bed997209841c9/research/erdos-gyarfas-conjecture/LAYERED-PATHS-EG07.md).
We use its separated layers, trimming, projection of heavy labels to
tuples, Hamiltonian cycle of ports and four-point identity. We change
the ordering of the copies to give a **repeatable** operation.
The order matters for retaining the label. Separately, on three
bins two successive pairs of passages give the earlier idempotent
pairing even if there is no single region meeting all three bins.
Splitting at equal counts of such opportunities lets us apply the
ordered-graph estimate a second time.

In parallel eg17 obtained the crossing obstruction for heavy pairs
of arbitrary cost at a longest object. Eg07 is treating unlabelled
top gaps by combining crossing, sparse support and the two-bin
count. The argument here does not use a bound on crossings of heavy
pairs. It allows arbitrary starting length and requires changes
which work in combination.

## Elementary changes and the ordered-graph estimate

Suppose the conclusion fails. Put $a=qt$ and $R=2k(k+1)$. Divide
$P$ into consecutive nonempty bins of span strictly less than
$g/(4aR)$ with no required edge internal. Use $K=O_k(h+a m/g)$
bins, by first taking groups of $\lceil g/(4aR)\rceil$ sites and
then splitting at required edges. For a cycle start at some cut.
All subsequent partitions are refinements.

We cannot have $2a$ elementary changes of nonzero saving, with
disjoint deletions and insertions, usable in **any subset** before
requiring labels, each deleting at most $R$ intervals internal to
bins. Indeed at least $a$ have one sign. Divide them into $t$
batches of $q$. In each batch a nonempty consecutive part has
zero total change of label, by a repetition among the $q+1$
partial sums. Group the changes in each such part. Their total
deletions have length less than $g$. This contradicts failure.
The same argument with an extra parity coordinate rules out $4a$
operations supported within two bins with all even subsets usable,
when each deletes just one interval per bin.

Hereafter $M$ denotes a quantity at most
$C_k(\Delta a)^{C_k}$, with the constants allowed to increase a
bounded number of times depending only on $k$.

**Lemma 1.** In any refinement with $n$ bins, take pairwise
vertex-disjoint passages, joining different bins, with interiors
outside $P$. Keep one per unordered bin pair present. There are
at most $M n^{1+1/k}$ of them.

### Through connections from an ordered chain

We detail the modification of the layered proof linked above.
The bins are ordered vertices. Each passage gives a weighted edge
with one contact in the local order at either end. The weights
are lengths. Chords are allowed. We may close a path by a private
connection between its terminals, to be opened again at the end.

In eg07's trimming step for an $s$-edge segment, $2\le s\le k$,
a heavy label provides four paths between the same two vertices,
internally disjoint, in separated layers numbered $0,\ldots,s$.
The comparisons of incoming and outgoing contacts at an interior
vertex are fixed in each layer. Relative vertex orders of the four
paths at each interior layer and relative contact orders at either
end are monotone in a common indexing. This costs a constant
depending only on $k$ by the Ramsey selection in that proof.

Take any two of the four paths. At each used vertex delete the
interval between its two contacts and insert the selected passages.
In an interior layer the two vertices use disjoint intervals.
Keep the intervening portion of $P$. Suppressing that portion
joins an incoming to an outgoing incidence, by the common contact
comparison. On the remaining two ports per layer we therefore get
a cycle $H$ on the $r=s+1$ layers, with one incidence at each port.
Indeed the connections directed from lower to higher layer index
give two paths covering all layers, with common ends and disjoint
interiors, as in [eg07's reduction](https://github.com/1337isnot1337/solved-conjectures/blob/2dba9332b6e55f2ec2a1721164bed997209841c9/research/erdos-gyarfas-conjecture/LAYERED-PATHS-EG07.md#from-paths-to-the-two-cycles).
There is no internal circuit. The same $H$ and port assignments
work for all six choices of the pair of paths.

For each such type orient $H$ cyclically. **Orient the order
separately in each layer** so its incoming port is on the left
and its outgoing port on the right. Consider a chain of $r$ heavy
labels of this type, each strictly after the preceding one in
every such order, using separated intervals within every layer.
Use a pair of paths for each label. Within a layer the intervening
portion of $P$ joins the right port of each copy to the left port
of the next. Traversal from the left of a layer goes through one
edge of $H$ per copy. The resulting correspondence is $H^r$,
the identity on the layers. There is no closed piece since a
traversal advances by one copy each time. Thus the retained parts
of $P$ outside the spans in the layers are reconnected exactly
as before. This works simultaneously for any subset of successive
disjoint chains of length $r$, even when the orientations differ
from the direction along $P$.

Each chain deletes $2sr\le R$ intervals. We may arrange that
its saving is nonzero. Hold all pairs fixed except at the first
label, and let $w_i$ be the sum of the passage lengths on path
$i$ less its interior deleted lengths. Let $d_{ij}$ be the sum
of the two endpoint distances between contacts $i,j$. If all
savings vanish, we have $w_i+w_j+A=d_{ij}$ for all pairs and
one constant $A$. But

```math
             d_{13}+d_{24}-d_{12}-d_{34}=2d_{23}\gt0
```

by monotonicity, whereas the corresponding left sides cancel.
This is eg07's four-point test. Hence a chain of $2ar$ such
labels would contradict the elementary change bound.


### Counting the chains

We recall the quantitative details to make the dependence on $a$
explicit. Work across two disjoint ordered intervals, put
$\alpha=1/k$ and choose subsets $X,Y$ of maximum normalized density

```math
         \mu=\frac{e}{xy^\alpha+yx^\alpha}
```

with sizes $x,y$ and $e$ edges. Assume $e\gt0$. Write
$d_X=e/x$, $d_Y=e/y$, and for $s$ steps alternating between
sides $V_0,\ldots,V_s$ put
$P_s=\lvert V_0\rvert\prod_{i=0}^{s-1}d_{V_i}$.
By [eg07's degree trimming and layer count](https://github.com/1337isnot1337/solved-conjectures/blob/2dba9332b6e55f2ec2a1721164bed997209841c9/research/erdos-gyarfas-conjecture/LAYERED-PATHS-EG07.md#counting-paths)
with $D=8^k$, after degree trimming at least $\rho_k P_k$
paths can be taken in separated layers with fixed comparisons,
where $\rho_k\gt0$ depends only on $k$. Every fixed segment path
at $s$ consecutive steps has at most $D^{k-s}P_k/P_s$ extensions.

Use auxiliary partitions at the $s+1$ positions of a segment into
consecutive groups of ordered vertices. The partitions count walks
only. They do not modify our physical bins. By Lemma 2 of the
same proof the walks whose tuples of group indices lie in any
family missing a prescribed pair pattern are at most
$\delta P_s$. Here a pair pattern specifies strict order in
each coordinate, possibly reversed independently. The numbers
of groups can be taken polynomial in $1/\delta$ for fixed $k$.
Indeed the induction there takes $B$ groups in the last coordinate
with $2D^{s-1}B^{-1/k}\le\delta/2$, and tolerance at the preceding
stage $\delta/(2D\binom B2)$ or smaller by a fixed factor.
The length-zero case costs $O(1/\delta)$ groups. We take
$0\lt\delta\lt1$. If either original side is too small for the
partitions, $\mu\le\min(x,y)^{1-\alpha}$ already suffices for the
claimed bound with the choice below.

Trim segments in increasing length, retaining bounded multiplicity
per actual pair of endpoints at each position. For length one use
simplicity. At length $s$ label a distinct segment path by its
actual endpoints and the auxiliary group indices at the interior
positions. If shorter segments have multiplicity bound $B'$, any
fixed interior vertex belongs to at most $(B')^2$ such paths of a
given label, by splitting there. More than
$R_k(s-1)(B')^2$ paths thus suffice for $R_k$ with disjoint
interiors. Choose $R_k$ for the homogeneous four above and fix
one such four per heavy label. Use their type including the ports
of $H$, from a set of at most $T_k$ types.

For any one type consider the tuples of heavy labels, including
their endpoint group indices. In the strict product order with
the chosen layer orientations there is no chain of $2ar$ tuples.
Indeed strict inequalities separate the four paths of each label
from the four of the next throughout each layer. Thus the preceding
construction would apply. Classify the tuples by the greatest
length of a chain ending there. Each class misses the comparable
pair pattern. Hence we may discard all paths with heavy labels
at a cost of at most $2ar T_k\delta P_s$ segment paths, and
$2ar T_k D^{k-s}\delta P_k$ full paths. Take $\delta=c_k/a$
with $c_k\gt0$ small enough that all stages together lose at most
$\rho_k P_k/2$. The new multiplicity bound is the heavy threshold
times the product of the interior group counts. Thus it remains
polynomial in $a$ for fixed $k$, since only a bounded number of
stages is used.

Consequently $P_k\le M x\lvert V_k\rvert$ starting in $X$.
The definition gives $P_k/(x\lvert V_k\rvert)\ge\mu^k$ as in
eg07's conclusion. This bounds $\mu$ by $M$. Bisect the given
linear order and recurse on both halves. Summing the cross bounds
costs a convergent geometric factor depending only on $k$. This
proves Lemma 1.

## Three bins with a common middle strand

Here the word middle refers to its role in an exchange. The strand
can be anywhere along $P$. Work on three different bins, with a
fixed central bin $V$ and two targets. A row has a choice of two
passages from $V$, one to each target. The two options within a
row may meet each other. Assume the rows are disjoint in their
central spans, in each target's sites and in the interiors of their
passages. A central span is the closed interval covering the two
central contacts, possibly a singleton.

**Lemma 2.** There are fewer than $(12a)^4$ such rows for fixed
central and target bins.

Order by central spans. Twice taking a monotone subsequence gives
at least the fourth root of the number of rows with both target
coordinates monotone. Orient the three bins so those orders
increase. Call the targets $U,W$, with their assignment to be
specified. In six successive rows, take two of the first three
as $UV$ passages and two of the last three as $VW$ passages.
For each pair delete the intervals between its contacts on the
two bins. On the three strands this leaves precisely

```math
          U_L V_L,\qquad W_L U_R,\qquad V_R W_R.
```

Indeed each pair directly connects the two left ends and the two
right ends on its strands. The middle interval on $V$ joins the
two pairs. The subscripts indicate the oriented sides. Concatenating
two copies of this three-strand pairing gives the same pairing and
no extra loop, by following the middle path through the joins.

There is a choice of $U,W$ giving one object in the original
order. Write $A,B,C$ for the bins in that order, reverse all three
oriented lists together if necessary to make $A$ forward, and then
use this table. Each entry is $UVW$, with the central bin given
by the column. The letters in each entry denote bins in the
original order notation.

| Directions of B and C | A | B | C |
| --- | --- | --- | --- |
| ++ | CAB | ABC | BCA |
| +- | BAC | CBA | BCA |
| -+ | BAC | ABC | ACB |
| -- | BAC | ABC | BCA |

To check it, link the exit of $A$ in traversal order to the entrance
of $B$ and similarly for $B,C$. With the displayed three-strand
pairing this gives a path from the entrance of $A$ to the exit
of $C$ through all six ends. Thus any nonempty number of successive
copies works, and choosing none gives $P$.

For either group of three write $p_i$ for the length of the chosen
passage at index $i$ and $d_{ij}$ for the sum of the two contact
distances. The contribution to the saving is
$D_{ij}=d_{ij}-p_i-p_j$. If this is constant over the three pairs,
its value equals

```math
                    D_{12}+D_{23}-D_{13}=-2p_2\lt0.
```

Thus the two contributions cannot sum to zero for every choice
of the two pairs, as both would have to be constant. Each six rows
give an elementary change with nonzero saving and four deleted
intervals. If the monotone subsequence has $12a$ rows, we have
the forbidden $2a$ changes. This proves Lemma 2.

**Lemma 3.** With $n$ bins, suppose we have $T$ rows as above with
the central bin and two different targets varying from row to row.
Suppose rows in the same central bin have disjoint central spans
and each row is vertex-disjoint from every other row in its two
passages. Then

```math
                          T\le M n^{1+2/k}.
```

We may assume $T\ge 2n$. In each central bin split the rows into
successive groups of $d=\lfloor T/(2n)\rfloor$ with a possible
short remainder. Refine into at most $O(n)$ bins in total, keeping
each group wholly in one subbin of its own on the central side.
There are at least $n$ full groups. A full group using $u$ different
original targets has $d\le u^2(12a)^4$ by Lemma 2. Hence the
refined support graph, joining each new central bin to all new
bins receiving a target contact from it, has at least
$n\sqrt d/(2(12a)^2)$ different unordered edges.

For each such edge select one witnessing row and passage. A row
can be used at most twice. Discard at most half to leave no
repetitions. Apply Lemma 1 in the refinement. This gives
$\sqrt d\le M n^{1/k}$ and proves the bound.


## Counting actual sites

A site is a vertex of $P$. A region is a component outside its
sites, with the distinct neighboring sites as feet. Each region
has at least three feet by connectivity when $m\ge3$. A chord is
an edge between sites outside $P$. Every site is covered by a
region or chord by minimum degree. We assume $m\ge4$, absorbing
smaller $m$ into (1).

We give the details for using the estimates above since a single
large region might witness a quadratic number of bin pairs.

### Local rigidity

Use the [one-bin refinement](CIRCUMFERENCE-RESIDUES.md#bounding-the-number-of-feet)
with the elementary change observation. Explicitly, in a given bin
there are fewer than $2a$ disjoint connected sets outside $P$
each having at least $6a$ neighbors in the bin. Otherwise choose
successive triples of neighbors, always taking the earliest possible
third one. Each used prefix costs at most three neighbors from
any remaining set. Three leaves in a tree on one such set with
the feet attached have strict triangle inequalities. Some pair's
tree distance differs from its span, giving $2a$ independent
nonzero changes. Pruning a tree in a region to its feet in the bin
and repeatedly taking deepest subtrees with at least $6a$ foot
leaves thus bounds the feet per region there by $12\Delta a^2$,
since each subtree has at most $\Delta(6a-1)$ such leaves and
fewer than $6a$ remain.

In the bin consider the intervals admitting a replacement with
nonzero saving using just that interval and at most two passages
external to $P$, with ends there. Any disjoint family has size
at most $M$ by the same argument as in the
[refinement proof](CIRCUMFERENCE-RESIDUES.md#refining-the-bins).
Choose witnesses, then thin greedily to avoid reusing any region
or chord. The cost is at most twice the foot bound. There are
fewer than $2a$ remaining. Pierce all the intervals by the ordinary
earliest-right-endpoint rule and isolate the chosen sites as
singleton bins. The resulting partition has $n\le MK$ bins.

In each new bin every external passage has length exactly equal
to its span, so no chord is internal. A region has at most two
feet there by the three-leaf test. No two external passages with
disjoint interiors strictly interlace in a bin, since using both
and reversing their overlap gives a gain of twice that overlap.
These properties persist under further subdivision.

### Regions meeting three or more bins

In **any** partition with the preceding properties and $b$ bins,
at most $M b^{1+2/k}$ sites belong to the feet of regions meeting
at least three bins. For a region take a tree spanning it and
attach each foot once as a leaf. Repeatedly take a deepest subtree
with at least five of those leaves and remove it, rooting at a
nonleaf. Each such piece contains at most $4\Delta$ original
leaves and meets at least three distinct bins. At most four
leaves remain. If there were no removals, instead use the whole
tree of this region, which meets at least three bins by assumption.
The total number of feet of the region is at most
$(4\Delta+4)$ times its number of pieces.

Obtain one row per piece, using three leaves in different bins.
Take either of the tree paths from the first leaf to the two
others as its passage options. Within a row the paths can share
their initial portions. The interiors for different rows are
disjoint. At a site at most $\Delta$ rows use that foot, so
greedy thinning costs at most $3\Delta$ to make the rows
vertex-disjoint. Their central spans are singletons. Lemma 3
gives the asserted bound.

### Refinement on occupied bin pairs

At the partition into $n$ bins, set aside the regions meeting
three or more bins. All other regions and all chords meet exactly
two bins. The number of occupied pairs from these remaining
objects is at most $M n^{1+1/k}$. Choose a passage per pair.
Interiors are disjoint since each object belongs to just one
pair. At most $\Delta$ passages use a given foot. Greedily thin
by a factor at most $2\Delta$ and apply Lemma 1.

For each occupied pair separately use just these remaining objects
in the [two-bin refinement](CIRCUMFERENCE-RESIDUES.md#refining-the-bins).
An increasing or decreasing violation is a pair of passages with
different ends on each side and disjoint interiors in the indicated
orders, whose combined length differs from the sum of endpoint
distances. Pierce the unions of two intervals, one per side,
containing both types of violation. The cited argument uses
$O(a^2)$ points per pair. In detail, in a disjoint family of $N$
unions, choose both witnesses. Each object occurs in at most
two members by the foot bound of two. Thin to at least $N/8$ with
no shared objects and order at least $\sqrt{N/8}$ identically
in both bins after possibly reversing one. Choose a decreasing
violation in these orders in each. Each operation swaps the two
strands, so every even subset restores them. Thus $N\lt128a^2$
by the elementary bound. The two-interval piercing estimate in
that proof gives at most $16$ times the maximum such $N$ points.

Isolate all chosen points simultaneously into singletons, using
in total

```math
                    b\le M n^{1+1/k}
```

bins. For each final pair we can choose orientations making
increasing passages of the retained objects obey the length
identity whenever they are disjoint with distinct ends. In fact
both types of violation cannot persist on the pair. This argument
requires no common orientation across different pairs.

Set aside any further regions now meeting three or more bins.
All previously set-aside regions still do so. By the bound above
the union $X$ of sites covered by the set-aside regions has size
at most $M b^{1+2/k}$. Every object still in use belongs to
exactly one final pair.

### Links, changes of target and chord runs

Apply [the two-bin classification and local exclusion](CIRCUMFERENCE-GAPS.md#the-two-bin-regions)
to the remaining regions. Their within-bin routes have the exact
lengths needed there. Each such region is an edge, giving two
links of length two, one through each of its vertices. The local
exclusion only uses the length identity in one bin pair at a time,
so the chosen orientations suffice. Keep the chords as links of
length one. All link interiors are disjoint, and at most
$2\Delta$ links use a site.

Let $T$ count singleton or consecutive two-site intervals within
a bin at which the first site has a link to one target bin and
the last site has a link to another target bin. Fix one witness
for each. They give rows for Lemma 3. Each site belongs to at most
three central intervals and occurs at most $6\Delta$ times as
a target since each link in that role can serve at most three
intervals at its other end. Thus we can thin at a cost of
$O(\Delta)$ for vertex-disjointness including central spans.
Lemma 3 then gives $T\le M b^{1+2/k}$.

Write $U$ for the number of sites without a chord. By
[the target-bin change argument](CIRCUMFERENCE-GAPS.md#counting-changes-of-bin),

```math
               U\le(1+4\Delta)\lvert X\rvert+4\Delta T.
```

Indeed each two-bin region has feet $x,x+3$ on one side.
The intermediate site $x+1$ cannot link to the same target by
the local exclusion, so it belongs to $X$ or gives a change.
There are at most $\Delta$ regions per $x$, each with at most
four feet.

The number $J$ of final bin pairs containing chords is at most
$M b^{1+1/k}$ by Lemma 1 after thinning one chord per pair.
Use the ordered list of chords of **each occupied pair** as in
the cited argument, with the orientation giving the identity.
Strict alignment would give a square. Hence after reversing one
order the list is monotone in both coordinates. A step with a
coordinate advance at least two starts a new run in that
coordinate. Two consecutive steps without a large advance, or
a step of one in both coordinates, would give a square. The
number of covered sites is therefore at most three times the
number of individual large advances plus three per list.
Counting starts in the original bin order gives

```math
                 m-U\le 3\Delta(b+U+T)+3J.
```

The number of runs is independent of orientation, and a start
follows a site without a chord or records a change unless it is
first in the bin. Thus

```math
    m\le M b^{1+2/k}
      \le M K^{(1+1/k)(1+2/k)}
      \le M(1+h+m/g)^{1+4/k},
```

since $k\ge2$ and the extra factors polynomial in $a$ can enter
$M$. This proves (1).


## Checks, attribution and limits

On 12 December 2026 the
[finite replay](check_compatible_subpower.py) checked the three
choices of central bin, the four normalized orientations, and all
subsets and pair choices for three successive six-row groups. It
also tested the through connections on three through seven layers
with every port orientation, a seeded layer order and all subsets
of three chains. The counts were 24,000 and 3,968 paths and cycles
respectively. A further 42,000 tests covered the three- and
four-index weight identities. The through tests begin at $H$.
For the preceding two-path reduction see the separate
[eg07 checks](https://github.com/1337isnot1337/solved-conjectures/blob/2dba9332b6e55f2ec2a1721164bed997209841c9/research/erdos-gyarfas-conjecture/check_layered_paths_eg07.py).
These finite checks do not verify the asymptotic counting
argument. No independent mathematical review or formal verification.

Additional overlap check on 12 December 2026 UTC, following the
sources in the earlier notes. Searched for cycle lengths with
prescribed residue, circumference gaps, compatible changes,
ordered cycles and subpower bounds. Checked the project branches
and active drafts, GitHub repositories, commits and issues,
[Hexagon](https://hexagonmath.org/api/v1/works?q=cycle%20lengths),
[Zenodo](https://zenodo.org/api/records?q=%22cycle%20lengths%22%20%22gaps%22&size=25),
[DataCite](https://api.datacite.org/dois?query=%22cycle%20lengths%22%20AND%20%22residue%22),
[OpenAIRE](https://api.openaire.eu/search/publications?keywords=cycle%20lengths%20modulo%20graphs&format=json&size=50)
and arXiv. Coverage is bounded. Some GitHub code queries were
rate-limited. [Lyngsie and Merker, v2](https://arxiv.org/abs/1904.05076v2)
find cycles of prescribed length residue for odd moduli in large
3-connected cubic graphs. [Bai, Grzesik, Li and Prorok, v2](https://arxiv.org/abs/2511.03085v2)
obtain arithmetic progressions under higher degree assumptions.
Neither of these statements concerns repeatable modifications
preserving an arbitrary edge sum near a given $P$.
[EvanDashRust's switch density example](https://github.com/EvanDashRust/Conjecture-Killers/blob/38f6ce9485aafb1012ba5abd09d5f89995ef3a4e/Research/Erdos64/work/astra63/path_density.md)
warns against inferring positive density of small switches along a
path from positive root probability. We have used no such density
hypothesis. The two-bin refinement and grouping by partial sums are
adaptations of the earlier work credited above. No priority claim.

In particular (1) does not control the next gap at an arbitrary
interior point of the length spectrum. It neither forces the
starting residue to contain a power of two nor guarantees that
subset sums cover a specified loss. The connectivity hypothesis
also remains substantial for Erdős #64.
