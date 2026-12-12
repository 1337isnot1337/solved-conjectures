# Attachment gaps on a longest cycle

Research note for [issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296).
The goal is a simple cycle of length a power of two, of length at least four,
in every nonempty finite simple graph of minimum degree at least three.
The statements below constrain a possible counterexample at arbitrary
circumference. They do not establish a dyadic length. Author check only.

The virtual chords and the conclusion about removing a label with few
interior occurrences have a direct predecessor. See the [30 November
Graph-Theory-LLM-Proofs note, Phase 2 §3](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/0558528cf94227361abff0641592f71fba6b61ad/attacks_landmark/chords_of_longest_cycles/output.md).
The argument below uses the exceptional gap in Li and Liu's lemma and
counts the contributions of all three colors.

## A test for rerouting through several bridges

Let $C$ be a longest cycle in a finite simple graph $G$. Use any family of
pairwise vertex-disjoint connected subgraphs of $G-V(C)$ as regions. A
vertex of $C$ attaches to a region if it has a neighbor in that region.
Vertices attaching to the same region cannot be consecutive on $C$, since
one could replace their edge by a longer path. If $G$ has no four-cycle
they also cannot be two steps apart. A replacement path of length at least
three would increase the circumference, and one of length two would
complete a four-cycle.

**Gap test.** Choose any set $P$ of at least two pairwise nonconsecutive
vertices on $C$. Call each component of $C-P$ a gap, counting a single
vertex as a path with coincident endpoints. Call a gap deficient if some
endpoint has no region in common with any vertex of $P$. Then there are
at least two distinct deficient gaps. This allows several regions at one
vertex and several vertices of $P$ at one region.

**Proof.** For each region meeting $P$ by attachment, designate one such
vertex $p$ in $P$. Form an auxiliary graph on $V(C)$ from $C$ by joining
each nonmarked attachment of that region to $p$. These additions are
genuine chords by nonconsecutiveness of attachments. Retain one witness
region per added edge if necessary.

If at most one gap is deficient, apply [Li and Liu, version 2, Lemma
2.5](https://arxiv.org/pdf/2406.07942v2) with independent set $P$ on
the Hamilton cycle $C$ of this auxiliary graph. Their hypotheses require
a chord into $P$ at each endpoint of every gap except one, just as here.
They give a Hamilton cycle agreeing on the gap paths and using both an
old edge and a chord at some marked vertex.

For a witness region used by just one chord, replace the chord by a
simple path of length at least two through that region. A region used
twice has both chords incident to its designated vertex $p$. Replace
the entire two-edge path through $p$ by a path between its other ends
through the region, of length at least two. No region is used more
than twice. These replacements remove disjoint sets of edges and any
deleted internal vertex is marked, so cannot be an endpoint for any
other replacement. New interiors are disjoint and outside $C$. The
result is one simple cycle, with no loss of length. The mixed marked
vertex guarantees a region used just once and a strict increase, a
contradiction.

## A weighted cut inequality

For each region $i$ in a nonempty subfamily assign a set $A_i$ of at
least three of its attachments. Require the assigned sets to be pairwise
disjoint. Other incidences cause no restriction. Write $S$ for the union,
$t_i$ for the size of $A_i$, and $w(x)$ for the number of the two
neighbors of $x$ on $C$ outside $S$. Put $d_i$ equal to the sum of $w$
over $A_i$, and $b_i$ equal to the sum of its three smallest values
there. Let $D$ count edges of $C$ with exactly one end in $S$.

**Proposition.** The following hold for every such assignment.

```math
6 \le \sum_i b_i \le 3\sum_i \frac{d_i}{t_i},
\qquad
D=\sum_i d_i \ge 2\min_i t_i.
```

**Proof.** For one region all its assigned vertices have weight two.
Otherwise choose three minimizing vertices per region and add a triangle
on each chosen triple to $C$. The triangles are vertex-disjoint, with no
edge of $C$. The [Fleischner–Stiebitz coloring theorem as stated by
Li and Liu, Theorem 2.1](https://arxiv.org/pdf/2406.07942v2) gives a
proper three-coloring. In each color take only the chosen triple vertices
of that color. This gives one marked vertex per region, independent on
$C$. Every endpoint in $S$ has a region in common with a mark. Thus at
least two different gaps have endpoints outside $S$, by the gap test.
They contribute at least two edges from the marks to the complement of
$S$. Sum over the three colors. The second inequality follows by comparing
the average of the three smallest weights with the full average, and
the last by bounding each denominator below by the minimum.

In particular $S$ is proper and has at least three runs on the cycle.
If $D=6$, every region with $d_i>0$ has exactly three assigned vertices.
Indeed a larger denominator would make the displayed bounds inconsistent.
With at least two regions, each color then accounts for exactly two
crossing edges in distinct gaps.
Also, some region has at most two assigned vertices with both cycle
neighbors in $S$, since otherwise all $b_i$ vanish. This observation
applies repeatedly on deleting regions and recomputing $S$.

## Two mixed marks and one skipped vertex

The following refinement of the parity step is useful when a gap has
a single obstruction.

**Lemma.** Let $B$ be a cycle and $P$ a set of at least two
nonconsecutive marks on it. Add chords from unmarked vertices to marks,
at most one per unmarked vertex. Call a mark mixed on a Hamilton cycle
if exactly one incident edge of that cycle is a chord. If any Hamilton
cycle other than $B$ exists, each such cycle minimizing the number of
chords has at least two mixed marks.

**Proof.** Let $D$ be a minimizing cycle and work in $J=B\cup D$.
Let $R$ be the marks incident to a chord of $D$. All edges of $B$ not
incident to $P$ remain on $D$. Indeed, $P$ is independent in $J$, so
both cycles have exactly twice as many edges incident to $P$ as there
are marks and all edges off $P$ are old. In particular $J-R=B-R$, a
union of as many paths as there are vertices of $R$. At least two marks
are active, since a Hamilton cycle agreeing off a single vertex must
also agree there, by the degrees required at its two neighbors.

Suppose there is at most one mixed mark. At most one edge of $B$
incident to $R$ is retained by $D$. Every endpoint of a path of $B-R$
has degree three in $J$ unless it has no chord in $D$, in which case
all old edges there are retained. Thus at most one endpoint has degree
two. It cannot be a singleton path, since both its incident edges would
be retained at active marks.

Choose the path with this exceptional endpoint, or any path if there
is none. Some endpoint of the chosen path has an incident chord $e$
in $D$. All endpoints of the other paths have odd degree. Apply
[Li and Liu, Lemma 2.4(2)](https://arxiv.org/pdf/2406.07942v2) to
$J$ with marked set $R$ and the chosen path last. Another Hamilton
cycle $D'$ uses $e$. It can use only chords of $D$, so minimality
forces it to use all of them. By Lemma 2.4(1) both cycles contain all
edges off $R$. With at most one old edge incident to $R$ left to
choose, they must coincide, since two distinct simple cycles cannot
differ by just a single edge exchange. This contradicts the choice of
$D'$.

**Shortening a gap.** Return to the original longest $C$ and the
assigned sets, now assuming no four-cycle. Choose one mark per region,
independent on $C$, with at least two marks. If the sum of their
weights is two, each edge from a mark to the complement of $S$ leads
into a run of at least two vertices outside $S$.

Indeed the two edges lead into different gaps by the gap test. Suppose
one starts a segment $pxy$ with $p$ marked, $x$ outside $S$, and $y$
in $S$. The vertex $y$ is unmarked, since otherwise both boundary
edges concern the same gap. It is assigned to a different region from
$p$ by the two-step restriction. Temporarily delete $x$ and join $p$
to $y$, forming a shorter cycle $B$ with the same independent marks.
The star chords joining unmarked assigned vertices to their marks
remain genuine chords. All gaps except at most one now have support at
both endpoints, including a singleton gap if the shortened gap has
only one vertex.

[Li and Liu, Lemma 2.5](https://arxiv.org/pdf/2406.07942v2) gives a
second Hamilton cycle on this auxiliary graph. Take one minimizing its
number of chords. By the lemma above it has at least two mixed marks.
Lifting each region as in the gap test gains at least two edges overall.
If the temporary edge is retained, put back the original two-edge path
through $x$. Otherwise the lifted cycle already lies in $G$. Even
without putting $x$ back, the length is at least one more than that of
$C$, impossible.

**Consequences.** In a graph without a four-cycle, a cut with $D=6$
requires all three runs of the complement of $S$ to have length at
least two. Indeed all boundary vertices in $S$ occur in the minimizing
triples and each color has total weight two. With just one region this
follows directly from the two-step restriction.

More generally, at least five vertices of $C$ lie outside $S$. Otherwise
there are at most eight crossing edges. Six would require at least six
vertices outside by the preceding paragraph. With eight, all four
outside vertices are isolated along $C$. Among the three color classes
of minimizing triples some class has total weight two, since each has
weight at least two and the sum is at most eight. This contradicts the
shortening argument. The single-region case again follows directly.

In particular **every longest cycle in a 3-connected cubic graph
without a four-cycle has at least three chords**. In the non-Hamiltonian
case the vertices outside $S$ are exactly the chord ends, in pairs. In
the Hamiltonian case each vertex is a chord end and the order is at
least six, since the only smaller simple cubic graph is the complete
graph on four vertices. The Petersen graph again attains the bound.

## A strict cut for two or more regions

Continue to assume no four-cycle. Write $m$ for the least assigned
size. With at least two regions the stronger bound is

```math
D \ge 2m+2.
```

In particular the six-edge cuts in the cubic specialization that have
no chord label on one side can only isolate one region on that side.

**One adjacent pair of marks.** Choose one mark per region with just
one pair consecutive along $C$. Their total weight is still at least
two. For two regions the outside neighbors of that pair on $C$ are
outside $S$ by the one-step and two-step restrictions. For at least
three regions, compress the pair to one mark on a cycle $B$ shorter
by one. The remaining marks together with the combined one are
independent. Add star chords from each nonmarked assigned site to
the mark of its region, using the combined mark for either of its two
regions. No chord duplicates an edge of $B$, since an assigned site
just outside the pair cannot belong to either of its regions.

If the total weight were at most one, at most one gap would lack
support. As above, take a minimum alternative on $B$ with at least
two mixed marks. At the combined mark, restore the pair if both old
edges are used. If an old edge and a chord are used, enter on the
old side, traverse the pair edge if necessary, and exit through the
correct region. This gains at least one over the corresponding edges
of $B$. If two chords are used through the same region, bypass the
pair entirely. If through different regions, traverse the pair edge
between the two external routes. Neither loses length relative to
$B$. All other lifts are unchanged. Thus the gain is at least two
on a cycle shorter by only one. This is impossible.

**Excluding equality.** Fix an integer $m\ge 3$ and suppose a family
with all sizes at least $m$ and at least two regions has $D=2m$.
Choose such a family with the fewest regions. Two regions are impossible,
since the two-edge switch permits at most two internal edges of $C$
between their assigned sites. Thus for two regions one would have
$D\ge 4m-4>2m$.

All inequalities in the proof of the weighted cut bound are equalities.
In particular the sum of the minimizing triple weights is six and
every region with positive total weight has size $m$. If one such
region has every site of positive weight, remove it. The cut changes
by $2t_i-2d_i\le 0$, contradicting the weighted bound or minimality.
Consequently a region with positive total weight contains a site of
weight zero. For $m>3$ this contradicts equality between the average
of the three smallest weights and the full average. It remains to
consider $m=3$.

Let $u,v$ be sites of one minimizing triple with $w(u)>0$ and $w(v)=0$.
Orient $C$ so the successor $x$ of $u$ is outside $S$. Write $z$ for
the successor of $v$, which belongs to $S$. For coloring only, replace
the edges $ux,vz$ by $uz,vx$. This gives a single cyclic order by
reversing the segment from $x$ to $v$. No new edge is in a chosen
triangle. Indeed $x$ is outside, and $z$ cannot be assigned to the
region of $v$. Color this cycle and the chosen triangles by
Fleischner–Stiebitz.

Each of the three selections on the original $C$ has at most one
adjacent pair, namely $v,z$. Thus all have total weight at least two
and hence exactly two. The color of $u$ includes neither $v$ nor $z$.
In its selection replace $u$ by $v$. This leaves at most one adjacent
pair, since the successor $z$ of $v$ is absent. The weight drops below
two, a contradiction. This proves the strict bound since every cut
of a cycle is even.

## Cubic specialization and a dyadic restriction

Let $G$ be 3-connected, cubic and non-Hamiltonian. Each component off
$C$ has at least three attachments by connectivity. Every cycle vertex
is either an attachment to exactly one such component or a chord end,
exclusively. Label $C$ by these components and a common label for all
chord ends. In the multigraph with one vertex per label and one edge
per change of label along $C$, every nontrivial edge cut has size at
least twice the minimum attachment count, hence at least six. Indeed
use the side without the chord label in the proposition. The chord
label exists by applying the proposition to all components. In
particular there are at least three runs of chord ends, which gives
a placement constraint in addition to [Li and Liu, Corollary 1.6](https://arxiv.org/abs/2406.07942)
on the number of chords. The Petersen graph attains six with a nine-cycle
and one outside vertex.

For any disjoint assignment as above, orient $C$. A transition from
region $i$ to a different region $j$ occurs at most once, as in
[Birmelé, Lemma 4(iii)–(iv)](https://arxiv.org/abs/0711.2360). Otherwise
delete two edges $xy$ and $uv$ in that cyclic order, with $x,u$ in
$A_i$ and $y,v$ in $A_j$. The remaining paths join $y$ to $u$ and $v$
to $x$. Join $x$ to $u$ and $y$ to $v$ through the two regions. This
gives one longer cycle.

If the opposite transitions $ij$ and $ji$ both occur in a graph
without four-cycles, their endpoints are all distinct by the two-step
restriction. Write $L_i,L_j$ for the sets of lengths of simple paths
joining the respective pairs with interiors nonempty and wholly in
their regions. In a counterexample one necessarily has

```math
(2+L_i+L_j)\cap\{2^k:k\ge 2\}=\varnothing.
```

Indeed the transition edges close any two such paths into a simple
cycle. More generally take a simple cycle of region labels, choose one actual
transition edge for each step, and add an internal path through each
region between the terminals of the two incident transitions. Use a
zero-length path if the terminals coincide. The resulting lengths are
the number of transitions plus the sum of the independent path lengths.
Disjointness of the assigned sets and the regions proves simplicity.

The cut inequality gives many transitions but does not force the required
sum. Even a single outside vertex is possible in this setup. The
remaining gap includes controlling the chords on the original cycle
and handling graphs without 3-connectivity.

## Overlap check, 2026-12-12 UTC

The [problem record and discussion](https://www.erdosproblems.com/64)
and [Ducoffe and Dumitru, v1](https://arxiv.org/abs/2609.28594v1)
give the target and the minimal-counterexample setting. The argument
above does not assume a cubic reduction of a general counterexample.

- The [machine-generated November note](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/0558528cf94227361abff0641592f71fba6b61ad/attacks_landmark/chords_of_longest_cycles/output.md)
  ([run metadata](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/0558528cf94227361abff0641592f71fba6b61ad/attacks_landmark/chords_of_longest_cycles/meta.json),
  commit by Emanuele Natale) assigns one label per vertex of a chordless
  longest cycle, builds the same stars, lifts single and double uses
  and proves the peeling conclusion by parity when all gap endpoints
  have support. It combines this with an ordered four-edge exchange
  to bound circumference in terms of the number of covering components.
  The present gap test works with one exceptional gap, arbitrary marked
  sets and overlaps. The weighted bound concerns every disjoint assignment
  even in the presence of ordinary chords.
- The direct inputs are the two cited statements in Li and Liu, v2
  (16 April 2025). [Thomassen](https://doi.org/10.1016/j.jctb.2026.03.001),
  Theorems 1–4 and Corollaries 1–4, is close prior work on selecting
  independent attachments and exchanging cycles. His conclusion on some
  longest cycle applies to 3-connected graphs in general. The calculation
  here counts crossing edges for each disjoint assignment on a fixed
  longest cycle. [Ma and Xu, v1](https://arxiv.org/abs/2509.06345v1)
  bound path lengths for overlapping bridges along a tree.
- [Wu and Peng, v1.0.0](https://doi.org/10.5281/zenodo.25121782),
  Theorem 1, give bounds on order, circumference and ears for small
  circumference via finite search. [Gülebay](https://doi.org/10.5281/zenodo.24839927),
  Theorems 2, 4, 7 and 12, studies a shortest cycle above a power of
  two under the stronger forbidden intervals arising in triangle
  expansion. Neither restriction is assumed here.
- [TheDoctorHow, proof log](https://github.com/TheDoctorHow/erdos-gyarfas-conjecture/blob/a403240c1fc21cd2667e53fbf062895e72ad754b/PROOF-PROGRAM.md)
  includes failed independent-shortening and matching arguments.
  [EvanDashRust, research directory](https://github.com/EvanDashRust/Conjecture-Killers/tree/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64)
  studies a single component's contacts on a spine. The labels here
  track simultaneous rerouting through disjoint components.
- The [Duran Ballester manuscript revision](https://github.com/FragileTech/hypostructure/blob/ce38eab15f90798d11e2455d7df769571e77e5fe/to_formalize/erdos_64_proof.tex)
  leaves explicit open cases. [Anderson, Package A](https://doi.org/10.5281/zenodo.18106719)
  Lemma 2.1 fails for the complete graph on four vertices, whose
  fundamental cycle count is three. The [Gebendorfer record](https://zenodo.org/records/18232846)
  returned HTTP 410. No priority conclusion follows from a missing record.

Queries included “Erdős–Gyárfás”, “Erdos64”, “2609.28594”, “longest
cycle” with “Gyarfas”, “bridges”, “chord conjecture” or “bound vertices”,
and “power-of-two cycle” with “chord” or “circumference”. Checked the
two project branches, issue and pull request inventory, GitHub repositories,
code, discussions, forks and histories, [DataCite](https://api.datacite.org/dois?query=%22Erd%C5%91s%E2%80%93Gy%C3%A1rf%C3%A1s%22),
Zenodo version records, OpenAIRE, arXiv, [Hexagon Math](https://hexagonmath.org/pdf/2612.01080v1),
Semantic Scholar citations, the Omega and Principia collections, formal
conjecture repositories and Mathlib searches. Coverage is bounded.
Some GitHub, OpenAlex and citation requests were rate limited, indexing
of new deposits is incomplete and private work is outside the search.
No claim of priority or of independent review.

A second scan on the same date included “three chords” with “every
longest cycle”, “C4-free”, “3-connected cubic”, “girth” and “bound
vertices”, and the exact phrases “component bound” and “four-edge
switch” with “chordless longest cycle”. The last two identify the
November note directly. [Wu and Zhang, Theorem 1.5](https://arxiv.org/abs/2511.03422)
use a lower bound on circumference to force a chord. The three-chord
consequence above uses cubicity, 3-connectivity and the exclusion of
a four-cycle instead. The earlier two-chord theorem of Li and Liu
allows four-cycles. GitHub code search was intermittently rate limited.

## Finite check

Run the [Python check](check_longest_cycle_bridges.py) with Python 3.12
from this directory using the following command.

```sh
python3 check_longest_cycle_bridges.py
```

It enumerates base cycles of orders four through eleven with marked sets
up to rotation and reflection, allowing at most one chord per unmarked
vertex. It lists all Hamilton cycles, minimizing the pair consisting of
the number of chords and then the number of mixed marks among alternatives.
The 12 December run checked 147,961 configurations. All 68,536 with at
most one deficient gap had an alternative. Of the 95,119 configurations
with an alternative, all minima had at least two mixed marks and 81,027
had exactly two. This tests the auxiliary lemma only. The arbitrary-order
argument above is independent of enumeration.
