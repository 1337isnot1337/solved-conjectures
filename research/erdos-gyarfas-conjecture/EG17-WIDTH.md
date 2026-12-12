# A treewidth bound from short linkages in a shallow clique minor

Research on [Erdős problem 64](https://www.erdosproblems.com/64) for
[issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296).
Worker eg17, 12 December 2026. Written partial result under self-review.
No independent review, formal verification or claim of priority.

A dyadic cycle means a **simple** cycle of length $`2^k`$ with $`k\ge2`$.
[Erdős, 1995, p. 174, item 3](https://revistas.usp.br/resenhasimeusp/article/download/74798/78366#page=10)
asks whether every nonempty finite simple graph of minimum degree at least
three has one. This note leaves the question open.

## Statement

Let $G$ be a finite simple 2-connected graph with $n$ vertices, maximum
degree at most $`\Delta`$ where $`3\le\Delta\le n`$, and $b$ vertices of
degree below three. Put $`L=\log(2n)`$. If $G$ has no dyadic cycle, then

```math
\mathop{\mathrm{tw}}(G)
= O\left(L^{2/3}
\left(\Delta^{7/9} n^{8/9}+\Delta^{2/3} n^{2/3} b^{1/3}\right)\right).
```

All constants here are absolute. In particular, a 2-connected graph
of minimum degree three and bounded maximum degree has a dyadic cycle
when its treewidth exceeds $`C n^{8/9} L^{2/3}`$ for the corresponding
constant $C$. Arbitrary small degree defects can be placed anywhere.

The same bound with $b=0$ holds for the treewidth of an order-minimal
counterexample of minimum degree at least three, also minimizing size
among those of its order. Indeed, [Ducoffe and Dumitru, Theorem 2.3](https://arxiv.org/abs/2609.28594v1)
leave only the 2-connected case and a one-vertex sum of two 2-connected
graphs. Each summand has at most one degree defect. Join decompositions
at bags containing the common vertex. This handles the cut vertex only
for the width estimate. No assumption that a minimum counterexample is
cubic, 3-connected or even 2-connected is needed for this corollary.

## Idea and inputs

A shallow clique minor allows free choices of **which trees to connect**.
It gives no divisibility information about the actual connecting paths.
A uniform triple subdivision shows why that would be a serious gap.
We use vertices off the model as well. A short tree with three arms gives
three exits. If an edge at the centre can reach a fourth exit, four
ways through it have a useful length identity. If it cannot, a cut of
capacity three makes the ordinary degree condition available inside
a small region. This gives two paths with a difference of one or two.

The path input is [Chiba, Ota and Yamashita, Theorem 3, p. 3](https://arxiv.org/pdf/2008.09783#page=3)
at $k=2$. In a graph with roots $s,t$ such that adding $st$ makes it
2-connected, suppose every vertex other than $s,t$ and possibly one
exception has degree at least three, with at least one vertex subject
to the degree condition. Then there are two simple $s$–$`t`$ paths whose
lengths differ by one or two. We will only apply this with $st$ absent.

The four-route identity and the idea of pairing equal differences to
gain two are used in the prior
[linear-treewidth argument](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/LinearTreewidthRouting.md).
That work states a theorem for bounded-degree 3-connected graphs of
linear treewidth, with robustness and a short-cycle bound. We seek a
polynomially sublinear threshold and work in a finite model throughout.

## A local alternative

Take a tree $Y$ with centre $x$ and three internally disjoint arms
to $a,b,c$, all of positive length. Suppose $V$ is a connected vertex set
containing this tree, and every vertex in $V$ has degree at least three
in $G$. Form a graph on $V$ by taking all induced edges and adding one
extra vertex $o$ joined to every vertex with a neighbour outside $V$.
We call $a,b,c,o$ terminals. In applications a specified forbidden set
is disjoint from $V$ and has no neighbour there.

If $y$ is the first vertex on the $a$ arm and $y\ne a$, one of the
following is possible.

1. In $V$ there are two simple paths between the same two of $a,b,c$
   whose lengths differ by one or two.
2. The edge $xy$ has two outward paths at each end, avoiding $xy$,
   terminating at the four different terminals. They are disjoint
   except for their paired starts and avoid the opposite start.

To prove this, delete $xy$. Give $x$ and $y$ capacity two each, and
each other vertex capacity one. Use a source feeding just $x,y$ and
a sink reached from the four terminals. Split vertices to impose the
capacities, with all other arcs of capacity five. Incoming arcs into
$x,y$ from ordinary neighbours and outgoing arcs from terminals to
ordinary neighbours may be omitted. An integral flow of size four
gives option 2.

Otherwise the paths from $x$ to $b,c$ and from $y$ to $a$ certify that
a minimum vertex cut costs exactly three. It cannot include $o$ or $y$.
If it includes $x$, its other vertex $s$ lies on the $y$–$`a`$ path. In
the original graph the component $U$ of $y$ behind $x,s$ lies in $V$
and has no neighbours beyond $x,s$. Indeed the first edge leaving $V$
would give access to $o$, and hitting any surviving terminal already
gives access to the sink. Restoring $xy$ changes nothing with $x$
deleted. Each of $x,s$ touches $U$. Keep $U$ and these roots, omitting
any edge between the roots. Adding that edge makes the graph 2-connected.
After deleting either root this follows from connectivity of $U$, and
after deleting an interior vertex, any separated part missing both
roots would contradict 2-connectivity of $G$. Also $U$ has at least
two vertices by simplicity and the degree bound. Apply the path input
with no exception. Attach the $x$–$`b`$ and $s$–$`a`$ tails of the original
arms, which are disjoint and avoid $U$.

In the remaining case the cut consists of ordinary vertices $s,t,z$,
one on each of the paths to $a,b,c$ respectively. In the original
graph $x,y$ lie in a common component $U$ behind the cut, within $V$.
The same first-exit argument works from either start, using the suffix
after the last visit to a start. Every cut vertex touches $U$. Keep
$U$ and the cut, omitting edges within the cut, then add $st$. The
original path between $s,t$ through $y,x$ and the added edge lie in
a 2-connected block $B$ of order at least four. Each component outside
$B$ in this graph has just one attachment in $B$. Every such component
must contain $z$, since otherwise deleting its attachment would
separate it in $G$. Thus in $B-st$ all nonroots have degree at least
three except possibly $z$ if it is in $B$, or the unique attachment
towards $z$ otherwise. At least one nonroot still satisfies the bound.
The path input now gives two $s$–$`t`$ paths. Extend by the original
tails to $a,b$. Those tails avoid $U$ and the unused cut vertex $z$.
This proves option 1.


## Many opportunities in a shallow model

Suppose $G$ contains a clique minor of order $t$ and depth $r$. Set

```math
R=r+1,\qquad p=\Delta^2 R,\qquad
M=\frac{t^2}{1000p},\qquad K=\left\lceil\frac{10^4 p n}{t^2}\right\rceil.
```

We will prove that for a sufficiently large absolute $C$, the condition

```math
M \gt C\left(b+\Delta K^2+\Delta t R\log(2K)\right) \tag{1}
```

forces a dyadic cycle. We work under (1). In particular $t$ is large.
Counting the edges between branch sets gives $`t(t-1)\le n\Delta`$,
so $`K\ge5000\Delta R`$. By increasing $C$ we may make $t$ as large
a constant multiple of $`K+R^2`$ as needed, by the second and third
terms on the right of (1).

Use vertex-disjoint trees of radius at most $r$ as branch sets, taking a
shortest path tree in each. Choose one edge for every pair of trees.
Keep only the paths in each tree from its centre to its chosen contact
vertices. Each tree has at most $tR$ vertices and diameter at most $2r$.
Designate half the trees, rounding down, as source trees. The others
are initially available as **labels**, each label denoting a whole
branch tree. The chosen edge between any two labels is always available
when first connecting them. A label used in a construction will never
be offered again.

Suppose at least $t/4$ labels are still free. In each source tree append
one formal leaf per free label at its chosen contact, using the edge to
that label as a pendant edge. The new leaves are only symbols, so
coincidences inside different target trees are irrelevant. The degree
bound $`\Delta`$ still holds, and height is at most $R$.

We can find disjoint subtrees as follows. A desired subtree consists
of $Y$ as above with two further disjoint arms from each of $a,b,c$ to
formal leaves. The six leaves have different labels. All paths in this
tree are internally disjoint apart from their specified junctions.
Call the parts after $a,b,c$ the outer arms, excluding their starts.

Indeed, if a rooted subtree has more than $`4\Delta R`$ marked leaves,
in the minimal subtree spanning those leaves the branching vertices
(vertices of degree at least three) cannot lie on one path. Such a path
has at most $2R+1$ vertices and could account for at most
$`(2R+1)\Delta`$ leaves, counting the subpaths to leaves after suppressing
degree-two vertices. The case of no branching vertices has at most two
leaves. In the tree on branching vertices after suppression and deletion
of the leaves, choose a vertex with three neighbours. These give
$x$ and $a,b,c$. Take two outgoing leaf paths from each neighbour.
Choose a deepest rooted subtree over the threshold, take one such
configuration and discard that rooted subtree. This costs at most
$4p$ leaves since each child was below or at the threshold. Repeat
on the remaining tree. With $`t\ge32\Delta R`$ the count is at least
$`t/(32p)`$ per source tree. In all there are at least $10M$
configurations. They are disjoint on ordinary vertices, including
their outer arms.

### Extracting one short choice

Let $F$ contain all vertices already reserved for previous uses, including
any branch trees being held in full. It misses every free label.
Suppose
$`b+(\Delta+1)|F|\le M`$.
Discard configurations meeting $F$. Delete $F$, the free label trees
and all ordinary vertices of the surviving outer arms for the purpose
of partitioning only. Assign the remaining vertices to the nearest
surviving $Y$ by simultaneous breadth-first search, keeping each
$Y$ in its own cell. Ignore components reaching no $Y$.
At most $`b+\Delta|F|`$ cells contain a degree defect or a neighbour
of $F$, and at most $`n/K\le M/10`$ have more than $K$ vertices.
Choose a remaining cell $V$, with core $Y$.

We obtain a subgraph with exits on distinct free label trees, using
no other vertices of free labels. It has one of two forms.

* Two paths between the same two exits, of lengths differing by one or
  two. They may intersect each other. Only one is used at a time.
* An actual edge $xy$ with two paths leaving each end, disjoint as in
  option 2, now ending at four exits. Call this a diamond. Two paths
  ending at different exits on the same side of the edge can be joined
  at that end. Paths from opposite sides can be joined using $xy$.

If $y=a$, there is already a diamond, using both outer arms of $a$ and
one from each of $b,c$. Otherwise use the local alternative. For option 1
extend the two paths by the same two outer arms, one at either end.
For option 2 replace the final step to $o$ by a genuine edge to a
vertex $w$ outside the cell. Such a neighbour is never in $F$.
We first find one label for the path through $w$.

* If $w$ is on a free label, stop there.
* If it lies on an outer arm, continue to its label. Even on an outer
  arm of the selected configuration the other arm from that fork
  remains available.
* Otherwise $w$ belongs to another cell. Its search path to that core
  has length at most $K$, since its neighbour in $V$ can reach $Y$
  within $K-1$ steps. Stop on first reaching the other core and continue
  within that configuration to one of its leaves.

Use one outer arm from each of $a,b,c$ avoiding this fourth label.
When $w$ lay on one of their outer arms this also avoids the occupied
arm. These extensions are disjoint from one another and the portions
inside $V$. In particular an excursion into another cell never needs
the diameter of that cell. Each route through the resulting subgraph
has length at most $5K$, by the two cell bounds and the tree diameters.
The entire used subgraph, with alternatives, has $O(K)$ vertices.


## Connecting choices of comparable length

Take one label tree $H$ out of service and hold it in full. It will
close the cycles. For each short choice just extracted let $s$ be the
largest route length between exits. For a diamond split the exits into
a left pair and a right pair, one of each pair at $x$ and the other at
$y$, and consider only the four left-to-right routes. For two paths the
left and right exits are already specified. Use the least scale
$`B\in\{R,2R,4R,\ldots\}`$ with $`s\le B`$. Thus $`B\le10K`$.
Maintain one chain per scale and append this choice to its chain.

Here are the connection details. Consecutive junction trees
$`Z_{i-1}, Z_i`$ of a chain are joined by its $i$-th choice, with fresh
labels $`P_i,Q_i`$ on the two sides. Connect $`Z_{i-1}`$ to $`P_i`$,
$`P_i`$ to each left exit tree, each right exit tree to $`Q_i`$,
and $`Q_i`$ to $`Z_i`$, using chosen model edges. All trees have
different labels apart from the intended sharing of consecutive junctions.
Use their unique tree paths between contacts. A traversal uses only
the one left and one right exit selected at that step.

For $B=R$ only, insert a chain of extra fresh labels from $`P_i`$
toward $`Z_{i-1}`$. Starting at the contact in $`P_i`$ for this chain,
go to a new tree and continue to new trees until the length so far,
measured on arriving at the most recent tree, is at least $R$.
Each advance costs between one and $`2r+1`$, so at most $R$ extra labels
are used, with length below $3R$ on stopping. Then use the tree path
to the edge to $`Z_{i-1}`$. This ensures every route in this scale
has length at least $R$.

At every junction tree use its edge to $H$ as a third contact besides
the incoming and outgoing connections. For the initial and final trees
there are only two contacts. In each junction tree take as junction
vertex the median of the three contacts, or the contact toward $H$ in
the two-contact case. Coincident contacts are allowed. The tree paths
from the median to the three contacts meet only at the median, with
zero-length paths allowed. Hence the segment of the chain between any
two distinct junctions, closed through $H$, is a single simple cycle.
This assertion applies to every independent choice of the routes.
All pieces outside the branch trees used for those connections have
been kept disjoint by reserving their supports.

For later use the following bounds hold.

* The length of any step, measured between junction vertices, is at
  most $64B$. The choice costs at most $B$. The two junctions, the
  two side trees and two exit trees add at most $12r$ internal edges
  and four inter-tree edges, plus at most $5R$ for padding. The longest
  available route costs at least $B/2$ in every step.
* The closing path costs at most $8B$, using paths in two junction
  trees and $H$ and two joining edges. The parity of this cost is the
  sum modulo two of the distances of the two junctions to one fixed
  root of $H$, via the specified contacts. Any common portion inside
  the tree cancels twice.

### Accounting for reuse

Stop as soon as one chain has $`10^7 B`$ steps. The sum of all scale
targets is $O(K)$ by the geometric series. Padding occurs only at the
first scale and costs $O(R^2)$ labels in total. Every other step uses
a bounded number of labels. Thus at all times at least $t/4$ labels are
still free, by (1).

Hold the whole of $H$ and the last junction tree of each started chain.
When its outgoing connection is known, keep only the subtree of the
former last junction needed for the three contacts, and similarly keep
only used paths in other spent labels. **Spent labels never become free**.
Their unused vertices can serve as ordinary vertices in later cells.
Reserve all routes of every choice, all their actual connecting paths
including alternatives, and the pending trees just described. This
defines the set $F$ before each new extraction. Each completed step
contributes $O(K)$ vertices, including any padding, and each pending
tree has at most $tR$ vertices. Hence

```math
|F|=O(K^2+tR\log(2K)).
```

The constant is independent of the graph and of $C$. Taking $C$ large
in (1) gives the required $`b+(\Delta+1)|F|\le M`$. This proves
inductively that construction continues until some chain is full.
We keep just that chain and fix all its junctions.


## Getting an exact power

Use the longest choice at every even step. At the odd steps arrange
reference routes so that many disjoint changes of exactly two are
available inside **every** long interval of the chain.

Two-route choices start short. A difference of two works alone. Pair
successive occurrences of difference one in their order on the odd
steps. For a diamond let $a,b'$ be the left lengths from the preceding
junction to $x,y$, using the corresponding left arms, and $c,d$ the
right lengths from $x,y$ to the next junction. The four menu entries
are

```math
a+c,\qquad b'+d,\qquad a+1+d,\qquad b'+1+c.
```

Pair successive occurrences among the odd diamonds with the same
integer $d-c$. In each pair use the first entry at the first diamond
and the second entry at the second diamond. Changing to the third and
fourth entries respectively adds $`(1+d-c)+(1+c-d)=2`$, even if
the left lengths are different. Give any unpaired step an arbitrary
reference choice.

The number of pairing classes is at most $128B+2$, counting the
unit-difference class, since all costs are nonnegative and all menu
entries are at most $64B$. In any interval each class loses at most
two occurrences to incomplete pairs, one at either end. An interval
of $`m\ge2045B`$ steps therefore has at least

```math
\frac{\lfloor m/2\rfloor-2(128B+2)}{2}\ \ge\ 300B
```

independent changes by two. This counts a singleton change
conservatively. The interval can consequently gain any even number
from zero through $600B$.

Take a power $P$ with $`2^{17}B^2\le P\lt 2^{18}B^2`$. Along the
reference chain take the first junctions at or beyond each distance

```math
0,\qquad P-100B,\qquad 2(P-100B).
```

They exist since every even step contributes at least $B/2$.
Their overshoots are between zero and $64B$. Colour each by the parity
of its reference distance from the start plus its distance back to
the fixed root of $H$. Two colours agree. If their indices in this
list differ by $j$ (one or two), the reference cycle they give has
even length. Its shortfall below $jP$ lies between $28B$ and $264B$,
using the closing cost bound. The interval contains at least

```math
(P-164B)/(64B)\ \ge\ 2045B
```

steps. Fill the even shortfall with the available changes. This
produces a simple cycle of length $jP$, a power of two, proving (1).

## From shallow minors to treewidth

For a graph with no dyadic cycle the negation of (1) yields, for
every shallow model,

```math
t^2=O\left(
 \Delta^2 R b + \Delta^{7/3} R n^{2/3}
 + \Delta^6 R^4 L^2\right). \tag{2}
```

Indeed $`K=O(pn/t^2)`$ for $t\ge2$ by edge counting. If the middle term
on the right of (1) dominates the obstruction then
$`t^6=O(\Delta p^3n^2)`$. If the last dominates then
$`t=O(\Delta p R\log(2K))`$. For $R\le n$ we have
$`\log(2K)=O(L)`$, and for larger radii (2) is trivial.

Use [Plotkin, Rao and Smith as stated by Dvořák, Theorem 1](https://arxiv.org/pdf/2001.09679#page=2).
For an integer $`\ell\ge1`$, every subgraph of $G$ on at least two
vertices has a balanced separator of order at most
$`n/\ell+2h^2\ell\log_2 n`$ or a clique minor of order $h$ at depth
at most $`2\ell\log_2 n`$. Such a model in a subgraph is also in $G$.
Apply (2) in the **host**, retaining its original degree information.
Choose $h$ just above the resulting bound for clique order, allowing
integer rounding. With
$`A=\Delta^{7/3} n^{2/3}+\Delta^2 b`$, all these subgraphs have
balanced separators of order

```math
O\left(n/\ell + A\ell^2 L^2 + \Delta^6\ell^5 L^7\right).
```

A separator with components of size at most two thirds gives a balanced
separation of the same order. If one component has size at least a
third put it alone on one side. Otherwise collect components until the
first third is reached, or all are used. The two sides outside the
separator have size at most two thirds. Thus [Dvořák and Norin](https://arxiv.org/abs/1408.3869)
give the same big-O bound for treewidth.

Set $`u=(n/(A L^2))^{1/3}`$. When $u\le1$ the claimed bound follows
from $`\mathop{\mathrm{tw}}(G)\le n`$. Otherwise choose
$`\ell=\lfloor u\rfloor`$. The first two terms are $O(n/u)$ and
the ratio of the last to $n/u$ is bounded by

```math
\Delta^6 u^6 L^7/n
=\Delta^6 n L^3/A^2
\le \Delta^{4/3} n^{-1/3} L^3
\le n^{-1/7} L^3=O(1),
```

where $u\gt1$ implies $`\Delta\le n^{1/7}`$. Expanding $n/u$ proves
the statement.

## Remaining gap

The argument uses the supply of labels and the short radius together.
Large width with no control of order does not guarantee a shallow
model of the required size. Also, a previously used vertex of high
degree can spoil many cells. The estimate can become vacuous in both
regimes. Neither bounded width of all minimum counterexamples nor a
resolution of the minimum-degree-three problem follows.

## Checks and scope of the search

On 12 December 2026 I ran [the finite checks](eg17_width.py) with Python
3.14 and NetworkX 3.7. Run `python3 eg17_width.py` from this directory
without optimization. These tests exercise parts of the proof. They
neither enumerate counterexamples nor test every model of the theorem.

* In the NetworkX graph atlas through order seven, use a 2-connected
  graph with a possible exterior apex. Require at least five ordinary
  vertices and degree at least three away from the apex and its
  neighbours. There were 1,927 graph/apex choices. For each oriented
  edge and unordered triple admitting the starting arms, enumerate simple
  paths by vertex sets. Of 139,020 choices, 138,984 had the two-route
  alternative and the other 36 had the four outward paths.
* With seed 29617 the chain check tried 72 synthetic sequences at scales
  2, 3, 5, 11, 22, 37 with star closing paths. It checked the matching,
  parity, shortfall, disjoint switches and final identity across 10,172,576
  steps. All 72 filled the shortfall.

### Related work checked on 12 December 2026

This is a bounded search. The exact statement screened was the
minimum-degree-three problem above, and the more specific overlap
question was a sublinear width obstruction using short terminal routes.

* I checked this project's two catalogues, [the tracking thread](https://github.com/1337isnot1337/solved-conjectures/issues/296),
  the [abelian-cover result](../../results/erdos-gyarfas-abelian-covers/),
  the [exterior matching work](https://github.com/1337isnot1337/solved-conjectures/pull/1800)
  and the [mixed-seam work](https://github.com/1337isnot1337/solved-conjectures/pull/1400).
  Those structural assumptions are absent here.
* [Manuel Tröger](https://doi.org/10.5281/zenodo.24579634) treats
  treewidth three and pathwidth four. The
  [feixing-Aemeath manuscript](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/c13e1fc801b9072482623ad14e53d91e13b2a0e6/paper/main.pdf)
  reports treewidth four and the triangle-free case of treewidth five.
  These results address the low end of the width range. I did not run
  formal verifiers.
* The closest high-width argument is the linear result credited above.
  I also checked [the wall analysis](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/MeanStretchWallDescent.md)
  and [later notes](https://github.com/EvanDashRust/Conjecture-Killers/tree/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63).
  The wall estimate assumes bounded mean physical stretch. Here the
  model comes from the separator theorem. The present conclusion does
  not give the robustness or polylogarithmic cycle length claimed by
  the linear result.
* [Nostos](https://doi.org/10.5281/zenodo.24635956) and
  [the stage notes, sections 4.5–4.8 and 6.2–6.3](https://github.com/Prixkuri/Erdos-64/blob/8d41cb4ca7a4570541980f94cfcc91fdd58533c6/docs/results.en.md)
  cover high girth, short-cycle packings, and weighted traversals in
  particular decompositions. A cycle in a contracted graph need not
  lift to one of the same length. All lengths above count original edges.
* I checked [Hexagon](https://hexagonmath.org/api/v1/works?q=treewidth)
  for `pathwidth`, `treewidth`, `cycle lengths`, `power-of-two cycle`,
  `Petersen covers`, `degree three`, `prescribed lengths` and variants,
  including paging through `cycle`. I compared the TeX and PDF of
  [MathLab, sponsored by Chengyi Fang, 2612.01080v1](https://hexagonmath.org/pdf/2612.01080v1)
  to the [Zenodo versions](https://zenodo.org/api/records/25118064/versions),
  [first](https://doi.org/10.5281/zenodo.25058929) and
  [second](https://doi.org/10.5281/zenodo.25118064).
  Section 3 covers pathwidth three. The added order-164 cubic bipartite
  example concerns avoidance of **short** dyadic cycles. The Hexagon
  v2 metadata endpoint returned 404 at the time of the check.
* Queries included `Erdos Gyarfas conjecture`, `power-of-two cycles`,
  `power two cycle pathwidth` and `treewidth` with `power of two` in
  [Zenodo](https://zenodo.org/api/records?q=Erdos%20Gyarfas%20conjecture),
  [DataCite](https://api.datacite.org/dois?query=%22treewidth%22%20%22power%20of%20two%22)
  and [OpenAIRE](https://api.openaire.eu/search/publications?keywords=Erdos%20Gyarfas%20conjecture&format=json).
  I checked version relations and examined possible complete claims.
  The [Guillem Duran Ballester deposit](https://doi.org/10.5281/zenodo.22019344)
  must be distinguished from the [revised manuscript](https://github.com/FragileTech/hypostructure/blob/ce38eab15f90798d11e2455d7df769571e77e5fe/to_formalize/erdos_64_proof.tex),
  which leaves residual cases. For [Anderson](https://doi.org/10.5281/zenodo.18106719),
  package C, 1.1, a cycle-space sum need not be one simple cycle. For
  instance, the sum of two opposite faces of a cube is disconnected.
  Package D, 2.2, gives no derivation of the required negative mass.
  I could not verify a full resolution there.
* GitHub searches included code, issues, PRs, repository histories,
  authors, branches, forks, discussions and releases, including personal
  formalization projects. I checked the Erdős problem record,
  [the Omega tracker](https://github.com/the-omega-institute/trureturing/issues/14793),
  [the DeepMind statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/64.lean)
  and research trackers. I followed backwards references and checked
  Semantic Scholar forward records for [the 1997 source](https://doi.org/10.1016/S0012-365X%2896%2900173-2)
  and arXiv:2605.22844 and 2609.28594. OpenAlex citing-work requests
  returned HTTP 429. Indexing lags, inaccessible versions, unpublished
  work and other names can hide overlap. Neither a negative search nor
  a claimed solution on a tracker establishes the status of the problem.

The more specific search used `shallow clique minor`, `treewidth Gyarfas`,
`well-linked`, `admissible paths`, `LinearTreewidthRouting`,
`Erdos64 treewidth` and `group-labelled path lengths`. The GitHub search
also found [Cameron Lyons's rooted width-three argument](https://github.com/Cameron-Lyons/formal-math-lab/blob/38106d72c9812c4edcfb8de714539c71d40d2506/erdos/64-power-of-two-cycles/notes/treewidth-three.md).
[Reid Kawane's archive](https://doi.org/10.5281/zenodo.24865445) describes
finite obstructions at small widths. I read the record, without rerunning
its certificates. One GitHub code query was rate-limited, and several
multi-phrase Zenodo queries returned 400. I repeated them as plain terms.

### Checking an earlier claim at large width

[Gulmohar, Zenodo version 1.0.1](https://doi.org/10.5281/zenodo.22697825)
of 10 September 2026 claims the stronger absolute-width conclusion in
Theorem 5.2. I checked the deposit checksum, both copies of the paper
and the source. The related GitHub repository returned 404. The proof
infers that for fixed positive constants $`C_1,C_2`$ and every
sufficiently large $k$, having treewidth at least the grid threshold
$`w(k)`$ forces all even lengths from $`C_1 k`$ to $`C_2 k^2`$.
This intermediate assertion fails even under the degree hypothesis.

Indeed, fix such a $k$ with an even integer in this interval. Start
with a clique of order greater than $`w(k)+3`$. Replace each edge by
a private path of length greater than $`C_2 k^2`$. At each new vertex
attach by one bridge a separate cubic graph of girth greater than
$`C_2 k^2`$. The result has minimum degree at least three, still has
the clique minor, and has no cycle in the stated range.

For completeness, the cubic graphs here exist by starting with $K_4$
and repeatedly lifting a connected cubic graph $J$ to the graph on
pairs $`(v,S)`$ with $`v\in V(J)`$ and $`S\subseteq E(J)`$. Over
$`e=uv`$ join $`(u,S)`$ to $`(v,S\triangle\{e\})`$. Take a connected
component each time. The projection is locally bijective, so a shortest
cycle projects to a closed nonbacktracking walk. Such a walk of length
at most the old girth would have to be a simple cycle of that girth.
It would flip each of its edge coordinates once and could not close.
Thus the girth increases strictly. This refutes the proposed interval
step only. It does not refute the stated absolute-width conclusion.
