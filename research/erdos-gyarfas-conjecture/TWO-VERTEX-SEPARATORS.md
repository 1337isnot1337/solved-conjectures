# Two-vertex separators in a least obstruction to Erdős–Gyárfás

Working note, 12 December 2026. [Tracking issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7658435954).
Written argument by eg07, AI-assisted research for Cinna Davis.
[Sources, overlap and arithmetic checks](TWO-VERTEX-SOURCES.md). No independent
review or formal verification. The general conjecture remains open here.

A **dyadic** is a power of two at least four. All graphs are finite, simple
and undirected. Lengths count edges of simple paths and simple cycles.

## Scope and dependencies

Assume a nonempty graph of minimum degree at least three with no dyadic cycle
exists. Let $N$ minimize order over nonempty graphs without a dyadic cycle,
of minimum degree at least two, with at most one bivalent vertex. Minimize
edge count next and on ties prefer a bivalent vertex. Call the result $H$.
Existence for this relaxed problem also implies existence for the original
problem by joining two copies at their sole bivalent vertex if needed.
Every cycle stays in one copy.

The one-defect comparison comes from the reduction of
[Ducoffe and Dumitru, Theorem 4.2](https://arxiv.org/abs/2609.28594)
and the specific minimum in
[EvanDashRust's terminal comparison](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/terminal_comparison.md).
We build on the same project's
[serial alignment](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/serial_alignment.md)
and [return paths](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/chain_returns.md).
During the investigation, an overlap check found the same author's
[12 December reassembly and linear bound](https://github.com/EvanDashRust/Conjecture-Killers/commit/863399ac88132f20c7400b373e0f75077376b0a1),
timestamped 19:33 UTC. That work already proves the connectivity
reduction, the restriction on shared joints and, using the detour
margin, the linear bound with maximum width in place of maximum
charge. We use its structural reduction as a starting point.

Here we bound aggregate excess even without the detour margin, and
obtain simultaneous coverage near both ends of a sum. We use smaller rings of actual
blocks, each at a scale with only one possible power. Varying identifications
there forces an interval near each end of the full sum. No assertion of
priority is intended.

Here are the conclusions, including the starting reduction.

* If $H$ has no bivalent vertex it is cubic and 3-connected.
* Otherwise delete the bivalent vertex $q$. Write $k$ for the number of
  nonbridge blocks of the resulting chain, with distinct entry and exit
  vertices in each. At most one interface is an identification. If there
  is one, the graph can also be realized at the same order and size as
  a cubic obstruction with two-edge cuts.
* Let $a_i,b_i$ be the shortest and longest entry-to-exit lengths of
  block $i$, each increased by one. Put $M=\max_i b_i$. Fewer than
  $44M+2$ blocks can have $b_i\ne 2a_i$. A more general bound below
  covers subchains with any exterior return path.
* **With the additional input** $b_i\ge 2a_i+1$ for all the blocks,
  the entire chain has $k\lt 40M$. The
  [detour margin manuscript](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/detour_margin.md)
  reports this input by an extensive computer-assisted argument. Its
  dependencies have not been independently verified here. All arguments
  up to the stated substitution are independent of that input.

## The minimum and the joints

We use the [serial reassembly argument](https://github.com/EvanDashRust/Conjecture-Killers/blob/863399ac88132f20c7400b373e0f75077376b0a1/Research/Erdos64/work/astra63/serial_reassembly.md).
In brief, $H$ is 2-connected by keeping a side of a cut vertex
avoiding the defect, then pruning a leaf if necessary. Without a
defect the minimum size forces cubicity. A two-vertex cut in a
2-connected cubic graph gives a two-edge cut by distributing
the cut vertices according to their majorities of neighbors.
Contracting one cut edge and subdividing the other preserves cycle
lengths, order and size while producing a preferred bivalent vertex.

With a defect $q$, both neighbors are cubic by minimality. The blocks
of $H-q$ form a chain between them. The end blocks are nonbridges
and there are no consecutive bridges. Each nonbridge block has
distinct ports and retains degree at least three at all nonports.
Both ports must be bivalent in the block by minimality. If $f$
interfaces are shared vertices, the full ring uses $k+1-f$ linking
edges including the two at $q$. For $f$ positive, reassemble with
that many single-edge links and identify the remaining interfaces.
The same crossing lengths, order and size result, now with minimum
degree three. This forces cubicity again, hence $f=1$.

In these comparisons a cycle meeting two blocks must traverse the
ring once. At a shared port a passage between blocks uses one edge
from each. Each interface can be crossed at most once. The used
interfaces thus form a nonempty even subgraph of the ring, hence the
whole ring. Conversely all choices of one port path per block give a
cycle when there are at least three blocks, or two with separate links.

## Smaller rings and two path lengths one apart

Let $U_i$ for $1\le i\le k$ be 2-connected graphs of orders $n_i\ge3$
with distinct ports, no dyadic cycle, and all nonports of degree at least
three. Assume

```math
                \sum_i(n_i-1)\le N.
```

They can be the blocks just considered or the nonbridge blocks on a
subchain with an exterior return. Set $S_i$ equal to the set of simple
port-path lengths increased by one. In addition to $a_i,b_i,M$ above,
put

```math
 A=\sum_i a_i,\qquad B=\sum_i b_i,\qquad E_i=b_i-2a_i,\qquad
 X=\sum_i\max(E_i,0),\qquad Y=\sum_i\max(-E_i,0).
```

Use subscripts $J$ for sums restricted to a set of indices $J$.
We have $2\le a_i\le b_i\le n_i$.

**Ring test.** If $j=|J|\ge3$ and $`\sum_{i\in J} n_i\lt N`$, then
for every integer $0\le t\le j$ the sum of the $S_i$ over $J$ contains
$D_t+t$ for some dyadic $D_t$. Indeed, assemble disjoint copies in a ring,
identifying ports at $t$ interfaces and using single edges at the others.
The graph is simple even with every interface identified, because there
are at least three pieces with two distinct ports each. Its minimum
degree is at least three and its order is below $N$. A dyadic cycle must
traverse the ring, by the passage argument above. Its length is a sum
of one charge from each block, minus $t$. Different tests can give
different powers.

Two sufficient conditions for the order test are $2(k-j)>j$ or
$2A_J\le A$. In the first, unused blocks contribute at least $2(k-j)$
to the budget. In the second, they contribute at least
$2(A-A_J)/3\ge 2A_J/3\ge4j/3$, since $n_i-1\ge 2a_i/3$. Either
contribution exceeds the extra $j$ needed for disjoint copies.

**Consecutive lengths.** For $n_i\lt N$, the set $S_i$ contains
consecutive integers. We give details to specify the minimum used.
This is the peripheral-cycle argument of
[BothShoreUnitSteps](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/BothShoreUnitSteps.md)
and [OddPeripheralTerminalLengths](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/OddPeripheralTerminalLengths.md)
in a setting with no internal degree losses.

In $U_i$ choose a smallest nonempty set $C$ avoiding both ports and
having at most two external neighbors. All nonports together qualify.
The external neighbors are precisely two vertices $x,y$ by 2-connectivity,
and $|C|\ge2$ by degree. Form $F$ on $C$ and these neighbors with all
induced edges and $xy$ added if absent. It is 3-connected. After deleting
at most two vertices, all surviving boundary vertices lie in the same
component if any survive. Any other component lies in $C$ and is
strictly smaller than $C$, since every surviving boundary vertex has a
neighbor there if $C$ is intact. If both boundary vertices are deleted
and the graph disconnects, take any component. Such a proper component
contradicts the choice of $C$ as only deleted vertices can be its
external neighbors in $U_i$.

Write $K=F-xy$, a dyadic-free subgraph of $U_i$. Each boundary vertex
has at least two incident edges in $K$, all other vertices at least
three. Both boundary degrees must be two by minimality. If $K$ were
bipartite, add $xy$ for like colors, or merge $x,y$ for opposite
colors. In the latter case the neighborhoods are disjoint and $xy$ is
absent. All new cycles are odd in either construction. This gives a
smaller obstruction of minimum degree three. Thus $K$ is nonbipartite.
As $F$ minus both boundary vertices is connected, bipartitions of
$F-x$ and $F-y$ would agree there after a possible reversal, giving a
bipartition of $K$. Assume $F-y$ contains an odd cycle.

Among odd cycles $Z$ avoiding $y$ maximize the order of the component
$L$ of $F-V(Z)$ containing $y$. At least three rim sites see $L$ by
3-connectivity. If any open arc between consecutive such sites $p,q$
is nonempty, no other component off the rim can touch both its
interior and the outside of the closed arc. Nor can a chord have such
ends. Indeed, a path through that component or the chord and either
of the complementary rim arcs between its ends give two cycles, one
odd. The odd choice avoids $y$ and releases at least one of $p,q$ to
$L$, a contradiction. But then deleting $p,q$ disconnects that open
arc from $L$. Thus every rim site sees $L$.

If $x$ is on the rim, use its two arcs to a vertex at distance
$(|Z|-1)/2$ and a fixed continuation to $y$ through $L$. Otherwise,
by vertex Menger, link $x,y$ disjointly to distinct rim sites and
stop at the first hits. Both outside portions lie in $L$ since $xy$
is an edge. Together with $xy$ they extend to a spanning tree of
$L$. Delete $xy$ from this tree and give each rim site the color of
a tree part it sees, retaining the two different colors at the chosen
hits. The step $(|Z|-1)/2$ is coprime to $|Z|$, so two rim sites this
step apart have different colors. The disjoint connections to $x,y$
through their tree parts can be joined with either rim arc, giving
two lengths one apart. Both paths avoid $xy$ in both cases.

Finally link the original ports disjointly to $x,y$ in either order
by 2-connectivity and Menger, allowing trivial paths at common sites.
The links cannot enter $C$ before reaching the boundary. Appending
them to each of the two paths lifts the difference to the required
ports.

## Two intervals at controlled cost

First, $Y\le12M$. Otherwise restrict to indices with $E_i\lt0$,
of total lower charge $A_0\ge Y>12M$. Sort them by nonincreasing
$(-E_i)/a_i$. Take a dyadic $P$ with $A_0/6\lt P\le A_0/3$ and
the first prefix $J$ for which $A_J>P$. Then $P>2M$, so $j\ge3$,
and $A_J\le P+M\lt A_0/2$. Its weighted average ratio is at least
$Y/A_0$, so $Y_J\ge A_JY/A_0>2M$. Thus $B_J=2A_J-Y_J\lt 2P$.
This contradicts the ring test at $t=0$.

**Interval bound.** Fix an integer $p\ge2$. If $k\ge20pM$, there are nonnegative integers
$\ell,h$ such that the sum of all the $S_i$ contains every integer in
a nonempty interval

```math
             [A+\ell,B-h],\qquad 2\ell+h\le 4M+X/p.
```

An interval of width at least $M$ extends over any unused block by
taking the two extreme choices $a_i,b_i$, since their difference is
at most $M$. This preserves the two losses relative to the extrema.

Call an index wide when $b_i>5a_i/2$. If there are at least $6pM$
wide indices, choose the $M$ with least $E_i$ among them. Their total
$E_i$ is at most $X/(6p)$. Each has $b_i-a_i\le3E_i$, so their total
width is at most $X/(2p)$. Take two consecutive choices per selected
index, obtaining an interval of width $M$ and combined losses at
most $X/(2p)$. Extending to all indices gives the assertion.

Otherwise at least $14pM$ indices have $b_i\le5a_i/2$. Take $14M$
of these with least $\max(E_i,0)$, with sum of positive parts at most
$X/p$. Split them into two pools of $8M$ and $6M$. Both constructions
below automatically meet the order test by $2(k-j)>j$.

* In the first pool sort by nondecreasing $b_i$. Let $R$ be the sum
  of the first $4M$ upper charges. Each $b_i\ge3$ by consecutive
  lengths, so $R\ge12M$. Choose a dyadic $P$ with $R\lt 2P\le2R$.
  The largest prefix $J$ with $B_J\lt 2P$ has $4M\le j\lt8M$, since
  the whole pool contributes at least $2R$. Also $B_J\ge2P-M$.
  For each integer $0\le t\le M$ we have
  $A_J-t\ge(2P-M)/(5/2)-M>P/2$ since $P>6M$, and $B_J-t\lt 2P$.
  The ring test forces precisely $P$ as the dyadic. Thus this sum
  contains $[P,P+M]$. Its lower loss satisfies
  $2\ell=2(P-A_J)\le M+X_J$.
* In the second pool sort by nondecreasing $a_i$. Put $T$ equal to
  the sum of the first $2M$ lower charges, at least $4M$. Choose a
  dyadic $Q$ with $T\le Q\lt 2T$. The first prefix $I$ with
  $A_I>Q+M$ exists since the whole pool gives at least $3T$. It has
  more than $2M$ members and $A_I\le Q+2M$. Now $A_I-t>Q$ and
  $B_I-t\le(5/2)(Q+2M)\lt4Q$ for $0\le t\le M$. The sole possible
  dyadic in these tests is $2Q$. Hence the sum contains
  $[2Q,2Q+M]$, with upper loss $h=B_I-2Q-M\le 3M+X_I$.

Extend each interval separately over all the unused blocks. The two
extensions intersect, since one can choose simultaneously a sum in
each of the two original intervals and arbitrary charges elsewhere.
Their union covers the stated interval with the required losses, as
$X_I+X_J\le X/p$.

## Arbitrary exterior returns

Suppose a chain of these blocks occurs in $H$ with $f$ joints
identified and the other successive pairs linked by single edges.
Assume a path of length $r\ge1$ joins the first and last ports,
internally disjoint from the chain, using no chain edge. Put $e=r-1-f$.
Every sum of charges plus $e$ gives a cycle length. Indeed the
$k-1-f$ linking edges and the return supply exactly $k+e$ edges
and the block paths concatenate without a repeated site. The union
has at least $`\sum_i(n_i-1)`$ vertices, as required.

Take $p=2$. For $k\ge40M$ the shifted lower endpoint $A+e+\ell$ is at least
$k+1$. The shifted upper endpoint is strictly below twice it, since
otherwise the covered interval hits a dyadic. Consequently

```math
 X-Y=B-2A\lt e+2\ell+h\le e+4M+X/2,\qquad
 X\lt 8M+2Y+2e\le32M+2e.
```

Thus fewer than $44M+2e$ indices can have $b_i\ne 2a_i$ in this
range of $k$. Without a restriction on $k$ the bound is the maximum
of $40M$ and $44M+2e$. In the full chain through $q$ take $r=2$
and $e=1-f\le1$, proving the bound $44M+2$ stated above.

If every $b_i\ge2a_i+1$, then $Y=0$ and $k\le X$, giving

```math
                  k\lt\max(40M,8M+2r-2-2f).
```

For the full chain this gives $k\lt40M$. The hypothesis in raw
lengths is longest at least twice shortest plus two. No assumption
about the number of different terminal lengths, their gcd, the
maximum degree or the order of the largest block is needed for these
estimates.

The analysis leaves short chains, arbitrarily large pieces and the
3-connected case. In particular, spanning a dyadic between the two
extreme lengths of one piece does not show that the dyadic occurs.

## A simultaneous gap, measured in omitted lengths

The same proof locates a large gap even when the largest block
charge is unbounded relative to the number of blocks. Compare the
[block width jump](https://github.com/EvanDashRust/Conjecture-Killers/blob/863399ac88132f20c7400b373e0f75077376b0a1/Research/Erdos64/work/astra63/chain_jump.md),
which concerns a width exceeding one percent of earlier lower charges
under the detour input. We work with consecutive differences and can
measure against almost the entire preceding width.

In the chain with a return, choose **any** index set $I$ of size at
least $20pM_I$, where $M_I$ is its largest upper charge, and
$p\ge2$ is an integer. Write $w_i=b_i-a_i$, let $W_J$ denote the
sum of widths over $J$, and put $C=4M_I+X_I/p$. Suppose

```math
                    X-Y-e\ge C .
```

This assumes only a total surplus. For example the detour input
suffices if $e\le k/4$, since $X\ge k$, $Y=0$ and
$C\le k/10+X/2$. Then there is a nonempty set of remaining blocks
$R$ disjoint from $I$ such that **each** $j$ in $R$ has two
successive elements of $S_j$ differing by more than

```math
       1+W_J-C \ \ge\ 1+\left(1-\frac{6}{5p}\right)W_J,
       \qquad J=\{1,\ldots,k\}\setminus R .
```

To prove this, first use the interval bound on $I$ alone, with
the same budget $N$. Keep extending by any unused block whose
largest gap is at most one plus the current interval width. The
translates then unite into one integer interval, with no further
endpoint losses. If all blocks were used the shifted interval
would cover a dyadic, as its upper endpoint would be at least twice
its lower endpoint. Thus at termination, for the used set $J$ and
the remaining set $R$, every remaining largest gap exceeds
$1+W_J-\ell-h$. Finally $X_I\le W_I$ and
$4M_I\le W_I/(5p)$, since every width is positive.

There is also a test at **every** relevant scale simultaneously.
Write $T_R$ for the sum of the remaining $S_j$, and let $L_0$
and $U_0$ be the endpoints of the obtained interval on $J$, before
adding $e$. For every dyadic $D$ with
$A_R+L_0+e\le D\le B_R+U_0+e$ the entire integer interval

```math
                     [D-e-U_0,D-e-L_0]
```

is missing from $T_R$. It lies strictly between $A_R$ and $B_R$
because both extremes belong to $T_R$. In particular both the total
width jump and a single missing length test can underestimate the
restriction on the remaining choices.

The same reasoning works on the actual return spectrum when the
chosen blocks are a subchain. Use the return lengths in place of
$T_R$ and the shift $-1-f$ in place of $e$. An actual return may
visit other blocks in ways not expressible by independent choices.
Only disjointness from the chosen subchain is necessary.
