# Compatible chains for every simultaneous cycle state

All matching augmentations in the reviewed zero-cost cycle states can
be tested in one physical graph of maximum degree two. There are at
most $`u`$ candidate chains, where $`u`$ is the unmatched-leaf count.
A chain works in some state exactly when it never requires both settings
of the same cycle. At the chosen minimum, one conflicting pair of
settings on each chain certifies the absence of an augmentation in every
state. Neither $`u`$, chain lengths nor physical boundary sizes are
bounded by this reduction.

Retain the [full variable-pole minimum](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum)
and the [third and fourth objectives](POLE-REVERSAL-SURPLUS-EXCLUSION.md#1-refine-the-minimum-while-retaining-both-original-objectives).
Use the complete [ZC cycle construction](MATCHED-FLEXIBLE-CORRIDOR-EXCHANGES.md#6-a-zero-cost-cycle-preserves-the-whole-matching-response)
and its [simultaneous states](MATCHED-FLEXIBLE-CORRIDOR-EXCHANGES.md#7-simultaneous-switches-and-physical-exterior-incidences),
starting from one actual maximum matching $`N`$ of the physical leaf
graph $`E`$ on $`Z`$. This is a matching obstruction, not an edge-cut
or width bound for the original graph.

## 1. Complementary physical pair matchings on each cycle

Let $`Q_1,\ldots,Q_s`$ be any collection of the zero-cost cycle
components of $`B=F\cup N`$ covered by ZC. On $`Q_j`$, let
$`N_j^0`$ be its old matching connectors and $`N_j^1`$ the newly
saturated tail-one edges after the switch. The cycle has $`4m_j`$
vertices. Its old and new leaf sets $`Y_j^0,Y_j^1`$ partition all
these vertices, each with $`2m_j`$ elements. Thus

```math
P_j=N_j^0\cup N_j^1
```

is a fixed physical perfect matching of the whole cycle vertex set.
Its pairs carry labels $`(j,0)`$ or $`(j,1)`$ according to their
matching. A pair is active precisely in that bit state.

Every other edge of $`Q_j`$ has old tail allocation two in the ZC
traversal. It stays flexible in both states and never belongs to the
physical leaf graph, even when both endpoints are leaves. At each cycle
vertex, the one incidence outside the physical cycle is saturated and
unchanged. It may be a chord, join another switched cycle or meet any
outside vertex. No external owner is identified away.

Outside these cycles retain only old pole-free flexible leaves. Let
$`V_*`$ be their union with every vertex of the chosen $`Q_j`$.
The old unmatched-leaf set $`U_0`$ lies outside these cycles and is
unchanged in every state. All vertices of $`V_*\setminus U_0`$
are paired by the physical matching

```math
P_*=\left(N\setminus\bigcup_j N_j^0\right)\cup\bigcup_jP_j.
```

Outside matching pairs are always active; cycle pairs are active in
exactly one bit state. Each pair has one selected and one unselected
endpoint.

## 2. Exact residual edges and a degree-two graph

Let $`D_*`$ contain the physical edges with both endpoints in $`V_*`$
that are saturated with unchanged allocation and do not belong to
$`P_*`$. At a cycle vertex, these are its third incidences outside
the cycle. At a retained outside leaf, they are its saturated incidences
other than its fixed matching edge, if matched. Incidences to vertices
outside $`V_*`$ are discarded from this matching model only; they
remain actual edges of $`G`$.

For every complete bit assignment $`\epsilon`$, the exact leaf graph is

```math
E_\epsilon=
 \{\text{active edges of }P_*\}
 \cup\{e\in D_*:\text{both endpoints of }e\text{ are active}\}.
\tag{CG1}
```

Vertices of $`U_0`$ are always active. An outside matched leaf has
one remaining saturated incidence after removing its fixed matching
edge. A cycle vertex has one third incidence. An unmatched outside
leaf has at most two retained saturated incidences. Contract all
physical pairs in $`P_*`$ and retain the $`D_*`$ edges, obtaining
a multigraph $`K_*`$ with

```math
\Delta(K_*)\le2. \tag{CG2}
```

Each pair vertex has at most one retained incidence from each of its
two physical endpoints. If its degree is two, entering one port and
leaving the other therefore uses different endpoints. Parallel edges
remain distinct physical incidences. A loop on a contracted pair is
impossible in the simple original graph, since the pair edge already
joins its endpoints. No simplicity of $`K_*`$ is asserted.

The roots of $`K_*`$ are the uncontracted vertices of $`U_0`$.
Every other vertex represents a physical pair, either always active
or carrying one bit label. Its exact state graph is obtained by deleting
inactive pair vertices. Deletion adds no fictitious connecting edge.

## 3. A compatible chain is exactly a possible augmentation

A root-to-root chain is a path in $`K_*`$ with distinct root endpoints
and no root internally. Once a route leaves a root, the degree bound
forces it until it reaches a root or a degree-one end. A return to the
starting root is not an augmenting chain. Counting physical incidences,
there are at most $`|U_0|=u`$ root-to-root chains: each uses two root
incidences, every root has degree at most two, and each such incidence
belongs to at most one chain. Parallel physical choices are retained.
A component without two roots gives no augmenting path.

A chain is compatible if its pair vertices can all be active in one
assignment. The exact condition is

```math
\text{for no }j\text{ does the chain contain both a }(j,0)
\text{ pair and a }(j,1)\text{ pair}.
\tag{CG3}
```

If CG3 holds, assign each visited cycle its required bit and choose
the remaining bits arbitrarily. Insert the contracted pair edge at
every internal chain vertex. The one-incidence-per-endpoint property
gives a simple physical path alternating between $`D_*`$ edges and
active matching edges. It starts and ends with $`D_*`$ edges, and
its endpoints are unmatched. Hence it is an actual augmenting path
for the constructed matching in that state.

Conversely, an augmenting path in any state alternates between its
active pair edges and other leaf edges. By CG1 all those other edges
belong to $`D_*`$. An unmatched root cannot occur internally on an
augmenting path, so contraction gives a root-to-root chain in $`K_*`$.
Its labels are active in one state and satisfy CG3. Therefore

```math
\begin{gathered}
\text{some simultaneous cycle state has an augmenting path}
\\ \Longleftrightarrow
\text{ }K_*\text{ has a compatible root-to-root chain}.
\end{gathered}\tag{CG4}
```

This is not reachability in the union of the state graphs. A chain
requiring opposite settings of one cycle is expressly rejected. Nor
does it assume that individually allowed edges extend jointly: each
state's complete matching is the one already constructed by ZC.

## 4. The obstruction and its physical limits

ZC proves the constructed matching is maximum in every state. Thus
every root-to-root chain of $`K_*`$ contains both labels of at least
one cycle. Choose one such cycle and two oppositely labeled pairs for
each chain. At most $`u`$ conflict witnesses then certify the absence
of an augmentation in all simultaneous states, without enumerating
the $`2^s`$ assignments.

This controls the form of the obstruction, not its size in $`G`$.
The number $`u`$ has no upper bound here. A chain or its witnessing
cycle can have arbitrarily many vertices under the established results.
Discarded incidences to ordinary internal vertices, pole components or
other non-leaves have not disappeared from $`G`$, and every flexible
cycle edge remains there. CG2 consequently gives neither an original
edge-cut bound nor a response-preserving compression. A further argument
must break a state conflict or control these physical exits.

The [directed cycle-state packet theorem](DIRECTED-CYCLE-STATE-PACKETS.md)
handles every root-free cycle component of this same graph. Surviving
directed cycles supply the lost-arc bypasses, excluding the negative
interface from those components. An exact exterior-pair cost and its
equality exchange preserve the physical matching response; roots, path
lengths and discarded incidences remain unbounded.

## Written-proof review

The author wrote and reread the complete CG1--CG4 proof. The coordinating
and three-flow researchers independently read the full actual draft and
passed it. They checked the complementary pair partition, edges flexible
in both states, exact active leaf graph, one incidence per pair endpoint,
parallel-edge and root-stopping guards, both directions of the physical
chain lift, and the at-most-$`u`$ conflict certificate. The original
physical exits and unbounded quantities remain explicit.

The author reread the entire saved proof and both navigation changes.
Both independent reviewers then read the complete actual saved proof
and navigation diffs, verified all three physical hashes and all four
local dependency targets, and passed the package. Scoped Markdown,
delimiter, control-byte, link and whitespace checks passed. No new
external theorem, numerical test, formal verification or finite-core
conclusion is claimed.
