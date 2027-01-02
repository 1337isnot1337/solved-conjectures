# The bounded critical cubic closure is three-vertex-connected

This continues the [bounded cubic closure](GLOBAL-SINGLE-ZERO.md#8-a-bounded-cubic-closure-sharpens-the-boundary-reduction)
and retains the original marked minimum. The resulting zero-boundary
critical graph is three-vertex-connected. Its four or five cubic vertices
retain their specified positions in the bounded added tree. The proof
combines exact transfer supports across a separator with the original
seven deleted incidences; it does not bound the ordinary order.

## 1. Setup and two-connectivity

Retain the old quotient $`(Q,\beta)`$, added tree $`C`$, original
three-corner core $`T`$, and parameters $`a,b`$ from the linked closure
construction. Here $`b`$ is the boundary-support size, and $`a`$ counts
the old zero-boundary cubics after degree two has been excluded.

Let $`J`$ be the resulting closure. It is a simple,
connected, bridgeless zero-boundary graph, infeasible for nowhere-zero
$`\mathbf F_3`$ flows, but every proper vertex partition has a feasible
quotient. Its measure satisfies

```math
\mu(J)\le\mu(H)-30.
```

It has four or five cubic vertices, and all its three-edge cuts are
cubic stars. As an available global input, it also has a nowhere-zero
4-flow by da Silva and Lucchesi,
[Proposition 3.10, printed pp. 8–9](https://ic.unicamp.br/~reltech/2007/07-21.pdf):
every edge-3-critical graph has such a flow. The argument below does not
need this additional input.

The [original minimum](MARKED-CORE.md#the-counterexample-class-and-source-scope)
$`H`$ ranges over bridgeless marked
multigraphs with at most three marks, every three-edge cut separating
the marks. In particular its definition does not exclude two-edge cuts.

The graph $`J`$ has no articulation. If $`v`$ were one, contracting
all but any one component of $`J-v`$ into $`v`$ would give a proper,
flowable quotient. Its restriction is a zero-boundary flow on that
component together with $`v`$. These flows glue over their common vertex,
contradicting infeasibility of $`J`$. Thus $`J`$ is two-vertex-connected.

For distinct vertices $`u,v`$, a nontrivial $`uv`$-piece is a component
of $`J-\{u,v\}`$ together with the two poles and all incident edges
from that component. Each such piece attaches to both poles. If the edge
$`uv`$ exists, count it as a separate trivial piece. The pieces partition
the edge set and meet only in the two poles.

## 2. A unique piece transmits a nonzero value

For a piece $`B`$, let $`A_B\subseteq\mathbf F_3`$ be the set of
possible divergences at $`u`$ in a nowhere-zero assignment on all its
edges that conserves at every vertex other than $`u,v`$. The divergence
at $`v`$ is then its negative. The quotient $`J/(u=v)`$ is flowable;
restriction to each piece shows $`A_B\ne\varnothing`$. For a direct
edge piece this is immediate even though the quotient discards it.
Negating all values shows that each support is one of

```math
\{0\},\qquad\{1,-1\},\qquad\{0,1,-1\}.
```

The graph $`J`$ is flowable exactly when values selected from these
supports can sum to zero. Any number $`k\ge2`$ of nonzero values in
$`\mathbf F_3`$ can be signed to sum to zero: use opposite pairs when
$`k`$ is even, and one uniform triple plus pairs when $`k`$ is odd.
Consequently exactly one piece has support $`\{1,-1\}`$, and every
other piece has support $`\{0\}`$. Call the first piece active and
the others inactive. No piece has the third support above.

## 3. Criticality passes to the pieces

The general inheritance statement is classical: da Silva and Lucchesi,
[Theorem 4.6, printed pp. 12–13](https://ic.unicamp.br/~reltech/2007/07-21.pdf),
decompose a vertex-critical graph across a two-vertex separator into one
critical side and the other side with an added pole edge, for prime
modulus. Their vertex criticality uses arbitrary vertex-pair
identifications. We retain the explicit transfer argument here to track
each piece, its cubic vertices and the original marked-minimum budget.
The reconstruction-specific conclusion is the three-vertex-connectivity
proved in Section 5, not the general decomposition theorem.

For an inactive nontrivial piece $`B`$, add a fresh edge $`uv`$ and
write $`B^+=B+uv`$. This is nonflow: the added edge contributes a
nonzero transfer, whereas $`B`$ only permits zero. The graph $`B`$
itself has a nowhere-zero zero-boundary flow, so it is bridgeless;
thus $`B^+`$ is connected and bridgeless as well.

The graph $`B^+`$ is fully partition-critical. To see this, first
identify two of its vertices other than the pair $`u,v`$. Make the
same identification in $`J`$. A flow of that proper quotient still
has nonzero transfer on the unchanged active piece and zero transfer
on every other inactive piece. Its restriction to the identified
$`B`$ therefore has nonzero transfer. A nonzero value on the fresh
edge cancels it, giving a flow of the corresponding quotient of
$`B^+`$. If $`u,v`$ themselves are identified, use the restriction of
a flow of $`J/(u=v)`$; the fresh edge is then a discarded loop.
Flowability persists through further identifications, proving the
full partition statement.

The active piece $`A`$ itself is likewise fully critical for zero
boundary. It has no zero-boundary flow. For any identification of two
of its vertices other than the pair $`u,v`$, a flow of the corresponding
quotient of $`J`$ restricts to zero transfer on the identified $`A`$,
since every other piece still permits only zero. The pair $`u,v`$
is handled by $`J/(u=v)`$, as before.

If $`A`$ has an ordinary graph bridge $`e`$, that bridge separates
$`u`$ from $`v`$: a feasible nonzero-transfer assignment on $`A`$
would otherwise have a nonzero value across a cut whose total prescribed
boundary is zero. If $`A`$ contained another edge $`f`$, contracting
$`f`$ would retain $`e`$ as a bridge and retain distinct poles. Indeed
an edge directly joining the poles could not coexist with a bridge
separating them, and a bridge has no parallel mate. The quotient of
$`A`$ would still have no zero-boundary flow, contradicting its full
criticality. Thus an active piece with a bridge is exactly the single
edge $`uv`$. Every nontrivial active piece is bridgeless.

For each nontrivial piece the corresponding graph, $`A`$ or $`B^+`$,
is now a simple connected bridgeless fully zero-boundary critical graph
of measure at most

```math
\mu(J)+1\le\mu(H)-29.
```

Its private one-zero witnesses exclude degree two, and the
[saved critical two-/three-cut gluing argument](GLOBAL-SINGLE-ZERO.md#at-least-three-boundary-entries-remain-nonzero)
leaves only cubic-star
three-cuts. If it had at most three cubics, mark them, adding a second
arbitrary mark when there is only one. It would be an admissible smaller
nonflow graph in the original $`H`$ class. Therefore it has at least
four cubic vertices.

Every vertex of a piece other than its poles has exactly its degree in
$`J`$. At most two of the four required cubics can be the poles. Hence

```math
\text{every nontrivial }uv\text{-piece contains at least two
cubic vertices of }J\text{ outside }\{u,v\}.
```

This assertion also accounts for the active piece; it does not merely
bound the number of inactive pieces.

## 4. All two-vertex separators are in one bounded frame

Suppose $`\{u,v\}`$ is an actual two-vertex separator. There are at
least two nontrivial pieces. Since $`J`$ has at most five cubics, the
preceding bound allows exactly two such pieces.

Both poles have degree at least five. If the active piece is nontrivial,
its pole degree is at least three, and the other piece has pole degree
at least two because its capped graph has minimum degree three. If the
active piece is the direct edge, its two inactive pieces each contribute
at least two incidences and that edge contributes one. In either case

```math
\deg_J(u),\deg_J(v)\ge5.
```

In particular neither pole is cubic. Each connected component of the
induced cubic subgraph must lie wholly in one nontrivial piece, and the
two pieces must each receive at least two cubic vertices.

Recall the placements from the bounded closure. Without a final
identification the cubics induce a connected tree, or a three-vertex
path together with an isolated cubic. Neither placement can be separated
into two unions of connected components each having at least two
vertices. Therefore $`J`$ has no two-vertex separator in these situations.

It remains possible that exactly one tree vertex was identified with an
old vertex; denote its image by $`z`$. There are then exactly four
cubics, namely all other vertices of the five-vertex tree $`C`$. The
image of $`C`$ in $`J`$ is still connected and contains all four cubics.
Every vertex of that image except $`z`$ is cubic. A two-vertex separator
cannot contain a cubic, so it must contain $`z`$; otherwise this whole
connected image would survive in one component and no other piece could
contain two cubics. Thus

```math
\text{every two-vertex separator of }J\text{ contains the same vertex }z.
```

This is a consequence of the retained tree placement, not a general
bounded-cubic critical-graph assertion.

## 5. The deleted-incidence budget excludes the anchored separator

### Separator poles would have degree exactly five

Suppose $`\{u,v\}`$ is a separator. There are exactly two nontrivial
pieces, and the four cubics are split two per piece. Each associated
critical graph therefore has exactly two cubic vertices away from its
poles. Since it must have at least four cubics, both poles have degree
exactly three in that associated graph.

If the active piece is nontrivial, it contributes degree three at each
pole. The other piece is inactive, and adding its new edge $`uv`$
makes each pole cubic; it therefore contributes degree two in $`J`$.
There is no direct edge $`uv`$ in this situation, since such an edge
would itself be an active piece. Thus each pole has total degree five.

If the active piece is the direct edge $`uv`$, the two nontrivial
pieces are both inactive and each contributes degree two at each pole.
The direct edge adds one. Again,

```math
\deg_J(u)=\deg_J(v)=5.
```

This uses the exact internal cubic allocation, not only the earlier
lower bound on pole degrees.

### The mandatory fused pole has degree at least six

Let $`k_v`$ be the number of original deleted incidences crossing the
$`T`$-preimage of a quotient vertex $`v`$, as in the closure proof.
In the fusion situation $`b=7`$. Each of the seven supported vertices
of $`Q`$ consumes at least one deleted incidence, and the total number
of such incidences is at most seven. Consequently

```math
k_v=1\quad\text{on }\mathop{\mathrm{supp}}\beta,
\qquad k_v=0\quad\text{off }\mathop{\mathrm{supp}}\beta.
```

The original preimage of every quotient vertex is a proper ordinary
shore of $`T`$, with original cut at least five. Therefore

```math
\deg_Q(v)\ge4\quad\text{on }\mathop{\mathrm{supp}}\beta,
\qquad \deg_Q(v)\ge5\quad\text{off }\mathop{\mathrm{supp}}\beta.
```

The sole identification joins one tree vertex to one old vertex $`v`$.
The exact fused degree from the saved tree-part calculation is

```math
\deg_J(z)=\deg_Q(v)+\epsilon_v+3-2t_v,
\qquad 0\le t_v\le\epsilon_v\le1,
```

where $`\epsilon_v=1`$ precisely on the supported vertices. If
$`\epsilon_v=1`$, this is at least $`4+1+3-2=6`$. Otherwise it
is at least $`5+3=8`$. In either situation,

```math
\deg_J(z)\ge6.
```

But every separator must contain $`z`$, and every separator pole was
just shown to have degree five. This contradiction excludes all
two-vertex separators. The two-vertex-connectivity proved in Section 1
of $`J`$ and its at least four cubic vertices now imply that $`J`$
is three-vertex-connected.

The closure retains its bounded frame, complete boundary-response origin
and weighted cut-packing data. No arbitrary bounded-cubic classification,
order bound or nowhere-zero $`\mathbf F_3`$ flow for $`J`$ is used or
concluded.

## Verification and scope

On November 30, 2026, the coordinating and independent five-flow
reviewers passed the actual separator proof and its integrated file,
including the transfer dichotomy, inherited full criticality, the original
bridgeless marked-class scope and common-anchor consequence. Both then
passed the actual supplemental proof that exact pole degrees and the
seven-incidence budget exclude that anchor. The earlier block-count
alternative has been replaced by this stronger conclusion.

Both reviewers then passed the strengthened integrated file and README,
including the inherited notation and final degree contradiction. Scoped
Markdown and whitespace checks passed. No graph census or numerical test
is used. No ordinary-order bound or nonvanishing conclusion is claimed.
The three-flow reviewer additionally read the actual 2007 technical
report's Proposition 3.10 and Theorem 4.6; their statements are reused and
attributed above, with no novelty claim for either classical result.
