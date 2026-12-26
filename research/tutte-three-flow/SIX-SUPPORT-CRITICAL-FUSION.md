# Boundary cancellation and the surviving critical fusion

In the [rebuilt six-support branch](SIX-SUPPORT-BUNDLE.md), the exceptional
degree-two boundary vertex cannot have both neighbors carrying its own
boundary sign. This gives a choice of the cubic cap with three distinct
attachment owners on its first pair. If the chosen initial cubic $`P_5`$
closure has a proper infeasible critical quotient, exactly one ordinary
vertex is fused with the central path vertex. All other fusions are
excluded by the saved original-minimum reductions.

This argument leaves two possibilities: the initial five-cubic closure
is already critical, or the central fusion leaves two disjoint cubic
edges. The [subsequent normalized descent](CRITICAL-FIVE-PATH-DESCENT.md)
excludes the former. No ordinary-order bound or inherited original port
history is asserted.
The [central-fusion continuation](CENTRAL-SIX-SUPPORT-DESCENT.md) now excludes
the latter with a separate simultaneous wiring and normalization argument.

## 1. Delete a uniquely determined two-edge boundary response

Let $`w`$ be the supported degree-two vertex of $`Q_*`$, and write
$`\beta_*(w)=\eta\in\mathbf F_3^\times`$. The six supported entries
have three signs of each kind. Every other supported vertex has degree
at least four, and every unsupported vertex degree at least five.
The graph is simple, connected, bridgeless and fully partition-critical
for its prescribed boundary.

Suppose the distinct neighbors $`r,s`$ of $`w`$ both have boundary
$`\eta`$. Conservation at $`w`$ forces its two outgoing nonzero values
to be $`-\eta,-\eta`$. Their values at $`r,s`$ are both $`\eta`$.
Delete $`w`$ and its two edges, and change the boundaries at $`r,s`$
to zero. Call the result $`(Q_0,\beta_0)`$. Exactly three supported
vertices remain, all with boundary $`-\eta`$.

The old and new boundary problems are feasible simultaneously, by
extension or restriction of these two fixed values. Thus $`Q_0`$ is
infeasible. It is also fully partition-critical. Identify any two of
its vertices in $`Q_*`$ and restrict a flow of that proper quotient.
The two edges at $`w`$ remain nonloop and their values remain uniquely
fixed, even if $`r,s`$ are identified. Removing them gives the required
flow on the quotient of $`Q_0`$. Further identifications preserve it.

Only $`r,s`$ lost an edge, so $`Q_0`$ has minimum degree at least
three and only these two vertices can be cubic. There are at least five
vertices. It is connected: removing a degree-two vertex from the
bridgeless $`Q_*`$ cannot disconnect its two neighbors, since either
incident edge would then have been a bridge.

## 2. A three-charge closure contradicts the original minimum

Every bridge of $`Q_0`$ separates nonzero total boundary. Otherwise
identify two vertices within one of its shores of size at least two.
Such a shore exists because $`|V(Q_0)|\ge5`$. The bridge and its
zero boundary sum persist in that quotient, making a nonzero flow
impossible, contrary to full criticality.

Attach a new cubic $`t`$ to the three supported vertices. Its uniform
tuple cancels $`\beta_0`$ up to global sign, so the zero-boundary closure
$`J_0`$ is nonflow. It is bridgeless. Old nonbridges retain their cycles;
each old bridge has supported vertices on both sides and gains an
alternate path through the star. Each star edge lies on a cycle through
the connected old graph and another attachment.

Only $`r,s,t`$ can be cubic. The supported old vertices gain one edge
and have degree at least five. The measure is

```math
\mu(J_0)=\mu(Q_*)-3+4
=\mu(Q_*)+1\le\mu(K)-5<\mu(H).
```

Criticalize while keeping infeasibility. No bag contains two old
$`Q_0`$ vertices: identifying them first permits a boundary flow,
which extends over the fixed star tuple. A nontrivial bag therefore
contains $`t`$ and one old vertex. If the old vertex is supported its
fused degree is at least $`4+1+3-2=6`$; otherwise it is at least
$`3+3=6`$. No new cubic is created. Quotient cuts pull back, preserving
bridgelessness. The final critical graph has at most three cubics,
contrary to the [original-minimum consequence](LEAST-NORMALIZED-CRITICAL-REBUILD.md#7-incidence-signs-exclude-zero-and-two-supported-boundary-entries).

Hence the two neighbors of $`w`$ cannot both have boundary $`\eta`$.
Besides $`w`$, exactly two support entries have that sign. At least
one lies away from both neighbors. Choose it as the other port at the
endpoint of the added $`P_4`$ attached to $`w`$. The first cubic pair
then has external owners $`r,s,p_1,z`$, with $`r,s,p_1`$ distinct
before any identification with $`z`$.

This does not give the full port hypothesis of the original two-pair
descent. If the fused vertex $`z`$ is a neighbor of $`w`$ and also
owns a port in the other family, both families can repeat $`z`$.
Disjoint marked edges in a later replacement require a fresh proof.

## 3. A proper criticalization has exactly one fusion

Return to the chosen initial closure, and now call it $`J_{\mathrm{init}}`$.
Its five cubics induce

```math
w-t_1-t_2-t_3-t_4,
```

where the $`t_i`$ are the four added tree vertices. Every ordinary
degree is at least five, and
$`\mu(J_{\mathrm{init}})\le\mu(T)+6\le\mu(H)-34`$.
The old graph has at least six vertices and at most one tree attachment
at each old vertex.

Choose any fully critical infeasible quotient $`J`$. The
[closure-bag bounds](LEAST-NORMALIZED-CRITICAL-REBUILD.md#8-a-cubic-closure-with-one-explicitly-charged-exception)
still apply: no bag contains two old vertices, and no nontrivial bag
creates a cubic. The final graph must have at least four cubics, so at
most one of the initial five can be absorbed.

A tree-only nontrivial bag absorbs two cubics. A bag containing $`w`$
and a tree vertex does too, as does one containing two tree vertices
and an ordinary old vertex. Two separate nontrivial bags would also
absorb at least two. Consequently either $`J=J_{\mathrm{init}}`$, or the
entire partition has exactly one nonsingleton bag: one ordinary old
vertex $`z_0`$ and one added cubic $`t_i`$.

In the proper-quotient case, let $`z`$ be their image, and let $`\epsilon\in\{0,1\}`$ indicate
whether their attachment edge exists. Then

```math
\deg_J(z)=\deg_{J_{\mathrm{init}}}(z_0)+3-2\epsilon\ge6,
\qquad
\mu(J)=\mu(J_{\mathrm{init}})-1-\epsilon\le\mu(T)+5.
```

All other ordinary degrees remain at least five. The remaining cubics
induce exactly the initial path with $`t_i`$ removed.

## 4. All such quotients are three-vertex-connected

For the remainder of the argument, assume the quotient is proper, so
$`J`$ has exactly four cubics.

The graph $`J`$ is simple, connected and bridgeless, fully critical for
zero boundary, with only cubic-star three-cuts. Its measure margin is
stronger than $`\mu(H)-30`$. The
[generic critical separator proof](CUBIC-FRAME-SEPARATORS.md#3-criticality-passes-to-the-pieces)
therefore applies: each nontrivial two-pole piece contains at least two
cubics away from its noncubic poles. With four cubics, the two pieces
would each contain exactly two.

If the four cubics form $`P_4`$ or $`P_3`$ plus an isolated vertex,
that allocation is impossible. If they form two disjoint edges, the
retained image of the original path connects them through $`z`$.
Every separator must therefore contain $`z`$; otherwise that entire
image survives in one piece.

Each associated critical piece has exactly two internal cubics and
requires at least four in total. Both poles must be cubic in its
associated critical graph. Their full degree in $`J`$ is then exactly
five: either $`3+2`$ from the active and inactive pieces, or $`2+2+1`$
when a direct pole edge is active. This contradicts $`\deg_J(z)\ge6`$.
Thus every such $`J`$ is three-vertex-connected.

The [arbitrary-degree low-cut theorem](LOW-CUT-STRUCTURE.md) now gives
only adjacent-cubic-pair four-shores, because there are no quartics,
and singleton cubic-free five-shores.

## 5. The original minima exclude every noncentral fusion

There are at least five ordinary vertices: they are the old vertices
other than $`w`$, with the fused old vertex still ordinary. If the four
cubics form $`P_4`$, the exact hypotheses of the
[connected-four-cubic path argument](CONNECTED-FOUR-CUBIC-ELIMINATION.md#2-every-two-star-replacement-is-admissible)
hold: ordinary degrees at least five, ordinary order at least four,
the established connectivity and low cuts, and measure at most
$`\mu(T)+5`$. It returns a smaller original $`P`$ core.

If they form $`P_3`$ plus an isolated cubic, the
[quartic-tolerant protected-wire argument](LEAST-NORMALIZED-CRITICAL-REBUILD.md#the-path-plus-isolated-reduction-allows-ordinary-quartics)
applies, here with no quartics at all, and returns a smaller original
$`R`$ core. Both placements are impossible.

Deleting $`t_1`$ or $`t_3`$ gives the latter placement; deleting $`t_4`$
gives $`P_4`$. A proper criticalization can therefore only fuse the
central vertex $`t_2`$ with an ordinary old vertex, leaving two disjoint
cubic edges.

This verifies the connectivity and measure gates for that fusion
statement. It neither forces a proper criticalization nor excludes
the central fusion. The degree-two old vertex contributes two neighbor
attachments to one surviving pair, so the original seven-shore port
history and marked-endpoint disjointness are not inherited. The
[initial-critical-path descent](CRITICAL-FIVE-PATH-DESCENT.md) separately
forces a proper criticalization in this six-support branch.
The [central-fusion descent](CENTRAL-SIX-SUPPORT-DESCENT.md) supplies the
additional repeated-owner and cut proof that eliminates the remaining
alternative, without asserting inherited original port history.

## Written-proof review

The coordinating and independent five-flow researchers read and passed
both actual drafts: the neighbor-boundary cancellation and the critical
fusion reduction. They checked boundary-critical inheritance, the bridge
and cubic-star closure, no-new-cubic charging, the exact one-bag statement,
separator pole degrees and the saved low-cut and original-minimum inputs.
Both reviewers also read and passed the final saved proof, navigation
and README. The proper-quotient scope was made explicit before the
four-cubic argument. No numerical test,
formal verification or universal order bound is claimed.
