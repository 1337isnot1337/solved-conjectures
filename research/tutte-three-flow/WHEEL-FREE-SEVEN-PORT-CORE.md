# Wheel exclusion from the seven-port minimum

Within the retained conditional source, the exposed graph $`\Gamma`$
and the selected fully critical five-cubic path cap contain no wheel
subgraph. The proof uses the
[seven-port minimum](SEVEN-PORT-MINIMUM-TRANSFER.md) to make each
odd-wheel reduction preserve the failed physical tuple and return to
the quintic comparison class. It gives a reduction theorem, not a
large-wheel existence theorem or an order bound.

Keep the actual $`\Gamma`$, its seven distinct charged owners, the
[strengthened tip cut profile](GAMMA-BOUNDARY-RIGIDITY.md#7-the-strengthened-cut-profile),
and the [global five-cut label bound](FIVE-CUBIC-SIX-CUT-CHAINS.md#6-all-three-label-five-cut-sets-are-pairwise-disjoint).
There are at most two three-owner label sets of $`\Gamma`$ five-cuts.
The original
[upstream conditional gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates)
remain. Here $`W_k`$ denotes a wheel with a rim cycle of length $`k`$.
Since $`\Gamma`$ has maximum degree five, only $`W_3,W_4,W_5`$ need
be excluded.

## 1. The small wheels and the precise reduction

The [fixed-port K4 reduction](SEVEN-PORT-MINIMUM-TRANSFER.md#5-a-fixed-port-k4-reduction)
already excludes $`W_3=K_4`$. Its two-pair contraction saves two
vertices and five edges while retaining the failed tuple and the
comparison class, including repeated new port owners.

The even wheel $`W_4`$ is $`\mathbb Z_3`$-connected by
[Li–Luo–Wang, Discrete Mathematics 341 (2018), printed p. 45, Lemma 2.6(i)](https://lijiaao-dm-nk.com/pdf/pub/Jiaao08_Nowhere-zero3flow-ind_DM2018.pdf).
The graph $`\Gamma`$ is fully $`\beta_M`$-critical. Contracting a
nontrivial group-connected subgraph gives a smaller feasible boundary
quotient, whose flow lifts with its exact internal residual boundary.
Thus $`\Gamma`$ contains no $`W_4`$.

For $`W_5`$, use the same source's Lemmas 2.6(ii), 2.7 and
Proposition 2.9. The latter preserves five-edge-connectivity under
the specified wheel contraction of a five-edge-connected, essentially
eight-edge-connected graph. The odd-wheel lift also preserves our
fixed physical ports: remove the contraction's added edge $`xy`$ of
current $`w\ne0`$. The required old wheel residual sums to $`w`$ or
$`-w`$ on one partition class, so it is not the zero boundary.
Lemma 2.6(ii) realizes every such nonzero balanced wheel boundary.

## 2. Five-wheel degrees and at most four charged rim vertices

Suppose a $`W_5`$ has center $`z`$. Its center has degree five in
$`\Gamma`$, so it is unsupported and has no external edge. Every
rim vertex is quintic in the one-tip closure $`G`$. A charged rim
vertex carries precisely one tip port.

The rim has no chord. A chord together with its shorter two-edge
rim path makes a triangle; adding the center gives a $`K_4`$,
already excluded. Hence the degree accounting below has no hidden
chord or discarded internal loop.

Let $`X`$ be two adjacent rim vertices and $`Y`$ the other three rim
vertices together with $`z`$. Delete the ten wheel edges, identify
$`X`$ to $`x`$ and $`Y`$ to $`y`$, and add $`xy`$. The resulting
loopless graph $`G_1`$ has degree five at $`x`$, degree seven at
$`y`$ and at the unchanged external tip, and quintic degrees elsewhere.
It is five-edge-connected by the cited wheel-contraction proposition.
The physical ports remain distinct edge objects.

If at most four rim vertices are charged, choose $`X`$ so that
$`Y`$ contains at most two charged owners. With four charged vertices,
choose an adjacent charged pair. With three, choose an adjacent pair
meeting a charged vertex. With at most two, any pair works.

Detach all $`y`$-to-tip ports, supplemented to two incidences when
necessary, onto a fresh vertex $`w`$. Add three parallel $`wy`$
connectors. Then $`w`$ has degree five, while the remaining $`y`$
has degree eight and no incidence to the external tip. A new mixed
shore changes an old cut by $`5-2h`$, with $`h\le2`$. Thus the
expansion is five-edge-connected.

Completely split off the degree-eight $`y`$, preserving local
five-connectivity among survivors, as in the
[saved complete-removal argument](INITIAL-SEVEN-PATH-ELIMINATION.md#4-complete-removal-needs-only-ordinary-mader-splitting).
At every intermediate stage, a bridge would have no survivor on
one side: otherwise it contradicts the retained local connectivity.
That side would consist only of the splitting tip, whose even
positive remaining nonloop degree excludes a bridge. At degree two,
suppress the tip.

No new loop can occur at a surviving quintic, since it would lower
that vertex's cut degree below five. Nor can a new loop occur at
the external degree-seven tip: $`y`$ has no incidence to it.
All seven ports and their values therefore survive. The expansion
costs four in measure, and complete removal saves five, giving net
cost minus one. Each inverse operation preserves the prescribed
physical-port flow, and the wheel lift then gives an original flow.

The wheel contraction itself saves four vertices and nine edges,
so the complete construction saves fourteen in measure. It returns
a failed member of the seven-port comparison class, contradicting
its minimum.

## 3. Five charged rim vertices use the global cut labels

Suppose all five rim vertices are charged owners. Every adjacent
choice of $`X`$ leaves three ports at $`y`$. Choose $`X`$ so that
the complementary three rim labels are not a global $`\Gamma`$
five-cut label set. There are five different adjacent pairs and at
most two such label sets, so a choice exists.

There is no five-cut in $`G_1`$ separating the original tip from
$`y`$. Suppose otherwise, and orient its shore $`U`$ to contain
the tip and omit $`y`$. If $`x\notin U`$, the entire wheel lies
outside its old preimage, and the cut remains five in $`G`$.
The tip shore is not its singleton, whose star has size seven;
both old shores are nonsingleton, contrary to the strengthened
cut bound eight.

Thus $`x\in U`$. The old preimage outside $`U`$ contains $`Y`$,
hence four vertices and at least three charged owners. Its complement
in $`\Gamma`$ contains the two $`X`$ owners. The old cut in $`G`$
is eight: four wheel edges crossing $`X,Y`$ were replaced by one.
If $`k`$ is the number of charged owners outside $`U`$, then

```math
\delta_\Gamma(\text{old preimage outside }U)=8-k\ge5.
```

Therefore $`k=3`$, and this old preimage is a $`\Gamma`$ five-shore
whose labels are precisely the three rim labels in $`Y`$. That
contradicts the chosen pair.

Detach all three $`y`$-to-tip ports onto a fresh vertex $`w`$, and
join $`w`$ to the remaining $`y`$ by two parallel connectors.
The new degrees are five at $`w`$ and six at $`y`$, which again
avoids the external tip. For a mixed shore containing $`w`$ and
omitting $`y`$, let $`U`$ be its old portion. All three moved
incidences lead to the same external tip, so $`h`$ is zero or three,
and the new cut is

```math
\delta_{G_1}(U)+5-2h.
```

For $`h=0`$, this is at least five, including $`U=\varnothing`$.
For $`h=3`$, the shore $`U`$ contains the external tip and omits
$`y`$, so the preceding exclusion gives $`\delta_{G_1}(U)\ge6`$.
The new cut is therefore at least five. The extreme
$`U=V(G_1)\setminus\{y\}`$ has old cut seven and is also safe.
Thus the expanded graph is five-edge-connected.

Completely remove the unmarked degree-six $`y`$, retaining local
five-connectivity among survivors. At intermediate stages the same
bridge argument restricts a bridge to a tip-only shore, excluded by
the even positive nonloop degree. The quintic/nonadjacent-tip
argument again rules out every loop loss. All physical port values
survive. The expansion costs three and removal saves four, again
net cost minus one. Together with the wheel contraction this yields
the forbidden fourteen-unit saving.

## 4. The exposed graph and selected cap are wheel-free

All possible wheels in $`\Gamma`$ have been excluded. In particular,
each induced neighbor graph $`\Gamma[N(v)]`$ is a forest: a cycle
in it together with $`v`$ would be a wheel.

The [selected five-cubic path cap](EXCEPTIONAL-MAJORITY-PHASE-RETURN.md)
is wheel-free as well. A cap cubic could only be the center of a
$`K_4`$. An internal path cubic has two nonadjacent cap neighbors;
an end cubic has a cap neighbor whose sole ordinary attachment is
distinct from its own two attachments. Hence neither can have a
triangle as its neighbor graph.

If a cap cubic were on a wheel rim with an ordinary center, one of
its path neighbors would also lie on that rim. The ordinary center
would then have two cap-cubic neighbors, contrary to the seven
distinct attachment owners. Any remaining wheel would lie entirely
in $`\Gamma`$, already excluded.

These reductions do not force a wheel in a large graph. Wheel-free
graphs of maximum degree five can be arbitrarily large. The missing
response, criticality and original upstream gates remain; no order
bound or full nonvanishing conclusion follows.

The [triangle-component structure](TRIANGLE-COMPONENT-STRUCTURE.md)
uses this wheel exclusion and boundary-criticality to show that each
edge-sharing triangle component is an exact triangle-tree. Its size
and attachments remain unrestricted by that argument.

## Written-proof review

The coordinating and independent five-flow reviewers passed the
complete actual proof, the exact primary odd-wheel statements, and
the global five-cut label dependency. Both requested the explicit
intermediate-tip bridge explanation now given in Sections 2–3.
The same reviewers also passed the complete saved proof and both
navigation diffs at the reviewed hashes. This final change records
only those completed reviews. Scoped Markdown, all seven local proof
targets, controls, EOF and whitespace passed. No numerical test,
formal verification or conjecture resolution is claimed.
