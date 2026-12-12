# Full-support patches reduce at arbitrary boundary size

A terminal-free patch with full balanced nonzero boundary support admits
a strict reduction in the normalized response class, with no bound on its
boundary size. Complete nested splitting and, for an odd boundary, a
three-connector expansion preserve the protected cut bounds. The saved
restoration proof recovers the entire three-corner response.

This supplies an actual reduction for such patches. **It does not prove
that a large cleaned core contains one**, and gives no order or treewidth
bound.

## 1. Exact input and measure decrease

Use the [normalized response class](TERMINAL-FREE-SHORE-CLEANUP.md#1-the-invariant-at-completed-stages)
$`\mathcal N`$ and keep the original minima fixed. Thus $`K`$ has a unique
cubic $`c`$, quintics elsewhere, five distinct designated vertices
$`Z_0=\{c,u,v,x,y\}`$, marked ordinary edges $`g=uv,h=xy`$, exact normalized
support $`\{(+,+),(+,-),(-,+)\}`$, and only the cubic-star three-cut. Its
labelled auxiliary graphs satisfy

```math
\lambda(K+cu+cv)\ge5,
\qquad
\lambda(K-g-h+cu)\ge4.
```

Assume $`\mu(K)\le\mu(T)-1`$. Let $`A`$ be a nonempty shore disjoint from
$`Z_0`$ such that every balanced nonzero $`\mathbf F_3`$ tuple on its
individual boundary incidences extends through $`K[A]`$. Repeated boundary
owners remain distinguished incidences. Put

```math
a=|A|,
\qquad d=\delta_K(A),
\qquad m(A)=|A|+|E(K[A])|.
```

Every terminal-free shore has cut at least five, and the quintic degree
sum gives $`d\equiv a\pmod2`$. If $`a>1`$, there is a strictly smaller
member of $`\mathcal N`$ with the same full three-corner response. Before
any final phase localization, the exact measure loss is

```math
\begin{cases}
\dfrac72a,&d\text{ even},
\\[2pt] \dfrac72(a-1),&d\text{ odd}.
\end{cases}                                                   \tag{P1}
```

Both losses are at least seven. No upper bound on $`d`$ is assumed.

## 2. Contraction preserves the marked response exactly

Contract $`A`$ to a vertex $`s`$ and discard its internal loops. Its degree
is $`d`$. No marked endpoint or temporary-edge endpoint was contracted.
Every ordinary or auxiliary cut pulls back to an old cut, so the two
auxiliary connectivities remain at least five and four. Their stars at
$`s`$ coincide; their labelled difference consists of $`g,h,cv`$, all away
from $`s`$.

Restriction and the full boundary-extension hypothesis show that this
contraction preserves every marked response in both directions. After
further splitting, we use only the direction that every new flow lifts
to an old flow. The saved restoration argument then recovers all three
allowed corners. A fixed splitting choice need not preserve every old
flow by itself.

If $`d=5`$, contraction already returns a member of $`\mathcal N`$. Its
measure decrease is

```math
m(A)-1=\frac{7a-d}{2}-1=\frac72(a-1).                       \tag{P2}
```

## 3. Complete removal for an even boundary

If $`d`$ is even, then $`d\ge6`$. Apply
[complete nested (5,4) splitting](TWO-WIRE-RESPONSE-NORMALIZATION.md#7-complete-nested-54-splitting-with-a-bounded-edge-difference)
at $`s`$. All five designated vertices survive. Each survivor has total
degree five or six in the high auxiliary graph. A created loop would
lower its cut degree below five, contradicting the preserved local
connectivity between survivors. Thus no such loop occurs.

Complete removal leaves $`c`$ cubic and every other vertex quintic. Both
marks and the strong auxiliary bounds survive. Every output flow lifts
along the paired paths to the contracted graph, then fills $`A`$. In
particular the forbidden corner remains absent.

Only after completing the entire splitting block, apply
[anchored response restoration](TWO-WIRE-RESPONSE-NORMALIZATION.md#4-no-proper-subset-of-the-three-corners-survives)
and [three-cut phase localization](TWO-WIRE-RESPONSE-NORMALIZATION.md#6-exact-response-preserving-three-cut-localization).
The [strong auxiliary pullback](TWO-WIRE-RESPONSE-NORMALIZATION.md#10-response-localization-retains-the-stronger-auxiliaries)
retains both cut bounds and all four marked endpoints, with the prescribed
common reference-orientation adjustment. The result belongs to
$`\mathcal N`$. No earlier original-minimum test is needed inside the
splitting block.

Before localization there are $`|V(K)|-a`$ vertices. For the final degree
pattern, $`\mu=(7|V|-2)/2`$, so the exact loss is $`7a/2`$.
Localization only decreases measure further.

## 4. An odd boundary becomes an even splitting problem

Now suppose $`d\ge7`$ is odd. Replace the contracted vertex $`s`$ by
$`w,s'`$: put two old incidences at $`w`$, the other $`d-2`$ at $`s'`$,
and join the new vertices by three parallel connectors. Then $`w`$ is
quintic and $`s'`$ has even degree $`d+1\ge8`$. The new vertices and
connectors avoid all designated endpoints and marks. This expansion
increases measure by four.

In either auxiliary graph, a cut not separating $`w,s'`$ pulls back
exactly. Complement a separating cut so $`w`$ is inside and $`s'`$ is
outside. If $`U`$ consists of its old survivor vertices and $`h`$ counts
the two detached incidences entering $`U`$, its new cut size is

```math
\delta_{\mathrm{old}}(U)+5-2h,
\qquad 0\le h\le2.                                          \tag{P3}
```

For a nonempty proper survivor shore, this is at least the old
connectivity plus one. Empty $`U`$ gives the $`w`$-star of size five;
full $`U`$ gives the $`s'`$-star of size $`d+1`$. Thus the expanded
auxiliaries remain five- and four-edge-connected. They have the same
even star at $`s'`$ and the same three differing edges.

Every expanded-graph flow contracts the connectors to a flow on the old
contracted graph. Conversely, any flow on that graph extends across the
connectors: three nonzero field values can have any prescribed sum
$`0,1,-1`$. Thus expansion itself preserves the full marked response.

Remove $`s'`$ completely by the nested theorem. Every survivor again has
high-auxiliary degree five or six, including the new quintic $`w`$.
Preserved local connectivity excludes loops. The completed output is
loopless, has one cubic and quintics elsewhere, and retains both marks,
the strong cut bounds and the absence of the forbidden corner. The same
restoration and localization return a member of $`\mathcal N`$ with its
full response.

Before localization there are $`|V(K)|-a+1`$ vertices, giving loss
$`7(a-1)/2`$. Equivalently, contraction loses $`m(A)-1`$, expansion
adds four, and complete removal of the even tip loses $`(d+1)/2+1`$:

```math
m(A)-1-4+\frac{d+1}{2}+1=\frac72(a-1).                     \tag{P4}
```

Here $`a`$ is odd and, for a nontrivial patch, at least three. The loss
is at least seven. Temporary graph size during the block does not invoke
the original minimum: the completed output has the original measure
margin before the restoration tests.

## 5. A sufficient connectivity property and its limitation

Call a graph $`F`$ $`\mathbf Z_3`$-connected if every vertex boundary
$`\beta:V(F)\to\mathbf F_3`$ with total sum zero has a nowhere-zero
realization on its edges. If such a subgraph spans $`A`$, then $`K[A]`$
has the full boundary support used above. Assign arbitrary nonzero values
to the extra internal edges. Their divergences adjust the prescribed
external boundary to a zero-sum boundary on $`F`$, which extends by its
defining property.

Consequently a least-measure member of $`\mathcal N`$ has no nontrivial
terminal-free set spanning a $`\mathbf Z_3`$-connected subgraph. This is
a response-preserving reduction with actual cut control, even when the
patch boundary is unbounded.

It does not force such a subgraph in a large well-linked quintic region.
A minor or immersion argument needs its own boundary-extension proof.
Even subdivision need not preserve the property: two parallel edges
realize every $`\mathbf F_3`$ boundary on their two vertices, whereas
subdividing one gives a triangle. A uniform nonzero boundary on the
triangle is infeasible, since a cyclic edge assignment would traverse
all three field values and therefore use zero.

The [six-shore cleanup](TERMINAL-FREE-SHORE-CLEANUP.md#3-six-incidences-force-a-connected-four-cubic-closure)
proves full support under its precise small-boundary hypotheses. The
present reduction supplies a legitimate target for larger regions;
it neither supplies the structural existence theorem nor bounds order.

## Written-proof review

The root and five-flow researchers independently read and passed the
complete actual draft. They checked the equal stars and protected edge
difference, both parity cases, mixed cuts, loop exclusions, completed-block
measure margins, exact losses and the sufficient spanning-subgraph
condition. Both also passed the complete saved-file, README and local
navigation reviews, including the exact losses and the missing structural
existence theorem. No graph census, numerical test or formal verification
is used.
