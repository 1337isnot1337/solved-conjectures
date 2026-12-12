# Protected-wire normalization excludes the five-support terminal

The remaining five-support terminal closure is impossible. Its isolated
old cubic and added three-vertex cubic path yield a two-cubic graph with a
universal cubic-phase/ordinary-edge relation. Simultaneous splitting removes
even ordinary vertices while preserving three paths that avoid the edge.
A three-connector expansion then reduces all high degrees, including the
marked endpoints. At most two final quartic expansions return a strictly
smaller graph to the original ordinary-edge minimum, a contradiction.

Consequently the exceptional five-cubic four-cut that descends to this
terminal is also excluded. The same proof excludes the path-plus-isolated
placement in seven-support fusion closures under the precise hypotheses
of Section 10. Two-disjoint-edge placements and five-cubic closures having
only standard four-cuts remain; no ordinary-order bound or full three-flow
conclusion follows.

## 1. The remaining cubic placement supplies the input

Keep the original minima $`H,R,P,T`$ and the
[five-support terminal closure](CONNECTED-FOUR-CUBIC-ELIMINATION.md#6-remaining-scope).
Its zero-boundary cubic $`r`$ is isolated from the added cubic path $`C=P_3`$.
The [seven-incidence charging equality](SEVEN-SHORE-CRITICAL-DESCENT.md#2-criticalization-and-closure-need-only-the-retained-data)
has $`a=1,b=5`$ and $`2a+b=7`$. Thus $`r`$ has exactly two cancelling
external incidences, each of the five supported old vertices has one, and
every other old vertex has none. The original preimage of $`r`$ has cut
$`3+2=5`$ in $`T`$, so it is a singleton. Every other old closure vertex
has degree equal to its original preimage cut, hence at least five. In
particular the closure $`J`$ has no quartic vertex.

Contract $`C`$ to a quintic vertex $`z`$, obtaining $`G_0`$. It has sole
cubic $`r`$, all other degrees at least five, only the $`r`$-star three-cut,
and no four-cut. Indeed, its cuts pull back to cuts of $`J`$ that do not
split $`C`$. The [four-cut alternatives](LOW-CUT-STRUCTURE.md) cannot be
quartic stars, and every adjacent cubic pair lies inside $`C`$. Its five
attachment endpoints are distinct old supported vertices and avoid $`r`$.

The original path selects a particular minority-at-$`i`$ five-port type.
It cannot extend on $`J-C`$ for either cubic phase at $`r`$, since such an
extension would flow $`J`$. Split the $`z`$-spoke $`i`$ with any other spoke
$`j`$, leaving a cubic $`t=z`$ and a new ordinary edge $`g=xy`$.

For a shore omitting $`t`$, its cut loses two exactly when both selected
endpoints lie inside. The old cubic star contains neither endpoint and
there are no old four-cuts, so no cut of size at most two appears. A new
three-cut comes from an old five-shore containing both distinct endpoints.
If it omitted $`r`$, it would be a nonsingleton cubic-free five-shore of
$`J`$, contrary to the saved theorem. Consequently every three-cut
separates $`r,t`$. Each new three-cut contains $`g`$ wholly on one side;
the unchanged $`r`$-star also avoids it. Thus $`g`$ lies in no three-cut.

The resulting $`K`$ is admissible for the
[original marked minimum](MARKED-CORE.md#the-counterexample-class-and-source-scope)
with $`r,t`$ marked and is flowable. Its possible old five-port types have
minority at $`i`$ or $`j`$. The first is forbidden, so every flow satisfies

```math
b_t=\kappa f(g),\qquad \kappa\in\mathbf F_3^*.
```

The graph $`K-g`$ is three-edge-connected, giving three paths from $`r`$ to $`t`$
avoiding $`g`$. Contracting the path costs four in measure and the split
costs one. Since $`\mu(J)\le\mu(T)+2`$ in this five-support case,

```math
\mu(K)=\mu(J)-5\le\mu(T)-3
\le\mu(P)-9\le\mu(H)-43.
```

This establishes the input below without assuming regularity of the old
quotient bags.

## 2. Localize while retaining the distinguished edge

More generally, suppose $`K`$ is loopless and three-edge-connected, has
exactly two cubics $`r,t`$ and all other degrees at least four, and has an
ordinary nonloop edge $`g=xy`$. Assume every three-cut separates the cubics
and avoids $`g`$, every nowhere-zero flow satisfies a fixed cubic-phase/edge
relation, and $`\mu(K)+7\lt\mu(H)`$.

The two-cubic localization used in [MARKED-CORE.md](MARKED-CORE.md) does not
require ordinary degree regularity. Cap both shores of a nontrivial
three-cut and retain the shore containing $`g`$. Each cap is admissible
with its two cubics marked: cuts pull back to old cuts, and every three-cut
separates the cubics. Both caps are smaller and flowable. Fix a flow of the
discarded cap and scale it to the uniform boundary of a retained flow.
Gluing transfers the relation to one of the surviving cubics, including
when the originally distinguished cubic was discarded.

The endpoints of $`g`$ retain their degrees, and all other noncubic degrees
are unchanged. Iteration leaves only the cubic-star three-cuts and strictly
decreases measure whenever used. We may perform this localization between
splitting steps, relabelling the distinguished cubic and sign as needed.

At the main checkpoints, $`K`$ remains three-edge-connected, every three-cut
separates its cubics and avoids $`g`$, all other degrees are at least four,
and its universal relation holds. Marked minimality makes it flowable.

## 3. Use two uniform connectivity systems

Consider auxiliary graphs on the same vertices:

```math
G_1=K+2rt,\qquad G_2=K-g.
```

The two added $`rt`$ edges are individually identifiable. The graph $`G_1`$
is four-edge-connected and $`G_2`$ is three-edge-connected. Conversely,
preserving these bounds ensures that every new $`K`$ three-cut avoids $`g`$
by the second bound and separates $`r,t`$ by the first. At an ordinary
vertex away from $`x,y`$, the two split-stars coincide.

The primary source is Tibor Jordán,
[*Constrained Edge-Splitting Problems*, BRICS RS-99-37](https://www.brics.dk/RS/99/37/BRICS-RS-99-37.pdf),
Section 5.1, Theorem 5.2 and Corollary 5.3, printed pp. 17–18; the
[journal version](https://doi.org/10.1137/S0895480199364483) appeared in
*SIAM Journal on Discrete Mathematics* 17(1), 88–102 (2003).
For two graphs with the same even split-star, Theorem 5.2 supplies a pair
preserving both uniform connectivities whenever its degree is at least six.
At degree four, absence of such a pair makes one graph *round*, by
Corollary 5.3. Only the graph with odd connectivity requirement can be round,
by Theorem 3.6.

Apply this theorem at an ordinary even vertex $`v`$ away from $`g`$ while
its degree is at least six. The split preserves the bounds among the other
vertices. The current vertex has even nonloop degree at least four afterward,
so both bounds remain global. Delete loops with their inverse-splitting
histories retained. A loop at a cubic would violate the connectivity of
$`G_2`$. A loop at an ordinary degree-four or degree-five vertex would
violate that of $`G_1`$. Other loop deletions preserve degree at least four
and parity. Localize if needed before the terminal quartic step.

If all incidences at the split vertex have one neighbor, pairing two
parallel copies is directly harmless to connectivity between other
vertices. This elementary case needs no distinct-neighbor formulation
of the source theorem.

## 4. A quartic obstruction is pinned to four terminals

Suppose a quartic $`v`$ away from $`r,t,x,y`$ has no simultaneous pair.
Localize first so that only the cubic-star three-cuts remain. The round
description of $`G_2-v`$ gives four nonempty classes in cyclic order. There
is one edge between consecutive classes, none between opposite classes,
and one $`v`$-incidence into each class. Each class has cut three in $`G_2`$.
Its cut in $`G_1`$ is

```math
3+\mathbf 1[g\text{ crosses}]+2\mathbf 1[rt\text{ crosses}]\ge4.
```

Each class therefore contains one of $`r,t,x,y`$. With four classes and
four distinct protected vertices, each contains exactly one. The $`r,t`$
classes are three-shores in $`K`$ and hence singleton cubics. They cannot
be complementary cubic singletons, since their complements contain the hub
and the other two nonempty classes. The $`x,y`$ classes are cubic-free
four-shores.

Each of these last classes has full balanced four-port support. Every
proper nonempty subshore has old cut at least four: the only three-cuts
are the cubic stars, both outside the class. Cap the class by two adjacent
cubics selecting any requested balanced type. A proper mixed cut has size

```math
\delta_K(U)+3-2h\ge3,\qquad h\le2,
```

and the extreme cuts are the cap cubic stars. Every three-cut separates
the two new marks; no bridge appears. The cap is connected and has measure
$`\mu(K[A])+7\lt\mu(H)`$. Marked minimality supplies the requested type.
This includes a singleton quartic class.

Replacing both classes by quartic vertices therefore preserves their full
boundary support. The resulting support model is a four-cycle rim on
$`r,t,x,y`$, a hub $`v`$ adjacent to all four vertices, and an extra edge
$`g=xy`$. Every flow of this model extends independently over both classes.

## 5. The round model permits both marked signs

Orient $`g`$ from $`x`$ to $`y`$. The model has flows with $`b_t=1`$ and
either value of $`g`$, contradicting the universal relation.

If the rim order is $`r,x,t,y`$, set $`b_r=-1,b_t=1`$. Their hub incidences
cancel. Choose the values $`a,-a`$ on $`v\to x,v\to y`$, for either
$`a\in\{1,-1\}`$. At $`x`$ the contributions from the two cubics also
cancel, so $`f(g)=a`$. The equation at $`y`$ has the opposite sign. All
remaining values are fixed and nonzero by the cubic phases.

If the rim order is $`r,t,x,y`$, again set $`b_r=-1,b_t=1`$, consistent
with the edge $`rt`$. Write $`h`$ for the rim edge $`xy`$, oriented in the
same direction as $`g`$, and use hub values $`a,-a`$ as above. Conservation
at $`x`$ says

```math
f(h)+f(g)=1+a.
```

Choose $`a=-1`$. Then $`f(h)=-f(g)`$, allowing either nonzero value of
$`g`$. The equations at $`y,v`$ hold as well. Reversing a rim order changes
only the corresponding orientation signs.

Thus the round obstruction cannot occur. A simultaneous pair exists at
degree four. After that split the remaining degree-two tip is suppressed;
this preserves connectivity among all other vertices in both auxiliary
graphs. Any resulting loops retain their lifting histories.

## 6. The even-vertex lemma

The operations remove an even ordinary vertex or localize to a strictly
smaller graph. They never split at $`x,y`$, and the parities of surviving
ordinary degrees are unchanged by splitting and loop deletion. A flow
lifts through every split and restored loop, preserving $`g`$ and both
cubic phases. Localization transfers the relation as in Section 2.

Both auxiliary bounds hold at every main checkpoint. Hence the graph is
three-edge-connected, every three-cut separates the cubics and avoids
$`g`$, and three paths between the cubics avoiding $`g`$ remain available.
Finish with localization to the cubic-star three-cuts.

The resulting graph has the same distinguished edge and a universal
cubic-phase/edge relation. Every ordinary vertex away from $`x,y`$ has odd
degree at least five. The endpoints retain their parities and have degree
at least four. Measure does not increase, and decreases strictly if an
eligible even vertex was removed or a nontrivial three-cut was localized.

This lemma asserts no odd-tip extension of Jordán's theorem, and the
split-stars differ at $`x,y`$. The following expansion reduces both issues
to the even vertices already handled.

## 7. A three-connector expansion preserves both systems

Start with the input $`K_0`$ from Section 1, so
$`\mu(K_0)\le\mu(H)-43`$. At an ordinary vertex $`v`$ of degree $`D`$,
move $`a`$ old incidences to a new vertex $`w`$, leave the remaining
$`D-a`$ at $`v'`$, and join $`w,v'`$ by three parallel edges. If $`v`$
meets $`g`$, include $`g`$ among the moved incidences. Then

```math
\deg(w)=a+3,\qquad \deg(v')=D-a+3,\qquad
\mu(K_{\mathrm{new}})=\mu(K)+4.
```

Every flow on the expanded graph contracts to a flow on $`K`$: the
connector contributions cancel when the two vertex equations are added.
All old edge values, including $`g`$, remain nonzero and unchanged. Thus
the universal relation survives, with no assumption that a particular old
flow extends. In fact three nonzero $`\mathbf F_3`$ values can have any
prescribed sum, so the expansion also allows extension; only the
contraction direction is needed.

Check cuts in either auxiliary graph $`G_i`$. Let $`a_i`$ be its number
of moved incidences. A mixed shore, complemented to contain $`w`$ and omit
$`v'`$, has the form $`U\cup\{w\}`$, where $`U`$ contains old vertices
other than $`v`$. Its cut is

```math
\delta_{G_i^{\mathrm{new}}}(U\cup\{w\})
=\delta_{G_i}(U)+a_i+3-2h,\qquad 0\le h\le a_i.
```

Here $`a_1=a`$. Away from $`g`$, also $`a_2=a`$; at an endpoint of
$`g`$, $`a_2=a-1`$. In every application below $`a_1,a_2\le2`$.
For a proper nonempty old shore the increase is at least $`3-a_i\ge1`$.
The empty and full old shores give the two new stars, whose degrees meet
four in $`G_1`$ and three in $`G_2`$. Unmixed cuts pull back to old cuts.
Both global connectivity requirements therefore survive. The expanded
graph is admissible with the same two cubic marks, and the measure margins
below give flowability by minimality of $`H`$.

## 8. Every high degree strictly decreases measure

First remove even ordinary vertices away from $`g`$ using Section 6.
Apply Section 7 to any remaining high degree according to the table:

| Old vertex | Old degree | Moved incidences | Degree of $`w`$ | Degree $`E`$ of $`v'`$ |
| --- | --- | --- | --- | --- |
| Ordinary vertex away from $`g`$ | Odd $`D\ge7`$ | Any two | $`5`$ | $`D+1`$ |
| Endpoint of $`g`$ | Odd $`D\ge7`$ | $`g`$ and one other | $`5`$ | $`D+1`$ |
| Endpoint of $`g`$ | Even $`D\ge6`$ | Only $`g`$ | $`4`$ | $`D+2`$ |

In each case $`v'`$ is even, avoids $`g`$, and has degree $`E\ge8`$.
Run the even-vertex lemma at this particular vertex, with localizations
as needed, until it disappears. Do not process other tips first.

The expansion followed by removal strictly lowers measure, even if
localization discards $`v'`$ before splitting finishes. After $`j`$ splits,
a surviving $`v'`$ has nonloop degree exactly $`E-2j`$: splitting at that
tip cannot create a loop at itself, and a localization retaining it
preserves its degree. Loop deletions elsewhere only improve the bound.

If complete splitting removes $`v'`$, the total loss is at least
$`E/2+1`$, including the last degree-two suppression. Otherwise let $`Y`$
be the three-shore discarded with $`v'`$. It also contains one of the two
current cubics, so $`|Y|\ge2`$ and

```math
2|E(Y)|=\sum_{u\in Y}\deg(u)-3
\ge(E-2j)+3-3=E-2j.
```

Hence $`m(Y)\ge E/2-j+2`$. Replacing $`Y`$ by a cubic cap loses
$`m(Y)-1`$ units of measure. Together with the preceding splits the loss
is again at least $`E/2+1`$. Other localizations only improve this bound.
Thus the net change, including the expansion, is at most

```math
4-(E/2+1)=3-E/2\le-1.
```

A surviving $`w`$ retains its degree four or five: deleting a loop there
would give a cut of size at most three in $`G_1`$. An unprotected $`w`$
may instead be discarded by localization, which improves the decrease.
No high-degree vertex is introduced. Every completed stage strictly lowers
the nonnegative integer measure, so repetition terminates. All ordinary
vertices away from $`g`$ are now quintic; its two endpoints are quartic or
quintic. The measure has not increased from $`K_0`$.

There is no accumulated expansion cost. At any temporary high-degree
expansion, measure is at most $`\mu(K_0)+4`$. The even-vertex proof's
four-port cap adds at most seven, still strictly below $`\mu(H)`$.
Inverse splitting and localization preserve the universal relation and
the two auxiliary bounds throughout.

## 9. Finish the quartic endpoints and return to the original minimum

If an endpoint of $`g`$ is quartic, use Section 7 with $`D=4,a=2`$,
moving $`g`$ and one other incidence. Both replacement vertices are
quintic and joined by three parallel connectors. The two-system cut check
and contraction of flows still apply. No further even-tip removal is
needed. There are at most two quartic endpoints, so these expansions cost
at most eight in total.

The graph remains loopless, with an ordinary nonloop edge $`g`$, exactly
two cubics, and quintics elsewhere. Final edge-retaining localization
removes nonstar three-cuts without increasing measure or changing surviving
ordinary degrees. Marked minimality gives flowability. The result $`R'`$
satisfies

```math
\mu(R')\le\mu(K_0)+8\le\mu(H)-35.
```

Thus it belongs to the
[original ordinary-edge minimum class](MARKED-CORE.md#a-least-phase--phase-core-has-no-nontrivial-five-cut).
That class permits parallel ordinary edges, adjacent cubics and four-cuts;
it requires only the stated degree pattern, connectivity, cubic-star
three-cuts, ordinary distinguished edge and universal phase/edge relation,
with measure at most $`\mu(H)-13`$. Since $`g`$ crosses no three-cut,
deleting it remains three-edge-connected and supplies the three avoiding
paths. Every intermediate final upgrade and localization is below the
original $`H`$ budget; no response-cap test is needed after these upgrades.

For the input from Section 1, the stronger comparison is

```math
\mu(R')\le\mu(T)+5\le\mu(P)-1\le\mu(R)-22.
```

This contradicts the original minimum $`R`$, not the different minima
$`P`$ or $`T`$. Therefore the five-support terminal with an isolated old
cubic beside $`P_3`$ is impossible. Its supported degree-two alternative
was already excluded by the connected-four-cubic theorem, so no
five-support terminal remains in the retained seven-shore class. The
[exceptional five-cubic four-cut](SEVEN-SHORE-CRITICAL-DESCENT.md#4-the-exceptional-descent-retains-the-class-exactly)
always descends to such a terminal and is excluded as well.

The argument does not exclude all disconnected seven-support placements
or five-cubic closures with only standard four-cuts, and does not bound
ordinary order. The following extension removes one further placement
without changing the normalization proof.

## 10. The same argument excludes eligible path-plus-isolated closures

Let $`J`$ be a three-vertex-connected nowhere-zero-three-flow obstruction
whose four cubic vertices induce a path $`C=P_3`$ and an isolated cubic
$`r`$. Assume every other degree is at least five, only cubic-star
three-cuts occur, every four-cut has a quartic-singleton or adjacent-cubic-pair
shore, and every cubic-free five-shore is a quintic singleton. Keep the
original minima $`H,R,P,T`$ and suppose

```math
\mu(J)\le\mu(T)+7.
```

Such a graph is impossible. The five attachment incidences of $`C`$
avoid $`r`$. They have at least three distinct endpoints: deleting at
most two endpoints would otherwise separate $`C`$ from $`r`$, contrary
to three-vertex-connectivity. For the path's fixed minority port $`i`$,
therefore, choose a port $`j`$ with a different endpoint. Full distinctness
of all five endpoints is unnecessary.

Contract $`C`$ to a quintic $`z`$. The resulting graph has sole cubic
$`r`$, only its star three-cut, and no four-cut. Its cuts pull back to cuts
of $`J`$ not splitting $`C`$; there are no quartic vertices, and every
adjacent cubic pair lies inside $`C`$. The minority-at-$`i`$ type cannot
extend on $`J-C`$ for either phase at $`r`$.

Split spokes $`i,j`$. The selected endpoints are distinct, so the new
edge $`g`$ is ordinary and nonloop. For a shore omitting the new cubic,
its cut loses two exactly when both selected endpoints lie inside. The
old cubic star contains neither endpoint and there are no old four-cuts.
A new three-cut must therefore come from an old five-shore containing
both endpoints. If it omitted $`r`$, it would be a nonsingleton cubic-free
five-shore of $`J`$, impossible. Thus every three-cut separates the two
cubics and avoids $`g`$. Repeated endpoints among the other ports do not
affect these cut identities.

As in Section 1, marked minimality gives flowability and the forbidden
minority type forces a universal cubic-phase/$`g`$ relation. The measure is

```math
\mu(K)=\mu(J)-5\le\mu(T)+2\le\mu(H)-38.
```

Sections 2–9 apply with margin 38 instead of 43: an intermediate expansion
and response cap cost at most eleven; the final two quartic upgrades cost
at most eight and need no additional response cap. Every test remains
strictly below $`H`$. The returned original-minimum candidate satisfies

```math
\mu(R')\le\mu(J)+3\le\mu(T)+10
\le\mu(P)+4\le\mu(R)-17,
```

again contradicting the original minimum $`R`$.

**Seven-support application.** In the retained original-seven-shore class,
choose the $`b=7`$ closure tree as $`C_0=P_5`$. A four-cubic descendant
has exactly one identification, of a tree vertex with an old $`Q`$ vertex.
An old-old identification is excluded by criticality of $`Q`$; identifying
two tree vertices would leave at most three cubic singleton bags, contrary
to the original $`H`$ minimum.

The seven supported vertices exhaust the seven deleted incidences: each
has $`k_v=1`$, and every other old vertex has none. Each unfused old
closure vertex consequently has degree equal to its original preimage
cut, at least five. At the fused vertex,

```math
\deg_J(z)=\deg_Q(v)+\epsilon_v+3-2t_v,
\qquad t_v\le\epsilon_v\le1.
```

This is at least six on the support and at least eight off it. There are
no quartics. The [saved closure structure](SEVEN-SHORE-CRITICAL-DESCENT.md#3-the-separator-and-low-cut-proofs-still-apply)
supplies the remaining cut and connectivity hypotheses, and its measure
bound is $`\mu(J)\le\mu(T)+7`$.

Hence a fusion leaving $`P_3`$ plus an isolated cubic is excluded. For
the chosen path tree this includes fusion at its second or fourth vertex.
The two-disjoint-edge placement and five surviving cubics remain outside
this conclusion. No ordinary-order bound follows.

## Verification and scope

On November 30, 2026, the coordinating and independent five-flow reviewers
passed the complete actual path-cap input, even-vertex proof and expansion
extension, including simultaneous global connectivity, inverse-split
lifting, early-localization charging, the wheel sign assignments, final
quartic upgrades and the exact return to the original minimum. Both read
the actual primary splitting theorem and round-obstruction statements.
Both reviewers then passed the final integrated file, README summary and
dependency navigation. No enumeration or numerical test is used.

Both reviewers subsequently passed the complete actual Section 10 scratch
and final amended file, README summary and dependency navigation, including
the distinct selected endpoint pair, relaxed measure margin and seven-support
fusion degrees.
