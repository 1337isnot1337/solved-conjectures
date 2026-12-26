# Joint shore cleanup and finite four-cut chains

Starting with the actual normalized two-wire response graph, a terminating
sequence of response-preserving reductions removes every nonsingleton
five-shore and every six-shore avoiding the five designated vertices.
Interleaving these reductions with exact prefix replacement leaves at most
$`2N_0+2`$ four-cut interfaces, where

```math
N_0=9^8\cdot5^4\cdot2^{48}\cdot7^{2048}.
```

At most two interfaces cross a marked edge. Within each constant-terminal
run, the intervening layers have boundary eight and their interfaces are
disjoint. **The orders of these layers and the end pieces remain open.**
This is a reduction inside the normalized response class, not an assertion
that its descendants retain the original reconstruction data.

## 1. The invariant at completed stages

Keep the original minima $`H,R,P,T`$ fixed. Let $`K_0`$ be the actual output
of [two-wire normalization](TWO-WIRE-RESPONSE-NORMALIZATION.md), so
$`\mu(K_0)\le\mu(T)-1`$. Use the
[closed response class](FOUR-CUT-CHAIN-PUMPING.md#1-the-closed-response-class)
$`\mathcal N`$: a finite loopless multigraph $`K`$ with one cubic $`c`$,
quintics elsewhere, five distinct designated vertices
$`Z_0=\{c,u,v,x,y\}`$, ordinary marked edges $`g=uv,h=xy`$, and exact
normalized marked support

```math
\{(+,+),(+,-),(-,+)\}.
```

The graph is three-edge-connected, its only three-cut is the cubic star,
and its labelled auxiliary graphs satisfy

```math
\lambda(K+cu+cv)\ge5,
\qquad
\lambda(K-g-h+cu)\ge4.                                      \tag{C1}
```

Every completed stage retains $`\mu(K)\le\mu(K_0)`$. Endpoint names specify
the protected vertices; the two marked reference orientations are retained
separately. A saved phase localization can replace $`c`$ by a new cubic and
make the prescribed common reference-orientation adjustment. Rename that
cubic $`c`$; all four marked endpoints survive. This preserves the normalized
support and both conditions in (C1).

A shore is *terminal-free* if it avoids the current set $`Z_0`$. Every
nonempty terminal-free shore has cut at least five: the only three-cut is
the cubic star, and
[every four-cut separates the cubic from the low anchor](TWO-WIRE-RESPONSE-NORMALIZATION.md#11-the-exact-remaining-four-cut-placement).
The same applies to each nonempty subshore.

Write $`m(A)=|A|+|E(K[A])|`$ and $`\mu(K)=|V(K)|+|E(K)|`$. All tests below
are repeated on the current graph. No original $`T`$-bag history is part of
the invariant.

## 2. A terminal-free five-shore has full support

Let $`A`$ be a terminal-free five-shore, and put $`B=V(K)\setminus A`$.
Both shores are connected: two components would contribute at least six
cut incidences. The complement contains all five designated vertices, so
$`m(B)\ge9`$.

For any prescribed minority position among the five ports, close $`K[A]`$
by the [three-cubic path cap](LOW-CUT-STRUCTURE.md#5-a-five-cut-shore-without-a-cubic-is-a-singleton).
It selects exactly that balanced nonzero $`\mathbf F_3`$ five-port type,
up to negation. Every proper nonempty old subshore has cut at least five.
For a mixed cut, complement to put exactly one cap vertex on the shore.
Its cut is

```math
\delta_K(U)+3-2h,\qquad h\le2.
```

For nonempty proper $`U\subset A`$ this is at least four. Empty $`U`$ gives
the cap star; full $`U=A`$ gives at least four. Unmixed old cuts have size
at least five. Thus the closed graph is admissible for the original
$`H`$ minimum, with its three cap vertices marked. Its measure is

```math
m(A)+10=\mu(K)+5-m(B)\le\mu(K)-4<\mu(H).                     \tag{C2}
```

Minimality supplies a flow for every minority position; negation supplies
both signs. Therefore every balanced nonzero five-tuple extends through
$`K[A]`$.

Contract $`A`$ to one quintic. No marked endpoint or temporary edge lies
inside $`A`$. Every cut of the ordinary or auxiliary contracted graph pulls
back to an old cut. The degree sequence, marked edges and endpoints survive,
and full five-port support preserves the entire signed marked response in
both directions. Only internal edges are discarded as loops; no external
loop is created. The result belongs to $`\mathcal N`$.

For a nonsingleton shore this is a strict reduction, with loss

```math
m(A)-1=\frac72(|A|-1)\ge7,                                 \tag{C3}
```

since $`2|E(K[A])|=5|A|-5`$, so $`|A|`$ is odd and at least three.
Call this move F5. Its proof uses the measure margin, not minimality within
$`\mathcal N`$.

## 3. Six incidences force a connected four-cubic closure

Assume no move F5 is available, and let $`A`$ be a terminal-free six-shore.
Every nonempty subshore of $`A`$ has cut at least five, with equality only
for a singleton. Thus singleton preimages have cut threshold five and
nonsingleton preimages have threshold at least six. Also $`K[A]`$ is
connected, since two components would contribute at least ten boundary
incidences. It is bridgeless: two sides of a bridge would have cut sum
$`6+2<10`$.

Fix a balanced nonzero six-tuple, and suppose it fails to extend. Identify
vertices while keeping its boundary problem infeasible, discard loops,
and reach a fully partition-critical quotient $`(Q,\beta)`$. Retain the
six individual incidence labels and every $`K[A]`$ preimage. The quotient
is bridgeless and simple and has the private one-zero witnesses supplied
by full criticality. Its measure satisfies

```math
\mu(Q)\le\mu(K)-m(B)-6\le\mu(K)-7.                         \tag{C4}
```

For disjoint proper quotient shores with preimages $`U_i`$ and deleted
incidence counts $`k_i`$, the exact cut identities give

```math
\delta_Q(U_i)=\delta_K(U_i)-k_i,
\qquad
\sum_i k_i\le6,                                             \tag{C5}
```

where the left side uses the quotient shore corresponding to $`U_i`$.
These are precisely the hypotheses used in the
[six-incidence argument](ORIGINAL-SIX-SHORE-EXTENSION.md#2-six-incidences-force-six-distinct-support-vertices),
now verified for the current graph. We do not apply the original-shore
statement directly to a normalized descendant.

The [zero-boundary and two-support exclusions](GLOBAL-SINGLE-ZERO.md#at-least-three-boundary-entries-remain-nonzero)
use only full criticality, bridgelessness, the deficit bound and the original
measure margin. Hence $`b=|\mathop{\mathrm{supp}}\beta|`$ lies between three
and six. A degree-two vertex has nonzero boundary by its private witness.

Let $`a`$ count the zero-boundary cubics and all degree-two vertices.
Attach the cubic tree realizing the $`b`$ nonzero boundary entries, then
criticalize. No infeasible bag contains two old quotient vertices. The
[exact bag-degree formulas](GLOBAL-SINGLE-ZERO.md#exact-degrees-of-the-contracted-tree-parts)
bound the final cubic count by $`a+b-2`$. At this measure a fully critical
zero-boundary nonflow graph must have at least four cubics, by the original
$`H`$ minimum. Each supported quotient vertex consumes at least one of
the six retained incidences; each zero-boundary cubic consumes at least
two, and each supported degree-two vertex at least three. Consequently

```math
a+b\ge6,\qquad 2a+b\le6,
\qquad\text{so}\qquad a=0,\ b=6.                            \tag{C6}
```

All six labels therefore have distinct quotient endpoints. In the cubic
tree closure, every old vertex has degree exactly its original preimage
cut, hence at least five. There are at least six old vertices.

The closure tree is $`P_4`$ for three signs of each kind and $`K_{1,3}`$ for
six equal signs. These exhaust balanced nonzero six-tuples. It has four
cubic vertices and costs thirteen in measure. No further infeasible
identification is possible: a bag with two old vertices contradicts
quotient criticality, and any other nontrivial bag loses a cubic without
creating another, contrary to the four-cubic lower bound. Thus the
uncontracted closure $`J`$ is fully partition-critical, with

```math
\mu(J)\le\mu(K)+6\le\mu(T)+5.                              \tag{C7}
```

The arbitrary-degree
[separator argument](CUBIC-FRAME-SEPARATORS.md#1-setup-and-two-connectivity)
and [low-cut proof](LOW-CUT-STRUCTURE.md) apply with this smaller measure
margin. The connected placement prevents a two-vertex separator, so
$`J`$ is three-vertex-connected and has the required low-cut classification.
Its four cubics induce the connected closure tree, and all old degrees
are at least five.

These are the exact hypotheses in the
[connected four-cubic contradiction](CONNECTED-FOUR-CUBIC-ELIMINATION.md#1-exact-input-and-measure),
as checked in the [six-shore dependency argument](ORIGINAL-SIX-SHORE-EXTENSION.md#3-the-connected-four-cubic-contradiction).
The path case returns a smaller original $`P`$ core. In the claw case the
same argument first forces all old degrees even, then the fixed uniform
preflow at the degree-six tip invokes the tame-canvas theorem and forces
old degree four. This contradicts the degree bound five. The final
contradiction needs no retained seven-incidence capacity estimate.

The assumed tuple cannot fail: **every balanced nonzero six-tuple extends
through the current shore**.

## 4. Remove the six-shore and restore the full response

Contract $`A`$ to an unmarked degree-six tip $`s`$. The auxiliary graphs
remain nested and retain their five/four edge-connectivities by cut
pullback. Their stars at $`s`$ coincide; the three labelled differing edges
$`g,h,cv`$ are away from $`s`$. Apply
[complete nested splitting](TWO-WIRE-RESPONSE-NORMALIZATION.md#7-complete-nested-54-splitting-with-a-bounded-edge-difference)
to remove $`s`$ by three simultaneous splits.

There are at least five permanent survivors. No loop can be produced at
a survivor: its total high-auxiliary degree remains five or six, while
a loop would reduce its cut degree to at most four, contradicting the
preserved local connectivity five. Thus the ordinary output $`L`$ is
loopless, with its cubic and all quintic degrees unchanged. Both marks
and all four endpoints survive.

Every ordinary flow on $`L`$ lifts along the three paired paths to the
contracted six-tip graph. Its six nonzero currents sum to zero, so Section 3
extends them through $`A`$. Every such flow therefore lifts to $`K`$ with
the same cubic phase and marked values. In particular the forbidden corner
remains absent. This does not assert that every old flow survives a fixed
splitting.

The strong bounds imply the
[anchored restoration hypotheses](TWO-WIRE-RESPONSE-NORMALIZATION.md#2-the-anchored-class):
$`L+cu`$ has connectivity at least four, $`L-g-h`$ at least three, and every
three-cut separates $`c,u`$ and avoids both marks. After this complete
splitting block, the saved converters
[restore all three corners](TWO-WIRE-RESPONSE-NORMALIZATION.md#4-no-proper-subset-of-the-three-corners-survives).
The [exact three-cut localization](TWO-WIRE-RESPONSE-NORMALIZATION.md#6-exact-response-preserving-three-cut-localization)
then leaves only the cubic star. Its
[auxiliary pullback](TWO-WIRE-RESPONSE-NORMALIZATION.md#10-response-localization-retains-the-stronger-auxiliaries)
retains both bounds in (C1), moving the temporary edges to the new cubic
when necessary. All marked endpoints remain quintic. Apply the prescribed
common reference-orientation adjustment from that localization proof.

The result is in $`\mathcal N`$. Its measure loss before localization is
exactly

```math
\mu(K)-\mu(L)=m(A)+3=\frac72|A|\ge7,                        \tag{C8}
```

because $`2|E(K[A])|=5|A|-6`$ and $`|A|`$ is positive and even. Localization
can only decrease measure further. Call this move F6. It requires that
F5 has first been exhausted, but it may create new five- or six-shores.

## 5. The improved interface bound after shore cleanup

Suppose neither F5 nor F6 is available. By the
[canonical-chain theorem](CANONICAL-FOUR-CUT-CHAIN.md), the layer between
two four-cut interfaces in a constant-terminal-membership run is terminal-
free and has boundary six or eight. Six is excluded, so its boundary is
eight. The exact layer identity makes the two interfaces disjoint as
physical edge sets. In particular a run crossed by a marked edge has
at most one interface.

Use increasing shores containing $`u`$ and omitting $`c`$, and record the
membership of $`(v,x,y)`$. The marked-crossing patterns are

```math
000, 011\quad\text{for }g;
\qquad101, 110\quad\text{for }h.
```

The patterns $`011,101,110`$ are pairwise incomparable in coordinatewise
order. An increasing chain contains at most one of these, possibly
preceded by $`000`$. Therefore **at most two interfaces cross a marked edge**.
The only noncrossing patterns are $`100,111`$, so all other interfaces lie
in at most two unmarked runs.

For prefix replacement, evaluate the
[exact signatures](FOUR-CUT-CHAIN-PUMPING.md#2-four-stub-metadata-including-repeated-owners)
on the complementary shores containing $`c`$. These prefixes run in the
reverse order; membership runs and their counts are unchanged. Each run
has at most $`N_0`$ different signatures, including repeated port owners,
the full boundary/marked response and cut profiles truncated at six.
If there are more than $`2N_0+2`$ interfaces, one unmarked run has two equal
signatures. The [existing-prefix splice](FOUR-CUT-CHAIN-PUMPING.md#5-concrete-splice-of-equal-signatures)
then produces a smaller member of $`\mathcal N`$ with loss

```math
\frac72\bigl(|P'|-|P|\bigr)\ge7.                            \tag{C9}
```

Call this move P. Its validity does not require the absence of five- or
six-shores, and the splice may create them. It may also change the number
of four-cut interfaces.

## 6. A terminating joint reduction

At each completed stage perform the first applicable step:

1. If a nonsingleton terminal-free five-shore exists, perform F5 and restart.
2. Otherwise, if a terminal-free six-shore exists, perform F6 and restart.
3. Otherwise, if the four-cut chain has more than $`2N_0+2`$ interfaces,
   perform P using equal signatures in an unmarked run and restart.
4. If none applies, stop.

Each completed move preserves the full invariant in Section 1 and lowers
$`\mu`$ by at least seven. All tests, including terminal membership, are
redone after every move. The measure margins for the original $`H,R,P`$
tests are used at the completed stages specified in their proofs; in
particular the entire F6 splitting block precedes restoration.

For a graph in $`\mathcal N`$, the degree sum is $`5|V|-2`$. Its order is
even and, because the five designated vertices are distinct, at least six.
Hence

```math
\mu=\frac{7|V|-2}{2}\ge20.
```

The number of completed moves is at most

```math
\left\lfloor\frac{\mu(K_0)-20}{7}\right\rfloor.               \tag{C10}
```

This termination proof does not require any individual obstruction or
chain length to be monotone. All selections are effective finite tasks:
cut and signature search and the supplied splitting constructions suffice.
No computational efficiency bound is asserted.

## 7. Simultaneous output and scope

The final graph retains the exact three-corner response, designated marked
endpoints and both protected connectivities, and has measure at most that
of the actual initial output. Simultaneously:

- every terminal-free five-shore is a singleton;
- no terminal-free six-shore exists, so every nonsingleton terminal-free
  shore has boundary at least seven;
- the canonical four-cut chain has at most $`2N_0+2`$ interfaces;
- every layer within a constant-terminal run is connected, has even order
  and boundary eight, and its interfaces are pairwise disjoint;
- at most two interfaces cross a marked edge; all others lie in at most
  two unmarked runs.

The eight-boundary layers and the end pieces may still have large order.
This gives neither a uniform treewidth/order bound nor a contradiction to
the original $`T`$ minimum. Original reconstruction data are not silently
transferred: after F5 is exhausted, Section 3 reestablishes the six-incidence
hypotheses for the current graph before each F6 move.

## Written-proof review

The full five/six-shore proof and the constructive joint reduction received
independent actual-draft mathematical reviews by the root and five-flow
agents. Those reviews included the cited dependency hypotheses, strict
measure losses, retesting after every move and the two-crossing-interface
bound. Both agents also passed the complete saved-file, README and local
navigation review, including the complementary-prefix convention and the
explicit product defining $`N_0`$. No graph census, numerical test or formal
verification is used.
