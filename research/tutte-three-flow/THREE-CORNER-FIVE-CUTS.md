# The three-corner core has no nontrivial five-cut

Retain the separate $`H,R,P,T`$ minima from the
[three-corner core](THREE-CORNER-CORE.md#1-keep-the-three-minimum-classes-separate).
In particular, $`T`$ has one cubic $`r`$, quintics elsewhere, only
the cubic-star three-cut, no four-cut, and disjoint ordinary marked
edges $`g,h`$ with normalized support exactly $`(++),(+-),(-+)`$.
We have $`\mu(T)\le\mu(P)-6\le\mu(H)-40`$.

The preceding note excludes a nontrivial ordinary five-shore containing
neither whole mark, or leaving the two whole marks on opposite shores.
Here we exclude the crossed-mark and both-marks-inside cases. Consequently
every cut of size at most five in the minimum $`T`$ is a vertex star.
The three-corner response itself and a core-order bound remain open.

Write $`m(X)=|X|+|E_T(X)|`$. For a five-cut $`A\mid B`$ with
$`r\in A`$ and $`B`$ ordinary,

```math
\mu(T)=m(A)+m(B)+5,\qquad m(A)\ge7.
```

The quintic cap of $`B`$ is five-edge-connected, and the cap of $`A`$
has only its $`r`$-star three-cut and no four-cut. The old cubic has
at most one boundary incidence: deleting it gives boundary $`8-2k`$.
An ordinary vertex on either nonsingleton shore has at most two
boundary incidences: deleting it gives the forbidden even boundary
$`10-2k\le4`$ when $`k\ge3`$.

We use the saved one-cubic phase/edge and one-old-cubic edge-pair
conversions, each costing five units of measure and at most three
marks. They allow retained quartics. Returns to $`R`$, to $`P`$ and
to $`T`$ always use their respective full minimum classes.

## 1. A whole mark cannot share a five-shore crossed by the other

Suppose $`B`$ contains $`g`$ wholly and is crossed by $`h`$. Choose
such $`B`$ inclusionwise maximal, and call the $`h`$-port $`p`$.
Then $`m(B)=(7|B|-5)/2\ge8`$, since $`|B|`$ is odd and at least
three. The [intrinsic seven-port argument](THREE-CORNER-CORE.md#6-a-five-cut-cannot-separate-the-two-whole-marks)
uses only that $`g`$ is whole in $`B`$ and $`h`$ is not. It therefore
still gives full five-type support on $`B`$ and at least three types
on which both values of $`g`$ occur at every fixed boundary. On each
such flexible type, every $`A`$-extension has $`h=b_r`$: otherwise
gluing the choice $`g=-b_r`$ produces the forbidden corner.

**The exterior has full support.** Suppose type $`i`$ is missing
from $`A`$. Close ports $`i,j`$ by a wire and the other three by a
new cubic $`c`$. This selects exactly those two minority types and
has measure $`m(A)+5=\mu(T)-m(B)`$.

If $`i`$ has an ordinary endpoint, choose $`j`$ ordinary too. A cut
in $`A`$ drops by two exactly when it contains both wire endpoints.
A new ordinary three-shore would be an old five-shore containing
neither whole mark, hence a singleton. Distinct endpoints exclude
this. All three-cuts therefore separate $`r,c`$, and the ordinary
wire crosses none. Marked minimality supplies a flow; the sole type
$`j`$ makes the wire a signed cubic phase. Three-cut localization
returns a smaller $`R`$ core.

If the endpoints coincide at $`v`$, delete the closure loop. The
same calculation allows just the extra cubic-star cut at $`v`$.
Mark $`r,c,v`$, obtain a flow by $`H`$-minimality, and restore either
free loop value. This realizes both types, again a contradiction.

If $`i`$ is the unique port at $`r`$, choose any ordinary $`j`$.
The wire consumes that sole incidence, so $`r,c`$ are nonadjacent.
Ordinary cuts do not decrease and remain at least five; all three-cuts
separate the cubics. The sole supported type gives a fixed phase ratio.
The [phase-core cleanup](MARKED-CORE.md#a-fixed-star-cap-phase-reduces-to-a-nonadjacent-two-cubic-core)
returns a $`P`$ core of measure at most $`m(A)+5\lt\mu(P)`$.
Thus every type occurs on $`A`$.

**A flexible crossed port.** If $`p`$ is flexible on $`B`$, select
three flexible types $`S`$ containing it. Close $`A`$ by the cubic/quartic
cap: the three $`S`$ ports attach to the quartic $`d`$, and the other
two to a cubic $`c`$, joined to $`d`$. Its only three-cuts are the two
cubic stars. Indeed, a proper quartic-side three-cut would require
an old five-shore $`U`$ with at least three ports, giving the impossible
even cut $`|\delta_T(A\setminus U)|=10-2k(U)\le4`$; the cubic-side
cases use the old cubic's at most one port.

Every flow has $`h=b_r`$. The new $`h`$ joins its old ordinary endpoint
to $`d`$ and crosses no three-cut, so three paths between the cubics
avoid it. The saved ordinary-quartic endpoint cleanup applies at

```math
m(A)+8=\mu(T)+3-m(B)\le\mu(T)-5\le\mu(H)-45.
```

It returns a smaller $`R`$ core. Therefore $`p`$ is deterministic.

**A deterministic crossed port.** Choose three flexible types $`S`$,
with complement $`\{p,q\}`$. If $`p`$ is the only deterministic type,
choose $`q`$ not incident with $`r`$; otherwise $`q`$ is the other
deterministic type. First suppose $`q`$ is ordinary. The same cap puts
$`p,q`$ at $`c`$, so $`h=b_r`$ becomes a fixed $`r,c`$ phase ratio.
The two cubics are nonadjacent and have the only three-cuts.

Its only ordinary cut below five is the $`d`$-star. A nonempty mixed
ordinary four-shore $`U\cup\{d\}`$ would have

```math
|\delta_T(U)|=6,\qquad k(U)\ge3,\qquad
|\delta_T(A\setminus U)|=11-2k(U),
```

with all three $`S`$ ports in $`U`$. The value $`k=5`$ gives a bridge;
$`k=4`$ forces $`A\setminus U=\{r\}`$, contrary to the ordinary
endpoints of $`p,q`$. For $`k=3`$, the ordinary shore $`B\cup U`$
strictly enlarges $`B`$, still contains whole $`g`$ and is crossed by
$`h`$, contradicting maximality.

Add two temporary $`rc`$ edges and completely split $`d`$, preserving
local connectivity five between survivors. The saved argument excludes
loops and a third $`rc`$ edge. Delete the temporary edges, assign only
them zero when lifting, and apply phase-core cleanup. The measure is
$`m(A)+5=\mu(T)-m(B)\lt\mu(P)`$, a contradiction.

**The exceptional cubic port.** It remains that $`q`$ is the port at
$`r`$, and $`p,q`$ are the two deterministic types. Write $`a`$ for
the outward-from-$`A`$ majority. On the other three types both ports
have value $`a`$, and $`b_r=a`$. Since $`h=b_r`$, the orientation of
$`h`$ must point out of $`A`$; the inward orientation would contradict
these nonempty fibres. Type $`p`$ has $`h=-a,b_r=a`$, and type $`q`$
has $`h=a,b_r=-a`$. Hence every $`B`$-extension on either type has
$`g=b_r`$. Relative to its boundary majority, these give opposite
deterministic signs for $`g`$.

Close $`p,q`$ on $`B`$ by a wire $`e`$ and its remaining three ports
by $`c`$. Every flow has $`g=\pm e`$ with one fixed sign. If $`e`$
were a loop, changing its value would exchange the two types while
fixing $`g`$, contrary to those signs. Thus its endpoints are distinct.
Also $`e\ne g`$, since its $`p`$ endpoint belongs to $`h`$ and is
disjoint from $`g`$.

Every new three-cut is an old five-shore containing both wire endpoints.
If it did not contain whole $`g`$, it would contain neither whole
original mark, hence be a singleton, impossible. Thus every three-cut
separates $`c`$ from both whole $`e,g`$, and neither edge crosses one.
The graph is three-edge-connected and has measure $`m(B)+5`$.

The one-old-cubic edge-pair conversion also applies to these nonstar
cuts. After deleting $`e,g`$ and contracting the forbidden two-cubic
cap to a quartic root, a root-free shore has cut

```math
|\delta(U)|+2\,1_{\{g\text{ internal to }U\}}
             +2\,1_{\{e\text{ internal to }U\}}.
```

An old three-shore omitting $`c`$ gains four. All contracted three-cuts
separate $`c`$ from the root. Expanding it into two cubics creates no
bridge: a proper mixed cut is at least $`3+3-2a\ge2`$, with $`a\le2`$.
Every three-cut separates the three marks. The resulting nonflow graph
has measure

```math
m(B)+10=\mu(T)+5-m(A)\le\mu(T)-2\lt\mu(H),
```

contradicting marked minimality. This excludes every crossed-mark case.

## 2. Removing four-cuts with a common anchor

We need a phase-cap cleanup for the last case. Let $`J`$ have nonadjacent
cubics $`r,c`$, quintics elsewhere except possibly one quartic $`d`$,
only the two cubic-star three-cuts, and a universal fixed phase ratio.
Suppose every ordinary four-shore contains either one fixed whole
auxiliary edge, when there is no quartic, or the sole quartic $`d`$.
The support tests below are required to lie below $`\mu(H)`$.

Choose an inclusionwise maximal ordinary four-shore $`D`$; in the
quartic case its star supplies one. Its quartic cap is four-edge-connected.
Expanding that cap into two cubics in any prescribed two-plus-two
partition is bridgeless, with all three-cuts separating the two new
marks: the proper mixed bound is $`4+3-2a\ge3`$, where $`a\le2`$.
Its measure is $`m(D)+7`$, so marked minimality gives full four-port
support, comprising all three balanced types.

Replace $`D`$ by a quartic $`q`$. Every flow extends, preserving the
phase relation even if the auxiliary edge was discarded. Cuts pull
back, so only the old cubic-star three-cuts remain. A new ordinary
four-shore excluding $`q`$ would be an old one disjoint from $`D`$
and its common anchor; one containing $`q`$ and another vertex would
lift to a larger choice of $`D`$. Thus the $`q`$-star is the only
ordinary cut below five.

Add two temporary $`rc`$ edges and split $`q`$, preserving local
connectivity five between survivors. With at least four survivors,
loops and an extra $`rc`$ edge violate the retained cut bounds.
Delete the temporary edges, lift with only their values zero, and
apply phase-core cleanup. The resulting $`P`$ core has measure at most

```math
\mu(J)-m(D)-2.
```

If $`D=\{d\}`$, replacement is unchanged and splitting drops three,
as the formula states. If there is no quartic and no ordinary four-cut,
phase-core cleanup applies directly.

## 3. Both whole marks cannot lie in an ordinary five-shore

Now let $`B`$ contain both whole marks, with $`r\in A`$.
First suppose $`r`$ has no boundary incidence. The missing-type wire
and free-loop tests of Section 1 still apply: every ordinary five-shore
inside $`A`$ contains neither whole mark. Hence $`A`$ has full five-type
support. Call a type deterministic if $`b_r/a`$ is fixed, where $`a`$
is its outward boundary majority.

Two deterministic types of opposite signs cannot have coincident
endpoints: swapping their two boundary values at that endpoint exchanges
the types and fixes every internal edge and $`b_r`$. For distinct
endpoints, close the two ports by a wire and the other three by a cubic.
The wire/majority sign changes with the type, just as $`b_r/a`$ does.
Thus $`b_r`$ is a fixed signed ordinary-wire value. The cut calculation
from Section 1 and three-cut localization contradict the $`R`$ minimum.
All deterministic types therefore have the same sign.

If at least three types are deterministic, select three by the
cubic/quartic cap. Its cubics $`r,c`$ are nonadjacent, have a fixed phase
ratio, and have the only three-cuts by the even-complement argument
$`10-2k\le4`$. Every ordinary four-shore contains its sole quartic
$`d`$, since a shore excluding the gadget is an old ordinary shore of
$`T`$. Apply Section 2.

All support tests and survivor bounds in that application are strict.
Here $`\mu(J)=m(A)+8=\mu(T)+3-m(B)\lt\mu(P)`$. The complement of
the chosen $`D`$ contains two nonadjacent cubics and $`k`$ quintics;
its four-cut gives even $`k\ge2`$ and measure $`3+7k/2\ge10`$.
Consequently

```math
m(D)+7=\mu(J)+3-m(V(J)\setminus D)\le\mu(J)-7\lt\mu(H),
```

and at least four vertices survive the split. This gives a smaller
$`P`$ core. Therefore at most two types are deterministic, and at least
three admit both phases on every fixed boundary.

Choose three flexible types $`S`$. A $`B`$-extension on one cannot have
$`g=h`$: the choice $`b_r=-g`$ on $`A`$ would give the forbidden corner.
Thus every such extension has $`g=-h`$. Close $`B`$ by the cubic/quartic
cap selecting $`S`$. Its only three-cut is the new cubic star, and the
ordinary marks remain distinct. The one-old-cubic edge-pair conversion,
retaining the quartic, gives a nonflow graph with three marks and measure

```math
m(B)+13=\mu(T)+8-m(A)\le\mu(T)+1\lt\mu(H).
```

This excludes the case with no cubic boundary incidence.

**The cubic boundary port.** Suppose instead that $`q`$ is the unique
port at $`r`$. Missing ordinary types are excluded by the same ordinary
wire/free-loop tests. If $`q`$ were missing, close it with an ordinary
port by a wire. The two cubics in this closure are nonadjacent;
ordinary cuts are unchanged and at least five. Its sole supported
type gives a fixed phase ratio, so phase-core cleanup returns a
$`P`$ core of measure at most $`m(A)+5\lt\mu(P)`$. Thus $`A`$ again
has full support, and its phase is exactly its outward $`q`$ value.

Replace $`A`$ by a cap with cubic $`c`$, quintics $`x,y`$, internal
edges $`cx,cy`$ and two parallel $`xy`$ edges. Put $`q`$ at $`c`$
and two of the other ports at each of $`x,y`$. This cap has full support
and its cubic phase equals its $`q`$ value. Indeed, write that value
as $`b`$ and the other pair sums as $`X,Y`$, with $`b+X+Y=0`$.
The edges $`cx,cy`$ have outward-from-$`c`$ value $`b`$, and the
oriented $`xy`$ pair must sum to $`b-X`$. Every element of $`\mathbf F_3`$
is a sum of two nonzero elements, and the $`y`$ equation follows.

Contract the cap to the quintic root of $`B`$. Complement a mixed cut
until its cap part has at most two ports. Its nonempty possibilities
are just $`\{c\},\{x\},\{y\}`$, with respective port counts and cut
degrees $`(1,3),(2,5),(2,5)`$. Thus $`d-2h=1`$ in every case, and a
proper mixed cut is at least six. Extreme old shores give only the
$`c`$-star three-cut and no four-cut.

The resulting graph $`T'`$ has the required degrees and cuts. Every
new flow extends through $`A`$ preserving the cubic phase, and every
old flow extends through the full-support cap. Hence the entire
normalized three-corner support is preserved, with

```math
\mu(T')=\mu(T)+7-m(A)\le\mu(T).
```

Its fresh $`xy`$ double is disjoint from all four marked endpoints,
which remain in $`B`$. The [away-mark double reduction](THREE-CORNER-CORE.md#3-a-double-edge-meets-a-marked-endpoint)
and support restoration therefore give a member of the $`T`$ class at

```math
\mu(T')-7=\mu(T)-m(A)\lt\mu(T).
```

This handles even the equality case $`m(A)=7`$ and excludes the final
both-marks shore.

## Scope and verification

The preceding three-corner note and these two exclusions exhaust
nontrivial five-cuts: choose the shore omitting the sole cubic.
Thus every cut through size five is a vertex star. Doubles incident
to marked endpoints, the three-corner response and the core's order
remain unresolved.

On 2026-11-30 UTC, the coordinating and independent five-flow agents
reviewed both complete temporary proofs. Both actual-draft reviews
passed, including the separate minima, all cap cuts and signs,
maximal-shore and common-anchor cleanups, conversion budgets, and
the coordinate cap followed by strict double-edge descent. Both agents
then reviewed this integrated file, the preceding core note's scope
updates, and the README; both final actual repository-file reviews
passed on 2026-11-30 UTC. No numerical test, graph census or Lean
verification is used.
