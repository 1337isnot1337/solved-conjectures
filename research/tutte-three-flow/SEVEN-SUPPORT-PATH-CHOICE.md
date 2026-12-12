# A seven-port choice avoids nonstar four-cuts before normalization

Assume the initial cubic $`P_5`$ closure in the remaining
[seven-support branch](LEAST-NORMALIZED-CRITICAL-REBUILD.md) is already
fully partition-critical. Every nonsingleton cubic-free six-shore has
full boundary support and is therefore impossible, even when the closure
has its possible ordinary quartic. A simultaneous choice of the two
mixed port pairs then gives a three-corner response graph with no
nonstar four-cut. Its only possible four-cut is that quartic's star.

The two protected connectivity bounds also hold. This is a statement
before degree normalization. It neither forces the initial closure to
be critical nor proves that later normalization preserves the absence
of nonstar four-cuts or gives a strict measure decrease.
The [subsequent normalization](INITIAL-SEVEN-PATH-ELIMINATION.md) separately
removes that gate and excludes an initially critical path, including its
possible ordinary quartic. Proper critical quotients remain open.

## 1. The possible quartic is retained

Let $`J`$ be the initial five-cubic path closure in the rebuilt
$`(a,b)=(0,7)`$ branch of the least normalized core $`K_0`$.
Assume $`J`$ itself is fully critical for zero boundary. Its measure
satisfies $`\mu(J)\le\mu(T)+9`$.

Seven-incidence saturation puts the labels on seven distinct supported
vertices of the boundary quotient. Every old closure degree is exactly
its original $`K_0`$-preimage cut. All are at least five except
possibly one ordinary quartic $`q`$: every original ordinary
four-shore contains the low anchor, so disjoint quotient preimages allow
at most one.

The [generic separator argument](CUBIC-FRAME-SEPARATORS.md#3-criticality-passes-to-the-pieces)
gives three-vertex-connectivity. Two separator pieces would each need
two internal cubics and noncubic poles, whereas a connected cubic
$`P_5`$ cannot lie across their noncubic separator.

The [low-cut theorem](LOW-CUT-STRUCTURE.md) gives only cubic-star
three-cuts. For five cubics, a four-cut may have a quartic-singleton
or adjacent-cubic-pair shore, or split the cubics three versus two.
That last alternative is retained. It cannot have a cubic-free side,
so a cubic-free four-shore is exactly $`\{q\}`$ when $`q`$ exists.
Every cubic-free five-shore is a quintic singleton.

## 2. Criticalize a six-shore with its altered threshold

Suppose $`X`$ is a nonsingleton cubic-free six-shore, and put
$`Y=V(J)\setminus X`$. Every nonempty proper $`U\subset X`$
has cut at least five, except that $`U=\{q\}`$ may have cut four.
Every nonsingleton $`U`$ has cut at least six.

The graph $`J[X]`$ is connected: two components would have total
old boundary at least $`4+5>6`$. It is bridgeless: an internal bridge
would split it into shores whose old cuts total eight, but at most
one can be the unique cut-four singleton, so their total is at least
nine. The complement contains the induced cubic $`P_5`$, hence

```math
\mu(J[Y])\ge9,\qquad
\mu(J[X])=\mu(J)-\mu(J[Y])-6\le\mu(T)-6. \tag{QS1}
```

Prescribe a balanced nonzero six-tuple on the boundary of $`X`$.
If it fails to extend, identify vertices while retaining infeasibility,
discard loops, and reach a fully boundary-critical $`(R,\beta)`$.
Retain every original preimage and all six individual incidence labels.
The quotient is connected and bridgeless, and its measure is no larger
than QS1. For disjoint proper quotient shores with original preimages
$`U_i`$ and deleted incidence counts $`k_i`$,

```math
\delta_R(U_i)=\delta_J(U_i)-k_i,\qquad
\sum_i k_i\le6. \tag{QS2}
```

Here the left side denotes the corresponding quotient shore. The sole
cut-four preimage is $`\{q\}`$; other singleton preimages have cut
at least five, and nonsingletons at least six. Full criticality supplies
the [private single-zero witnesses](LEAST-NORMALIZED-CRITICAL-REBUILD.md#5-full-partition-criticalization-costs-at-most-four-identifications).

## 3. The six labels allow exactly two closure outcomes

A zero-boundary cubic of $`R`$ consumes at least two labels.
The only potential exception would be preimage $`\{q\}`$ with
old cut four and one label, but a single nonzero label has nonzero
boundary. If $`\beta=0`$, there are at most three cubics, contradicting
the [original-minimum consequence](LEAST-NORMALIZED-CRITICAL-REBUILD.md#7-incidence-signs-exclude-zero-and-two-supported-boundary-entries)
for a fully zero-boundary-critical nonflow graph below $`\mu(H)`$.

One supported entry is impossible by balance. If exactly two entries
remain, add an edge between them. The result is zero-boundary nonflow:
its nonzero edge realizes either $`\beta`$ or $`-\beta`$, and
global negation interchanges those. Every proper boundary quotient
extends over that edge, so full criticality persists, including
partitions that make the added edge a discarded loop. The result is
bridgeless and has measure at most $`\mu(T)-5`$.

Its cubics are old zero-boundary cubics or supported degree-two vertices
of $`R`$. Each consumes at least two labels; the latter consume at
least three except possibly at $`q`$. Again there are at most three,
contrary to the same original-minimum consequence. Therefore

```math
3\le b=|\mathop{\mathrm{supp}}\beta|\le6.
```

A degree-two vertex has nonzero boundary, by its private zero witness.
Let $`a`$ count zero-boundary cubics and supported degree-two vertices.
Let $`e`$ count degree-two vertices with preimage $`\{q\}`$.
Each counted by $`e`$ uses two labels; every other supported degree-two
vertex uses at least three, every zero-boundary cubic at least two,
and every other supported vertex at least one. Thus

```math
2a+b\le6+e,\qquad 0\le e\le\min\{1,a\}. \tag{QS3}
```

Attach the [cubic tree realizing the boundary](GLOBAL-SINGLE-ZERO.md#one-tree-realizes-the-prescribed-boundary).
It has $`b-2`$ vertices and costs $`3b-5`$ in measure. The closure
is bridgeless and nonflow. Criticalize it. No infeasible bag contains
two old vertices. The [tree-bag degree bound](LEAST-NORMALIZED-CRITICAL-REBUILD.md#8-a-cubic-closure-with-one-explicitly-charged-exception)
shows that no nontrivial bag creates a cubic. Its final cubic count
is at most $`a+b-2`$. The measure is at most $`\mu(T)+7<\mu(H)`$,
so the final graph must have at least four cubics. Hence $`a+b\ge6`$,
and QS3 forces precisely

```math
(a,b,e)=(0,6,0)\quad\text{or}\quad(1,5,1). \tag{QS4}
```

For $`(1,5,1)`$, the minimum charges exhaust all six labels.
The sole old cubic is $`q`$, using two labels and one tree attachment.
The other four supported vertices use one label each; other vertices
use none. All ordinary closure degrees equal their old preimage cuts,
at least five because $`q`$ is now cubic. There are at least four
ordinary vertices. The three-vertex cap together with $`q`$ induces
$`P_4`$ or a claw, and

```math
\mu(\text{closure})\le\mu(J[X])+10\le\mu(T)+4. \tag{QS5}
```

For $`(0,6,0)`$, the six labels have distinct supported quotient
owners. Every old closure degree equals its preimage cut, at least
five except for at most the one quartic $`q`$. There are at least
six ordinary vertices. The four tree cubics induce $`P_4`$ or a
claw, and

```math
\mu(\text{closure})\le\mu(J[X])+13\le\mu(T)+7. \tag{QS6}
```

In either case the initial closure is already fully critical: a proper
infeasible identification either contains two old vertices, impossible,
or loses a cubic without creating another, contrary to the four-cubic
lower bound.

## 4. The connected-four contradiction proves full support

The generic separator argument gives three-vertex-connectivity of
these four-cubic closures. Their low-cut theorem now has the stronger
four-cubic conclusion: only quartic-singleton or adjacent-cubic-pair
four-shores. Their cubic-free five-shores are singletons.

They meet the exact arbitrary-degree hypotheses of the
[connected-four proof](CONNECTED-FOUR-CUBIC-ELIMINATION.md#2-every-two-star-replacement-is-admissible):
ordinary degrees at least four, at least four ordinary vertices and
measure at most $`\mu(T)+7`$. For $`P_4`$ the two-star normalization
returns to the original smaller phase minimum $`P`$. For the claw,
the proof first forces all ordinary degrees even, then its checked
tame-canvas application forces every ordinary degree to be four.

That contradicts ordinary degrees at least five in QS5. In QS6 it
contradicts at least six ordinary vertices and at most one ordinary
quartic. No original-$`T`$ incidence bound is imported.

Thus every balanced nonzero six-tuple extends through $`J[X]`$.
Since $`X`$ is nonsingleton, $`J/X`$ is a proper quotient and
has a flow. Its nonzero boundary tuple extends through $`X`$,
contradicting nonflowability of $`J`$. There is no nonsingleton
cubic-free six-shore. Singleton ordinary degree-six vertices remain
permitted.

## 5. The contracted seven ports and the selectable quartic

Contract the initial cubic $`P_5`$ to a tip $`s`$ and call the
graph $`G`$. Its seven tip edges have seven distinct owners.
The fixed forbidden tuple has five majority ports and two minority
ports. Every nonempty proper ordinary shore has cut at least seven
unless it is a singleton of degree five or six, or the possible
quartic $`q`$.

If $`q`$ exists, it owns a port. Its original preimage has cut four,
hence contains the low anchor $`u`$ and its deleted marked-edge
label. Saturation puts each of the seven labels in a separate supported
bag, so that label cannot cancel internally.

Choose two mixed pairs, each joining one minority and one majority
port, with four distinct owners. Require $`q`$ to be selected if
it exists. There are at least four different possible unpaired
majority triples: all ten three-subsets of the five majority ports
if $`q`$ is absent or a minority, and the four three-subsets of
the other four majority ports if $`q`$ is a majority.

Split the selected pairs to labelled edges $`g,h`$, obtaining
$`D`$ with cubic $`s`$. All old degrees are unchanged.

## 6. A nonstar four-cut determines the unpaired triple

Orient a cut of $`D`$ to omit $`s`$ and call its shore $`U`$.
Let $`k`$ count its old tip incidences, and $`m`$ count selected
pairs entirely inside. Then

```math
\delta_D(U)=\delta_G(U)-2m,\qquad m\in\{0,1,2\}. \tag{SC1}
```

The full ordinary shore gives the cubic-star three-cut. A proper
singleton has its unchanged old degree, so its only possible four-cut
is $`\{q\}`$.

For a nonsingleton four-shore, $`m=0,1`$ would give an old
ordinary cut of size four or six, impossible. Thus

```math
m=2,\qquad\delta_G(U)=8,\qquad k\ge4. \tag{SC2}
```

Its nonempty ordinary complement $`V`$ has cut $`15-2k`$.
For $`k=5`$ this is five, but $`V`$ owns two distinct ports,
contrary to singleton status. For $`k\ge6`$ it is at most three.
Therefore

```math
k=4,\qquad \delta_G(V)=7, \tag{SC3}
```

and $`V`$ contains exactly the three unpaired majority owners.
It contains neither minority and omits $`q`$, which was selected.

Conversely, any ordinary seven-shore with exactly those three ports
gives a nonstar four-cut on its complement. The bijection matching
the two selected majority ports to the minorities does not affect
this criterion.

## 7. At most one majority triple is obstructed

Suppose ordinary seven-shores $`V,W`$ contain different majority
triples, no other ports, and omit $`q`$. Put $`I=V\cap W`$
and $`U=V\cup W`$. The triples overlap in one or two owners.

If they overlap in two, $`I`$ is nonsingleton and has cut at least
seven. The union has four majority ports and is a proper nonsingleton
ordinary shore. A cut of size seven there would give an ordinary
complement of size six containing three distinct owners, contrary
to Section 4. Thus $`\delta_G(U)\ge8`$. Submodularity contradicts

```math
14=\delta_G(V)+\delta_G(W)
\ge\delta_G(I)+\delta_G(U)\ge15. \tag{SC4}
```

If they overlap in one, $`I`$ contains a port owner and omits
$`q`$, so its cut is at least five. The union contains all five
majority ports. Its ordinary complement contains the two distinct
minority owners and has cut at least seven; the complement identity
then gives $`\delta_G(U)\ge10`$. Again

```math
14\ge5+10=15. \tag{SC5}
```

At most one admissible majority triple is therefore the port set of
an ordinary seven-shore. Choose another of the at least four possible
triples and pair the remaining two majority ports with the minorities.
The resulting $`D`$ has no nonstar four-cut. Its only possible
four-cut is the star of $`q`$.

## 8. Both protected bounds hold for the same choice

Order the first selected pair as $`(x_1,y_1)`$, with $`x_1=q`$
if the quartic exists, and the second as $`(x_2,y_2)`$. Write
$`g=x_1y_1`$ and $`h=x_2y_2`$.

Splitting only the second pair preserves connectivity at least five
except possibly the untouched $`q`$-star. An ordinary cut drops by
two only when it contains both distinct selected owners; an old
five- or six-cut cannot do so. The tip has degree five after that
one split. Consequently

```math
D+sx_1+sy_1=(G\text{ split on }x_2,y_2)+g
```

has connectivity at least five: the added $`g`$ raises the sole
possible quartic exception by one. The low auxiliary is

```math
D-g-h+sx_1=G-sy_1-sx_2-sy_2.
```

A nonsingleton ordinary cut starts at least seven and loses at most
three. An ordinary singleton other than $`q`$ loses at most one,
since the three deleted owners are distinct; $`q`$ loses none.
The tip star has size four. Thus

```math
\lambda(D+sx_1+sy_1)\ge5,\qquad
\lambda(D-g-h+sx_1)\ge4.
```

Only the cubic-star three-cut remains in $`D`$. A nonsingleton
ordinary three-cut would require both pairs inside and old cut seven.
Its ordinary complement has cut $`14-2k\le6`$. For $`k=4`$
the complement owns three ports and is nonsingleton, contrary to
Section 4. For $`k\ge5`$ its cut is at most four, but it cannot
be $`\{q\}`$: the selected $`q`$ lies inside the first shore.
Singleton degrees remain at least four.

Orient the two marks so the missing corner restores the forbidden
seven-tuple. The [anchored response restoration](TWO-WIRE-RESPONSE-NORMALIZATION.md#4-no-proper-subset-of-the-three-corners-survives)
applies with ordinary degrees at least four. Contracting the path
costs eight and the two splits cost two, so

```math
\mu(D)=\mu(J)-10\le\mu(T)-1.
```

This supplies exactly the three allowed corners with both protected
bounds and no nonstar four-cut.

## 9. The remaining normalization gate

Everything above concerns an initially fully critical seven-support
path closure. Proper critical quotients are not excluded.

The graph $`D`$ may have high ordinary degrees or its one quartic.
An even marked endpoint's conversion can create a new four-shore.
In the tight original bag-credit cases the seven-support measure
identity can pay only for an equal-size normalized output. Thus the
absence of nonstar four-cuts before normalization does not by itself
give a smaller original $`T`$ core or a strict decrease in
$`\mathcal N`$. Neither of those conclusions, nor an ordinary-order
bound, is asserted.
The [single-graph normalization](INITIAL-SEVEN-PATH-ELIMINATION.md) now
handles this remaining gate with direct quartic removal and original
bag credits, returning to the larger original minimum. Its conclusion
still does not exclude proper critical quotients of the initial path.

## Written-proof review

The coordinating author and independent three-flow and five-flow reviewers
read the complete actual quartic-aware six-shore argument. The
five-cubic nonstandard four-cut alternative was explicitly retained;
only its cubic-free consequence is used. Both independent reviewers
checked the zero/two-support exclusions, modified incidence charge,
tree-bag degree bound, exact cap measures and the connected-four
dependencies.

The three-flow author and coordinating and five-flow reviewers then
read and passed the full simultaneous port-choice proof, including
both overlap cases, the quartic's selected-owner role, every extreme
shore and both auxiliary bounds. The coordinating and five-flow reviewers
then read the complete saved proof, both navigation changes and all local
dependency links; both final integration reviews passed. No numerical test,
formal verification or universal order theorem is claimed.
