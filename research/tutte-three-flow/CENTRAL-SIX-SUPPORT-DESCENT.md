# The central fusion excludes the rebuilt six-support branch

The proper central fusion in the
[rebuilt six-support branch](SIX-SUPPORT-CRITICAL-FUSION.md)
also gives a strictly smaller member of the same least normalized class.
Repeated attachments within a cubic pair cancel exactly. A simultaneous
choice of the two wire pairings then preserves the marked response and
the protected cuts, including cross-family repeated owners. Retained
original bag losses pay for the complete degree normalization.

Together with the [initial critical-path descent](CRITICAL-FIVE-PATH-DESCENT.md),
this excludes $`(a,b)=(1,6)`$. The rebuilt alternative is therefore
$`(a,b)=(0,7)`$. The seven-support branch and an ordinary-order bound
remain open.

## 1. Retained input and exact triangle cancellation

Let $`K_0`$ be least in the
[normalized class](LEAST-NORMALIZED-CRITICAL-REBUILD.md#1-minimum-and-exact-auxiliary-data).
Its six-support boundary quotient $`Q`$ has exceptional degree-two
vertex $`w`$. The chosen initial closure has cubic path
$`w-t_1-t_2-t_3-t_4`$. The
[neighbor-cancellation choice](SIX-SUPPORT-CRITICAL-FUSION.md#2-a-three-charge-closure-contradicts-the-original-minimum)
makes the other endpoint port $`p_1`$ at $`t_1`$ different from both
neighbors $`r,s`$ of $`w`$. The other tree ports are $`p_2`$ at
$`t_2`$, $`p_3`$ at $`t_3`$, and $`p_4,p_5`$ at $`t_4`$.
The five $`p_i`$ are distinct supported old vertices.

The [proper-quotient theorem](SIX-SUPPORT-CRITICAL-FUSION.md#3-a-proper-criticalization-has-exactly-one-fusion)
leaves only the fusion of $`t_2`$ with an ordinary old vertex $`z_0`$.
Write $`z`$ for its image and $`J`$ for the quotient. It is simple
and three-vertex-connected, fully partition-critical and nonflow for
zero $`\mathbf F_3`$ boundary. Its four cubics induce the disjoint
edges $`wt_1`$ and $`t_3t_4`$. All ordinary degrees are at least five,
$`\deg_J(z)\ge6`$, and

```math
\mu(J)\le\mu(T)+5\le\mu(H)-35.
```

There are at least five ordinary vertices. Only cubic-star three-cuts
occur; every four-cut has an adjacent-cubic-pair shore; every cubic-free
five-shore is a singleton. The two four-port families, grouped by their
cubic endpoints, are

```math
A=(r,s)\mid(p_1,z),\qquad B=(z,p_3)\mid(p_4,p_5). \tag{CS1}
```

All four owners within each family are distinct. To prove this, simplicity
first excludes $`z=p_1`$ and $`z=p_3`$. The remaining possibilities
are $`z\in\{r,s,p_4,p_5\}`$, and admit the following exact cancellation.

Suppose adjacent cubics have common ordinary neighbor $`z`$, and
their other external owners $`p,q`$ are distinct. Delete the two
cubics and their five incident edges, and add the wire $`pq`$, obtaining
$`J'`$. Cubic conservation says that the two incidences at $`z`$
cancel and that the $`p,q`$ incidences are opposite. Hence $`J`$
flows if and only if $`J'`$ flows. The equivalence persists after
any identification of surviving vertices. If the wire becomes a loop
and is discarded, its nonzero value can be chosen freely to restore the
two cubic phases. The restored cubics remain distinct and their common
edge remains nonloop.

Consequently $`J'`$ is nonflow and fully partition-critical. It has at
least seven vertices. Only $`z`$ loses two incidences, so its degree
remains at least four; exactly the other two cubics survive. Full
criticality implies connectedness and bridgelessness here. A bridge
would survive a proper identification on one of its shores. If the graph
were disconnected, identifying vertices in different components gives
a one-vertex gluing whose zero-boundary flows still restrict to the old
components, including a nonflow component. Both contradict criticality.

The [original-minimum consequence](LEAST-NORMALIZED-CRITICAL-REBUILD.md#7-incidence-signs-exclude-zero-and-two-supported-boundary-entries)
requires at least four cubics in such a smaller critical graph, whereas

```math
\mu(J')=\mu(J)-6<\mu(H).
```

This is a contradiction. In family $`A`$, the other owners are $`p_1`$
and the other one of $`r,s`$, distinct by the neighbor choice. In
family $`B`$ they are $`p_3`$ and the other one of $`p_4,p_5`$,
also distinct. Thus the cancellation covers every remaining repetition.

Cross-family repetitions remain possible: $`r`$ and/or $`s`$ may
coincide with $`p_3,p_4,p_5`$. They are retained below.

## 2. Nonsingleton cubic-free six-shores have full support

Suppose $`X`$ is a nonsingleton cubic-free six-shore of $`J`$.
Every nonempty proper $`U\subset X`$ has old cut at least five, and
equality five implies a singleton. A four-cut cannot have a cubic-free
shore here: its opposite shore contains all four cubics and cannot be
an adjacent-cubic-pair shore. Smaller cuts are excluded as well.

The induced graph $`J[X]`$ is connected, because two components would
have total boundary at least ten. It is bridgeless: an internal bridge
would split it into shores with total old boundary eight, again less
than ten.

Apply the [six-incidence proof](CRITICAL-FIVE-PATH-DESCENT.md#2-there-is-no-nonsingleton-cubic-free-six-shore)
to any forbidden balanced nonzero tuple on these six incidences.
Its preimage input is precisely the singleton-five/nonsingleton-six
threshold just proved. Six-label charging and cubic closure force
$`a=0,b=6`$, all six labels on distinct supported vertices, old closure
degrees at least five and at least six old vertices. The connected
four-cubic $`P_4`$ or claw closure cannot have a proper infeasible
quotient retaining four cubics, by the saved no-two-old-vertices and
no-new-cubic bag argument.

The measure bound uses this ambient graph, without original-$`T`$
shore data. Put $`Y=V(J)\setminus X`$. It contains the two disjoint
cubic edges, so $`\mu(J[Y])\ge6`$. The six-boundary closure satisfies

```math
\mu(J[X])+13
=\mu(J)-\mu(J[Y])+7
\le\mu(J)+1\le\mu(T)+6. \tag{CS2}
```

This lies within the
[connected-four argument](CONNECTED-FOUR-CUBIC-ELIMINATION.md#2-every-two-star-replacement-is-admissible).
Its path case returns to the original $`P`$ minimum; its claw case
forces an ordinary quartic, contrary to all old degrees being at least
five. Thus $`J[X]`$ has full balanced six-boundary support.

Since $`|X|\ge2`$, contracting $`X`$ is a proper partition of
$`J`$ and has a flow. Its complementary response extends over
$`J[X]`$, contradicting nonflowability. Every cubic-free five- or
six-shore is therefore a singleton. This argument does not exclude
singleton degree-six vertices.

In particular, every ordinary shore of at least two vertices has cut
at least seven. The same holds for its ordinary complement when that
complement has at least two vertices.

## 3. Choose both wire pairings with their owners retained

Delete the four cubics and write $`B`$ for the induced old graph.
For nonempty proper $`U\subset V(B)`$, put $`d(U)=\delta_B(U)`$ and
let $`k(U)`$ count its attachment incidences. Then

```math
\delta_J(U)=d(U)+k(U),\qquad
\delta_J(V(B)\setminus U)=d(U)+8-k(U). \tag{CS3}
```

Close each family by a compatible pairing, joining opposite sides in
CS1. Every choice is loopless by Section 1. In each family select its
$`z`$-incident wire as the reference, and call the other two wires
$`g,h`$. Let $`S`$ be the resulting graph on $`B`$, and let
$`j(U)`$ count new wires crossing $`U`$.

All ordinary degrees are unchanged, so singleton and cosingleton
$`S`$ cuts have size at least five. For other shores both cuts in
CS3 are at least seven. Since $`j\equiv k\pmod2`$, a cut of size
at most three forces exactly

```math
d=3,\qquad j=0,\qquad k=4. \tag{CS4}
```

The two wires internal to such a shore must be one from each family.
Otherwise adjoining that family's original cubic pair gives a nonstar
three-cut in $`J`$, with old vertices and two cubics on both sides.

The following choice uses only the symbolic owner incidences. It retains
four distinct marked endpoints and distinct reference endpoints
$`a,b`$ other than $`z`$.

If both $`r,s`$ repeat in family $`B`$, rename them so that
$`r=p_3`$ when that repetition occurs. Then $`s`$ is necessarily
$`p_4`$ or $`p_5`$. Use references $`zr,zs`$. The marks are
$`p_1s`$ and the edge from $`r`$ to the remaining $`B`$ owner.
Their endpoints are distinct, and all four wires form one tree on
five owners. No union of whole wire components contains just one wire
from each family, excluding CS4.

If exactly one of $`r,s`$ repeats, call it $`x`$ and the other
$`y`$. Use reference $`zx`$ in family $`A`$, and choose the
family $`B`$ reference $`zv`$ with $`v\ne x`$. Its options are
$`p_4,p_5`$, so this is possible. The remaining $`B`$ mark touches
$`x`$, while the $`A`$ mark $`p_1y`$ is disjoint from all three
other wires. The wire components have family counts $`(1,2)`$ and
$`(1,0)`$. No union has counts $`(1,1)`$. The marks are disjoint,
and the reference endpoints $`x,v`$ are distinct.

If neither repeats, all six non-$`z`$ owners are distinct. Consider
two diagonally opposite choices of the two matchings. If both were bad,
orient their CS4 shores $`U,V`$ to contain $`z`$. Each contains
its two reference wires and excludes both marks. Their intersection
$`I`$ has exactly the two $`z`$ incidences, while

```math
O=V(B)\setminus(U\cup V)
```

has exactly the $`p_1,p_3`$ incidences. We have $`d(I)\ge4`$:
a singleton contains $`z`$ of degree at least six, and a nonsingleton
has old cut at least seven. Also $`d(O)\ge5`$, because $`p_1,p_3`$
are distinct. Submodularity gives the contradiction

```math
6=d(U)+d(V)\ge d(I)+d(U\cup V)=d(I)+d(O)\ge9. \tag{CS5}
```

One of the two choices is good, with distinct reference endpoints and
disjoint marks automatically. In every owner regime the selected
$`S`$ is four-edge-connected with all required labels.

## 4. The one-cubic graph has the required protected cuts

Replace references $`za,zb`$ by the star $`ca,cb,cz`$, retaining
$`g,h`$. Call the graph $`D`$. Only the old degree at $`z`$
changes, dropping by one but remaining at least five. The marks have
four distinct old endpoints and avoid $`z,c`$. The sole cubic is
$`c`$, and

```math
\mu(S)=\mu(J)-10,\qquad \mu(D)=\mu(J)-8. \tag{CS6}
```

Every flow of $`D`$ restores the references with a common value
oriented out of $`z`$. Orient the marks so that each original cubic
pair extends exactly when its marked value is the negative of the
$`c`$ phase. The normalized corner $`(-,-)`$ would expand both
pairs and flow $`J`$, so it is forbidden.

Complement a cut so $`z`$ is outside, and let $`U`$ be its old
vertices. Let $`h_0\in\{0,1,2\}`$ count reference endpoints $`a,b`$
inside, let $`\ell`$ count crossing marks, and let $`i`$ count
marks entirely inside. Incidences are counted even when a reference
endpoint is also a marked endpoint. Then

```math
\begin{aligned}
k&=h_0+\ell+2i,& j&=h_0+\ell,
\\ \delta_S(U)&=d+h_0+\ell,&
\delta_D(U\cup\{c\})&=d+\ell+3-h_0.
\end{aligned}
\tag{CS7}
```

Cuts with $`c`$ also outside have their $`S`$ values. Empty
$`U`$ gives only the cubic star. For $`U=V(B)\setminus\{z\}`$,
the cuts with $`c`$ outside and inside have sizes respectively
$`\deg_J(z)\ge6`$ and $`\deg_J(z)-1\ge5`$.

For other shores, $`\delta_S\ge4`$, so mixed cuts have size at
least three. A nonstar three-cut forces $`h_0=2`$ and
$`d+\ell=2`$, hence old cut $`\delta_J(U)=4+2i`$. For
$`i=0`$ this is an impossible ordinary four-cut; for $`i=1`$
it is a six-cut on a nonsingleton containing $`a,b`$; for
$`i=2`$ the complementary ordinary cut is four. All are impossible.
Thus only the $`c`$-star three-cut remains.

For an unmixed four-cut, $`\delta_J(U)=4+2i`$. The cases
$`i=0,1`$ are impossible; the latter would make $`U`$ a
singleton old six-shore, whereas a $`D`$ singleton has degree
at least five. Therefore $`i=2`$: both marks are wholly opposite
$`c`$.

A mixed four-cut forces $`h_0=2`$, $`d+\ell=3`$ and
$`k=2+\ell+2i`$. If $`\ell=2`$, the old cut is five with four
ports, impossible for a singleton owner of multiplicity at most two.
If $`\ell=1`$, either $`U`$ or its old complement has cut five
and three ports, also impossible. If $`\ell=0,i=0`$, $`U`$ has
cut five and contains distinct $`a,b`$. If $`\ell=0,i=2`$, its
complement has cut five and contains $`z`$ of degree at least six.
Consequently every mixed four-cut has exactly

```math
h_0=2,\qquad \ell=0,\qquad i=1,\qquad d=3,\qquad k=4. \tag{CS8}
```

The whole mark on $`c`$'s side is the same for all such cuts.
Otherwise old shores $`U,V`$ for opposite choices both contain
$`a,b`$. Their intersection has two ports and is nonsingleton,
hence has internal cut at least five. The complement of their union
contains $`z`$ and has two ports, hence has internal cut at least
four. Submodularity again gives $`6\ge9`$. Repeated cross-family
owners cause no gap: if they already forbid opposite choices, such
$`U,V`$ do not exist.

No five-cut crosses both marks. With $`c`$ outside, CS7 gives old
cut five, contradicting singleton status because the disjoint marks
require at least two owners inside. With $`c`$ inside, its size five
gives $`d=h_0`$. The bound $`\delta_S=2h_0+2\ge4`$ leaves
$`h_0=1,2`$. The former gives an ordinary four-cut in $`J`$,
and the latter a nonsingleton six-cut containing $`a,b`$.

Choose as $`g=uv`$ the mark wholly opposite $`c`$ on every
four-cut; if there are no mixed four-cuts, either mark works. All
four-cuts avoid both marks. The exact auxiliary bounds are

```math
\lambda(D+cu+cv)\ge5,\qquad
\lambda(D-g-h+cu)\ge4. \tag{CS9}
```

For the first, the cubic star and every four-cut gain two; other cuts
already have size at least five. For the second, the cubic star gains
one, a four-cut loses no mark and gains one, a five-cut loses at most
one mark, and a larger cut loses at most two.

The [anchored restoration](TWO-WIRE-RESPONSE-NORMALIZATION.md#4-no-proper-subset-of-the-three-corners-survives)
now supplies all three allowed corners. Its ordinary-degree and measure
hypotheses hold by this construction and the next section. No original
shore extension property is transferred to later descendants.

## 5. Original bag losses pay for a strict normalized descent

Use the [exact accounting](CRITICAL-FIVE-PATH-DESCENT.md#1-retained-input-and-an-exact-measure-identity)
for the least graph $`K_0`$. The exceptional preimage of $`w`$
has two vertices and three internal connectors, so its contraction
costs four. Let $`C`$ be the sum of all other nonsingleton bag
losses. Saturation excludes deleted marks internal to these bags.
Thus

```math
\mu(Q)=\mu(K_0)-10-C,\qquad
\mu(J_{\mathrm{init}})=\mu(Q)+13.
```

Put $`\epsilon=1`$ when $`z_0=p_2`$ and zero otherwise. The
central fusion deletes $`\epsilon`$ edges, so

```math
\mu(J)=\mu(Q)+12-\epsilon,\qquad
\mu(D)=\mu(K_0)-6-\epsilon-C. \tag{CS10}
```

For a surviving old bag $`U`$, write $`D_U=\delta_{K_0}(U)`$ and

```math
C_U=|U|-1+e_{K_0}(U)=\frac{7|U|-D_U}{2}-1.
```

Its degree in $`D`$ is $`D_U`$, except at $`z`$, where it is
$`D_U+2-2\epsilon`$. The vertex $`z`$ is unmarked. All marked
endpoints are therefore distinct old bags with exactly their original
cut degrees. An even marked endpoint has $`|U|\ge2`$, and

```math
C_U\ge\max\{0,6-D_U/2\}. \tag{CS11}
```

Apply the saved
[complete nested splitting](TWO-WIRE-RESPONSE-NORMALIZATION.md#7-complete-nested-54-splitting-with-a-bounded-edge-difference)
and [degree-normalization blocks](TWO-WIRE-RESPONSE-NORMALIZATION.md#9-endpoint-expansions-preserve-both-stronger-bounds)
to CS9. They retain the labelled marks and their four owners. Unmarked
operations and odd endpoint operations are nonincreasing. Each even
endpoint's possible positive cost is paid once by CS11. An intermediate
loop deletion loses one unit and pays the corresponding increase of
one if a future endpoint degree falls by two. Response localization
retains marked endpoint identities and degrees.

These are the same completed-block rules as in the initial-path proof.
At every completed checkpoint,

```math
\mu(D)+C\le\mu(K_0)-6-\epsilon\le\mu(T)-7. \tag{CS12}
```

All original $`H,P,R`$ margins therefore hold whenever restoration
or a cap argument is invoked. No such call is made during an unfinished
block. The result belongs to the same class $`\mathcal N`$: one cubic,
all other degrees five, disjoint ordinary marks, the sole cubic-star
three-cut, exact three-corner support and both auxiliary bounds.
Its measure is strictly below $`\mu(K_0)`$, a contradiction.

The proper central fusion is impossible. The initial-critical-path
descent excludes the other alternative, so the rebuilt six-support
branch is eliminated. This does not exclude the seven-support branch
or bound ordinary order.

## Written-proof review

The coordinating and independent five-flow researchers read the complete
actual CS1–CS12 draft and passed its mathematics and dependency scope.
They checked triangle cancellation through arbitrary survivor quotients,
the six-shore closure budget, all symbolic repeated-owner wiring regimes,
the complete mixed-cut identities, the common four-cut mark side, and
the exact original bag credits. The seven-support and order limitations
were retained.

Both reviewers then read the complete saved proof, all four navigation
and current-state changes, and the exact local dependency links. Both
final integration reviews passed. No numerical test, formal verification
or universal order theorem is claimed.
