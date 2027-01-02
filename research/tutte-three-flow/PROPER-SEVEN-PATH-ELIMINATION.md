# Proper seven-support quotients exclude a strict normalized entry

The proper critical quotient left by the
[initial-path elimination](INITIAL-SEVEN-PATH-ELIMINATION.md) is impossible
in the same conditional marked-minimum framework. Choosing the path's
middle port away from the possible quartic gives the needed separator
bound. A simultaneous reference choice then avoids every nonstar cut
below five. Original bag credits and one additional complete splitting
block return a graph below the original three-corner minimum.

Together with the initial-path elimination, this rules out an entry in
the normalized class of measure strictly below the fixed original
three-corner minimum. It therefore excludes the particular reconstructed
two-pair input that supplies such an entry.

This does **not** exclude every three-corner core or prove Tutte's
three-flow conjecture. The saved route from a three-corner core to the
strict normalized class assumes a particular proper critical quotient;
it does not cover an initially critical five-cubic closure. Earlier
marked-path, distinguished-four-cycle and fixed-phase hypotheses are
also conditional. Section 8 records these gates explicitly.

## 1. Choose the cap before criticalizing

Let $`K_0`$ be least in the
[normalized class](LEAST-NORMALIZED-CRITICAL-REBUILD.md#1-minimum-and-exact-auxiliary-data),
and $`Q`$ its rebuilt fully boundary-critical quotient. The retained
result gives $`(a,b)=(0,7)`$. The seven deleted labels have seven distinct
supported owners. Every old closure degree is its original $`K_0`$-preimage
cut, at least five except possibly one quartic $`q`$. If present,
$`q`$ is supported.

Every original nonsingleton bag contains at most one original marked
endpoint and at most one vertex outside that endpoint set. Two marked
endpoints would contain two distinct labels, whereas the
[all-ordinary-pair transfer](LEAST-NORMALIZED-CRITICAL-REBUILD.md#5-full-partition-criticalization-costs-at-most-four-identifications)
excludes two outside vertices. No marked edge is internal to a bag.
Thus all nonsingleton bags have two vertices; the general credit formula
below still applies.

Normalize the signs as five majority and two minority entries. Choose
the path $`t_1t_2t_3t_4t_5`$ realizing them, with majority ports
$`a,b`$ at $`t_1`$, minority $`c`$ at $`t_2`$, majority
$`d`$ at $`t_3`$, minority $`e`$ at $`t_4`$, and majority
$`f,g`$ at $`t_5`$. These seven owners are distinct. Choose $`d\ne q`$
when the quartic exists; there are five majority owners. The path fixes
the prescribed whole tuple up to global negation.

Write $`J_{\mathrm{init}}`$ for this nonflow bridgeless closure.
The [initial-path theorem](INITIAL-SEVEN-PATH-ELIMINATION.md) says it
is not fully critical. Choose a proper infeasible vertex quotient $`J`$
that is fully critical.

No infeasible bag contains two old vertices: their proper boundary
quotient of $`Q`$ flows, extends over the fixed tree, and pushes forward
through further identifications. The
[tree-bag degree bound](LEAST-NORMALIZED-CRITICAL-REBUILD.md#8-a-cubic-closure-with-one-explicitly-charged-exception)
shows that no nonsingleton bag creates a cubic. A smaller fully
zero-boundary-critical graph must have at least four cubics. Consequently
exactly one initial cubic is lost, in a single bag consisting of one
old vertex $`z_0`$ and one tree vertex $`t_i`$.

Let $`z`$ be their image, and let $`\epsilon=1`$ if $`z_0`$ owns
the port at $`t_i`$, otherwise zero. If $`d_0`$ is its old closure
degree, then

```math
\deg_J(z)=d_0+3-2\epsilon,\qquad
\mu(J)=\mu(J_{\mathrm{init}})-1-\epsilon. \tag{PQ1}
```

For original nonsingleton bags put

```math
C_U=|U|-1+e_{K_0}(U)
=\frac{7|U|-\delta_{K_0}(U)}2-1,\qquad C=\sum_U C_U.
```

The exact accounting is

```math
\begin{aligned}
\mu(Q)&=\mu(K_0)-6-C,
\\ \mu(J_{\mathrm{init}})&=\mu(K_0)+10-C,
\\ \mu(J)&=\mu(K_0)+9-C-\epsilon\le\mu(T)+8.
\end{aligned} \tag{PQ2}
```

Full criticality and the
[saved private-witness and cut-gluing facts](LEAST-NORMALIZED-CRITICAL-REBUILD.md#7-incidence-signs-exclude-zero-and-two-supported-boundary-entries)
make $`J`$ simple, connected and bridgeless, with only cubic-star
three-cuts. Its measure is at most $`\mu(H)-32`$.

## 2. Three-connectivity and the noncentral fusions

An endpoint fusion leaves cubic $`P_4`$. A next-to-endpoint fusion
leaves $`P_3`$ plus an isolated cubic. The
[generic separator argument](CUBIC-FRAME-SEPARATORS.md#3-criticality-passes-to-the-pieces)
gives three-vertex-connectivity in both cases: two nontrivial separator
pieces need two internal cubics each, their poles are noncubic, and a
cubic connected component of order at least three cannot split between
them.

For $`i=3`$, the image of the original path connects all four cubics
through $`z`$. Every separator must contain $`z`$. The
[exact four-cubic allocation](CUBIC-FRAME-SEPARATORS.md#separator-poles-would-have-degree-exactly-five)
forces each separator pole to have degree five. But $`\deg_J(z)\ge6`$:
if $`z_0=q`$, the center port was chosen elsewhere, so
$`\epsilon=0`$ and $`\deg_J(z)=7`$; otherwise $`d_0\ge5`$
and PQ1 gives at least six. Thus this case is also three-vertex-connected.

The [arbitrary-degree low-cut theorem](LOW-CUT-STRUCTURE.md) now applies.
Every four-cut has a quartic-singleton or adjacent-cubic-pair shore.
Every cubic-free five-shore is a quintic singleton. There are at least
seven ordinary vertices and at most one ordinary quartic.

We need a small, explicit enlargement of two saved measure bounds.
The [connected-four proof](CONNECTED-FOUR-CUBIC-ELIMINATION.md#2-every-two-star-replacement-is-admissible)
still works when its input has measure at most $`\mu(T)+9`$.
Its two-star replacement has measure at most

```math
\mu(T)+4\le\mu(P)-2,\qquad \mu(T)+4\le\mu(H)-36.
```

Complete normalization is nonincreasing. The saved phase cleanup and
five-unit tests stay below $`H`$ and return strictly below $`P`$.
The claw's tame-canvas argument is unchanged and would force every
ordinary vertex quartic, impossible when at least four ordinary vertices
are present and at most one is quartic.

The [quartic-tolerant path-plus-isolated proof](LEAST-NORMALIZED-CRITICAL-REBUILD.md#the-path-plus-isolated-reduction-allows-ordinary-quartics)
also works at this enlarged input bound. Its contraction and split cost
five, giving protected-wire input at most $`\mu(T)+4\le\mu(H)-36`$.
An intermediate expansion and response test cost at most eleven; the
final quartic upgrades cost at most eight. Its original-minimum candidate
satisfies

```math
\mu(R')\le\mu(J)+3\le\mu(T)+12
\le\mu(P)+6\le\mu(R)-15. \tag{PQ3}
```

Only these numerical margins change. Ordinary degree at least four,
three-connectivity, the stated low cuts and the distinct selected endpoints
protecting quartic stars remain required. Applying these arguments to
$`J`$ excludes both noncentral placements. Only central fusion remains.

## 3. Central owners and the surviving quartic

The surviving cubic pairs are $`t_1t_2`$ and $`t_4t_5`$. Their
four-port families are

```math
(a,b)\mid(c,z),\qquad (z,e)\mid(f,g). \tag{PQ4}
```

If $`z_0=c`$ or $`e`$, a parallel edge to a surviving cubic contradicts
simplicity. If $`z_0\in\{a,b,f,g\}`$, the corresponding adjacent cubic
pair has a common ordinary neighbor $`z`$. Its other exterior owners
are distinct.

Use the [exact triangle-pair cancellation](CENTRAL-SIX-SUPPORT-DESCENT.md#1-retained-input-and-exact-triangle-cancellation):
delete the pair and its five incident edges, and add a wire between
those other owners. It preserves zero-boundary flowability in both
directions, also after every identification of surviving vertices and
when the wire becomes a discarded loop.

The resulting graph is fully critical and nonflow, with only the other
two cubics. The degree at $`z`$ is at least four, since
$`\deg_J(z)\ge6`$; any other quartic remains quartic. Its seven old
vertices survive, so the saved critical connectedness and bridgelessness
argument applies. Measure drops by six, contradicting the original
$`H`$ consequence requiring at least four cubics.

Therefore $`z_0=d`$ with $`\epsilon=1`$, or $`z_0`$ is unsupported
with $`\epsilon=0`$. The seven owners $`z,a,b,c,e,f,g`$ are distinct.
There are two ports at $`z`$ and one at each other owner. The possible
$`q`$ is not $`z`$ because it is supported and $`d\ne q`$.

## 4. Full support on a six-shore with the new budget

Suppose $`X`$ is a nonsingleton cubic-free six-shore. The low-cut theorem
gives precisely the thresholds used in the
[quartic-aware six-label proof](SEVEN-SUPPORT-PATH-CHOICE.md#2-criticalize-a-six-shore-with-its-altered-threshold):
every proper nonempty old subshore has cut at least five, except
possibly $`\{q\}`$ of cut four; a nonsingleton has cut at least six.

The induced graph $`J[X]`$ is connected and bridgeless. Two components
would cost at least $`4+5>6`$, and an internal bridge would require two
old shore cuts totaling eight, again less than nine. Its complement
$`Y`$ contains the two disjoint cubic edges, so $`\mu(J[Y])\ge6`$.
Thus

```math
\mu(J[X])=\mu(J)-\mu(J[Y])-6
\le\mu(J)-12\le\mu(T)-4. \tag{PQ5}
```

For a forbidden balanced six-tuple, criticalize $`J[X]`$ while retaining
its labels and old preimages. The same six-label proof gives

```math
2a'+b'\le6+e,\qquad e\le\min\{1,a'\},\qquad a'+b'\ge6.
```

The zero- and two-supported-boundary exclusions use the same signed
incidence charges and original $`H`$ consequence. The only outcomes are
$`(a',b',e)=(0,6,0)`$ and $`(1,5,1)`$.

In the first, the four-cubic $`P_4`$ or claw closure has at least six
old vertices, old degrees at least five except at most one quartic,
and measure at most $`\mu(J[X])+13\le\mu(T)+9`$.
In the second, $`q`$ becomes the old cubic, all other degrees are at
least five, at least four ordinary vertices remain, and the connected
four-cubic closure has measure at most $`\mu(T)+6`$.

No proper infeasible identification can retain four cubics, so each
initial closure is fully critical. The generic separator and low-cut
proofs apply, and Section 2's explicit measure enlargement excludes both
outcomes. The claw contradiction uses the quartic count, not an
original-$`T`$ incidence inequality.

Therefore $`J[X]`$ has full balanced six-boundary support. The proper
quotient $`J/X`$ flows, and its complementary boundary tuple extends
through $`X`$, contradicting nonflowability. Every cubic-free five-
or six-shore is singleton. Every ordinary nonsingleton shore consequently
has cut at least seven. Singleton degree-six vertices remain permitted.
No original-$`T`$ shore history is imported.

## 5. Four reference choices and the forbidden corner

Rename $`a,b`$ as $`a_0,a_1`$ and $`f,g`$ as $`b_0,b_1`$.
For $`i,j\in\{0,1\}`$, replace the cubic pairs by the wires

```math
za_i,\quad ca_{1-i},\quad zb_j,\quad eb_{1-j}.
```

Replace the two $`z`$-reference wires by a new cubic $`t`$ adjacent
to $`z,a_i,b_j`$, keeping the other two wires as marks $`G,H`$.
Their four ordinary endpoints are distinct. The resulting graph
$`D_{ij}`$ is loopless. Old degrees are unchanged except

```math
\deg_D(z)=d_0+2-2\epsilon\ge5.
```

Every flow restores the references with the same value out of $`z`$.
Orient the marks so that an original cubic pair extends exactly when its
mark equals minus the new cubic phase. A $`(--)`$ flow would restore
both pairs and flow $`J`$, so that corner is forbidden. The measure is

```math
\mu(D)=\mu(J)-8=\mu(K_0)+1-C-\epsilon. \tag{PQ6}
```

We restore the full response only after checking the cuts.

## 6. One reference choice removes all nonstar low cuts

Let $`B`$ be the ordinary graph of $`J`$. Orient any new cut to omit
$`z`$, and let $`U`$ be its old vertices. Write $`d=\delta_B(U)`$,
let $`h`$ count the reference owners $`a_i,b_j`$ in $`U`$,
let $`\ell`$ count crossing marks, and let $`\kappa`$ count whole
marks inside. Its old incidence count and complementary cut are

```math
k=h+\ell+2\kappa,\qquad
\delta_J(U)=d+k,\qquad
\delta_J(B\setminus U)=\delta_J(U)+8-2k. \tag{PQ7}
```

If $`t`$ is also outside, its new cut is $`m=d+h+\ell`$.
A singleton cut at most four is precisely $`\{q\}`$. Otherwise the
old nonsingleton bound seven forces $`\kappa=2`$, $`\ell=0`$ and
old cut $`m+4\in\{7,8\}`$. For $`h=1`$ the complementary shore
contains $`z`$ and a missing reference owner but has cut at most six.
For $`h=2`$ its cut is at most four despite containing $`z`$ of
degree at least six. Hence $`h=0`$.

The unmixed obstructions are therefore exactly ordinary complementary
shores of cut seven or eight with port set

```math
\{z\text{ twice},a_i,b_j\}.
```

Conversely each such shore gives the corresponding new nonstar cut
of size three or four.

If $`t`$ is inside, then $`m=d+\ell+3-h`$ and

```math
\delta_J(U)=m-3+2h+2\kappa.
```

The empty old shore gives the cubic star, and
$`U=B\setminus\{z\}`$ gives the $`z`$-star of size at least five.
For other $`U`$ with $`m\le4`$, the cases $`h=0,1`$ give an old
cut at most five containing multiple owners, or a complementary such
shore containing $`z`$, both impossible. With $`h=2`$, the cases
$`\kappa=0,2`$ are excluded in the same way. Thus $`\kappa=1`$.
Its four owners force old cut $`m+3\ge7`$, so $`m=4`$.
If $`\ell=1`$, the complement has cut five and contains $`z`$ and
another owner. Hence $`\ell=0`$.

The mixed obstructions are exactly ordinary seven-shores with one of

```math
\{z\text{ twice},c,a_{1-i}\},
\qquad
\{z\text{ twice},e,b_{1-j}\}. \tag{PQ8}
```

At most one of these four possible port sets is obstructed. Two in the
same family have intersection cut at least seven, since it contains
$`z`$ and the minority owner. Their union has five ports; its ordinary
complement has three distinct owners and cut at least seven, making
the union cut at least nine. Submodularity would give $`14\ge16`$.

For two different families, the intersection contains $`z`$ and has
cut at least six. Their union has six ports; its complement contains
two distinct remaining majority owners and has cut at least seven,
making the union cut at least eleven. This would give $`14\ge17`$.

If no mixed type occurs, unmixed obstructions for both opposite choices
$`(0,0),(1,1)`$ would total at most sixteen, whereas their intersection
and union have cuts at least six and eleven. Thus one choice works.

If the sole mixed type is $`\{z\text{ twice},c,a_0\}`$, choose
reference $`a_0`$. Both choices in the other family avoid the mixed
type. An unmixed obstruction for either would have cut at most eight;
its intersection with the mixed seven-shore contains $`z,a_0`$ and
has cut at least seven. Their union has five ports and cut at least
nine. This contradicts $`7+8<7+9`$. Relabeling covers the other
sole mixed types.

The chosen $`D`$ therefore has only its cubic-star three-cut and
possibly the $`q`$-star four-cut. The same classification rules out
cuts of size at most two. No prior connectivity claim for the intermediate
wire graph or numerical graph enumeration is needed.

## 7. The last unit and the original-minimum return

The graph $`D`$ is admissible for $`H`$ and has measure at most
$`\mu(K_0)+1\le\mu(T)\le\mu(H)-40`$. It is flowable.
Its support omits $`(--)`$. A further missing corner forces a fixed
phase/edge or edge/edge relation; the
[arbitrary-degree one-cubic converters](TWO-WIRE-RESPONSE-NORMALIZATION.md#3-the-two-five-unit-converters-with-nonstar-three-cuts)
cost five and contradict $`H`$. Thus all three allowed corners occur.

If $`q`$ exists, it is one of the six non-$`z`$ port owners. A
reference-owner $`q`$ is unmarked and has exactly one $`t`$-edge.
Completely remove it by Mader splitting, retaining local connectivity
five between ordinary survivors and three to $`t`$. Both marks are
untouched; a loop at $`t`$ would violate its retained local connectivity.
Every flow lifts with cubic phase unchanged.

A marked-owner $`q`$ has no $`t`$-edge. Apply the
[direct marked-quartic argument](INITIAL-SEVEN-PATH-ELIMINATION.md#2-remove-the-selected-quartic-including-a-possible-marked-loop):
a discarded marked loop would force the universal other-mark phase
relation and its five-unit contradiction. In either case retain two
distinct ordinary nonloop marks, possibly sharing owners, and decrease
measure by at least three.

After this step, or immediately when $`q`$ is absent, use the
[single-graph normalization](INITIAL-SEVEN-PATH-ELIMINATION.md#3-expansions-preserve-the-small-cut-invariant).
Move both marked incidences together at shared owners. Complete every
unmarked even remainder before an $`H`$ or response test. The small-cut
invariant and oriented marked lifts persist. The block costs are
$`(5-d)/2`$ for an odd high vertex, $`6-d/2`$ for an even marked
owner, and negative for direct unmarked even removal.

Every initial non-$`z`$ degree is its original preimage cut.
At $`z`$ the degree is $`d_0+2-2\epsilon`$; if it becomes marked
after quartic removal, its positive even-owner cost is no larger than
the cost computed from $`d_0`$. Its original bag credit therefore
suffices. An original singleton quintic is odd, even after fusion at
$`z`$, so needs no positive credit. Shared-owner charges and loop-loss
payments are exactly those of the saved normalization. Total positive
cost is at most $`C`$ after accounting for loop losses.

For $`\epsilon=1`$, PQ6 plus these credits gives at most $`\mu(K_0)`$.
When $`q`$ exists, its removal instead gives at most
$`\mu(K_0)+1-\epsilon-3<\mu(K_0)`$.

The remaining case has no quartic and $`\epsilon=0`$. Process the
unmarked $`z`$ first. Its degree is $`d_0+2\ge7`$.
An odd degree gives a block cost

```math
\frac{5-(d_0+2)}2\le-1;
```

an even degree admits direct removal, decreasing measure by at least
five. All marks and remaining credits survive. This pays the one
additional unit in PQ6.

After that first complete step, all completed checkpoints, including
their allocated positive costs, have measure at most $`\mu(K_0)`$.
The saved $`H`$ tests and converters restore every allowed corner.
The final graph belongs to the
[actual original minimum class](THREE-CORNER-CORE.md#1-keep-the-three-minimum-classes-separate):
one cubic, all other vertices quintic, only the cubic-star three-cut,
no four-cut, and two distinct ordinary marks with precisely the
three-corner response. Parallel edges and shared owners are allowed.
Its measure is at most $`\mu(K_0)\le\mu(T)-1`$, a contradiction.

Thus no proper critical quotient of the chosen seven-support path
can occur in this framework. The initial-critical alternative was
already excluded separately.

## 8. Exact consequence and the upstream implication gates

Fix the original minima $`H,R,P,T`$ used throughout the proof. If a graph
in the stated normalized class has measure at most $`\mu(T)-1`$, choose
one of least measure. The rebuilt six-support branch is excluded by the
saved initial-path and central-fusion arguments. The seven-support branch
has neither an initially critical closure nor a proper critical quotient,
by the preceding note and this proof. Thus such a strict normalized entry
cannot exist.

The [actual two-pair descent](TWO-PAIR-RESPONSE-DESCENT.md#1-exact-placement-and-the-eight-attachments)
starts with a particular original-seven-shore closure whose middle path
vertex is fused with an old vertex. Its
[paid degree normalization](TWO-WIRE-RESPONSE-NORMALIZATION.md#1-exact-initial-measure-and-bag-credits)
does supply a strict entry. This particular reconstructed placement is
therefore excluded.

There is no unconditional $`T\longrightarrow\mathcal N`$ implication
in those constructions. Their input is not the initially critical
five-cubic path closure of an arbitrary $`T`$. In particular, the
initially critical five-cubic case with only standard four-cuts is not
excluded by replacing $`K_0`$ with $`T`$: that would lose the strict
bound $`\mu(K_0)\le\mu(T)-1`$ used in the final return.

Earlier implications have their own explicit hypotheses. The
[marked-core note](MARKED-CORE.md#rigid-pairs-permit-a-change-of-marked-vertex)
does not force the three marks to form a path. In that path case, a
four-cycle through the distinguished majority edge supplies the clean
ordinary-edge core $`R`$; existence of that cycle is not proved.
The [fixed star-cap phase construction](MARKED-CORE.md#a-fixed-star-cap-phase-reduces-to-a-nonadjacent-two-cubic-core)
supplies $`P`$ only under its universal phase-ratio hypothesis.
The [compatible splitting](PHASE-CORE-SPLITTING.md) then supplies $`T`$.

Consequently the present result does not yet imply phase freedom at
that uniform-charge star cap: the remaining $`T\longrightarrow\mathcal N`$
gate must first be closed. It also does not assert independent joint
freedom of cubic phase and ordinary marked-edge value, a full-conjecture
proof, or an ordinary-order bound.

## Written-proof review

The coordinating and independent five-flow reviewers passed the complete
actual application draft and reopened the connected-four and phase-cleanup
proofs, quartic-tolerant path input, bag bounds, six-label criticalization,
separator and low-cut proofs, and single-graph normalization. Both checked
the enlarged measure margins, exact central owners, all selector cuts,
quartic removal and the extra one-unit payment.

The simultaneous selector was also written independently by the
coordinating author and passed separate actual-file reviews by the
three-flow and five-flow authors. Its application hypotheses are proved
here rather than inferred from its cut calculation.

Both reviewers subsequently passed the complete saved proof and all three
navigation diffs at their recorded hashes. The saved scope explicitly
retains the strict-entry and earlier conditional gates. This is a written
mathematical argument, not formal verification or a numerical test.
