# A transferable minimum for seven physical ports

Within the retained conditional source, $`\Gamma`$ minimizes measure
among all loopless seven-port fragments with the same failed nonzero
physical tuple, a five-edge-connected one-tip closure, and quintic
ordinary vertices. The port objects remain individually labelled;
their owners may coincide, and parallel ordinary edges are allowed.
This enlarged minimum permits a global $`K_4`$ reduction.

Keep the actual original
[minimum classes](THREE-CORNER-CORE.md#1-keep-the-three-minimum-classes-separate)
$`H,R,P,T`$ and the retained
[source](SEVEN-OWNER-BOUNDARY-RESPONSE.md#1-exact-source-data)
$`\Gamma=T-c_0-g_0-h_0`$. Its seven physical ports have a fixed
failed balanced tuple $`\sigma`$ with five plus and two minus
entries. Neither this failure nor the source is inferred from an
unconditional reduction of the original conjecture; the
[upstream gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates)
remain.

Let $`X`$ range over the stated fragments, and let $`F`$ be its
one-tip closure. The tip has degree seven. The measure $`\mu(X)`$
counts only ordinary vertices and internal edges, excluding its
seven formal ports and the external tip. In this class,

```math
2e(X)=5|X|-7,\qquad |X|\text{ is odd},\qquad
\mu(X)=\frac{7|X|-7}{2}. \tag{MT1}
```

The known $`\Gamma`$ belongs to the class by its
[strengthened cut profile](GAMMA-BOUNDARY-RIGIDITY.md#7-the-strengthened-cut-profile).
Any strictly smaller failed member has at least two fewer ordinary
vertices and therefore satisfies

```math
\mu(X)\le\mu(\Gamma)-7=\mu(T)-13. \tag{MT2}
```

Sections 1–4 exclude such a member. The comparison does not assert
that arbitrary contractions or immersions preserve this class.

## 1. Minimize first and remove every nontrivial five-shore

Choose a minimum-measure failed member $`X`$ of this class. Under
the assumed strict improvement on $`\Gamma`$, MT2 holds.

Let $`U`$ be a nonsingleton ordinary shore of $`F`$ with
$`\delta_F(U)=5`$. It is proper among the ordinary vertices because
$`\delta_F(X)=7`$. Every proper nonempty subshore of $`U`$ has old
cut at least five.

Every balanced nonzero assignment on its five boundary incidences
extends through $`F[U]`$. Attach the three-cubic path realizing any
chosen five-port minority type. For a mixed shore consisting of an
ordinary set $`U_0`$ and a proper set $`C_0`$ of cap cubics, its cut is

```math
\delta_F(U_0)+3|C_0|-2e(C_0)-2h,
```

where $`h`$ counts cap ports entering $`U_0`$. A singleton end cubic
has at most two ports, and the middle cubic has one. Two adjacent
cubics have three ports, and two nonadjacent cubics have four.
For proper nonempty $`U_0`$, the respective lower bounds are four,
six, three and three. The extreme ordinary sets give cap-tree cuts.
Thus the test graph is bridgeless, every three-cut separates the
three cap marks, and it is admissible for the original $`H`$ class.
Its measure is

```math
\mu(F[U])+10\le\mu(X)+10\le\mu(T)-3\lt\mu(H). \tag{MT3}
```

The $`H`$ minimum supplies a flow realizing the chosen type; global
negation handles the other sign.

Replace $`U`$ by one quintic vertex. The seven original port objects
and their fixed currents survive, even if several now share an
owner. All closure cuts pull back, so five-connectivity survives.
The full five-port extension lifts any putative $`\sigma`$-flow to
$`X`$, so the new member is still failed. Its measure is

```math
\mu(X')=\mu(X)+1-\mu(F[U])\lt\mu(X).
```

It remains loopless after discarding the contracted internal edges.
Every other ordinary vertex is quintic, and the new vertex has cut
degree five. This contradicts the chosen minimum. Consequently the
new auxiliary source has the exact thresholds

```math
\delta_F(U)=5\quad\text{for ordinary singletons},\qquad
\delta_F(U)\ge6\quad\text{for ordinary nonsingletons}. \tag{MT4}
```

This includes $`U=X`$, whose cut is seven. The fragment $`X`$ is
connected: two components would have total closure boundary at
least ten rather than seven. It is bridgeless: an internal bridge
would give two old ordinary cuts totaling nine.

## 2. Criticalize with the actual new-source bags

Criticalize the failed boundary of $`X`$ by arbitrary infeasibility-
preserving vertex identifications. Keep all seven signed port
incidences and their original $`F`$-preimages. The resulting $`Q`$
is simple, connected, bridgeless and fully boundary-critical.
An old degree-two zero-boundary vertex is excluded by a private
one-zero edge witness.

For every nonsingleton original bag $`U`$, put

```math
C_U=|U|-1+e_X(U)=\frac{7|U|-\delta_F(U)}2-1,\qquad
C=\sum_U C_U.
```

Then

```math
\mu(Q)=\mu(X)-C. \tag{MT5}
```

A quotient shore with old preimage $`W`$ and $`k`$ port incidences
has internal cut exactly $`\delta_F(W)-k`$. The total label budget
over disjoint preimages is seven. MT4 supplies exactly the singleton-
five/nonsingleton-six input in the
[seven-shore criticalization](SEVEN-SHORE-CRITICAL-DESCENT.md#2-criticalization-and-closure-need-only-the-retained-data).
Every preimage here belongs to $`F`$, not to the old graph $`T`$.

The sign charge counts a zero-boundary cubic with at least two
labels and a supported degree-two vertex with at least three.
Zero or two supported entries are excluded by the original $`H`$
minimum after the saved private-witness argument and, for two
entries, adding their cancelling edge. If $`a`$ counts zero-boundary
cubics plus supported degree-two vertices and $`b`$ is the number
of nonzero boundary vertices, the tree closure and its fully critical
quotient must retain at least four cubics. Hence

```math
2a+b\le7,\qquad a+b\ge6,\qquad
(a,b)\in\{(1,5),(0,6),(0,7)\}. \tag{MT6}
```

The added tree has $`b-2`$ cubics and measure increment $`3b-5`$.
Every infeasible closure bag has at most one old $`Q`$ vertex.
A nonempty tree set $`F_0`$ joined with one old vertex $`v`$ has degree

```math
\deg_Q(v)+\epsilon_v+|F_0|+2c(F_0)-2t_v
\ge\deg_Q(v)+2\ge4,
```

because $`t_v\le\epsilon_v\le1`$. A nonsingleton tree-only bag is
noncubic. Consequently at most one tree/old fusion is possible.

For $`(a,b)=(1,5)`$, saturation makes every noncubic closure degree
at least five. Its four cubics form a connected tree or a $`P_3`$
plus an isolated old cubic, and its measure is at most
$`\mu(X)+10\le\mu(T)-3`$.
For $`(a,b)=(0,6)`$, at most one of its at least six ordinary
vertices is quartic, all others have degree at least five, and
its measure is at most $`\mu(X)+13\le\mu(T)`$.
The generic separator and low-cut proofs apply within these stronger
$`H`$ margins. The
[connected-four elimination](CONNECTED-FOUR-CUBIC-ELIMINATION.md) and
[quartic-tolerant path-plus-isolated elimination](LEAST-NORMALIZED-CRITICAL-REBUILD.md#10-the-initial-rebuilt-closure-must-have-five-cubics)
exclude both cases. In the claw case, the conclusion that every
ordinary vertex is quartic contradicts the stated counts.

These are the arguments in the
[original seven-shore closure analysis](ORIGINAL-SEVEN-SHORE-EXTENSION.md#2-the-retained-closure-outcomes),
now with $`F`$ supplying every reference preimage cut and MT2
supplying the stronger explicit budgets.

## 3. The initial five-cubic path returns strictly below the original minimum

Only $`(a,b)=(0,7)`$ remains. Each of the seven incidences has a
distinct supported quotient owner. After the selected $`P_5`$ cap,
every ordinary degree is its $`F`$-preimage cut, at least five.
There is no quartic exception. Write $`J_{\mathrm{init}}`$ for this cap.
Its exact measure is

```math
\mu(J_{\mathrm{init}})=\mu(X)+16-C\le\mu(T)+3-C. \tag{MT7}
```

If it is fully critical, its connected cubic $`P_5`$ forces
three-vertex-connectivity by the generic separator proof. The low-cut
theorem retains five-cubic three-versus-two four-cuts, but excludes
cubic-free four-shores; every cubic-free five-shore is a quintic
singleton.

The saved six-shore criticalization excludes every nonsingleton
cubic-free six-shore. Its complementary cubic $`P_5`$ has mass at
least nine, so the six-label connected-four test has measure at most
$`\mu(J_{\mathrm{init}})-2\le\mu(T)+1`$. Its old degrees are at least
five. The full-critical gluing step excludes the shore. This does
not exclude a singleton degree-six vertex.

The [seven-port selector](SEVEN-SUPPORT-PATH-CHOICE.md#5-the-contracted-seven-ports-and-the-selectable-quartic)
uses exactly these old cut bounds and seven distinct owners. It does
not require the new source to be an original $`T`$ shore. It chooses
two mixed pairs leaving one cubic and two distinct ordinary marks,
with no nonstar three-cut or any four-cut and with the $`(-,-)`$
corner absent. The resulting $`D`$ has

```math
\mu(D)=\mu(J_{\mathrm{init}})-10=\mu(X)+6-C
\le\mu(T)-7-C. \tag{MT8}
```

Flowability from the original $`H`$ minimum and the original one-cubic
converters restore all three other corners. The
[single-graph normalization](INITIAL-SEVEN-PATH-ELIMINATION.md#3-expansions-preserve-the-small-cut-invariant)
applies to all remaining ordinary degrees at least five.

For an even marked endpoint with bag $`U`$, its positive block cost
is at most $`\max\{0,6-\delta_F(U)/2\}`$. Its original credit pays
this, since $`C_U\ge0`$ and

```math
C_U-\left(6-\frac{\delta_F(U)}2\right)=\frac{7|U|}{2}-7\ge0.
```

Singletons start quintic and need no positive credit. Loop losses
pay later increases, shared owners are charged once, and completed
blocks retain the marked values and the sole-cubic-star/no-four-cut
conditions. Thus the final graph lies in the exact original $`T`$
class and satisfies

```math
\mu(\mathrm{final})\le\mu(X)+6\le\mu(T)-7,
```

a contradiction. The $`H`$ conversion and intermediate expansion
budgets are stronger than those checked in the
[original initial-path return](ORIGINAL-SEVEN-SHORE-EXTENSION.md#3-the-initially-critical-path-returns-below-the-original-minimum).

## 4. A proper central quotient has the same strict comparison

If $`J_{\mathrm{init}}`$ needs a proper fully critical quotient,
exactly one old vertex fuses with one tree cubic. No further
identification can retain four cubics. With $`\epsilon\in\{0,1\}`$
recording adjacency,

```math
\mu(J)=\mu(X)+15-C-\epsilon\le\mu(T)+2-C-\epsilon. \tag{MT9}
```

All old degrees were at least five, so the fusion degree is at least
six. The generic separator proof gives three-connectivity.
Noncentral fusions leave a $`P_4`$ or a $`P_3`$ plus an isolated
cubic, already excluded at these stronger measures.

For central fusion, simplicity and exact adjacent-cubic triangle
cancellation exclude supported owners other than the center port.
The two four-port families have the common fusion owner $`z`$ and
six other distinct owners, with $`\deg_J(z)\ge6`$.
Actual $`Q`$ simplicity and the seven distinct attachments supply
these facts; no source port placement is imported by analogy.

The same six-label argument excludes nonsingleton cubic-free
six-shores: the complementary two cubic edges have mass at least
six, and the test closure has measure at most
$`\mu(J)+1\le\mu(T)+3`$. The
[simultaneous proper-path selector](PROPER-SEVEN-PATH-ELIMINATION.md#5-four-reference-choices-and-the-forbidden-corner)
supplies a one-cubic graph $`D`$ with only its cubic-star three-cut,
no four-cut, distinct ordinary marks and the forbidden corner.
Its measure is

```math
\mu(D)=\mu(J)-8=\mu(X)+7-C-\epsilon. \tag{MT10}
```

Every other old degree equals its $`F`$-preimage cut. At $`z`$ it is
$`\delta_F(U)+2-2\epsilon`$, and its initial marks are elsewhere.
Thus the same source credits pay every positive normalization cost;
the fusion cannot increase an even marked cost relative to its
credited old degree. All marked-loop and shared-owner guards are
those in the saved
[complete-block proof](INITIAL-SEVEN-PATH-ELIMINATION.md#5-complete-normalization-blocks-and-their-credits).

After restoration and normalization the original $`T`$ candidate
satisfies

```math
\mu(\mathrm{final})\le\mu(X)+7-\epsilon\le\mu(T)-6,
```

a contradiction. No extra one-unit unmarked-$`z`$ saving is needed.

All closure outcomes of the least failed $`X`$ have been excluded.
Therefore $`\Gamma`$ is minimum in the stated physical seven-port
class. This is not a minimum over arbitrary minors, immersions or
unmarked nonflow graphs. It neither bounds order nor supplies the
missing tuple.

## 5. A fixed-port K4 reduction

Suppose $`\Gamma`$ contains a $`K_4`$. Partition its four vertices
into two pairs. Delete its six edges, identify each pair to a new
vertex $`x,y`$, and add the edge $`xy`$. In the one-tip closure each
new vertex is quintic: its four surviving external incidences plus
the new edge. All seven physical port objects survive, although
their owners may now coincide. No loop is introduced because
$`\Gamma`$ is simple; parallel edges are allowed in the comparison
class.

A cut keeping $`x,y`$ together is unchanged under lifting. A cut
separating them lifts by adding exactly three cut edges: four old
$`K_4`$ edges crossed the pair partition, while just $`xy`$ crosses
afterward. Both lifted shores contain at least two old vertices.
The strengthened tip bound therefore gives old cut at least eight
and new cut at least five. Thus the new one-tip closure is
five-edge-connected.

For the fixed-port flow lift, let the new $`xy`$ current be
$`w\ne0`$. Delete $`xy`$ and prescribe at every old $`K_4`$ vertex
the residual that cancels its unchanged exterior current. The four
residuals sum to zero, and their sum on one pair is $`w`$ or $`-w`$.
Hence they are not all zero. Up to permutation and global negation,
every nonzero balanced $`\mathbb F_3`$ tuple on four vertices is

```math
(+1,-1,0,0),\qquad (+1,+1,+1,0),\qquad (+1,+1,-1,-1).
```

A unit-current orientation of $`K_4`$ has divergence
$`2d^+(v)-3\equiv2d^+(v)\pmod3`$.
The first tuple is realized by the transitive tournament with
outdegrees $`(0,1,2,3)`$, after permuting vertices. The second is
realized by a sink plus a directed triangle on the other vertices,
with outdegrees $`(0,2,2,2)`$; reversal gives its negation.
The third is realized by a directed four-cycle with the two diagonals
oriented so that their tails are adjacent along the cycle, giving
outdegrees $`(1,1,2,2)`$, after permutation. Every required residual
therefore extends with nonzero values on all six old edges.

All exterior values, including the seven labelled port currents,
are unchanged. The smaller fragment remains failed and satisfies the
comparison class. It saves two vertices and five edges, exactly
seven in measure, contradicting the minimum just proved.
Thus $`\Gamma`$ has no $`K_4`$ anywhere, including one meeting charged
owners.

This is the $`K_4`$ instance of the odd-wheel transfer in
[Li–Luo–Wang, Discrete Mathematics 341 (2018), printed p. 45, Lemmas 2.6(ii), 2.7 and Proposition 2.9](https://lijiaao-dm-nk.com/pdf/pub/Jiaao08_Nowhere-zero3flow-ind_DM2018.pdf).
The explicit cut and residual proofs above retain the prescribed
physical ports. They do not assert that a large core must contain
such a subgraph.

The [wheel reduction](WHEEL-FREE-SEVEN-PORT-CORE.md) uses this minimum
with fixed physical ports to exclude every wheel from the retained
exposed graph and selected path cap. It does not bound their orders.

## Written-proof review

The coordinating, five-flow and Mahler reviewers passed the complete
actual MT1–MT10 proof and its source-minimum, preimage-cut and
complete-block dependencies. The coordinating and Mahler reviewers
also passed the explicit fixed-port $`K_4`$ clarification. The
primary odd-wheel source was read at its actual printed statements.
The coordinating and independent Mahler reviewers also passed the
complete saved proof and both navigation diffs at the reviewed hashes.
This final change records only those completed reviews. Scoped Markdown,
all thirteen local proof targets, controls, EOF and whitespace passed.
No numerical test, formal verification, order bound or conjecture
resolution is claimed.
