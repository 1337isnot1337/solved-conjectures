# The seven owners support every balanced boundary except two

In the original conditional marked-minimum framework, keep the actual
seven-support exposed graph $`\Gamma=T-c_0-g_0-h_0`$ from the
[boundary-rigidity theorem](GAMMA-BOUNDARY-RIGIDITY.md). Let $`W`$ be its
seven distinct labelled owners, and let $`\beta_M`$ be its original
forbidden boundary. The full response on those owners, allowing zero
entries, is exactly

```math
\left\{\beta\in\mathbb F_3^W:\sum_{w\in W}\beta(w)=0\right\}
\setminus\{\beta_M,-\beta_M\}.
```

Thus $`\Gamma`$ realizes 727 of the 729 balanced vectors on $`W`$.
The new step proves all twenty-two nonzero balanced six-tuples on each
choice of six owners. Two cubic stars leave the omitted owner quartic;
complete splitting there gives an exact return below the original
phase minimum if either six-boundary type is absent.

The same construction with one added ordinary edge couples each six-entry
tuple to some opposite nonzero charges at its omitted owner and an
unsupported vertex. These extensions flow both possible center fusions.
Consequently every forbidden five-cubic path cap in this setting is
itself fully partition-critical; no proper infeasible cap quotient remains.

Its [cyclic six-cuts form two disjoint chains](FIVE-CUBIC-SIX-CUT-CHAINS.md).
Every intervening layer is connected, has even order and boundary eight
or ten. The [original-prefix bound](ORIGINAL-SIX-CHAIN-PREFIX-BOUND.md)
bounds chain lengths, while region orders remain open.
The [global label packing and cap choice](FIVE-CUBIC-SIX-CUT-CHAINS.md#7-a-cap-choice-avoids-every-cyclic-six-cut)
permit a fully critical representative with no cyclic cut of size at
most six. The [stronger cap choice](FIVE-CUBIC-SIX-CUT-CHAINS.md#8-a-simultaneous-choice-raises-every-five-cut-contribution-to-eight)
excludes exposed five-cuts from contributing any cyclic cut through
size seven. The [six-cut label choice](SIX-CUT-LABEL-PACKING-AND-CAP-CHOICE.md)
leaves one possible majority-owner exception. The
[exceptional phase return](EXCEPTIONAL-MAJORITY-PHASE-RETURN.md)
excludes it, so some fully critical cap has no cyclic cut through seven.
Core order remains open.

This retains the [upstream conditional gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates)
and the actual retained $`(a,b)=(0,7)`$ case. The two missing vectors
are not excluded, and no order bound or three-flow conclusion follows.

## 1. Exact source data

Use the [original separate minima](THREE-CORNER-CORE.md#1-keep-the-three-minimum-classes-separate).
The graph $`\Gamma`$ is simple and connected, has degree four at each
vertex of $`W`$, and degree five elsewhere. Also

```math
\mu(\Gamma)=\mu(T)-6,\qquad
\mu(T)\le\mu(P)-6\le\mu(H)-40. \tag{SX1}
```

Add a new tip with one edge to each owner in $`W`$, obtaining
$`G_{\mathrm{tip}}`$. Its
[strengthened cut profile](GAMMA-BOUNDARY-RIGIDITY.md#7-the-strengthened-cut-profile)
gives cut at least eight for every nonempty proper ordinary nonsingleton
shore. Ordinary singleton cuts have size five, and the whole ordinary
shore has cut seven. In particular, $`\Gamma`$ is four-edge-connected.

We first prove that, for each omitted owner $`d\in W`$, every tuple

```math
\beta:W\setminus\{d\}\longrightarrow\mathbb F_3^*,\qquad
\sum\beta=0 \tag{SX2}
```

extends to a nowhere-zero flow with internal divergence $`\beta`$ on
those six owners and zero at all other vertices of $`\Gamma`$.
No deleted edge or incidence is restored at $`d`$.
There are twenty-two such tuples: two uniform and twenty with three
positive and three negative entries.

## 2. Every two-star cap is admissible

Fix any partition $`W\setminus\{d\}=A\sqcup B`$ into two triples.
Add cubic vertices $`r,t`$ joined respectively to $`A,B`$, obtaining
$`K`$. Its old vertices are quintic except for the quartic $`d`$.
The new cubics are nonadjacent, and neither is adjacent to $`d`$.
The exact measure is

```math
\mu(K)=\mu(\Gamma)+8=\mu(T)+2. \tag{SX3}
```

For an old shore $`U\subseteq V(\Gamma)`$, put
$`k(U)=|(A\cup B)\cap U|`$ and
$`D(U)=\delta_\Gamma(U)+k(U)`$. For nonempty proper $`U`$,

```math
D(U)=\delta_{G_{\mathrm{tip}}}(U)-\mathbf1_{d\in U}. \tag{SX4}
```

Hence $`D(U)\ge7`$ for nonsingleton $`U`$; singleton values are four
at $`d`$ and five elsewhere. The entire old shore has value six.

A cut not separating $`r,t`$, after complementing, is an old-shore
cut. Its only possibility below five is the $`d`$ star. A cut separating
the cubics has a shore $`U\cup\{r\}`$ and size

```math
D(U)+3-2h,\qquad h=|A\cap U|\le3. \tag{SX5}
```

For $`U=\varnothing,V(\Gamma)`$ these are the two cubic stars.
Every proper nonsingleton $`U`$ gives

```math
D(U)+3-2h\ge7+3-6=4. \tag{SX6}
```

For $`U=\{d\}`$ the mixed cut has size seven. Every other singleton
has $`h\le1`$ and gives size at least six. Thus $`K`$ is
three-edge-connected, its only three-cuts are the two cubic stars,
and every four-cut not separating them is the $`d`$ star.

Mark $`r,t`$. This is admissible for the
[actual minimum](MARKED-CORE.md#the-counterexample-class-and-source-scope)
$`H`$, and $`\mu(K)\le\mu(H)-38`$. Therefore $`K`$ is flowable.
Four-cuts separating $`r,t`$ are allowed at this stage.

## 3. Remove the quartic while retaining both phases

Suppose all nowhere-zero flows of $`K`$ satisfy

```math
b_r=\sigma b_t,\qquad \sigma\in\{1,-1\}. \tag{SX7}
```

Add two identifiable temporary $`rt`$ edges, obtaining $`K^+`$.
It is four-edge-connected. Every two distinct vertices of
$`V_0=V(K^+)\setminus\{d\}`$ have local edge connectivity at least
five: a cut separating the cubics gains two edges, while every other
cut below five is the $`d`$ star and separates no two survivors.

Completely split the quartic $`d`$ by the
[saved local-connectivity argument](CONNECTED-FOUR-CUBIC-ELIMINATION.md#3-normalize-all-ordinary-degrees-simultaneously).
Initially it has no incident bridge. At the intermediate degree-two
stage, a bridge would either separate two surviving vertices or isolate
the positive even-degree tip by one edge. Both are impossible, so the
completion is permitted.

Each survivor has degree five before any possible loop loss. A surviving
loop would lower its cut degree to at most three, contradicting retained
local connectivity five to another survivor. Thus no loop is lost.
The temporary edges never participate in a split. No additional $`rt`$
edge is created, since $`d`$ has no edge to either cubic. Equivalently,
three $`rt`$ edges would give the proper shore $`\{r,t\}`$ cut at
most four.

The completed graph $`K^{+\prime}`$ is loopless, quintic and
five-edge-connected. The six other labelled owners survive. Delete
exactly the two temporary edges, obtaining $`S`$. It has two nonadjacent
cubics, quintics elsewhere, every three-cut separating the cubics, and
every ordinary shore of cut at least five. Its exact measure is

```math
\mu(S)=\mu(K)-3=\mu(T)-1. \tag{SX8}
```

The graph $`S`$ is admissible with marks $`r,t`$, so it is flowable.
Every such flow lifts to $`K`$ with both phases unchanged: assign zero
to the two untouched temporary edges, invert the two splits, then delete
those same zero edges. Each original $`K`$ edge receives a nonzero path
value. Consequently $`S`$ inherits SX7.

## 4. A fixed phase ratio contradicts the original phase minimum

The [saved phase cleanup](MARKED-CORE.md#a-fixed-star-cap-phase-reduces-to-a-nonadjacent-two-cubic-core)
applies exactly to $`S`$. It localizes its nontrivial three-cuts without
increasing measure and excludes four-cuts by the marked minimum. Its
largest auxiliary conversion costs at most five, within

```math
\mu(S)+5=\mu(T)+4\le\mu(H)-36.
```

It gives a flowable member $`P'`$ of the
[actual original phase class](MARKED-CORE.md#a-least-phase--phase-core-has-no-nontrivial-five-cut):
two nonadjacent cubics, quintics elsewhere, only cubic-star three-cuts,
no four-cuts, and a universal fixed phase ratio. Moreover

```math
\mu(P')\le\mu(S)=\mu(T)-1<\mu(P). \tag{SX9}
```

The original class's upper size cap $`C`$ is also satisfied, since
$`\mu(P')<\mu(P)\le C`$. This contradicts the minimum $`P`$
for either sign of $`\sigma`$. The all-even exception in the general
two-star normalization does not arise: every old vertex except $`d`$
is quintic, and the other six labelled owners survive.

At a cubic over $`\mathbb F_3`$, all outward values are equal.
A $`K`$-flow therefore restricts to internal divergences $`b_r`$ on
$`A`$, $`b_t`$ on $`B`$, and zero elsewhere in $`\Gamma`$.
Its two possible normalized types are the uniform six-tuple when
$`b_r=b_t`$ and the selected three-plus/three-minus tuple when
$`b_r=-b_t`$. If either were absent, every flow would have a fixed
ratio, just excluded. Both types occur for every triple partition.
This proves SX2 in full.

## 5. All smaller supports extend by marked minimality

Let $`\beta:W\to\mathbb F_3`$ have sum zero and support size
$`s\le5`$, with zero divergence off $`W`$.
For $`s=0`$, $`\Gamma`$ itself is admissible with no marks and
flows. The case $`s=1`$ is impossible. For $`s=2`$, join the two
distinct supported owners by one edge. The graph stays four-edge-connected,
has measure $`\mu(T)-5`$, and flows by $`H`$-minimality. Restricting
and globally negating if necessary gives $`\beta`$.

For $`3\le s\le5`$, attach a cubic tree with $`s`$ ports, one
at each supported owner. It has $`s-2`$ vertices and $`s-3`$
internal edges, for a total cost

```math
(s-2)+(s-3)+s=3s-5\le10. \tag{BR1}
```

For $`s=3`$ use one cubic star; the tuple is uniform. For $`s=4`$
use two adjacent cubics, putting the two positive ports at one and the
two negative ports at the other. For $`s=5`$ use a three-vertex path,
putting the minority port at its middle and the four majority ports at
its ends. Cubic conservation forces the chosen tuple up to global sign.

Here is the complete marked-cut check. If a shore has a nonempty proper
old part $`U`$ and tree part $`Y`$, its cut size is

```math
\delta_\Gamma(U)+\delta_{\mathrm{tree}}(Y)
+|\{\text{port edges separated by }U,Y\}|\ge4. \tag{BR2}
```

If the old part is empty, a nonempty pure tree shore has cut

```math
3|Y|-2e_{\mathrm{tree}}(Y)
=|Y|+2\mathop{\mathrm{comp}}_{\mathrm{tree}}(Y). \tag{BR3}
```

It is three only for a singleton cap vertex. The whole-old-part case
is complementary. Thus the enlarged graph is bridgeless and its only
three-cuts are the new cubic stars. For $`s=4,5`$, mark all two or
three cap vertices. For $`s=3`$, mark the cap vertex and any old
vertex. These are valid marking sets for the original $`H`$ class;
the auxiliary old mark need not be cubic.

The measure is at most $`\mu(T)+4\le\mu(H)-36`$.
$`H`$-minimality, restriction and global negation give the desired
boundary. Therefore every balanced boundary on $`W`$ with at most
five nonzero entries extends.

## 6. Exact full response and remaining scope

Sections 2–4 give every balanced support-six boundary. The
[direct-tip theorem](GAMMA-BOUNDARY-RIGIDITY.md#6-all-twenty-replacements-and-the-exact-boundary-response)
gives every balanced support-seven boundary except $`\pm\beta_M`$,
which are absent by the original forbidden fibre. Together with Section 5,
the response is exactly

```math
\left\{\beta\in\mathbb F_3^W:\sum\beta=0\right\}
\setminus\{\beta_M,-\beta_M\}. \tag{BR4}
```

The zero-sum space has $`3^6=729`$ elements. On a fixed support of
size $`s\ge1`$, the number of balanced nonzero-entry tuples is
$`(2^s+2(-1)^s)/3`$. Including support choices, the counts at sizes
$`0,2,3,4,5,6,7`$ are respectively

```math
1,\quad42,\quad70,\quad210,\quad210,\quad154,\quad42.
```

Exactly forty of the final forty-two occur, and all earlier vectors do.
This gives the claimed 727 of 729.

The two-vector omission alone is not contradictory. A triangle with all
three vertices designated as terminals realizes seven of its nine balanced
boundaries: a directed cycle gives the zero vector and its acyclic
orientations give the six vectors with support two. It misses the two
nonzero uniform vectors. That example fails the present degree and cut
hypotheses, but prevents a generic support-only inference.

A switch from one of the six-entry witnesses to the missing seven-entry
boundary still requires a suitable directed path system or another global
argument using the retained graphic and criticality conditions. No such
existence theorem, ordinary-order bound or removal of an upstream gate is
claimed here.

## 7. A supported center fusion has a six-entry flow

Label the absent tuple's majority owners $`a,b,d,f,g`$ and minority
owners $`c,e`$. Attach the path $`t_1t_2t_3t_4t_5`$ with ports
$`a,b`$ at $`t_1`$, $`c`$ at $`t_2`$, $`d`$ at $`t_3`$,
$`e`$ at $`t_4`$, and $`f,g`$ at $`t_5`$. Identify $`t_3`$
with its supported old owner $`d`$ and discard the resulting loop.
Call the graph $`J_d`$. Its old graph is still the literal $`\Gamma`$.
The remaining cubic pairs have owner groups

```math
(a,b)\mid(c,d),\qquad(d,e)\mid(f,g). \tag{SF1}
```

Give the outward phases at $`t_1,t_2`$ the values $`s,-s`$ and
those at $`t_4,t_5`$ the values $`t,-t`$, for nonzero $`s,t`$.
Both internal pair edges then have consistent nonzero values. The
induced internal divergence on $`\Gamma`$, in the order
$`(a,b,c,d,e,f,g)`$, is exactly

```math
(s,s,-s,t-s,t,-t,-t). \tag{SF2}
```

At $`d`$, the two currents outward toward $`t_2,t_4`$ are $`s,-t`$,
so its required internal divergence is $`t-s`$. These two incidences
are summed separately; no boundary value is assumed to survive a fusion
unchanged. All vertices outside the seven owners require zero divergence.

For $`t=-s`$, SF2 is the absent seven-tuple, since $`-2s=s`$ in
$`\mathbb F_3`$. For $`t=s`$, it is

```math
(s,s,-s,0,s,-s,-s). \tag{SF3}
```

This balanced six-entry tuple extends by Sections 2–4. Attach the two
cubic pairs with phases $`(s,-s)`$ and $`(s,-s)`$. Their added
currents cancel at $`d`$, match the other entries of SF3, and remain
nonzero on every cap edge. This constructs a nowhere-zero flow of
$`J_d`$ directly. Hence a central fusion with its supported port owner
cannot be an infeasible quotient in the actual rigid seven-support case.

The [saved one-bag and central-owner classification](GAMMA-BOUNDARY-RIGIDITY.md#1-exact-source-measure-and-the-proper-cap-alternative)
leaves only $`d`$ or an unsupported old vertex as the possible owner
in a proper final infeasible critical quotient. The former is now
excluded. An unsupported owner has degree five in $`\Gamma`$, is not
adjacent to the path center before fusion, and has fused degree eight.
Its later double-wire degree is seven, exactly the $`\epsilon=0`$
case of the [saved neutral rewrite](GAMMA-BOUNDARY-RIGIDITY.md#3-every-original-bag-credit-must-be-zero).
That rewrite changes the source graph and does not give a fixed-$`\Gamma`$
boundary identity.

The supported-center argument alone leaves the unsupported-center proper
quotient. The following coupling also flows that alternative. Neither
step excludes an initially fully critical path cap or the two missing
boundary vectors.

## 8. An opposite-pair coupling excludes every proper cap quotient

Fix $`d\in W`$ and an unsupported vertex $`z\notin W`$.
For every balanced nonzero six-tuple $`\beta`$ on
$`W\setminus\{d\}`$, there is some $`w\in\mathbb F_3^*`$
for which $`\Gamma`$ has internal divergences

```math
\beta\text{ on }W\setminus\{d\},\qquad
w\text{ at }d,\qquad -w\text{ at }z,
\qquad0\text{ elsewhere}. \tag{UC1}
```

The sign $`w`$ may depend on the tuple. This asserts a single coupled
flow, not a sum of separately obtained flows or both possible pair signs.

To prove it, fix a triple partition $`A\sqcup B=W\setminus\{d\}`$.
Attach stars $`r,t`$ on those triples and add one ordinary edge
$`e=zd`$, obtaining $`K`$. If $`zd`$ was already present, the added
edge is a distinct parallel object. Every old vertex is quintic except
$`z`$, which has degree six. Neither cap cubic is adjacent to $`z`$.
The measure and old-shore cut are

```math
\mu(K)=\mu(\Gamma)+9=\mu(T)+3\le\mu(H)-37, \tag{UC2}
```
```math
D(U)=\delta_{G_{\mathrm{tip}}}(U)-\mathbf1_{d\in U}
+\mathbf1_{e\in\delta(U)}. \tag{UC3}
```

For proper nonempty nonsingleton $`U`$, UC3 is at least seven.
Singleton values are six at $`z`$ and five everywhere else, including
$`d`$. The entire old shore has size six. A cut keeping the cubics
together therefore has size at least five. A separating cut has size

```math
D(U)+3-2h,\qquad h=|A\cap U|\le3. \tag{UC4}
```

The empty and whole-old cases are the cubic stars. Every proper
nonsingleton gives at least four. At a singleton $`h\le1`$, with
$`h=0`$ at $`d,z`$, so those mixed cuts have size at least six.
Thus $`K`$ has only its two cubic-star three-cuts and is admissible
with those two marks. It is flowable by $`H`$-minimality.

If all flows had a fixed phase ratio, add the two temporary $`rt`$
edges. UC3–UC4 make this graph globally five-edge-connected. Completely
split the only even vertex $`z`$, preserving local connectivity five
between all other vertices. The positive-even-degree bridge guard is
the one used in Section 3, so all three splits are permitted. Every
survivor is quintic; a created loop would lower its cut degree to at
most three and is impossible. Splitting at $`z`$ creates no loop at
$`z`$ itself. The temporary edges are untouched, and $`z`$ has no
incidence to either cubic, so no extra $`rt`$ edge appears.

Delete the two temporary edges after removing $`z`$. The result $`S`$
has two nonadjacent cubics, quintics elsewhere, every three-cut separating
the cubics, and ordinary shores of cut at least five. All seven labelled
owners survive, and

```math
\mu(S)=\mu(K)-4=\mu(T)-1. \tag{UC5}
```

It is flowable by marked minimality. Temporarily giving the untouched
$`rt`$ edges value zero and inverting the splits lifts every flow to
$`K`$ with both phases preserved. The added edge $`e`$ receives a
nonzero value, without any need to prescribe or protect that value.
The same exact phase cleanup and original size cap from Section 4 give

```math
\mu(P')\le\mu(S)=\mu(T)-1<\mu(P). \tag{UC6}
```

Its five-unit conversions fit $`\mu(S)+5\le\mu(H)-36`$.
Hence neither phase ratio is universal. Restrict a flow with the desired
ratio to $`\Gamma`$ and orient $`e`$ from $`z`$ to $`d`$ with
its resulting value $`w`$. This gives the six-tuple and opposite charges
$`w,-w`$. Equal phases give the uniform tuples and opposite phases give
the selected three-plus/three-minus tuple. Arbitrary triple partitions
and global negation prove UC1.

Now identify the path center $`t_3`$ from Section 7 with an unsupported
old vertex $`z`$. Its port becomes the edge $`zd`$, and no cap edge
is discarded. For pair phases $`s,-s`$ and $`t,-t`$, and value $`w`$
on $`zd`$ outward from $`z`$, the induced divergences are

```math
\begin{aligned}
(a,b,c,e,f,g)&=(s,s,-s,t,-t,-t),
\\ d&=w,\qquad z=t-s-w.
\end{aligned} \tag{UC7}
```

At $`z`$ the three added outward currents are $`s,-t,w`$, which
explains its displayed divergence. Choose $`A=\{a,b,e\}`$ and
$`B=\{c,f,g\}`$. UC1 gives a flow with values
$`(s,s,-s,s,-s,-s)`$ on those six owners and some opposite nonzero
charges $`w,-w`$ at $`d,z`$. Attach both cubic pairs with phases
$`(s,-s)`$ and give $`zd`$ value $`w`$. Then $`t=s`$ in UC7,
so every divergence matches. This directly flows the unsupported fusion.

The supported fusion was flowed in Section 7. The saved classification
already excludes every other proper final infeasible critical quotient.
The initial path cap is nonflow because its unique boundary type is
the original absent tuple. If any proper vertex partition of that cap
were nonflow, further criticalization would give one of the excluded
proper final quotients. Therefore the initial forbidden path cap is
fully partition-critical.

This leaves that initially fully critical five-cubic path as the open
alternative. No original missing seven-tuple, upper order bound, or
upstream phase-freedom conclusion is obtained. The coupled construction
does not pull an arbitrary fusion flow back to the original graph.

The [unit-defect boundary formulation](UNIT-DEFECT-BOUNDARY-BISECTION.md)
uses the six-entry extension to construct a near-bisection with all
orientation cut residuals at least minus one. It gives an exact cubic-
support augmentation, without forcing that support or bounding order.

## Written-proof review

The coordinating and independent five-flow reviewers passed the complete
actual SX and BR drafts. Both reread the original marked class, the saved
two-star normalization and the exact bounded phase minimum. They checked
all cap cuts, the lone-quartic completion and exact measure loss, both phase
signs, the small-support markings and the full response count.
Both reviewers also passed the complete saved proof and both navigation
diffs at the reviewed hashes. Scoped Markdown, local targets, control
bytes, EOF and whitespace checks passed. The final change records only
these completed reviews. No enumeration, numerical test or formal
verification is claimed.

Both reviewers also passed the complete actual supported-center consequence,
including SF2's separate currents and the saved proper-quotient classification.
Both also passed the actual saved Section 7 and both navigation diffs at
the reviewed hashes. Scoped Markdown, dependency targets and whitespace
checks passed; the final change records only these completed reviews.

Both reviewers passed the complete actual opposite-pair coupling and
unsupported-fusion proof. They checked all cap cuts, the degree-six
completion and exact measure loss, the unknown pair sign, UC7's currents
and the full-partition-critical consequence. Both also passed the actual
saved Section 8, lead and navigation diffs at the reviewed hashes.
Scoped Markdown, dependency targets and whitespace checks passed; the
final change records only these completed reviews.
