# The seven-support exposed graph is critical and misses exactly one type

Keep the original conditional marked-minimum framework and the actual
forbidden-corner graph $`\Gamma=T-c_0-g_0-h_0`$. Suppose its fully
boundary-critical quotient is in the retained case $`(a,b)=(0,7)`$.
Then the quotient has no nontrivial original bags: it is $`\Gamma`$
itself. In particular, $`\Gamma`$ is simple and fully boundary-critical.

Adding its seven labelled ports to one tip gives a graph in which every
proper ordinary nonsingleton shore has cut at least eight. Every mixed
pairing of the two minority ports with two distinct majority ports is
admissible. Their responses show that $`\Gamma`$ supports exactly twenty
of the twenty-one balanced nonzero boundary types, up to global negation.
This conclusion no longer requires its chosen initial cubic path cap
to be critical.

The one missing type is not excluded. The result retains the
[upstream conditional gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates),
the original $`T`$ source and the stated $`(0,7)`$ case. It does not
prove a core-order bound, phase freedom in the upstream cap, or the
three-flow conjecture.

## 1. Exact source measure and the proper-cap alternative

Use the [original separate minima](THREE-CORNER-CORE.md#1-keep-the-three-minimum-classes-separate).
Incidence saturation gives seven distinct supported quotient owners,
seven distinct original owners and no internally deleted mark in any bag.
Every old closure degree is its original $`T`$-preimage cut, at least
five. There is no ordinary quartic.

For nonsingleton original bags put

```math
C_U=|U|-1+e_T(U)
=\frac{7|U|-\delta_T(U)}2-1,\qquad C=\sum_U C_U.
```

Choose a cubic path $`t_1t_2t_3t_4t_5`$ realizing the forbidden tuple.
Its majority ports are $`a,b`$ at $`t_1`$, $`d`$ at $`t_3`$,
and $`f,g`$ at $`t_5`$; its minority ports are $`c`$ at $`t_2`$
and $`e`$ at $`t_4`$. Let $`J_{\mathrm{init}}`$ be the closure.
If it is fully critical, the
[initial Gamma argument](GAMMA-ONE-MISSING-TYPE.md#3-every-nontrivial-bag-would-force-a-strict-decrease)
already proves $`C=0`$.

Otherwise choose a proper infeasible critical quotient $`J`$.
The [one-bag argument](PROPER-SEVEN-PATH-ELIMINATION.md#1-choose-the-cap-before-criticalizing)
uses full boundary criticality of $`Q`$: no infeasible bag contains two
old vertices, no nonsingleton bag creates a cubic, and the original
$`H`$ consequence requires at least four cubics. Thus exactly one
bag $`\{z_0,t_i\}`$ occurs. Let its image be $`z`$, its old closure
degree $`d_0`$, and let $`\epsilon=1`$ when $`z_0`$ owns the port
at $`t_i`$, otherwise zero. Then

```math
\begin{aligned}
\mu(Q)&=\mu(T)-6-C,
\\ \mu(J_{\mathrm{init}})&=\mu(T)+10-C,
\\ \mu(J)&=\mu(T)+9-C-\epsilon,
\\ \deg_J(z)&=d_0+3-2\epsilon\ge6.
\end{aligned} \tag{PG1}
```

The [generic separator and enlarged placement arguments](PROPER-SEVEN-PATH-ELIMINATION.md#2-three-connectivity-and-the-noncentral-fusions)
apply at $`\mu(J)\le\mu(T)+9`$. They give three-vertex-connectivity
and exclude the noncentral fusions. The
[triangle-pair cancellation](PROPER-SEVEN-PATH-ELIMINATION.md#3-central-owners-and-the-surviving-quartic)
and simplicity then leave $`z_0=d`$ with $`\epsilon=1`$, or an
unsupported old $`z_0`$ with $`\epsilon=0`$.
The seven owners $`z,a,b,c,e,f,g`$ are distinct, with two cap incidences
at $`z`$. All ordinary degrees remain at least five.

The later [six-entry extension](SEVEN-OWNER-BOUNDARY-RESPONSE.md#7-a-supported-center-fusion-has-a-six-entry-flow)
constructs a flow when $`z_0=d`$, and its
[opposite-pair coupling](SEVEN-OWNER-BOUNDARY-RESPONSE.md#8-an-opposite-pair-coupling-excludes-every-proper-cap-quotient)
also flows the unsupported-center alternative. Thus no proper infeasible
cap quotient remains: the initial forbidden path cap is fully critical.
The accounting below was established before these extensions and remains
valid. The initially critical cap itself is not excluded.

## 2. Refresh the six-shore budget to the required value

The [four-cubic low-cut theorem](LOW-CUT-STRUCTURE.md) applies because
$`\mu(J)\le\mu(T)+9\le\mu(H)-31`$. Every four-cut has an
adjacent-cubic-pair shore, and every cubic-free five-shore is singleton.

For a nonsingleton cubic-free six-shore $`X`$, the induced graph is
connected and bridgeless by the $`5+5`$ cut count. Its old subshores
have cut at least five, with equality only at a singleton. The complement
contains two disjoint cubic edges and has measure at least six, so
$`\mu(J[X])\le\mu(J)-12`$.

The [six-incidence criticalization](SEVEN-SUPPORT-PATH-CHOICE.md#2-criticalize-a-six-shore-with-its-altered-threshold),
now without a quartic, gives only $`a'=0,b'=6`$ for a failed tuple.
The resulting critical closure has four connected cubics, at least six
old vertices and old degrees at least five. Its measure is at most

```math
\mu(J[X])+13\le\mu(J)+1\le\mu(T)+10. \tag{PG2}
```

This is one above the displayed proper-path bound, so check the
[connected-four proof](CONNECTED-FOUR-CUBIC-ELIMINATION.md#2-every-two-star-replacement-is-admissible)
with its actual constants. The two-star replacement costs five and has
measure at most $`\mu(T)+5\le\mu(P)-1`$ and $`\mu(H)-35`$.
Complete normalization is nonincreasing, phase cleanup does not increase
the candidate measure, and its five-unit tests remain below $`H`$.
The path return is therefore still strictly below $`P`$.
The claw argument forces every old vertex quartic, contradicting their
lower degree bound five. The generic separator and low-cut inputs also
fit, since the closure is at most $`\mu(H)-30`$.

Consequently $`X`$ has full balanced support. Its proper contraction
flows by criticality, and that tuple extends through $`X`$, a
contradiction. Every ordinary nonsingleton shore of $`J`$ therefore
has cut at least seven. Singleton degree-six vertices remain allowed.

The [simultaneous central selector](PROPER-SEVEN-PATH-ELIMINATION.md#6-one-reference-choice-removes-all-nonstar-low-cuts)
now has all its inputs. It replaces the two cubic pairs and chosen
references by one cubic $`t`$ and two ordinary marks. Choose its output
$`D`$ with only the cubic-star three-cut and no four-cut or smaller cut.
Its ordinary degrees are unchanged except at $`z`$, and

```math
\deg_D(z)=d_0+2-2\epsilon\ge5,\qquad
\mu(D)=\mu(T)+1-C-\epsilon. \tag{PG3}
```

The three cubic neighbors and four distinct marked owners are disjoint.
The inherited corner $`(--)`$ is absent. The $`H`$ margin is at least
39, so flowability and the five-unit converters restore all three corners.

## 3. Every original bag credit must be zero

Suppose $`C>0`$ and choose a nonsingleton original bag $`U`$.
Its original cut $`d_U`$ is at least six: an ordinary five-shore of
$`T`$ is singleton. Its degree in $`D`$ is $`d_U`$, or
$`d_U+2-2\epsilon`$ if it is $`z`$.

Process this vertex first. An unmarked even vertex can be completely
removed. An odd vertex has degree at least seven, so its
[saved normalization block](INITIAL-SEVEN-PATH-ELIMINATION.md#5-complete-normalization-blocks-and-their-credits)
saves at least one unit. An even marked vertex avoids the cubic and
carries one mark, so the
[direct marked-even removal](GAMMA-ONE-MISSING-TYPE.md#1-exact-source-measure-and-a-removable-marked-even-vertex)
applies. Its size hypothesis holds because PG3 and $`C\ge1`$ give
$`\mu(D)\le\mu(T)`$. A discarded marked loop has the same
free-value contradiction as in that lemma.

In every case the first complete block saves $`\gamma\ge1`$ and
leaves $`C_U`$ unused. At $`z`$, unchanged parity and weakly larger
degree only improve the cost. Other old survivors retain their bag
identities; a transferred mark receives its new owner's credit, shared
owners are charged once, and fresh quintics need none. Loop losses pay
any later increase of an even-owner cost. Remaining positive cost is
at most $`C-C_U`$.

Thus the final candidate in the actual original $`T`$ class satisfies

```math
\begin{aligned}
\mu(\mathrm{final})
&\le\mu(T)+1-C-\epsilon-\gamma+(C-C_U)
\\ &=\mu(T)+1-\epsilon-\gamma-C_U\lt\mu(T).
\end{aligned} \tag{PG4}
```

All response tests follow completed blocks within the original measure
margin. This contradiction gives $`C=0`$ in the proper-cap branch too.
Together with the initial-cap result, $`Q=\Gamma`$ in the stated
$`(0,7)`$ case. Full boundary criticality, simplicity and private
one-zero witnesses therefore hold for the actual exposed graph.

The proper-cap calculation alone supplies only an equal-measure return
when $`C=0`$. In particular, a flow of a central fusion need not separate
into the original old-vertex charge and tree-center charge. The next
sections obtain the full response directly from $`\Gamma`$ instead.

## 4. Original six-shores with no whole mark

Let $`X`$ be a proper ordinary shore of the original $`T`$ with
$`\delta_T(X)=6`$, containing neither marked edge wholly. Every
balanced nonzero six-boundary extends through $`T[X]`$ by the
[original-six theorem](ORIGINAL-SIX-SHORE-EXTENSION.md#1-statement).
Contract $`X`$ to a degree-six vertex $`s`$. Both marks survive as
distinct ordinary nonloop edges, possibly sharing $`s`$. The original
cubic and its phase remain; cuts pull back, so only its star three-cut
occurs and there is no four-cut. All other ordinary vertices are quintic.

Every flow extends through $`X`$ preserving the marked values and
cubic phase, so the forbidden corner stays absent. If
$`m(X)=|X|+e_T(X)`$, the contraction has measure $`\mu(T)+1-m(X)`$.
An unmarked $`s`$ can be completely split, at cost $`-4`$.
If marked, use the
[degree-six marked block](INITIAL-SEVEN-PATH-ELIMINATION.md#5-complete-normalization-blocks-and-their-credits),
moving both marks together when needed. Two expansions and complete
removal of the unmarked degree-eight remainder cost at most
$`6-6/2=3`$.

Both moved pairs avoid two cubic incidences. The mixed-cut formula and
survivor local connectivity five/three preserve the cut conditions.
Distinct marked objects survive, shared owners are allowed, and permanent
quintics and the cubic cannot lose loops. After the completed block,
$`H`$-flowability and the five-unit converters restore the full response.
The final original-class candidate satisfies

```math
\mu(\mathrm{final})\le\mu(T)+4-m(X). \tag{SG1}
```

Original quintic parity gives

```math
2e_T(X)=5|X|-6,\qquad
m(X)=\frac{7|X|-6}{2},\qquad |X|\text{ is even}. \tag{SG2}
```

If $`|X|\ge4`$, then $`m(X)\ge11`$, contradicting minimality.
Thus any such shore has two vertices and exactly two internal parallel
edges. Neither edge is a deleted mark, so both belong to $`\Gamma`$.
Its simplicity excludes this last possibility as well.

## 5. The direct seven-tip graph has no nonsingleton six-shore

Add a new degree-seven tip to $`\Gamma`$, joining its seven labelled
edges to the seven distinct original owners. Call the result
$`G_{\mathrm{tip}}`$. Every ordinary vertex is quintic. For a set
$`X`$ of original ordinary vertices let $`i(X)`$ count whole original
marks inside $`X`$. Restoring the deleted edges gives

```math
\delta_{G_{\mathrm{tip}}}(X)=\delta_T(X)+2i(X). \tag{SG3}
```

Each deleted cubic edge has the same cut contribution as its new tip
incidence. A crossing mark contributes one tip incidence, while a whole
internal mark contributes two, giving the displayed excess.

For a nonempty proper subset of the ordinary vertex set, the original
cut is at least five. A tip-graph five-cut is therefore a quintic singleton
with $`i=0`$. A six-cut forces $`i=0`$ and an original six-shore,
excluded by Section 4. Every proper ordinary nonsingleton shore in
$`G_{\mathrm{tip}}`$ has cut at least seven. The entire ordinary shore
has cut seven, as the tip degree requires.

This supplies the seven-port cut calculation directly, without any
criticality assumption on an added cubic path cap.

## 6. All twenty replacements and the exact boundary response

Let $`M=\{m_1,m_2\}`$ be the minority labels of the absent type and
$`P`$ its five majority labels. Each original deleted mark joins one
majority and one minority owner. Choose distinct $`a,b\in P`$ and
split $`(m_1,a)`$ and $`(m_2,b)`$ at the degree-seven tip into two
marked wires. The three unpaired majority edges remain at the cubic tip.
The four selected owners are distinct and ordinary degrees stay five.

The [seven-port cut calculation](SEVEN-SUPPORT-PATH-CHOICE.md#6-a-nonstar-four-cut-determines-the-unpaired-triple)
and its [three-cut check](SEVEN-SUPPORT-PATH-CHOICE.md#8-both-protected-bounds-hold-for-the-same-choice)
use exactly the five/six-cut hypotheses proved in Section 5. The only
possible nonstar four-cut gives a proper ordinary seven-shore of
$`G_{\mathrm{tip}}`$ whose ports are exactly the unpaired majority
triple. It has no minority owner, hence contains neither original mark
wholly. In SG3 its $`i(X)`$ is zero. It is therefore an actual original
$`T`$ seven-shore with no whole mark, contradicting the
[original whole-mark theorem](ORIGINAL-SEVEN-SHORE-EXTENSION.md#5-an-original-seven-shore-contains-a-whole-marked-edge).

Every choice consequently has only its cubic-star three-cut and no
four-cut or smaller cut. Its exact measure is

```math
\mu(D)=\mu(\Gamma)+8-2=\mu(T). \tag{SG4}
```

Inverse mixed-pair lifting sends a $`(--)`$-flow to the forbidden
boundary of $`\Gamma`$. The graph is flowable by $`H`$-minimality,
and the one-cubic converters restore the three corners within the
$`\mu(T)+5<\mu(H)`$ margin. All twenty choices are thus equal-measure
members of the original minimum class.

For the pairing $`(m_1,a),(m_2,b)`$, the three allowed corners have
minority sets

```math
\{a,m_2\},\qquad \{m_1,b\},\qquad \{a,b\}.
```

They supply every two-subset except the absent $`M`$. Balanced nonzero
seven-tuples up to negation have exactly these twenty-one possible
minority sets, proving the asserted twenty-of-twenty-one response.
The guaranteed rectangles are exactly the twenty $`K_{2,2}`$ subgraphs
of $`K_7`$ containing edge $`M`$, with bipartitions
$`\{m_1,a\}\mid\{m_2,b\}`$.

The proper-cap calculation alone did not establish all twenty choices;
the original-six reduction and direct tip graph now supply them.
No flow of a central fusion is assumed to lift to the old seven-terminal
tensor. No identity excluding this support pattern, strict decrease among
the equal-measure replacements, or bound on the ordinary order is proved.

The [full-boundary continuation](SEVEN-OWNER-BOUNDARY-RESPONSE.md) also
allows zero entries on the seven owners. It proves every balanced
six-entry boundary, and smaller caps supply all supports through five.
The exact response is consequently 727 of the 729 balanced vectors,
with only the two globally opposite original vectors absent. Their
absence is still not excluded.

## 7. The strengthened cut profile

Let $`X`$ be a nonempty proper subset of the ordinary vertex set of
$`G_{\mathrm{tip}}`$, with $`|X|\ge2`$. Section 5 gives cut at least
seven. If equality holds, SG3 says

```math
7=\delta_T(X)+2i(X). \tag{EC1}
```

The original nonsingleton ordinary threshold is $`\delta_T(X)\ge6`$.
Thus $`i(X)=0`$ and $`\delta_T(X)=7`$, contrary to the original
whole-mark theorem. Consequently

```math
\delta_{G_{\mathrm{tip}}}(X)\ge8. \tag{EC2}
```

Ordinary singleton cuts have size five; the entire ordinary shore has
size seven. Hence the only cuts of $`G_{\mathrm{tip}}`$ of size at
most seven are ordinary quintic stars and the tip star.

Now let $`X`$ and its complement in $`V(\Gamma)`$ both have at least
two vertices. Write $`k`$ for the number of boundary labels in $`X`$
and $`d=\delta_\Gamma(X)`$. Applying EC2 to both shores gives

```math
d+k\ge8,\qquad d+7-k\ge8. \tag{EC3}
```

Every nontrivial cut of $`\Gamma`$ therefore has size at least five.
Its singleton degrees are four at the seven charged owners and five
elsewhere. Thus $`\Gamma`$ is four-edge-connected and its four-cuts
are exactly the supported singleton stars. If a nontrivial cut has size
five, EC3 forces $`3\le k\le4`$: it splits the seven labels three
versus four. This calculation does not prescribe their signs.

## 8. The precise canvas input still fails tameness

The tip graph is critical for its fixed absent preflow under every
nontrivial tip-respecting partition, because $`\Gamma`$ is fully
boundary-critical. This does not make it a tame canvas. In
[*Flow-critical graphs*, arXiv:2502.01451v3](https://arxiv.org/html/2502.01451v3),
Definitions 1.11 and 1.14 require degree at least $`4+|\tau(v)|`$.
Its ordinary zero-boundary quintics have $`|\tau|=3`$ and would need
degree seven. The new nonsingleton cut bound does not repair these
singleton failures in Theorem 1.12.

Observation 7.1 does apply to the bordered critical $`\Gamma`$, but
adds a new tip edge at every vertex. Its tip degree is
$`n=|V(\Gamma)|`$, not seven; the old degrees become five at the
seven charged owners and six elsewhere. Corollary 1.22 excludes
$`n=7`$, since it would permit only one nonquartic non-tip vertex.
The exact degree sum $`2|E(\Gamma)|=5n-7`$ makes $`n`$ odd, so
this yields only $`n\ge9`$.

Theorem 1.6's zero-boundary nonflow hypothesis also does not match:
$`\Gamma`$ has a nonzero prescribed boundary, while the tip graph
is flowable for its other types. These source facts yield no upper
order bound or exclusion of the missing type.

## Written-proof review

The coordinating and independent five-flow reviewers passed the complete
actual PG and SG drafts. Both checked the refreshed connected-four
$`\mu(T)+10`$ bound, first-block unused credit and marked-loop guard,
and the neutral-fusion charge limitation. Both also read the original-six
and seven-port dependencies, checked the marked degree-six cost, parity
and double-edge exception, and verified the actual-shore use of SG3 and
the whole-mark theorem.

Both reviewers also passed the complete saved proof and navigation,
including all seventeen local proof links and the retained conditional
scope. Scoped Markdown, control-byte and whitespace checks passed.
No numerical test, formal verification or full-conjecture claim is made.

Both reviewers subsequently passed the complete actual EC1–EC3 draft
and its primary-source applicability audit. They independently reread
the stated canvas definitions, extension hypotheses and Observation 7.1.
Both also passed the final saved Sections 7–8, lead and README navigation.
Scoped Markdown, local links, control bytes and whitespace checks passed.
