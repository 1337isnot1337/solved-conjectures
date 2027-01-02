# The initial Gamma closure leaves exactly one missing boundary type

Consider the actual forbidden-corner graph
$`\Gamma=T-c_0-g_0-h_0`$ of the original three-corner minimum.
In the seven-supported-boundary case, assume a chosen initial cubic
$`P_5`$ closure of its critical quotient is already fully critical.
Then no original quotient bag is nontrivial: the quotient is
$`\Gamma`$ itself.

Every mixed pairing of the two minority ports with two distinct majority
ports now gives an equal-measure original-minimum graph. Their restored
three-corner responses imply that $`\Gamma`$ supports exactly twenty
of the twenty-one balanced nonzero seven-boundary types, up to global
negation. Only the originally forbidden type is missing.

This is a conditional response reduction. It does not exclude that
one-missing-type support, treat a proper final critical quotient, bound
order or prove the three-flow conjecture. The
[original seven-shore theorem](ORIGINAL-SEVEN-SHORE-EXTENSION.md) is used
below only on an actual original shore whose internal marked-edge
contribution is zero; it is not applied to $`\Gamma`$ itself.

The [boundary-rigidity continuation](GAMMA-BOUNDARY-RIGIDITY.md) handles
the proper-cap alternative as well in the retained $`(0,7)`$ case.
An original-six-shore reduction supplies all twenty pairings directly,
without transferring a central fusion's boundary tensor. The remaining
one-missing-type pattern is still not excluded.

## 1. Exact source measure and a removable marked even vertex

Criticalize the forbidden boundary of $`\Gamma`$ and call the quotient
$`(Q,\beta)`$. Assume the retained case is $`(a,b)=(0,7)`$.
Incidence saturation gives seven distinct support owners and no internally
deleted mark in any bag. The seven original owners in $`T`$ are
therefore distinct as well. Every old closure degree is its original
$`T`$-preimage cut.

For original nonsingleton bags define

```math
C_U=|U|-1+e_T(U),\qquad C=\sum_U C_U.
```

Unlike the source of an induced ordinary seven-shore, the exact measures
are

```math
\mu(Q)=\mu(T)-6-C,\qquad
\mu(J_{\mathrm{init}})=\mu(T)+10-C,\qquad
\mu(D)=\mu(J_{\mathrm{init}})-10=\mu(T)-C. \tag{GD1}
```

Here $`J_{\mathrm{init}}`$ is the chosen cubic path closure, assumed
fully critical, and $`D`$ is its two-split graph, verified in Section 2.
There is no ordinary quartic.

We first extend the
[direct marked-quartic argument](INITIAL-SEVEN-PATH-ELIMINATION.md#2-remove-the-selected-quartic-including-a-possible-marked-loop)
to an even marked vertex of degree at least six. Retain the original
minima and assume the input measure is at most $`\mu(T)`$.
Suppose a one-cubic graph has only its cubic-star three-cut, no four-cut, ordinary degrees
at least five, distinct ordinary marks with three-corner support, and
an even marked owner $`v`$ carrying only one mark $`g`$. Require
that $`v`$ have no edge to the cubic $`c`$.

Completely split $`v`$ with local requirements five between ordinary
survivors and three to $`c`$. The other mark's two ordinary owners
survive. The saved even-tip bridge guard permits completion. Transfer
$`g`$ to the wire produced by its pair. Its owners are ordinary because
$`v`$ has no cubic neighbor; the other mark $`h`$ is untouched
as a distinct edge object. Delete loops while retaining their histories.

The marked wire cannot be a discarded loop. Otherwise its freely
assignable nonzero value in every inverse lift would force
$`h=+b_c`$ in every flow of the loopless output: if a flow had
$`h=-b_c`$, choose the restored loop value to give
$`g=h=-b_c`$. The loopless output is admissible and flowable by
$`H`$-minimality; its universal ordinary-edge/phase relation gives
the [five-unit contradiction](TWO-WIRE-RESPONSE-NORMALIZATION.md#3-the-two-five-unit-converters-with-nonstar-three-cuts).

Thus the operation retains a distinct ordinary nonloop mark, possibly
sharing owners with $`h`$, and preserves the forbidden corner under
lifts. It decreases measure by at least $`\deg(v)/2+1`$.
The usual converters restore the full response. The newly marked owner
need not still avoid the cubic; later operations use the general
shared-owner normalization.

## 2. The actual initial-critical input has enough margin

The [generic separator argument](CUBIC-FRAME-SEPARATORS.md#3-criticality-passes-to-the-pieces)
makes $`J_{\mathrm{init}}`$ three-vertex-connected: its five cubics
form a connected path. Its measure satisfies

```math
\mu(J_{\mathrm{init}})\le\mu(T)+10\le\mu(H)-30.
```

This is the exact input margin of the
[arbitrary-degree low-cut proof](LOW-CUT-STRUCTURE.md).
Its five-cubic three-versus-two four-cut alternative is retained.
In particular every cubic-free five-shore is singleton, and an ordinary
four-shore is impossible because there are no ordinary quartics.

To exclude a nonsingleton cubic-free six-shore, use the no-quartic
[six-incidence criticalization](SEVEN-SUPPORT-PATH-CHOICE.md#2-criticalize-a-six-shore-with-its-altered-threshold).
Its complement contains $`P_5`$ of measure at least nine. The resulting
connected-four closure therefore has measure at most

```math
\mu(J_{\mathrm{init}})-2\le\mu(T)+8.
```

The [explicit enlarged connected-four budget](PROPER-SEVEN-PATH-ELIMINATION.md#2-three-connectivity-and-the-noncentral-fusions)
covers this value. All old closure degrees are at least five, so the
path and claw contradictions apply. The resulting full-support extension,
combined with full criticality, excludes the nonsingleton six-shore.

The [seven-port choice](SEVEN-SUPPORT-PATH-CHOICE.md#5-the-contracted-seven-ports-and-the-selectable-quartic)
now applies with no quartic. It supplies $`D`$ with only its cubic-star
three-cut, no four-cut, ordinary degrees at least five, and no
$`(--)`$ response. The graph is flowable by $`H`$; the one-cubic
converters restore all three corners. Even when $`C=0`$ its measure
is only $`\mu(T)\le\mu(H)-40`$, so these tests remain valid.

The cubic's neighbors are the three unpaired majority owners. The four
marked owners are the selected mixed-pair endpoints and are disjoint
from those three neighbors.

## 3. Every nontrivial bag would force a strict decrease

Suppose $`C>0`$ and select a nonsingleton original bag $`U`$.
It is a proper ordinary shore of $`T`$. The original cut theorem makes
its cut $`d_U\ge6`$: a cut of size five could only isolate a single
ordinary vertex. Its corresponding $`D`$ vertex has exactly that degree.

If the vertex is unmarked and even, remove it completely. If it is odd,
marked or not, use the
[odd normalization block](INITIAL-SEVEN-PATH-ELIMINATION.md#5-complete-normalization-blocks-and-their-credits),
whose cost is $`(5-d_U)/2\le-1`$.
If it is even and marked, Section 1 applies: it carries one mark and
avoids the cubic because the seven actual port owners are distinct.

In every case the first complete block saves at least one unit of measure
and leaves its positive credit $`C_U`$ unused. Write the saving
as $`\gamma\ge1`$.

Other old vertices retain their original bag identities. A newly marked
owner from a direct split is an old survivor with its own credit, and
fresh quintics need none. Shared owners are charged once. Remaining
positive normalization costs are at most $`C-C_U`$; loop losses pay
any resulting increase of a later block cost. Consequently the final
original-minimum candidate satisfies

```math
\mu(\mathrm{final})
\le\mu(T)-C-\gamma+(C-C_U)
=\mu(T)-C_U-\gamma<\mu(T). \tag{GD2}
```

Every response test occurs after a complete block within the original
$`H`$ margin. This contradicts $`T`$-minimality.

Hence $`C=0`$. The fully boundary-critical quotient is exactly
$`\Gamma`$, with no identifications. In particular $`\Gamma`$ is
simple and has private one-zero witnesses. This does not assert simplicity
of the original graph at its two deleted marked edges.

## 4. Every one of the twenty pairings is admissible

Fix the forbidden balanced boundary type. Let
$`M=\{m_1,m_2\}`$ be its two minority labels and $`P`$ its five
majority labels.

The [cap-choice classification](SEVEN-SUPPORT-PATH-CHOICE.md#6-a-nonstar-four-cut-determines-the-unpaired-triple)
says that a bad choice can only arise from a proper ordinary seven-shore
$`V`$ of the contracted seven-tip graph whose tip ports are exactly
the three unpaired majority labels. Such a shore contains no minority
port. Since $`C=0`$, it is an actual vertex subset of the original
$`T`$.

Restoring the deleted original marks gives the exact identity

```math
\delta_{G_{\mathrm{tip}}}(V)=\delta_T(V)+2i(V), \tag{GD3}
```

where $`i(V)`$ counts whole original marked edges inside $`V`$.
Each original mark has one majority and one minority label. Thus
$`i(V)=0`$ here. The proposed obstruction is a proper ordinary
seven-shore of $`T`$ containing neither original mark wholly.
The [whole-mark consequence](ORIGINAL-SEVEN-SHORE-EXTENSION.md#5-an-original-seven-shore-contains-a-whole-marked-edge)
excludes it.

All ten unpaired majority triples and both mixed bijections for each
complementary majority pair are therefore admissible. Each of these
twenty replacements has one cubic, quintics elsewhere, only the cubic-star
three-cut, no four-cut, two distinct ordinary marks, and measure exactly
$`\mu(T)`$. Full response restoration makes each a member of the same
minimum class.

This uses the original seven-shore theorem on the actual $`T`$ shore
in GD3, after proving its internal marked-edge term vanishes. It does
not apply full support directly to $`\Gamma`$.

## 5. Exactly one of the twenty-one types is missing

Balanced nonzero seven-tuples up to global negation are indexed by
the twenty-one two-subsets of the seven labels: select the two minority
positions. The original $`M`$ is absent by the forbidden-corner
construction.

Take distinct $`a,b\in P`$ and pair $`m_1`$ with $`a`$ and
$`m_2`$ with $`b`$. Orient the new marks so the absent corner
$`(--)`$ restores $`M`$. The other three normalized corners
exchange the minority in the first pair, second pair, or both. Their
minority sets are exactly

```math
\{a,m_2\},\qquad \{m_1,b\},\qquad \{a,b\}. \tag{GD4}
```

The guaranteed rectangles are precisely the twenty $`K_{2,2}`$
subgraphs of $`K_7`$ containing the fixed edge $`M`$.
For this choice their bipartition is
$`\{m_1,a\}\mid\{m_2,b\}`$.
Equivalently, choose a disjoint opposite edge $`\{a,b\}`$ in ten
ways and one of its two matchings to $`m_1,m_2`$.
The other rectangles, including
$`\{m_1,m_2\}\mid\{a,b\}`$,
are not asserted admissible by this argument.

All three non-$`M`$ rectangle edges occur by Section 4. Varying
$`a,b`$ and the mixed bijection supplies every two-subset except
$`M`$. Thus $`\Gamma`$ has precisely twenty of the twenty-one
balanced boundary types, up to sign.

This exact response statement concerns the fixed original seven-port
graph in the initially critical path branch. No graphic boundary-support
identity excluding the one-missing-type pattern is supplied. Proper
final critical quotients and a strict secondary decrease among these
equal-measure rewrites remain outside this note.

## Written-proof review

The coordinating and independent five-flow reviewers passed the complete
actual GD1–GD4 draft. The five-flow reviewer reopened the generic separator
and low-cut input at the exact $`\mu(H)-30`$ margin, the six-label
criticalization and enlarged connected-four budget, and the direct
marked-loop and complete-splitting credit arguments.

Both checked the unused-credit strict decrease, GD3 on a genuine original
seven-shore, the twenty admissible pairings and their precise rectangle
scope. No assertion of one-missing-type impossibility was included.

Both reviewers also passed the complete saved proof and navigation,
including the explicit input-measure hypothesis of Section 1. Scoped
Markdown, local-link, control-byte and whitespace checks passed.
No numerical test, formal verification, order bound or full-conjecture
claim is made.
