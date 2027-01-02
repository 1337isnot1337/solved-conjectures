# The two-pair closure gives an exact three-corner response with protected cut bounds

The remaining two-disjoint-cubic-edge placement admits a simultaneous wire
replacement with the full three-corner response and smaller marked measure.
The original six-shore extension theorem then restricts its four- and
five-cuts, giving nested augmented connectivities five and four. These are
the input to the [degree normalization](TWO-WIRE-RESPONSE-NORMALIZATION.md).
The final obstruction remains ordinary four-cuts, not a proved finite-core
or original-minimum contradiction.

Write $`\delta_G(U)`$ for the size of the cut and $`\mu(G)=|V(G)|+|E(G)|`$.
The original minima remain distinct throughout.

## 1. Exact placement and the eight attachments

Use the [retained original-seven-shore class](SEVEN-SHORE-CRITICAL-DESCENT.md#1-retain-an-original-seven-shore-and-its-individual-charges), choose the $`b=7`$ closure tree
$`P_5`$, and suppose its middle cubic is fused with an old Q vertex z. The
four remaining cubics of the fully critical, three-vertex-connected J
induce two disjoint edges. Denote their vertex pairs by $`C_1,C_2`$ and let
$`B=J\setminus(C_1\cup C_2)`$.

All vertices in B have degree at least five in J, and z has degree at
least six. Only cubic-star three-cuts occur. The [saved low-cut theorem](LOW-CUT-STRUCTURE.md) shows that every four-cut has a quartic
singleton or an adjacent-cubic-pair shore, and every cubic-free five-shore
is a quintic singleton. There are no quartics. The measure satisfies
$`\mu(J)\le \mu(T)+7`$.

Each $`C_i`$ has four attachment incidences, grouped as two at each of its
cubics. Its flow support is the one balanced type $`A_i`$ which is constant
on each such pair and opposite on the other pair. Its two compatible
wire pairings join opposite-phase ports; call them $`Q_i^0,Q_i^1`$.

The eight attachments have no repeated old endpoint except z. There is
one z incidence in each $`C_i`$ family, from the old middle-tree adjacency.
If the old vertex fused with the middle cubic also carried a support
attachment elsewhere on $`P_5`$, z has one further incidence in one family.
Thus at most one family has a repeated endpoint, namely one pair at z.

For a nonempty proper $`U\subsetneq V(B)`$, write $`d(U)=\delta_B(U)`$ and let k(U)
count its attachment incidences. Its old J cut is $`d(U)+k(U)`$, and the
complementary old-vertex shore has cut $`d(U)+8-k(U)`$. Both are at least
five. If either shore has at least two attachments, its cut is at least
six: equality five would make it a singleton quintic, but the only vertex
with multiple attachments is z, whose degree is at least six.

## 2. A global choice makes the double-wire closure four-edge-connected

Close each four-pole by one of its two compatible pairings. Choose them
loopless; this is always possible. A loop could only close the repeated
z pair, and at most one of the two compatible matchings does that.
Let S be the graph on B with the resulting four labelled ordinary wires.

For any shore U, let j(U) be the number of new wires crossing it. Then

```math
\delta_S(U)=d(U)+j(U),\qquad j(U)\equiv k(U)\pmod2.
```

The two old-shore bounds in Section 1 show that a cut of S of size at most
three can occur only with

```math
k(U)=4,\qquad j(U)=0,\qquad d(U)\in\{2,3\}.
```

Indeed $`k=0,8`$ forces $`d\ge 5`$; $`k=1,7`$ forces $`d\ge 4`$ and $`j\ge 1`$;
$`k=2,6`$ forces $`d\ge 4`$; and $`k=3,5`$ forces $`d\ge 3`$ and $`j\ge 1`$.
For $`k=4`$ the bounds give $`d\ge 2`$, and a positive j is at least two.

The two internal wires on U must be one from each family. If both were
from the same family $`C_i`$, adjoining $`C_i`$ to U in the original J would give
a cut of size $`d\le 3`$ with two cubics on each shore. This contradicts J's
three-edge-connectivity and cubic-star-only three-cuts.

If a family has a repeated endpoint z, a loopless matching makes both its
wires incident with z. Since the low-cut alternative above allows no crossing wire, those two wires
are always on the same side, contrary to the preceding paragraph. Hence
every loopless choice is four-edge-connected in this case.

Otherwise all four matching choices are loopless. Two diagonally opposite
choices cannot both be bad. Suppose their low-cut shores are U,V. In
each family, the two distinct compatible matchings have the property that
any chosen pair from one meets any chosen pair from the other in one
port. Since U,V each contain one whole wire from each family, their
intersection has exactly two attachment incidences and their union six.
These are proper shores, and the old-shore bounds give

```math
d(U\cap V)\ge4,\qquad d(U\cup V)\ge4.
```

Submodularity now contradicts

```math
6\ge d(U)+d(V)\ge d(U\cap V)+d(U\cup V)\ge8.
```

The four choices form two diagonal pairs, so at least two choices are
good. Choose one. In all endpoint cases there is a loopless S with
edge-connectivity at least four. This is a simultaneous cut argument,
not a census of graphs.

## 3. The shared endpoint produces one cubic

In each family choose a reference wire e_i incident with z, and call its
other wire g_i. Remove e_1,e_2 and add one cubic c joined to their two
other endpoints and to z. Call the resulting graph D. Both reference
wires are nonloops, so this operation is defined even when other ordinary
endpoints coincide. The two remaining marked edges g_1,g_2 are distinct,
ordinary and nonloop. The [retained port accounting](TWO-WIRE-RESPONSE-NORMALIZATION.md#8-actual-disjoint-marked-endpoints-and-the-two-high-anchors) shows that their four endpoints are in fact distinct.

Every D flow lifts to an S flow by replacing the c-star with the two
reference wires. If b is the outward c phase, both wires oriented from z
to their other endpoints have value b. At z their combined outgoing
contribution 2b equals the old z-to-c contribution -b in $`\mathbf F_3`$.

Orient the remaining marks as g,h so that expansion of the corresponding
original cubic pair is possible exactly when $`g=-b`$, respectively $`h=-b`$.
This is only a choice of orientation signs. If both equalities held, both
original pair caps would expand and give a J flow. Therefore D never has
the normalized marked corner (--).

The only cubic is c; the old z degree decreases by one and is still at
least five. Every other degree is unchanged and at least five. Moreover

```math
\mu(S)=\mu(J)-10,\qquad \mu(D)=\mu(S)+2=\mu(J)-8\le\mu(T)-1.
```

## 4. No nonstar three-cut is introduced

Unmixed cuts with c and z on the same side have their S values. For a
mixed cut, complement so c is inside and z outside. If U is its set of
old vertices and h is the number of selected reference endpoints in U,
then

```math
\delta_D(U\cup\{c\})=\delta_S(U)+3-2h,\qquad h\le2.
```

The empty old shore gives the c-star. The full old shore excluding z
gives the z-star on the complementary side, of size at least five.
Other old shores have $`\delta_S\ge 4`$, so no cut of size at most two appears.
A nonstar three-cut would require $`\delta_S(U)=4`$ and $`h=2`$.

Both reference wires then cross U. Section 1's bounds imply $`d(U)\ge2`$,
so $`\delta_S=4`$ forces $`d=2`$ and exactly those two wires crossing. The port
count must be four: $`d=2`$ is impossible at all other k by Section 2.
Exactly one of the two remaining wires is therefore internal to U and
the other external. Accordingly U has three ports from one original
family and one from the other.

Adjoin to U the whole cubic pair of the three-port family. Its cut in J
has size

```math
d(U)+(4-3)+1=4.
```

It is neither a quartic singleton nor an adjacent-cubic-pair shore: it
contains old vertices as well as one pair, while its complement contains
z and the other pair. This contradicts the saved four-cut classification.
Thus D is three-edge-connected and only its cubic-star three-cut remains.

## 5. All three allowed corners occur

D is flowable by H-minimality: mark c and any other vertex. Its measure
is below H and its sole three-cut separates these two marks. Normalize
the cubic phase to one. Its nonempty response support lies in

```math
\{(+,+),(+,-),(-,+)\}.
```

A proper nonempty subset of these three points forces either one marked
edge to be a fixed signed cubic phase, or the two marked edges to have a
fixed signed ratio. The [saved one-cubic phase/edge and one-old-cubic edge-pair conversions](FULL-RESPONSE-WIRE-DESCENT.md#4-restore-all-three-allowed-responses) remain valid with arbitrary other degrees: their
contracted five-/four-pole caps use only the cut bounds, and all old
ordinary degrees are retained. Both cost five, still below H here.

Explicitly, for the phase/edge conversion, deleting c and the ordinary
edge and contracting the three-cubic replacement cap gives a graph whose
old shore U has cut $`\delta_D(U)+2\mathbf1[\text{edge internal to }U]`$. All such cuts
are at least four, including the complementary old c-star because the
edge is internal. Expanding the five-pole along a three-cubic path has
only three-cuts separating its three new marks.

For the edge-pair conversion, the contracted four-pole has the same old
c-star as its only three-cut; deleted edges are ordinary and avoid c.
Its two-cubic expansion retains c as the third mark, and every new
three-cut separates marks. In each conversion select the forbidden
boundary pattern to obtain a smaller admissible nonflow graph. This
contradicts H-minimality.

Therefore the normalized response of D is exactly the three allowed
corners. This is support preservation, not a count identity.


## 6. Retain the middle port as well as the eight attachments

Keep Q, the middle-path fusion z, B, S and D from Sections 1–4. Write q for the old
endpoint of the middle $`P_5`$ port before fusion. The graph B is Q with
one additional edge zq if q differs from z; if $`q=z`$ that edge was a
discarded fusion loop. Its eight attachment incidences consist of the
six other original seven-shore labels and two new incidences at z.
Every attachment endpoint other than z is distinct. At most one family
has an extra occurrence of z.

Let U be a nonempty old shore with z outside, and let X be its original
T-preimage. Write $`d=\delta_B(U)`$, k for the eight attachment incidences
in U, and j for the four S wires crossing U. The original middle
incidence at q and the additional B edge zq cancel in the cut count:

```math
\delta_T(X)=\delta_Q(U)+k+\mathbf1[q\in U]=d+k.
```

The same formula holds when $`q=z`$, since both extra terms are zero.
The old-shore bounds from the two-pair proof are

```math
\begin{array}{c|ccccc}k&0,8&1,7&2,6&3,5&4\\\hline d\text{ at least}&5&4&4&3&2\end{array}
```

In particular $`d=2`$ forces $`k=4`$.

The [original-six-shore extension lemma](ORIGINAL-SIX-SHORE-EXTENSION.md#4-a-consequence-inside-an-actual-seven-shore-quotient) has this precise Q consequence:
if $`\delta_T(X)=6`$ for a proper Q shore U, then U is a singleton. Otherwise
contracting U, extending its induced balanced six-tuple through T[X],
and pushing forward would flow Q.

## 7. Four-cuts with c and z on the same side contain both marks

Take a D four-cut and first suppose c and z are on the same side.
Orient the other shore as $`U\subseteq V(B)`$. Let i be the number of whole
internal S wires. Since both reference wires are incident with z,
these can only be g,h. The port count is $`k=j+2i`$, while $`d+j=4`$.
Consequently the original-preimage cut identity gives

```math
\delta_T(X)=4+2i.
```

The case $`i=0`$ is an impossible original ordinary four-cut. If $`i=1`$,
the original cut is six, so U is one quotient vertex. But every old
vertex has degree at least five in D, contradicting its D cut four.
Thus $`i=2`$: both whole marked edges lie in U, opposite c and z.

## 8. Mixed four-cuts all put the same mark beside c

Now orient the D shore with c inside and z outside, and write its old
part as U. Let $`h_{\mathrm{ref}}`$ count the two reference endpoints in U. The exact
mixed formula gives

```math
4=d+j+3-2h_{\mathrm{ref}}.
```

Since S is four-edge-connected, $`h_{\mathrm{ref}}=2`$ and $`d+j=5`$. Both references
cross U. Put i equal to the number of internal marked wires and $`\ell`$
equal to the number of crossing marked wires. Then

```math
j=2+\ell,\qquad k=2+\ell+2i,\qquad d=3-\ell.
```

The old-shore bounds force $`i=1`$ and $`\ell=0`$. Indeed $`\ell\ge2`$ gives $`d\le 1`$; $`\ell=1`$ gives $`d=2`$
but odd k; with $`\ell=0`$ the alternatives $`i=0,2`$ give $`k=2,6`$ and require
$`d\ge 4`$. Therefore every mixed four-cut has

```math
d=3,\qquad k=4,\qquad j=2.
```

with exactly one whole mark on the c side and the other whole mark
on the z side. No marked edge crosses the cut.

Two such cuts cannot put different marked edges on the c side. Their
old shores U,V would both contain the two reference endpoint incidences,
while U contains the g pair and V the h pair. Their intersection has
two attachment incidences and their union six. Both are nonempty proper
old shores (the union still omits z), so the old-shore bounds and submodularity give

```math
6=d(U)+d(V)\ge d(U\cap V)+d(U\cup V)\ge8.
```

a contradiction. If a marked wire is incident with z, it cannot be the
internal mark of either shore; thus repeated-z cases cause no exception.

We may interchange the names g,h so that g is never on the c side of
a mixed four-cut. Combined with Section 7, this proves:

```math
\text{Every four-cut of }D\text{ avoids }g,h\text{ and separates }c\text{ from the whole edge }g.
```

The three-corner support is symmetric under this interchange.

## 9. No five-cut crosses both marks

Suppose a D five-cut crosses both g,h, and orient it with z outside.
Its old part U is nonempty and proper; an empty part would give only
the c-star. If c is outside, no wire is internal: both marks cross and
the reference wires cannot be internal without z. Hence $`k=j`$ and

```math
\delta_T(X)=d+k=d+j=5.
```

The original five-cut theorem makes X a singleton quintic. Thus U is
one old vertex other than z. Such a vertex carries at most one of the
eight attachment incidences, but crossing both marks would require at
least two. This is impossible.

If c is inside, the mixed formula gives $`d+j=2+2h_{\mathrm{ref}}`$. The S bound
forces $`h_{\mathrm{ref}}\ge1`$. With $`h_{\mathrm{ref}}=1`$, the two marked wires and one reference
wire cross, so $`j\ge 3`$ and $`d\ge 2`$, contradicting $`d+j=4`$. With $`h_{\mathrm{ref}}=2`$,
all four wires cross: $`j=4`$, $`d=2`$, $`k=4`$. The original-preimage identity gives cut six, so
the original-six-shore lemma forces U to be a singleton. Again a
non-z old vertex has at most one attachment incidence, contrary to $`k=4`$.
Thus the proposed five-cut does not exist.

## 10. Stronger simultaneous connectivity at the actual input

D already has only its cubic-star three-cut. By Section 8 every four-cut
separates c from any chosen endpoint t of g, and crosses neither mark.
Section 9 excludes a five-cut losing two marked edges. It follows that

```math
\begin{gathered}
\lambda(D+2ct)\ge5,\qquad\lambda(D-g-h+ct)\ge4,
\\ D-g-h\text{ has only the }c\text{-star three-cut}.
\end{gathered}
```

Temporary copies of ct are individually labelled. The two augmented
graphs above are nested and differ by exactly three edges: g,h and one
temporary ct copy. Their stars agree away from c and marked endpoints.

The preceding cut identities refer to the actual original bags and middle-port history. We do
not assert their inheritance by arbitrary later normalized graphs.
What can be preserved by splitting are the displayed connectivity
requirements, provided an appropriate simultaneous theorem is
established and the response/measure hypotheses are checked.

## Verification and scope

On November 30, 2026, the coordinating and independent five-flow reviewers
both passed the complete actual draft proofs and their stated dependencies.
Both reviewers also passed the exact integrated package and README,
including the local dependency links and the remaining four-cut scope. This is a partial
structural result toward the original three-flow conjecture; no finite-order
bound, full nonvanishing theorem or Lean verification is claimed. Scoped
Markdown, local target/anchor and whitespace checks passed on the integrated
package; no numerical or formal proof check was run.
