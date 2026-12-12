# The two-pair response has a smaller quintic normalization with protected cut bounds

The reconstructed two-pair descent normalizes to a strictly smaller graph
with one cubic, quintics elsewhere, only the cubic-star three-cut, four
distinct marked endpoints and exactly the same three allowed responses.
It retains two augmented connectivity bounds of five and four. Every
remaining four-cut separates the cubic from one fixed marked endpoint,
and at most one marked edge crosses it.

**Ordinary four-cuts remain.** They prevent application of the original
minimum $`T`$ despite the strict measure decrease. No finite-order bound
or complete three-flow conclusion is claimed. The input comes from
[TWO-PAIR-RESPONSE-DESCENT.md](TWO-PAIR-RESPONSE-DESCENT.md); all original
reference-graph extension statements stay confined to that input.

## 1. Exact initial measure and bag credits

Start with the [actual two-pair graph](TWO-PAIR-RESPONSE-DESCENT.md) D from an original ordinary
seven-shore Z of T. Write $`\Gamma=T[Z]`$. Its fully boundary-critical quotient
Q retains all seven nonzero charges at distinct quotient vertices. Let
$`V_1,\ldots,V_s`$ be the original bags of this quotient, and put

```math
\begin{aligned}
b_i&=|V_i|,&e_i&=|E_T(V_i)|,&\delta_i&=\delta_T(V_i),
\\ C_i&=b_i-1+e_i=\frac{7b_i-\delta_i}{2}-1,&&C=\sum_i C_i,
\\ m(Z^c)&=|Z^c|+|E_T(Z^c)|.
\end{aligned}
```

All original vertices of Z are quintic. Only internal bag edges are
discarded as loops, so $`\mu(Q)=\mu(\Gamma)-C`$. The $`P_5`$ closure costs sixteen;
its sole identification fuses the middle tree cubic with an old vertex
z. Let $`f\in\{0,1\}`$ count their common edge before fusion. The fusion
costs $`1+f`$, and the simultaneous wire/star descent costs eight. Hence

```math
\mu(D)=\mu(Q)+7-f=\mu(T)-m(Z^c)-C-f.
```

This equality is stronger than the earlier $`\mu(D)\le \mu(T)-1`$.

Before fusion, an old closure vertex has degree $`\delta_i`$, since each
supported vertex loses exactly one of the seven original incidences in
Q and gains exactly its one tree port; other vertices lose and gain none.
Thus its degree in D is $`\delta_i`$ unless it is z. At z the degree is

```math
D_z=\delta_i+2-2f.
```

In particular a singleton original bag gives degree five, except that
the fused singleton has degree five or seven. Every even marked-endpoint
degree in the initial D therefore belongs to a nontrivial original bag.
For such a bag, whether fused or not,

```math
C_i\ge\max\{0,6-D_i/2\}.
```

For a nonfused bag this follows from $`b_i\ge 2`$ and its formula for C_i.
For the fused bag the same formula becomes $`C_i=(7b_i-D_i)/2-f`$,
which gives the same inequality because $`f\le 1`$.

## 2. The anchored class

Let K be a loopless graph with a unique cubic c, two distinct ordinary
nonloop marked edges g,h, and a retained vertex t incident with g.
Shared marked endpoints and ordinary parallel edges are allowed. Assume

```math
\begin{gathered}
\lambda(K+ct)\ge4,\qquad\lambda(K-g-h)\ge3,
\\ \deg_K(x)\ge4\quad(x\ne c),\qquad\mu(K)\le\mu(T)-1.
\end{gathered}
```

Here $`ct`$ in the first line is one additional temporary labelled edge.
It need not be an old edge of K. Assume also that no K flow has
$`g=h=-b_c`$, using the fixed marked orientations.

The actual two-pair D satisfies these hypotheses with any endpoint t of g, by the [reconstructed cut bounds](TWO-PAIR-RESPONSE-DESCENT.md#10-stronger-simultaneous-connectivity-at-the-actual-input) and cubic-star-only three-cut statement.
Common even splitting away from c and the marked endpoints preserves the
two connectivity inequalities when a simultaneous admissible pair is
chosen. It cannot create another cubic: away from c,t the first graph
forces degree at least four, and at t the second graph forces degree at
least four because g is incident there. Delete loops while retaining their inverse-splitting histories. The measure only drops.

Every K three-cut avoids both marked edges and separates c from t.
In particular g is wholly on the t side of each such cut. Marking c,t
therefore puts K in the original H admissibility class. Its measure is
strictly below H, so it is flowable. Its normalized marked support is a
nonempty subset of $`\{(+,+),(+,-),(-,+)\}`$.

We use the [separate original minima](THREE-CORNER-CORE.md#1-keep-the-three-minimum-classes-separate) and their saved bounds

```math
\mu(T)\le\mu(P)-6\le\mu(R)-27\le\mu(H)-40.
```

## 3. The two five-unit converters with nonstar three-cuts

The existing one-cubic phase/edge converter applies if every three-cut
separates the cubic c from the whole ordinary edge e. Its contracted
five-pole cap has, on an old shore U not containing c, cut

```math
\delta_K(U)+2\mathbf1[e\text{ is wholly in }U].
```

Every old three-cut has e wholly in U, so this quantity is at least four
for every nonempty old shore. The three-cubic path expansion is bridgeless
and all its three-cuts separate its three new marks. A universal relation
$`e=\pm b_c`$ selects a forbidden path-cap type, producing an admissible
nonflow graph of measure $`\mu(K)+5`$. No ordinary-degree-five assumption is
used: all old ordinary degrees are simply retained.

Likewise, the one-old-cubic edge-pair converter applies if every three-cut
has c on one side and both whole edges g,h on the other. After contracting
its two-cubic four-port cap, the cut of an old shore U is

```math
\delta_K(U)+2\mathbf1[g\text{ wholly in }U]+2\mathbf1[h\text{ wholly in }U].
```

An unchanged old three-cut therefore has c on its old shore and the cap
on the other. Mixed cuts in the expanded cap have one new cubic on each
side; a cut of size two can occur but no bridge occurs. Consequently
every three-cut separates the marks c and the two new cap cubics. This is
precisely the original bridgeless H class, which permits two-cuts.
A universal signed g/h relation again gives a forbidden cap of cost five.

These are the [saved converters](FULL-RESPONSE-WIRE-DESCENT.md#4-restore-all-three-allowed-responses), with the placement of the possibly nonstar
three-cuts stated explicitly. Both resulting measures are below H by the displayed original-minimum bounds.

## 4. No proper subset of the three corners survives

A proper nonempty subset of the three allowed corners forces one of

```math
g=\pm b_c,\qquad h=\pm b_c,\qquad g=\pm h.
```

on every K flow. This elementary support statement also covers a
singleton support.

The first relation is immediately excluded by Section 3, since every
three-cut separates c from t and hence from the whole edge g.

For the second relation, if every three-cut separates c from h, use the
same converter. Otherwise choose a three-cut whose c side X contains the
whole edge h. Cap its complementary side by a new cubic r, retaining X.
Call the capped graph F. Fix one flow on the opposite cap, obtained by
restricting a K flow. Its global negation supplies either possible
three-port phase. Thus every F flow extends through this fixed opposite
cap after choosing its sign, and the universal c/h relation holds on F.

The graph F has exactly two cubics c,r; every other degree is at least
four. Orient any of its three-cuts with r outside: it corresponds to an
old K three-cut $`U\subseteq X`$, which contains c because t is outside X.
Thus every F three-cut separates c,r and avoids h. F is
three-edge-connected. Its measure is

```math
\mu(F)=\mu(K)-\bigl(|V(K)\setminus X|+|E(K-X)|\bigr)+1\le\mu(K).
```

The [full protected-wire normalization](PROTECTED-WIRE-NORMALIZATION.md#2-localize-while-retaining-the-distinguished-edge) applies to exactly this input: two cubics,
ordinary degrees at least four, all three-cuts separating the cubics and
avoiding the ordinary protected wire, and a universal phase/wire relation.
Its simultaneous even stage explicitly handles degree-four tips; its
odd-tip and marked-endpoint expansions handle all higher degrees. Its
final two quartic endpoint upgrades cost at most eight in total, while
the preceding normalization does not increase the measure. The auxiliary
flowability/cap tests need at most eleven units of margin below H.
Here $`\mu(F)\le \mu(T)-1\le \mu(H)-41`$, so the margin is sufficient. The return
to the original R class has

```math
\mu(R')\le\mu(F)+8\le\mu(T)+7\le\mu(R)-20.
```

contradicting the R minimum. Neither adjacency of c,r nor ordinary
four-cuts invalidate that saved normalization or the R class.

Finally suppose $`g=\pm h`$. If no three-cut separates the two whole marks,
every three-cut has both on the t side and Section 3 applies. Otherwise
choose such a cut, and let X be its t/g side, which excludes c,h. Cap X
by a new cubic r. Fix a flow on the other cap. For any flow on the X cap,
choosing the sign of the fixed other flow matches its phase and makes
the old h value a fixed signed multiple of b_r. The universal g/h
relation therefore forces g to be a fixed signed multiple of b_r on
every flow of this cap. There is only one cubic r. Every three-cut of
the cap, oriented with r outside, is an old K three-cut $`U\subseteq X`$;
it contains t and the whole edge g. The one-cubic converter applies
again. The cap has measure at most $`\mu(K)`$, and its conversion costs five.

Every displayed relation is impossible. Thus K has exactly all three
allowed normalized marked corners. This is a support statement, not an
identity of flow counts.

## 5. No three-cut separates the two marked edges

Suppose such a cut exists and let X be its t/g side as above. Choose
a K flow from the corner (+,-), with $`g=b_c`$ and $`h=-b_c`$.
Fix its restriction to the c/h cap. On that cap b_c and $`h=-b_c`$
are now fixed. Every flow on the X cap with the matching boundary phase
must have $`g=b_c`$, since the other value would realize the forbidden (--).
Global negation gives the same fixed signed g/b_r relation for the other
cap phase. Section 3's one-cubic converter gives a contradiction exactly
as in the last paragraph of Section 4.

Therefore every K three-cut places c on one side and both whole marked
edges on the t side.

## 6. Exact response-preserving three-cut localization

For completeness, three-cuts separating c,t are linearly ordered by
their c sides. If two were incomparable, their four nonempty corners
I,X,Y,O would, by submodularity and posimodularity, all have cut three,
with no edges between $`I,O`$ or between $`X,Y`$. Writing $`a=|E(I,X)|`$, $`b=|E(I,Y)|`$,
$`c_0=|E(X,O)|`$, $`d=|E(Y,O)|`$ gives

```math
b+c_0=3,\qquad a+d=3,\qquad a+b=3,\qquad a+c_0=3.
```

and hence $`b=c_0`$ and $`2b=3`$, impossible. Thus a largest c-side X exists.
By Section 5 it contains neither mark and excludes t.

Cap its complement by a new cubic r, retaining both marks and t. Fix
the restriction to X of a K flow from the (++) corner. If the X cap
admitted the opposite boundary phase while b_c stayed fixed, one could
negate the retained (++) flow and glue it to that X flow, producing
(--). Hence the relative phase between c and this cut is fixed.
Negating flows supplies both global signs. It follows that replacing X
by r preserves exactly the three allowed marked corners, after one
common sign adjustment to the marked orientations if necessary.

The resulting graph L has only the cubic-star three-cut. Indeed every
three-cut of L oriented away from r pulls back to a K three-cut whose
c side contains X; maximality makes it precisely X, hence the r-star.
All retained ordinary degrees and both marked edges are unchanged.
The graph L-g-h remains three-edge-connected because its shore cuts
pull back to the corresponding K-g-h cuts. Consequently L+rt is
four-edge-connected. Its measure is at most $`\mu(K)`$, and it is strictly
smaller when X is a nonstar shore.

Thus an available common splitting operation can be followed by exact response restoration and localization back to the anchored, cubic-star-only class. The next section supplies complete splitting for the stronger reconstructed auxiliaries.

## 7. Complete nested (5,4) splitting with a bounded edge difference

Let G contain H as a spanning multigraph on $`V\cup\{s\}`$. Their s-stars
coincide and have even degree. Require connectivity at least five between
surviving V vertices in G and at least four in H. Suppose G minus H
has at most four edges. Then a complete simultaneous splitting exists.

The primary source is Tibor Jordán, [*Constrained Edge-Splitting Problems*, BRICS RS-99-37](https://www.brics.dk/RS/99/37/BRICS-RS-99-37.pdf), Theorem 5.2 and Corollary 5.3 (printed pp. 17–18), with the survivor-local condition (1), round definition and Lemma 3.5 (printed pp. 10–11). Theorem 5.2 supplies common splits down to degree four. They retain
nesting and the same extra-edge set. One-neighbor loops are harmless;
degree two is suppressed immediately.

At a hypothetical degree-four failure, only the odd-requirement graph G
can be round. Its four cyclic bags each have cut five, one tip incidence,
two edges to each neighboring bag, and none to the opposite bag.

Choose opposite tip neighbors $`x_0,x_2`$. The pair is admissible in $`G`$ by the round
structure (Theorem 3.6 of the same source). If it were H-inadmissible, a nonempty proper survivor shore U
containing them would have $`\delta_H(U)\le 5`$. The survivor complement has
cut $`\delta_H(U)+4-2q\ge4`$, where q counts its tip neighbors. Therefore $`q=2`$.

Inside a partial G-round bag, let a count its five exterior incidences
in U and let d be the internal cut between the selected and unselected
portions. Survivor connectivity five gives

```math
d+a\ge5,\qquad d+5-a\ge5,\qquad d\ge\max\{a,5-a\}.
```

Fill or empty the bag according to membership of its tip neighbor.
This cannot increase the G cut, independently of the other bags' current
memberships. Rounding all bags leaves exactly two opposite bags, whose
cut is ten. Hence $`\delta_G(U)\ge 10`$. But nesting and the at-most-four extra
edges give $`\delta_G(U)\le \delta_H(U)+4\le 9`$, a contradiction.

Thus a common pair exists. Complete with immediate degree-two suppression.
This proves the theorem with survivor-local requirements; it does not
claim that a temporary degree-four or degree-two tip has global
five-connectivity before removal.

## 8. Actual disjoint marked endpoints and the two high anchors

The marks in the actual two-pair D have four distinct endpoints. Each
reference wire consumes its family's mandatory z incidence. If the
optional extra z incidence occurs, only that family's remaining mark
can meet z; the other mark does not. Every non-z attachment endpoint is
distinct. This sharpens the earlier harmless allowance of shared endpoints.

Name g as in the [reconstructed four-cut restriction](TWO-PAIR-RESPONSE-DESCENT.md#8-mixed-four-cuts-all-put-the-same-mark-beside-c) and orient its endpoints as u,v.
Choose u as the low anchor. Since every initial four-cut puts whole g
opposite c, the following auxiliaries have the stated connectivity:

```math
\begin{aligned}
G&=K+cu+cv,&\lambda(G)&\ge5,
\\ H_0&=K-g-h+cu,&\lambda(H_0)&\ge4.
\end{aligned}
```

Initially $`K=D`$. The temporary copies are individually labelled even when
an actual edge has the same endpoints. Their edge difference consists of
g,h,cv, so Section 7 applies at any even tip away from c and the marked
endpoints.

At a completed checkpoint the two stronger bounds imply the weaker anchored conditions:
K+cu is four-edge-connected and K-g-h is three-edge-connected. The cubic
c remains unique: vertices away from c,u,v have degree at least five,
v has degree at least five by H_0, and u has degree at least four.
The existing anchored restoration/localization lemma therefore applies
when its measure bound holds.

## 9. Endpoint expansions preserve both stronger bounds

Use the same three-parallel-connector expansion, but move two old
incidences from the processed vertex to a new quintic w. At a marked
endpoint include its unique marked edge. Move every incident temporary
cu or cv edge together with that marked endpoint. Both ends of g stay
distinct, and no operation identifies them or either h endpoint.

The high detached count is at most three: two old incidences and at most
one high temporary incidence. The low detached count is at most two:
two old incidences, minus its marked incidence if present, plus the low
temporary incidence only at u. Consequently the exact mixed-cut change

```math
\delta_{\mathrm{old}}(U)+a_i+3-2h_i,\qquad0\le h_i\le a_i.
```

is at least $`\delta_{\mathrm{old}}(U)`$ in G and at least $`\delta_{\mathrm{old}}(U)+1`$ in H_0.
The new quintic star has high degree at least five and low degree at
least four. The remainder is unmarked and has the same degree $`D+1`$ in
both auxiliary graphs: every temporary or marked discrepancy moved to w.
Extreme shores and unmixed cuts therefore satisfy the two stronger bounds as well.

If D is odd and at least seven, remove that even remainder completely
by Section 7. The net ordinary measure change is at most $`(5-D)/2`$.

If D is even and at least six, the remainder has odd degree $`D+1\ge7`$.
Apply one more unmarked two-incidence expansion to it and remove the
new even remainder of degree $`D+2`$ completely. The net change is at most

```math
8-\left(\frac{D+2}{2}+1\right)=6-\frac D2.
```

The only marked quartic allowed by the two stronger bounds is u. Its two-incidence expansion
already yields two quintics and costs four, again $`6-D/2`$. No quartic
upgrade is needed at any other endpoint. All even unmarked vertices are
removed directly; odd quintics are retained. No persistent high-degree
vertex is created. Other surviving degrees do not increase, so the procedure terminates.

The graphs remain nested with exactly the same three labelled difference
edges, now incident with the relocated endpoints. Common complete splits
never touch those edges. Ordinary flows contract and lift through their retained splitting histories. Intermediate expansions require no H-flowability
call before their full reduction block is completed.

## 10. Response localization retains the stronger auxiliaries

Apply the already proved restoration only at completed checkpoints.
It gives the full three-corner support. Every three-cut then has both
whole marks on the side opposite c. The maximal-c-shore localization
retains u,v and both h endpoints and replaces c by a new cubic r.
Move the two high temporaries to ru,rv and the low temporary to ru.

Every cut of either retained auxiliary, oriented away from r, pulls back
to the corresponding old augmented cut. The new r-star has high degree
five and low degree four. Hence both stronger bounds survive. The exact
phase argument preserves the full marked response, with a common marked
orientation adjustment if needed.

Section 1 pays every positive endpoint cost from its original nontrivial bag. A loop deletion at another surviving vertex lowers its degree by two and its measure by one. After $`\ell`$ such deletions at an original even marked endpoint,

```math
\max\{0,6-(D_i-2\ell)/2\}\le\max\{0,6-D_i/2\}+\ell.
```

The loop losses pay the added cost. Odd endpoints remain odd and at least five, so their eventual normalization costs are nonpositive. Newly retained quintics cannot lose a loop without violating an auxiliary connectivity bound. Endpoints are never identified, and each original endpoint bag is charged once. Other even removals, odd normalizations and localizations only decrease measure. Consequently the sum of all positive charges at every completed checkpoint is at most the initial credit $`C`$, and the measure is at most

```math
\mu(T)-m(Z^c)-f\lt\mu(T).
```

by the exact initial quotient-bag and fusion measure identity. All response
restoration margins remain those in Sections 2–4.

The procedure terminates with one cubic c, all other vertices quintic,
only the cubic-star three-cut, four distinct marked endpoints, exact
three-corner support, and both stronger connectivity bounds.

## 11. The exact remaining four-cut placement

For a four-cut put

```math
\begin{aligned}
\alpha&=\mathbf1[c,u\text{ separated}],&\beta&=\mathbf1[c,v\text{ separated}],
\\ j_g&=\alpha\mathbin{\mathrm{xor}}\beta,&j_h&=\mathbf1[h\text{ crosses}].
\end{aligned}
```

The high and low inequalities give

```math
\alpha+\beta\ge1,\qquad\alpha\ge j_g+j_h.
```

Hence $`\alpha=1`$ and at most one marked edge crosses. If $`\beta=0`$, then g
crosses and h does not. If $`\beta=1`$, whole g lies opposite c, but h may
cross. No h-avoidance claim is made in that branch.

In particular every remaining four-cut separates c from u. Adding one
extra cu edge to the final graph gives only the c-star cut of size four;
all other cuts have size at least five. Ordinary four-cuts in the graph
itself remain a genuine gate to invoking T minimality. Neither the original
six-shore extension nor the original Q cut identities are claimed for
these later descendants. The retained conclusion is the explicit pair
of augmented connectivity invariants and the full marked response.

## Verification and scope

On November 30, 2026, the coordinating and independent five-flow reviewers
both passed the complete actual draft proofs and their stated dependencies.
Both reviewers also passed the exact integrated package and README,
including the local dependency links and the remaining four-cut scope. This is a partial
structural result toward the original three-flow conjecture; no finite-order
bound, full nonvanishing theorem or Lean verification is claimed. Scoped
Markdown, local target/anchor and whitespace checks passed on the integrated
package; no numerical or formal proof check was run.
