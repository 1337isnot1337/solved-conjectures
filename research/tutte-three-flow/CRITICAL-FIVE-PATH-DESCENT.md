# The initial critical five-cubic path admits a strict normalized descent

In the [six-support branch](SIX-SUPPORT-BUNDLE.md) of the least normalized
class, the chosen initial five-cubic path closure cannot already be
fully partition-critical. A seven-port replacement followed by the saved
degree normalization would give a normalized core with measure at least
seven smaller than its minimum.

Together with the [critical-fusion reduction](SIX-SUPPORT-CRITICAL-FUSION.md),
this leaves only the proper central fusion in this branch. The
[central-fusion continuation](CENTRAL-SIX-SUPPORT-DESCENT.md) separately
excludes that alternative. No ordinary-order bound or exclusion of the
seven-support branch follows.

## 1. Retained input and an exact measure identity

Let $`K_0`$ be the least member of the [saved class](LEAST-NORMALIZED-CRITICAL-REBUILD.md#1-minimum-and-exact-auxiliary-data) $`\mathcal N`$. It has one cubic $`c_0`$,
all other vertices quintic, and the two disjoint marked edges. Write
$`\Gamma=K_0-c_0-g_0-h_0`$. Its prescribed forbidden boundary is infeasible.
In the rebuilt $`(a,b)=(1,6)`$ branch, Q is the fully boundary-critical
quotient of $`\Gamma`$. The exceptional degree-two vertex w has preimage
$`\{u,a\}`$, joined by three internal edges. Its bag contraction costs four.
Every other supported vertex has one deleted incidence; every unsupported
vertex has none. No removed marked edge is internal to a bag.

For each other nonsingleton bag U put

```math
C_U=|U|-1+e_{K_0}(U)=\frac{7|U|-\delta_{K_0}(U)}2-1,
\qquad C=\sum_U C_U.
```

The deletion of $`c_0`$, its three spokes and the two old marks costs six.
Thus the exact identities are

```math
\mu(Q)=\mu(K_0)-10-C,
\qquad \mu(J)=\mu(Q)+13=\mu(K_0)+3-C. \tag{CP1}
```

Here J is the chosen six-port four-cubic-tree closure from the [saved boundary-sign construction](SIX-SUPPORT-BUNDLE.md#1-saturation-fixes-the-six-boundary-signs), with w attached at an endpoint. Its five
cubics induce $`P_5`$, every ordinary degree is at least five, and every
surviving ordinary vertex has degree exactly $`\delta_{K_0}(U)`$ for its bag.
Assume in this note that J itself is fully partition-critical.

The original bound $`\mu(K_0)\le\mu(T)-1`$ also gives $`\mu(J)\le\mu(T)+6`$ by the
looser saved estimate. A connected induced cubic path cannot split into
two critical separator pieces each requiring two internal cubics and
noncubic poles. The [generic separator argument](CUBIC-FRAME-SEPARATORS.md#3-criticality-passes-to-the-pieces)
therefore gives three-vertex-connectivity. The [saved low-cut theorem](LOW-CUT-STRUCTURE.md) applies, in particular: every cubic-free five-shore is a singleton.

## 2. There is no nonsingleton cubic-free six-shore

Suppose A is such a shore, and put $`B=V(J)\setminus A`$. Every nonempty proper
$`U\subset A`$ has $`\delta_J(U)\ge5`$, with equality only for a singleton.
No three-cut can occur there, and a four-cut cannot split the five
cubics 2+3 or isolate a quartic or adjacent cubic pair. Both exclusions
use that theorem and the absence of ordinary quartics.

J[A] is connected: two components would cost at least ten boundary
edges. It is bridgeless: the two shores of an internal bridge would
have total J-cut six plus two, contrary to their individual lower
bounds five. The complement contains the induced $`P_5`$, so $`\mu(J[B])\ge9`$.

Apply the [six-incidence proof](TERMINAL-FREE-SHORE-CLEANUP.md#3-six-incidences-force-a-connected-four-cubic-closure)
to a hypothetical balanced nonzero six-port tuple not extending across
A. Here its input is supplied directly by these J-subshore bounds,
not by original-T preimages. For precision, the steps are as follows.
Criticalize the infeasible prescribed-boundary graph J[A], retaining
the original preimages of its quotient vertices. Each proper preimage
has old cut at least five, or at least six when nonsingleton, and the
six labelled incidences have total crossing count at most six. The
zero/two-support exclusions and cubic-tree closure use the original
H-minimum exactly as in the saved six-incidence argument. Its incidence
charge gives $`2a+b\le6`$, while the at-least-four-cubic consequence gives
$`a+b\ge6`$. Hence $`a=0,b=6`$ and all six labels remain separate supported
entries. All old vertices in the cubic closure have degree at least
five, and there are at least six of them.

The boundary tree is $`P_4`$ for the balanced 3+3 signs and a claw for the
uniform six signs. Its four cubics remain connected. No proper
infeasible identification can keep four cubics: no bag has two old
vertices, and every nontrivial bag absorbs a tree cubic without
creating a new one. Thus this closure is itself fully critical.
Its measure is bounded by

```math
\begin{aligned}
\mu(Q_A)+13&\le\mu(J[A])+13
\\ &=\mu(J)-\mu(J[B])-6+13
\\ &\le\mu(J)-2\le\mu(T)+4.
\end{aligned} \tag{CP2}
```

The [connected-four-cubic proof](CONNECTED-FOUR-CUBIC-ELIMINATION.md#2-every-two-star-replacement-is-admissible) applies.
The path returns a smaller original P core. For the claw the tame
canvas theorem forces every ordinary vertex to be quartic, contrary
to their established degrees at least five. The six-tuple therefore
extends across A.

Since $`|A|\ge2`$, contracting A is a proper partition of J. Its flow supplies
a nonempty balanced six-port response of B. The full support on A glues
to it, contradicting the nonflowability of J. This proves the assertion.
It does not exclude a singleton ordinary vertex of degree six: the
contraction needed to obtain B's support would then not be proper.

## 3. Two arbitrary mixed pairs give the stronger anchored inequalities

Contract the entire induced $`P_5`$ to a tip s, obtaining G. The ordinary
induced graph is unchanged. G is five-edge-connected; every ordinary
shore of size five or six is a singleton. Indeed such shores correspond
to cubic-free shores of J, by the preceding section. The seven source
incidences have at most two at each ordinary owner.

Write the five-cubic path as $`w-t_1-t_2-t_3-t_4`$. Its seven exterior positions
are $`r,s_0`$ at w, $`p_1`$ at $`t_1`$, $`p_2`$ at $`t_2`$, $`p_3`$ at $`t_3`$, and $`p_4,p_5`$ at $`t_4`$.
The five $`p_i`$ have distinct owners. The two minority positions in the
forbidden tuple are $`p_1,p_3`$, whereas $`r,s_0,p_2,p_4,p_5`$ are majority.
In particular choose the two mixed pairs

```math
(p_1,p_2),\qquad(p_3,p_4).
```

Their four owners are distinct. Denote them $`x_1,y_1,x_2,y_2`$, and the two
new wires by $`g=x_1y_1`$ and $`h=x_2y_2`$. Split these two pairs at s and call
the resulting graph D. Its tip s is cubic; all ordinary degrees are
unchanged and at least five. No new loop is created.

One split with distinct owners preserves five-edge-connectivity between
all surviving vertices other than its tip: a violating shore would
have old cut five or six containing both owners, whereas every such
ordinary shore is a singleton. After one split the tip has degree
five, so the whole one-split graph is five-edge-connected.

The high auxiliary of D is exactly a one-split graph with an added wire:

```math
D+sx_1+sy_1=(G\text{ split at }(x_2,y_2))+g.
```

Consequently it has edge-connectivity at least five. The low auxiliary is

```math
D-g-h+sx_1=G-sy_1-sx_2-sy_2. \tag{CP3}
```

Every nonsingleton proper ordinary shore had cut at least seven and
loses at most three. Each singleton loses at most one, since $`y_1,x_2,y_2`$
have distinct owners. The tip star becomes four. Thus the low graph
has edge-connectivity at least four.

For completeness D has only its cubic-star three-cut. Orient any other
shore away from s and let k be the number of chosen pairs lying wholly
inside it. Its D-cut is its G-cut minus $`2k`$. If $`k\le1`$, a cut at most three
would require an old five-shore containing two distinct owners, which
is impossible. If $`k=2`$, it contains four distinct owners and has old
cut at most seven. Old cuts at most six have already been excluded, so
the cut must be seven. If t is its number of old tip incidences, $`t\ge4`$,
and the complementary ordinary shore has cut

```math
7+7-2t=14-2t.
```

For $`t=4`$ this is six and the complement contains three tip incidences,
so it cannot be a singleton under the maximum owner multiplicity two.
For $`t\ge5`$ it is at most four. Both are impossible. The full ordinary
shore is just the complement of the tip star and is excluded from this
argument. There are no nonstar cuts of size at most three.

Normalize the phase of s to be the majority sign. Orient the two marks
so that their $`(-,-)`$ corner restores the forbidden seven-tuple. Such a
D-flow would extend over the original $`P_5`$, impossible. The [saved anchored response restoration](TWO-WIRE-RESPONSE-NORMALIZATION.md#4-no-proper-subset-of-the-three-corners-survives) applies to CP3 and the high bound and
supplies exactly the three allowed corners, with no new minimum invoked.

The contraction of $`P_5`$ costs eight and the two splits cost two. Therefore

```math
\mu(D)=\mu(J)-10=\mu(K_0)-7-C. \tag{CP4}
```

## 4. Retained bag credits pay the complete degree normalization

Invoke the [complete splitting and degree-normalization procedures](TWO-WIRE-RESPONSE-NORMALIZATION.md#7-complete-nested-54-splitting-with-a-bounded-edge-difference), with s as its unique cubic, $`x_1`$ as low anchor and $`x_1,y_1`$
as high anchors. The differences of the nested auxiliary graphs are
the two labelled marks and the high temporary $`sy_1`$. Their endpoints
are distinct. The hypotheses are precisely the bounds proved above;
no descendant is asserted to retain the original six-shore property.

Every original marked endpoint in D corresponds to a surviving bag U
of $`K_0`$, with initial degree $`D_U=\delta_{K_0}(U)`$. If this degree is even,
U is nonsingleton, because a singleton old vertex is quintic. The saved
complete expansion blocks have positive part of the cost at most
$`\max\{0,6-D_U/2\}`$, and

```math
C_U=\frac{7|U|-D_U}{2}-1\ge\max\left\{0,6-\frac{D_U}2\right\}
\qquad(|U|\ge2). \tag{CP5}
```

Each endpoint bag is charged only once. As in the saved proof, an
intermediate loop deletion lowering a future even endpoint by two
loses one unit of measure and pays the resulting one-unit increase
of its normalization bound. Odd endpoint normalizations, unmarked
even removals and unmarked odd normalizations are nonincreasing.
New quintics cannot lose a loop under the retained auxiliary bounds.
Response localizations preserve endpoint identities and degrees and
only lower measure.

No H/restoration call is made during an unfinished expansion block.
At every completed checkpoint, CP4-CP5 bound the measure by

```math
\mu(D)+C\le\mu(K_0)-7\le\mu(T)-8. \tag{CP6}
```

Thus all original H/P/R margins in the saved anchored restoration hold.
At termination the graph has one cubic, all other vertices quintic,
four distinct marked endpoints, precisely three normalized corners,
only its cubic-star three-cut, and the stronger high/low connectivities.
It is a member of $`\mathcal N`$, of measure at most $`\mu(K_0)-7`$. This contradicts the
choice of $`K_0`$.

Therefore the chosen initial five-cubic $`P_5`$ closure cannot already be
fully critical. The separately reviewed fusion theorem consequently
leaves only its proper central-fusion alternative. This proof alone
does not eliminate that alternative or bound ordinary order.
Its [separate continuation](CENTRAL-SIX-SUPPORT-DESCENT.md) supplies the
central-fusion descent with its own owner, cut and bag-credit proof.

## Written-proof review

The coordinating and independent five-flow reviewers read and passed the
complete actual CP1–CP6 proof and its saved dependencies. They checked the
six-incidence transfer, singleton-six exception, distinct-owner auxiliary
cuts, exact measure identity and each original bag's normalization credit.
The reuse of the six-incidence proof and complete-block normalization is
limited to the explicit hypotheses and budgets recorded above. Both
reviewers then read the complete saved proof and navigation changes and
passed the final integration. The final wording explicitly takes the
positive part of each expansion cost. No numerical tests, formal
verification or global order bound is claimed.
