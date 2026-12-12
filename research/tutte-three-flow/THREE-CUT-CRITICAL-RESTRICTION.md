# Reanchored three-cut restriction and an essential critical core

**Reviewed partial research, December 1, 2026.** An actual pair response can be chosen as a new reference while keeping every formerly unused physical edge fixed. Constrained private and pair normalization makes the new common response support a subgraph of the old one. Reanchoring before induced restriction removes every degree-two support vertex and every nontrivial three-edge support cut.

The terminal graph is either the legitimate two-vertex single-edge source or a simple graph whose common support and physical graph are three-edge-connected with every three-edge cut a vertex star. This is an essentially four-edge-connected critical core, with no proved order bound.

Every step preserves an absent pushed boundary, full vertex-identification criticality and the actual private/pair response certificates. All unused original edges and exterior currents remain recorded for literal lifting. Sections 1–9 keep the reference direction on every retained edge; Sections 10–14 explicitly change it by reanchoring. The abstract reanchoring argument makes no claim to preserve the original minority-incidence profile, seven-owner boundary pattern or weak-set minimum. The physical maximum-degree bound remains at most five because every graph restriction is induced.

The [original-coordinate continuation](ORIGINAL-MINIMUM-AND-TWO-STATE-COMPRESSION.md) reattaches the seven-owner graph and records its exact energy and exterior reachability costs. It proves an exact fixed-selected-set pole rectangle and a two-state three-cut compression retaining the original minimum through its recorded physical return. The latter can add a labelled comparison edge; its original objective is evaluated after lifting, not replaced by an ordinary reduced-graph minimum. No charge, weight or order bound is inferred.

Use the complete [AP fixed-reference private construction](ANCHORED-PRIVATE-PAIR-RESPONSES.md#3-anchor-the-family-to-an-arbitrary-fixed-weak-orientation) and [PE tied-pair source](PAIR-SUPPORTED-CRITICAL-RESTRICTION.md#9-the-pair-enlarged-source-and-its-literal-sign-choices), with their exact conditional Gamma gates. Write $`B\mathbf1=\beta+a_*`$, $`a_*=e_q-e_p`$, and keep every original edge separately labelled. The graph is simple and connected. Every private witness is $`\psi_f=\mathbf1+x_f-e_f`$, with the AP reference and mutual differences binary-indecomposable. Adjacent pair responses are tied to $`\eta_f=\psi_f+e_f=\mathbf1+x_f`$. Each nonadjacent pair retains one actual guaranteed sign $`\kappa`$ and a response of boundary $`\beta+\kappa`$. All equations below are over $`\mathbb F_3`$.

The next section supplies individual pair/reference atomicity without altering the tied private family. Mutual pair/pair atomicity is not assumed. Every physical pool may be empty; the statement is that its only binary null subset is empty.

## 1. Individual atomic pair pools coexist with the tied family

Keep the AP private witnesses unchanged. For each nonadjacent pair,
keep its one guaranteed $`\kappa`$ sign fixed and choose a response $`\eta`$
with the fewest physical disagreements from D in this finite nonempty
class. Choices for different pairs are independent. Write $`\eta=\mathbf1+y`$,
where y is binary and

```math
By=\kappa-a_*.\tag{TC1}
```

Adjoin the formal $`e_*`$ of incidence $`a_*`$ and a separately labelled formal
pair edge h of incidence $`-\kappa`$. The fixed reference $`(\mathbf1,0,0)`$ and the
pair row $`(\eta,1,1)`$ have common boundary $`\beta+a_*`$. Their difference has
physical part y and two marked coefficients 1 at $`e_*`$,h. A complete
nonzero physical assignment with $`e_*=1,h=0`$ would repair $`\beta`$ and is
forbidden. This prohibition does not concern other formal patterns.

For a binary null subset J of the difference, if J contains $`e_*`$ but
not h, copy the pair row into the reference on J. If it contains h but
not $`e_*`$, copy the reference into the pair row. Either yields that
forbidden pattern. If J avoids both marks and is nonempty, copying
reference values into the pair row on J keeps its original pair
boundary and strictly decreases disagreements from D. This contradicts
the chosen minimum. A proper null subset containing both marks reduces
to its nonempty complement. Thus this difference is binary-indecomposable.
This is the actual AP one-mark argument with a pair coordinate; it does
not require optimizing the private family again.                      TC2

For an adjacent pair f, its tied response already has this property.
The AP reference difference consists of the pool $`x_f`$, coefficient $`-1`$
on the physical f, and coefficient 1 on $`e_*`$. Replace only the marked
physical coordinate f by a new formal h of incidence $`-a_f`$ carrying
coefficient 1. The incidence contribution is identical. Binary null
subsets correspond bijectively, so the pair/reference difference of
$`\eta_f=\mathbf1+x_f`$ is atomic too. All formal coordinates remain distinct even
when their endpoints coincide with each other or an original edge.

Consequently one PE family has BOTH full pair-response availability
with the tied adjacent choices AND atomic reference differences for
EVERY pair. Each physical pool has no nonempty binary null subset,
and every restriction to original physical edges has signed zero
coefficient one. Mutual pair/pair atomicity is NOT claimed.           TC3

Use this family for the enlarged support U from PE: the union of all
private pools and all pair pools. PE's connectivity, bridge, two-cut,
degree-two independence and induced-criticality proofs apply unchanged.

## 2. The exact three-cut trace and a private response outside the poles

Let T be a vertex shore with p,q in T. Suppose BOTH T and $`B_0=V\setminus T`$ have
at least two vertices, and $`\delta_U(T)`$ consists of exactly three edges
which are all co-oriented in D. Denote their common sign in the
T-cut sum by $`\sigma\in\{1,-1\}`$. Since U is bridgeless, both shores are
U-connected: two components on one shore would each have at least
two crossing edges, more than the available three. In particular
there is an internal physical edge on each shore.                     TC4

For any private index f internal to either shore, its cut equation is

```math
\sigma\sum_{a\in\delta_U(T)}x_f(a)=0.
```

because $`a_f(T)=a_*(T)=0`$. Thus its binary trace is exactly 000 or 111.
The same alternatives hold for every pair response whose endpoints
both lie in T: $`\kappa(T)=a_*(T)=0`$. Every other ORIGINAL crossing edge
is outside U, and all these internal-index private witnesses and pair
responses have the identical D current 1 on it. The trace therefore
determines their agreement on the ENTIRE physical cut, not only its
three used edges.                                                    TC5

Choose an internal private index g in $`B_0`$. Its atomic reference
circulation contains the physical mark g in $`B_0`$ and the formal pole
edge $`e_*`$ wholly in T. Its support is connected. Trace 000 would
leave it with no crossing edge at all, since g is internal and all
unused original crossing edges agree with D. Hence

```math
x_g|_{\delta_U(T)}=(1,1,1)\qquad\text{for every }g\in E(G[B_0]).\tag{TC6}
```

This step needs an internal private index; it does not apply to an
arbitrary singleton opposite shore.

## 3. Every retained private and pair response fixes the exterior

For $`f\in E(G[T])`$, trace 111 would make $`\psi_f`$ and the chosen $`\psi_g`$
agree on every original crossing edge by TC5. Use $`\psi_g`$ on T and
$`\psi_f`$ on $`B_0`$, with their common cut values. On both shores this has
boundary $`\beta`$, and both private zeros have been replaced by nonzero
values. It is a forbidden nowhere-zero $`\beta`$ assignment. Thus every
retained private index f has trace 000.

The atomic reference difference for such f has both marks in T and
no crossing support. Connectedness of its support forces its whole
support into T plus $`e_*`$. Therefore $`\psi_f`$ equals D on ALL original
edges outside G[T], not merely on the crossing edges.                 TC7

Now take any pair response $`\eta`$ whose two endpoints lie in T. If its
trace were 111, it would agree with $`\psi_g`$ on every physical crossing
edge. Use $`\psi_g`$ on T and $`\eta`$ on $`B_0`$. The former has boundary $`\beta`$ on T
and no zero there, because g is internal to $`B_0`$. The latter has boundary
$`\beta`$ on $`B_0`$, since both of its pair-error endpoints lie in T, and has
no zero anywhere. Their common cut values again give a nowhere-zero
$`\beta`$ assignment. Thus $`\eta`$ has trace 000. Its atomic reference support
has both formal edges wholly in T and no crossing support, so it lies
entirely in T plus those two formal edges. Hence $`\eta`$ likewise equals
D on EVERY original edge outside G[T].                               TC8

Even without the individual pair atomicity, the trace-zero conclusion
would allow replacing $`\eta`$ on $`B_0`$ by D and then restricting it. TC3 is
useful because it retains the whole original pool certificate literally,
without a new response selection or an exterior modification.

## 4. The full induced source and recursive terminal object

Let $`b_{\rm out}`$ be the divergence on T of the fixed D currents on all edges
outside G[T], and define $`\beta_T=\beta|_T-b_{\rm out}`$. Since both poles remain
in T, D has boundary $`\beta`$ at every deleted vertex. Thus $`\beta_T`$ is
balanced, any nowhere-zero $`\beta_T`$ assignment extends by D to a forbidden
$`\beta`$ assignment, and the restricted reference satisfies

```math
B_T\mathbf1=\beta_T+a_*|_T.\tag{TC9}
```

Every retained physical private index keeps its unique zero and its
actual boundary $`\beta_T`$. Every retained pair response keeps boundary
$`\beta_T+\kappa`$, its chosen sign and all its physical nonzero coordinates.
The tied adjacent responses remain tied because the graph is induced.
Identifying each retained pair gives a nowhere-zero quotient flow;
pushing through further identifications proves full boundary criticality
of the absent $`\beta_T`$, exactly as in PE11. All private mutual and every
individual pair/reference atomicity certificate is retained, since
TC7–8 make all omitted coordinates identical to D.                   TC10

The induced graph G[T] is connected by TC4. If it has two vertices,
they are p,q and its one physical edge has the zero private witness;
its pushed boundary is zero. This legitimate terminal case is kept.
Otherwise the reusable AP/PE/TC data hold with the same poles, restricted
D and pushed boundary. Recompute U using only retained indices/pairs.
All original outside currents are fixed under composition.

One can alternate this operation with the simultaneous PE degree-two
restriction. For PE, its equality of every retained response to D on
all omitted edges also retains the individual pair atomicity from TC3.
Each nonempty operation removes vertices, so the process terminates.
At a terminal state with at least three vertices, the recomputed U is
spanning and bridgeless, has only singleton two-edge cuts, and has
nonpole degree at least three. Moreover

```math
\text{Every co-oriented }U\text{ three-edge cut with both shores nontrivial separates }p\text{ and }q.\tag{TC11}
```

The excluded opposite-pole-free shore may have arbitrary size. This is
stronger than eliminating degree-two vertices or checking one private
pool. The retained exceptions are exact: singleton pure cubic support
vertices, mixed-sign three-edge cuts, and pole-separating three-edge
cuts are not removed by this proof. Their number, the higher-degree
part and the original graph order remain unbounded. Original owner
labels and exterior incidences are recorded, but neither the original
weak minimum nor its seven-owner degree formulas are inherited.


## 5. The three exact states and their full shore supports

Take a shore T containing both p,q, with $`K=V\setminus T`$. Suppose both shores
have at least two vertices and $`\delta_U(T)`$ has three edges, with mixed
D signs. Label them $`e_1,e_2,e_3`$ so their T signs are

```math
(\varepsilon,\varepsilon,-\varepsilon),\qquad\varepsilon\in\{1,-1\}.\tag{MC1}
```

Let $`t_i`$ and $`b_i`$ be their physical endpoints in T and K respectively.
Endpoints on the same shore may coincide; all three physical edges
remain distinct. U is bridgeless, so each shore is U-connected: two
components on one shore would need at least four cut edges. Thus
both shores have an internal physical private index.

For $`z\in\{0,1\}^3`$, give the three used cut edges their actual D-oriented
currents $`1+z_i`$ and keep every other physical cut current 1. A shore
assignment of boundary $`\beta`$, with every internal edge nonzero, is
possible only if

```math
z_1+z_2-z_3=0,\qquad z\in\{0,\alpha=(1,0,1),\gamma=(0,1,1)\}.\tag{MC2}
```

Indeed the old pole column has total zero on T and K, so summing $`\beta`$
on either shore equals its D cut sum. These three solutions are the
entire nonzero-current boundary list, not just the chosen witnesses.
For each shore define its FULL response set $`\mathcal R_T`$ or $`\mathcal R_K`$ to consist of
states in this list permitting a nowhere-zero internal assignment of
boundary $`\beta`$ with exactly the prescribed physical cut currents.

The reference D restricted to K realizes state zero, since K has no pole.
The two shore response sets are disjoint: a common state glues to a
nowhere-zero $`\beta`$ assignment on G, which is absent. $`\mathcal R_T`$ is nonempty:
choose any internal private index g in K and restrict $`\psi_g`$ to T;
it is nonzero there and has boundary $`\beta`$. Its unused cut coordinates
are all one, and its three used cut coordinates give a state in MC2.
Consequently there are exactly two cases:

```math
\begin{aligned}
\text{(I)}\quad&\mathcal R_K=\{0\};
\\ \text{(II)}\quad&\mathcal R_K=\{0,\gamma\},\quad\mathcal R_T=\{\alpha\},\quad\text{after interchanging }e_1,e_2.
\end{aligned}\tag{MC3}
```

In case I the nonempty $`\mathcal R_T`$ may have one or both of the other states.
If $`\mathcal R_K`$ contained both nonzero states, disjointness would make $`\mathcal R_T`$
empty, so case II is exhaustive when $`\mathcal R_K`$ is not a singleton.

## 6. Singleton outside response gives the old-pole restriction

In case I, every private witness indexed by $`f\in E(G[T])`$ is a
nowhere-zero $`\beta`$ assignment on K, so its cut trace belongs to
$`\mathcal R_K=\{0\}`$. The same holds for every pair response whose endpoints lie
in T: its pair error has no endpoint in K. All unused cut coordinates
are also unchanged, so every retained reference difference has zero
physical cut support. Its marks are entirely in T (plus its formal
comparison coordinates). Atomicity forces its entire support into T.
Thus EVERY retained private and pair response equals D on ALL omitted
edges. Restrict to G[T], push the boundary by those fixed exterior
currents, and retain p,q. The complete PE/TC argument preserves absent
boundary, full pair-quotient criticality, tied choices and all atomic
certificates. This is a genuine induced reduction even when the
chosen outside private family used only ONE nonzero cut trace.       MC4

## 7. Singleton pole-side response moves both poles into the other shore

In case II, every private index g internal to K has cut trace $`\alpha`$:
its restriction to T is nonzero with boundary $`\beta`$, so it must use
the SOLE state in $`\mathcal R_T`$. Every pair response whose endpoints lie in K
has this same trace for the same reason. Fix one internal $`g_0`$ in K
and use the actual nonzero T restriction of $`\psi_{g_0}`$ and the cut state
$`\alpha`$ as a common exterior assignment $`\zeta`$ on all edges outside G[K].
It has boundary $`\beta`$ at every deleted T vertex.

Define $`\beta_K^\alpha`$ by subtracting the divergence of these fixed
exterior currents from $`\beta`$ on K. This boundary is balanced. If it
had a nowhere-zero assignment on G[K], adjoining $`\zeta`$ would repair
$`\beta`$ on G. Every restricted $`\psi_g`$ remains its private witness, and
every restricted pair response retains its actual one-sign pair error.
For an adjacent pair, the tied response $`\psi_g+e_g`$ is still tied after
restriction. Any other retained pair is still nonadjacent because
the graph is induced. Identifying each retained pair annihilates its
actual pair residual and gives a nowhere-zero quotient flow. Pushing
through further identifications proves full criticality for the
absent $`\beta_K^\alpha`$.                                                MC5

For precision, let $`\beta_K^0`$ be the boundary induced by the original
D exterior. $`D[K]`$ has boundary $`\beta_K^0`$ because the old poles lie in T.
State $`\alpha`$ changes cut currents only on $`e_1,e_3`$. The change of their
exterior divergence on K is $`-\varepsilon e_{b_1}+\varepsilon e_{b_3}`$. Therefore

```math
\begin{gathered}
\beta_K^\alpha=\beta_K^0+\varepsilon(e_{b_1}-e_{b_3}),
\\ B_K\mathbf1=\beta_K^\alpha+a_{\rm new},\qquad a_{\rm new}=\varepsilon(e_{b_3}-e_{b_1}).
\end{gathered}\tag{MC6}
```

If $`b_1=b_3`$, the original $`D[K]`$ would already realize $`\beta_K^\alpha`$,
contradicting its absence. Hence these endpoints are distinct. They
are the new two poles: for $`\varepsilon=1`$ set $`p'=b_1,q'=b_3`$; for $`\varepsilon=-1`$
set $`p'=b_3,q'=b_1`$. The baseline on the retained induced graph is still
EXACTLY the original D restricted to K, not a new arbitrary orientation.
The common exterior $`\zeta`$ may differ from the old D and is recorded
literally as part of the lifting data.                               MC7

## 8. Literal atomic certificates pass through the pole transfer

First take two private indices g,h internal to K. Their cut traces
are both $`\alpha`$, including agreement on every unused original crossing
edge. Their mutual difference has its two private marks in K and
zero cut support. Its atomic support is connected and so lies wholly
in K. Thus all retained private witnesses have the SAME T interior;
the exterior $`\zeta`$ chosen above already equals their old exterior.
Their mutual atomicity is retained literally on K.                    MC8

For a reference difference, consider either a retained private index
g or a retained pair with both endpoints in K. Its old atomic support
consists of its actual retained physical part, its retained pair formal
coordinate if there is one, and an exterior block. That exterior block
contains the old formal pole edge $`e_*`$, every used cut coordinate in
state $`\alpha`$, and its T-interior difference from D. Its divergence is
zero on T, and its divergence on K is exactly $`a_{\rm new}`$. The last assertion
also follows by subtracting MC6 from the retained private/pair boundary.
All physical coefficients and formal signs remain the old actual ones.

Replace this ENTIRE exterior block, for comparison only, by a separately
labelled formal edge of incidence $`a_{\rm new}`$ carrying coefficient one. The
result is exactly the reference difference of the retained response
against $`D[K]`$ in the new two-pole model. Any binary null subset of this
new support lifts to an old binary null subset: if it omits the new
formal edge, take just its retained coordinates; if it includes that
edge, include the WHOLE old exterior block. Equality of the block
boundary proves nullity at every original vertex. A nonempty proper
new subset lifts to a nonempty proper old subset, because the block
is nonempty (it contains the old formal edge), and all remaining
coordinates are in bijection. This contradicts old atomicity.
Thus every private and individual pair/reference certificate passes
to the new poles. No path shape, independent route choice or sign
freedom inside the exterior block has been assumed.                  MC9

A pair response may have had a different T interior from $`\zeta`$. This
does not affect the retained reference certificate: the block argument
uses that response's own old exterior. For a literal extension of its
restricted values, replacing its T interior by the common $`\zeta`$ is
legal because both have boundary $`\beta`$ on T and exactly cut state $`\alpha`$.
No mutual pair/pair atomicity is claimed or needed.                   MC10

## 9. A recursive core whose nontrivial three-cuts separate the poles

Case I retains T; case II retains K and moves the poles to the two
actual cut endpoints in MC7. Each is a proper connected induced graph
with at least two vertices, full pushed-boundary criticality, the
actual private/pair family, the tied adjacent choices, all stated
atomic certificates and unit baseline equal to the old D restriction.
All omitted physical edge currents are fixed by the appropriate actual
exterior assignment. Composition gives a literal lifting rule back
to the initial original graph. Initial owner data and all original
attachments are retained as data; no original weak-minimum claim follows.

Alternate these mixed-cut restrictions with TC's co-oriented three-cut
restriction and PE's degree-two deletion. Recompute U from the retained
responses after each step. Every nonempty step decreases the number of
vertices, even if it relocates the poles. A graph on two vertices is
the previously retained single-edge terminal exception. Otherwise
termination leaves

```math
\begin{gathered}
U\text{ is spanning and bridgeless; every two-edge cut is a singleton cut;}
\\ \deg_U(v)\ge3\quad(v\notin\{p,q\});
\\ \text{every }U\text{ three-edge cut with both shores nontrivial separates the poles.}
\end{gathered}\tag{MC11}
```

The last statement applies to BOTH orientations of a three-cut. It is
not ordinary four-edge-connectivity: pure cubic singleton shores and
pole-separating three-cuts remain, as do all unused original edges.
No upper bound for their number or for the final graph order follows.
The baseline restriction preserves the original at-most-one minority
incidence at every retained nonpole; original pole exceptions disappear
if those poles are removed. The boundary itself may spread, and the
original seven-owner degree pattern and weak-set minimum do not transfer.
                                                                    MC12


## 10. The reusable source and the fixed-exterior constraint

Let G be the current connected simple graph, with at least three
vertices, and let $`\beta`$ be a balanced $`\mathbb F_3`$ boundary having no nowhere-zero
realization. Keep an actual nowhere-zero reference j with

```math
Bj=\beta+a_*,\qquad a_*=e_q-e_p,\quad p\ne q.
```

For every physical edge f keep a $`\beta`$-private response $`\psi_f`$: its only
zero is f. For every unordered vertex pair u,v keep a nowhere-zero
response $`\eta_{uv}`$ of boundary $`\beta+\kappa_{uv}`$, where $`\kappa_{uv}`$ is one actual
nonzero multiple of $`e_u-e_v`$. Adjacent responses are tied by
$`\eta_f=\psi_f+j_fe_f`$. In unit reference coordinates the AP private/reference
and private/private differences are binary-indecomposable, and every
individual pair/reference difference is atomic as in TC1--3. Mutual
pair/pair atomicity is not asserted. Let U be the enlarged union of
all physical private and pair pools.                                RA1

More explicitly, a private pool is supported where $`\psi_f`$ differs from
j, with its distinguished coordinate f omitted. A pair pool is the
support of $`\eta_{uv}-j`$. Every edge outside U therefore has the j current
in every pair response and in every private response except its own
zero. None of those unused physical edges is deleted from G.

Choose ANY one existing pair response $`\eta_{ab}`$ and set $`j'=\eta_{ab}`$. Its
actual error $`\kappa_{ab}`$ defines distinct new poles p',q', in one of the
two orders of a,b, so $`Bj'=\beta+e_{q'}-e_{p'}`$. The old and new references
agree on every edge outside U. All old private responses are still
feasible in the constrained classes

```math
\Omega_f=\{\psi:\psi\text{ is }\beta\text{-private at }f,\quad
\psi(e)=j'(e)\text{ for every }e\in E(G)\setminus E(U),\ e\ne f\}.\tag{RA2}
```

In particular, if f itself lies outside U, its prescribed zero is the
sole exception to the exterior equality; $`\Omega_f`$ does not require the
nonzero $`j'(f)`$ at that coordinate. The OLD $`\psi_f`$ is an actual witness
of nonemptiness, for this case as well as for f inside U.

Every old nonadjacent pair response also belongs to its class with
its old $`\kappa`$ fixed and every outside-U coordinate fixed at j'. Thus
all of these classes are nonempty and finite. No claim of two available
signs for a nonadjacent pair is needed.

Reorient each physical edge so j' has current one. This is the literal
$`\mathbb F_3`$ sign change of its incidence column, not an edge replacement. All
remaining arguments use these unit coordinates; $`\beta`$ and the actual
new pole error are unchanged as vertex divergence vectors.           RA3

## 11. Constrained normalization does not activate an unused edge

Choose one member of each $`\Omega_f`$ to maximize first the sum of exact
physical edge agreements with j', and then the sum of exact edge
agreements over all pairs of private responses. These are finite
integer objectives. The original weak-set minimum is not invoked.

Adjoin the separately labelled formal pole edge $`e_*'`$ with incidence
$`e_{q'}-e_{p'}`$. A private response, with formal current one, and the unit
reference, with formal current zero, have the same augmented boundary.
Their difference has a physical mark -1 at f and formal mark +1 at $`e_*'`$.
Any binary null subset containing exactly one mark copies to a
nowhere-zero $`\beta`$ assignment: when it contains only $`e_*'`$, copy the
private response into the reference; when it contains only f, copy
the reference into the private response. If a nonempty null subset
avoids both marks, copying the reference into the private response
strictly improves the primary score and stays in $`\Omega_f`$. Indeed the
difference outside U can occur only at f, which this subset avoids.
A proper null subset containing both marks has a nonempty null
complement. Hence all private/reference differences are atomic.      RA4

For two private indices f,g, exactly-one-mark null subsets again repair
$`\beta`$, and both-mark proper subsets reduce to their complements. If
J is a nonempty binary null subset avoiding f,g, consider the two
SEPARATE candidate copies on J, first $`\psi_f\leftarrow\psi_g`$ and second
$`\psi_g\leftarrow\psi_f`$. Both keep their private constraints. Outside U their
only possible differing coordinates are f,g, so both candidates stay
in the constrained classes. Their primary-score changes sum to zero.
Each is at most zero by maximality, so each is exactly zero. For the
secondary score, changes against every third response cancel between
the two candidates. The f,g edge agreement increases by $`|J|`$ in each
candidate, giving a strictly positive total $`2|J|`$. At least one candidate
contradicts secondary maximality. Thus all mutual private differences
are atomic as well.                                                 RA5

For each nonadjacent pair, retain its guaranteed $`\kappa`$ and choose a
response closest to j' within its nonempty fixed-outside-U class.
The TC1--2 two-formal-mark argument applies literally. An improvement
copy avoiding the marks changes only coordinates in U; a one-mark
copy would repair the absent $`\beta`$ boundary. Hence each pair/reference
difference is atomic. For an adjacent physical edge f, define the
NEW tied response $`\psi_f+e_f`$ in the unit coordinates. This fills its
zero with the actual new reference current. On an outside-U edge
it still agrees with j', including when that edge is f. The TC3 marked
coordinate replacement proves its individual pair/reference atomicity.
Its error sign is the actual reference sign on f, which is available
by this explicit filling; no old adjacent sign is prescribed.          RA6

This supplies the entire reusable RA1 family with the new reference.
All its pools lie in the old U. If U' denotes their new enlarged union,

```math
U'\subseteq U.\tag{RA7}
```

The underlying physical graph G, its absent $`\beta`$ and full criticality
have not changed. Only the reference, selected witnesses and their
common used support have changed. In particular, every original unused
edge remains present with the same fixed reference current.

## 12. Which existing support results apply to the new baseline

The saved CS/PE connectivity and bridge proof uses only the equations
$`Bx_f=a_f-a_*'`$ and the private diagonal $`x_f(f)=0`$, not the original owner
pattern. The two-edge trace/repair proof likewise uses the complete
physical cut, including all unused edges. It gives: U' is spanning,
connected and bridgeless; every two-edge cut of U' is a singleton cut.
The tied adjacent response in RA6 supplies exactly the premise for
PE's independence and simultaneous deletion of nonpole degree-two
vertices. Those are therefore available for the new source.           RA8

Likewise TC/MC's full three-state response and induced restriction use
only this reusable family, its atomic certificates and the unit
baseline with two errors. They do not need a weak-set optimum or a
one-minority-incidence profile. Their final original-profile observation
is not used to justify RA3. The complete fixed-exterior returns,
full pushed-boundary criticality, tied adjacent responses and atomic
certificates do transfer. Every restriction below invokes precisely
these source-independent parts of PE and TC/MC.

## 13. Every degree-two vertex or nontrivial three-cut can now be removed

Suppose v has U-degree two. Choose any two distinct vertices a,b
other than v; they exist because $`|V(G)|\ge3`$. Reanchor to $`\eta_{ab}`$ and
normalize as above. By RA7, $`\deg_{U'}(v)\le2`$; by spanning bridgelessness,
$`\deg_{U'}(v)\ge2`$. Thus v still has degree two and is now a nonpole.
PE's simultaneous degree-two restriction removes v (and possibly other
nonpole degree-two vertices), retaining the new poles and the whole
reusable critical source. This is a proper induced restriction.       RA9

Suppose instead $`\delta_U(T)`$ has size three and both T and V minus T
have at least two vertices. Choose distinct a,b inside T, reanchor
to their existing response, and normalize. The new poles both lie in
T, irrespective of the actual guaranteed $`\kappa`$ sign. RA7 gives
$`|\delta_{U'}(T)|\le3`$. Connected bridgelessness makes this at least two.
It cannot be two because both shores are nontrivial and RA8 forbids
such a two-cut. Therefore the SAME physical cut still has exactly
three used edges. All other physical crossing edges remain unused
and fixed at their original reference values.

Apply TC/MC with both new poles in T. For the new reference orientation
those three edges are either co-oriented or mixed; both cases were
proved. The restriction keeps T, or keeps its complement and moves
both poles according to the complete response dichotomy. Either way
it removes a nonempty proper shore and preserves the full source.
No pole-separating cut, sign-lock or choice of independent port values
is left as an exception to this operation.                           RA10

## 14. Iteration, monotone physical data and the exact terminal graph

While a degree-two support vertex or a nontrivial three-edge support
cut exists, perform the appropriate reanchoring and induced restriction.
Each round removes at least one vertex. In a restriction the new pool
support, recomputed from retained responses, is contained in the old
support induced on the retained vertices. Together with RA7 this means
no previously unused physical edge is activated at any later round.
Its current remains fixed until that edge itself is omitted.

The boundary changes only under an actual induced restriction, by
subtracting the divergence of its recorded exterior currents. Those
currents have the old prescribed boundary at every omitted vertex.
The resulting extensions compose through all rounds and provide an
actual nowhere-zero realization on the original graph if one existed
on the final pushed-boundary graph. Reanchoring itself does not alter
the boundary or this previously fixed exterior. Full identification
criticality survives every restriction by the retained actual pair
responses, not by invoking a fresh minimum.                          RA11

The process terminates. The two-vertex single-edge absent-boundary
source remains a separate legitimate terminal exception. Otherwise
its final common support $`U_\infty`$ has minimum degree at least three,
is connected and bridgeless, has no two-edge cut, and has no nontrivial
three-edge cut. Thus it is three-edge-connected and every three-edge
cut is a vertex star: an essentially four-edge-connected support.
Since $`U_\infty`$ is spanning in the retained induced physical graph
$`G_\infty`$, the SAME connectivity and three-cut conclusions hold for
$`G_\infty`$. All unused physical edges are still present.                 RA12

The physical graph is an induced subgraph of the original $`\Gamma`$, so
it remains simple and has maximum degree at most five in the original
three-flow application. Its pushed boundary may spread, and its
reference orientation has been changed by actual pair responses.
Preservation of the original minority-incidence profile, seven-owner
degree pattern or weak-set minimum is not established by this abstract
reduction. The number of vertices in this essential core and the original
graph order are not bounded by the argument.


## Written-proof review and remaining scope

The author derived and read TC1–11 and MC1–12 in full. The coordinating reviewer and five-flow reviewer independently read and passed the complete TC argument against the actual saved AP/PE interface. The coordinating reviewer and five-flow reviewer also completed and passed the full MC argument, its exact response sets and all sign/exterior-block checks. The held scratch hashes are TC `3e5607dbba61ec9c44e6bd553047eb0982598c298dc5737e4999fa744ba705aa` and MC `85d89d22313bf6602b4730ba456fa8db01f7320c2db36d5c8778f07cc4d4dd21`. The author, coordinating reviewer and five-flow reviewer each read the complete saved proof and both navigation diffs and passed the final integration. The author also checked the scoped Markdown and all four dependency/navigation targets.

The author, coordinating reviewer and five-flow reviewer each read the complete RA1–12 scratch at `1df64a5e33dac9403d92633696db3dc21be2d9d7b4852faaae3aff23db9daf4a` and passed the constrained reanchoring, support inclusion and essential-core proof. The author, coordinating reviewer and five-flow reviewer each read the complete saved RA section, revised lead and both full navigation diffs and passed the final integration. The author also passed the scoped Markdown and exact dependency checks. The preceding saved-review receipt concerns the unchanged TC/MC proof.

This is a source-preserving induced restriction with recorded exterior currents and actual reference changes. It establishes neither a terminal graph-order bound nor preservation of the old weak minimum or minority profile. It does not assert two signs for a nonadjacent pair or import a fresh external existence theorem. No numerical experiment or formal verification is claimed.
