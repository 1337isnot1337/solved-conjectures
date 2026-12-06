# The initial seven-support path cannot already be critical

The [seven-port choice](SEVEN-SUPPORT-PATH-CHOICE.md) can be normalized
without reintroducing a nonstar four-cut. If its selected ordinary quartic
exists, remove it directly by complete splitting. A discarded marked loop
would force a forbidden universal relation on the other mark. Shared
marked endpoints are allowed by the original minimum and remain controlled.

After that step, two-incidence expansions and single-graph Mader splitting
preserve local connectivity five between ordinary vertices and three to
the cubic. The original bag credits pay for the entire normalization,
which returns a graph strictly smaller than the original $`T`$ minimum.
Thus an initially fully critical seven-support $`P_5`$ is impossible.

This note excludes the initial-critical branch only. A
[separate proper-quotient argument](PROPER-SEVEN-PATH-ELIMINATION.md)
now completes the exclusion of a strictly smaller normalized entry.
The earlier route from an arbitrary original three-corner core to such
an entry remains conditional; no ordinary-order bound is claimed.

## 1. Source data and the original target class

Let $`K_0`$ be least in the
[normalized class](LEAST-NORMALIZED-CRITICAL-REBUILD.md#1-minimum-and-exact-auxiliary-data),
and assume its initial seven-support cubic-path closure $`J`$ is fully
partition-critical. The [quartic-aware cap choice](SEVEN-SUPPORT-PATH-CHOICE.md)
gives a loopless graph $`D`$ with cubic $`c`$, two distinct ordinary
marks $`g,h`$ with four distinct endpoints, and precisely the normalized
three-corner response. Every other degree is at least five, except for a
possible unique quartic $`q`$. The only cuts of size at most four are
the $`c`$-star and possibly the $`q`$-star.

Saturation makes every old closure degree equal to its original
$`K_0`$-preimage cut. Let

```math
C_U=|U|-1+e_{K_0}(U)
   =\frac{7|U|-\delta_{K_0}(U)}2-1,\qquad C=\sum_U C_U,
```

where the sum is over all nonsingleton bags. No deleted marked edge is
internal to a bag. Deleting the old cubic and two marks costs six; the
seven-port cubic tree costs sixteen; its contraction and the two mixed
splits cost ten. Consequently

```math
\mu(Q)=\mu(K_0)-6-C,\qquad
\mu(J)=\mu(Q)+16,\qquad
\mu(D)=\mu(J)-10=\mu(K_0)-C. \tag{NQ5}
```

The [actual original minimum](THREE-CORNER-CORE.md#1-keep-the-three-minimum-classes-separate)
requires one cubic, all other vertices quintic, only the cubic-star
three-cut, no four-cut, and two distinct oriented ordinary edges with
exactly three-corner support. It permits parallel edges and shared marked
endpoints. Its measure satisfies $`\mu(T)\le\mu(H)-40`$, whereas
$`\mu(K_0)\le\mu(T)-1`$.

## 2. Remove the selected quartic, including a possible marked loop

If $`q`$ exists, the cap choice selected it as one of the four mixed-pair
owners. Its unique old tip incidence was consumed by that split, so
$`q`$ has no edge to $`c`$. It has precisely one marked incidence,
say $`g=qa`$, and $`h`$ avoids it.

Among survivors other than $`q`$, ordinary pairs have local edge
connectivity at least five, and pairs involving $`c`$ at least three.
The exceptional $`q`$-star separates no survivors. Complete Mader
splitting at the even degree-four tip preserves these requirements.
The precise theorem and its iterative hypotheses are recalled in
Section 4.

The pair containing $`g`$ produces a wire $`ab`$, whose other owner
$`b`$ is ordinary because $`q`$ has no cubic neighbor. Transfer the
mark with the orientation determined by its two-edge inverse path.
The other mark remains a distinct edge object, even if parallel to the
new wire. Remove loops with their histories. The result has no four-cut,
only the cubic-star three-cut, all ordinary cut degrees at least five,
and measure at most $`\mu(D)-3`$.

The marked wire cannot be a discarded loop. Otherwise take the loopless
result $`L`$. It is flowable by $`H`$-minimality: mark $`c`$ and any
other vertex. Every $`L`$ flow lifts, and the deleted marked loop may be
assigned either nonzero value independently of $`h`$ and the cubic
phase. If a flow had $`h=-b_c`$, choose the loop to make the lifted
$`g=-b_c`$, contradicting the forbidden corner in $`D`$. Hence every
$`L`$ flow would satisfy $`h=+b_c`$. The
[saved one-cubic phase/edge converter](TWO-WIRE-RESPONSE-NORMALIZATION.md#3-the-two-five-unit-converters-with-nonstar-three-cuts)
gives a nonflow $`H`$-candidate at measure $`\mu(L)+5<\mu(H)`$,
a contradiction.

Thus retain two distinct ordinary nonloop marks, possibly sharing one
or both endpoints. Every flow still lifts to $`D`$ with its oriented
marked values and cubic phase. If $`q`$ was absent, start with $`D`$
itself instead.

## 3. Expansions preserve the small-cut invariant

At each completed checkpoint maintain one cubic $`c`$, all ordinary
degrees at least five, and no cut of size at most four other than the
cubic star. The two marks remain distinct, ordinary and nonloop; shared
owners are permitted.

This cut condition is equivalent to local connectivity at least five
between every two ordinary vertices and at least three from $`c`$ to
each ordinary vertex. A cut separating ordinary vertices is at least
five; the only nonempty shore with no ordinary vertex is $`\{c\}`$.
At least two distinct ordinary marked owners survive every complete
removal.

For an ordinary vertex $`s`$ to be processed, move two incidences to a
fresh vertex $`w`$ and join $`w,s`$ by three parallel connectors.
At a marked endpoint move all its marked incidences: either its one
mark and another incidence, or both marks together. At an unmarked
vertex choose the two incidences not both incident with $`c`$. This
is possible in the high odd degrees where the expansion is used,
since $`c`$ has degree three. A pair containing a mark has at most
one cubic incidence automatically.

The new $`w`$ is quintic; the old remainder has degree $`\deg(s)+1`$.
All other degrees are unchanged. The operation costs four in measure.
For a mixed shore containing $`w`$ but not $`s`$, let $`U`$ be
its old vertices other than $`s`$, and let $`t`$ count moved
incidences whose other ends lie in $`U`$. Its cut is

```math
\delta_{\mathrm{old}}(U)+5-2t,\qquad 0\le t\le2. \tag{NQ1}
```

For $`U=\varnothing`$ this is five. For $`U=\{c\}`$ the choice
gives $`t\le1`$, so the result is at least six. Every other nonempty
old shore omitting $`s`$ has cut at least five, including the extreme
$`U=V_{\mathrm{old}}\setminus\{s\}`$; its mixed cut is at least six.
Unmixed cuts pull back to old cuts. Hence no new cubic, quartic or
nonstar four-cut is created.

Contracting the three connectors sends every expanded flow to an old
flow. All old incidences remain nonzero, and their sums conserve at the
merged vertex. The marked orientations and cubic phase are unchanged.
When both marks move together, their distinct edge objects and ordinary
endpoints are retained, even if the marks are parallel.

## 4. Complete removal needs only ordinary Mader splitting

The primary source is Lau and Yung,
[*Efficient Edge Splitting-Off Algorithms Maintaining All-Pairs Edge-Connectivities*](https://cs.uwaterloo.ca/~lapchi/papers/splitting-off.pdf),
Theorem 1.2 and Section 1.1, printed pages 1185–1186.
It allows arbitrary local requirements. An even tip with no incident
cut edge admits complete splitting preserving them.

Use requirement five for every pair of ordinary survivors and three
for each pair involving $`c`$. The removed tip is unmarked; all
marked owners survive. At the start there is no incident bridge.
During splitting, a bridge at the tip would separate two survivors,
contrary to their preserved connectivity at least three. The only
other possibility is a tip-only shore, which would require remaining
nonloop degree one, impossible along the even sequence.

Only survivor connectivity is required during this block. The temporary
tip may have degree four or two; no $`H`$ or response-restoration
claim is made before complete removal. Delete loops with their histories.
They do not affect survivor cuts. A loop at a quintic would lower its
cut degree below five, while a loop at $`c`$ would lower it below
three. Neither can occur. Old high-degree survivors may lose loops,
but their cut degrees remain at least five and parity is unchanged.

The marked edges cannot be touched by a split at the unmarked tip,
so neither mark becomes a loop during these later operations.
After complete removal the survivor requirements restore the full
small-cut invariant. Every ordinary flow lifts along the paired paths,
with deleted loop values chosen nonzero, preserving both marks and
the cubic phase. Removing an even vertex of degree $`E`$ decreases
measure by $`E/2+1`$, with any additional loop deletion decreasing
it further.

No prescribed marked-edge pairing or compatibility with a particular
witness flow is used.

## 5. Complete normalization blocks and their credits

Remove an unmarked even vertex directly. For an odd vertex of degree
$`d\ge7`$, expand once as in Section 3 and completely remove its
even unmarked remainder of degree $`d+1`$. The new marked owner,
if any, is the permanent quintic $`w`$. The net change is at most

```math
4-\left(\frac{d+1}{2}+1\right)
=\frac{5-d}{2}\le-1. \tag{NQ2}
```

For an even marked endpoint of degree $`d\ge6`$, expand once.
Its unmarked remainder has odd degree $`d+1\ge7`$. Expand that
remainder again, avoiding two cubic incidences, and completely remove
the even remainder of degree $`d+2`$. The net change is at most

```math
8-\left(\frac{d+2}{2}+1\right)=6-\frac d2. \tag{NQ3}
```

A vertex carrying both marks is processed once and moves both to the
same fresh quintic. Fresh quintics cannot later lose loops and are
never processed again. Other surviving degrees do not increase.
Completing each block before starting another therefore terminates
with only quintic ordinary vertices.

Every initial even marked owner is a nonsingleton original bag.
This remains true of an owner newly marked by the direct quartic
split: it is an old $`D`$ vertex, with its original pre-loop degree
$`d_U=\delta_{K_0}(U)`$. Thus

```math
C_U\ge\max\{0,6-d_U/2\}. \tag{NQ4}
```

Credits are assigned to all original nonsingleton bags, not just the
four initial marked owners. A shared owner is charged once. An
intermediate loop deletion lowering an unprocessed even endpoint by
two loses one unit of measure and pays the resulting increase of
at most one in its later positive block cost. A singleton old quintic
cannot lose such a loop. Once an endpoint has been processed, it lies
at a fresh quintic and incurs no further charge.

All other operations are nonincreasing. If $`\rho=0`$ when the
quartic was absent and $`\rho=3`$ when it was removed directly, every
completed checkpoint has measure at most

```math
\mu(D)-\rho+C
=\mu(K_0)-\rho
\le\mu(T)-1. \tag{NQ6}
```

Additional loop losses are already accounted for in this inequality.
A strict decrease relative to $`K_0`$ is not needed to return to
the original, larger $`T`$ minimum.

## 6. Restore the response and contradict the original minimum

At every completed checkpoint the graph is admissible for $`H`$:
mark $`c`$ and any other vertex. It is bridgeless and its only
three-cut is the cubic star. The measure is below $`H`$, so it
has a flow. Every flow lifts to the original $`D`$, so its normalized
support is a nonempty subset of the three allowed corners.

Every proper nonempty subset forces a fixed signed cubic-phase/edge
relation or a fixed ratio between the two marked edges. The saved
[one-cubic converters](TWO-WIRE-RESPONSE-NORMALIZATION.md#3-the-two-five-unit-converters-with-nonstar-three-cuts)
apply to arbitrary ordinary degrees and cost five, well within the
original measure margin. As stated in the
[original support-restoration rule](THREE-CORNER-CORE.md#1-keep-the-three-minimum-classes-separate),
they allow shared ordinary endpoints and parallel marked edges.
Their nonflow outputs contradict $`H`$-minimality. Hence all three
corners occur at each completed checkpoint.

The final graph is loopless, has one cubic and all other vertices
quintic, only the cubic-star three-cut and no four-cut. Its two distinct
ordinary marks have exactly the three-corner response. By NQ6 it is
a strictly smaller candidate in the actual $`T`$ class, a contradiction.

Thus the initial seven-support cubic path cannot already be fully
critical, including when the cap-choice graph has its ordinary quartic.
The initial closure must have a proper infeasible critical quotient.
The [subsequent proper-quotient proof](PROPER-SEVEN-PATH-ELIMINATION.md)
analyzes those placements and source credits separately. Together the
two results exclude the strict normalized class used here, not every
original three-corner core or the full conjecture.

## Written-proof review

The coordinating and independent five-flow reviewers read the complete
actual NQ1–NQ6 proof and independently reopened Lau–Yung Theorem 1.2,
its complete-splitting paragraph and the original minimum and converters.
They passed the expansion-cut invariant, temporary-tip and loop guards,
flow lifting, original bag credits and return to the actual minimum.

The coordinating and three-flow authors then wrote separate direct-quartic
extensions. Both actual versions were read and passed by the other
researcher and by the five-flow reviewer. These reviews included the
free marked-loop value, shared owners, newly marked old-bag credits and
the remaining proper-quotient scope.

The coordinating and independent five-flow reviewers subsequently passed
the complete final saved proof, all three navigation diffs and the exact
local dependency targets. No numerical test, formal verification or
universal order theorem is claimed.
