# Full-support patches with one protected endpoint have bounded representatives

A full-support patch containing one marked endpoint can be replaced by
one quintic for odd boundary size, or two quintics for even boundary size.
The replacement preserves the normalized response class and gives an
exact measure decrease when the patch exceeds that representative order.
In a least member, every such five-shore is a singleton, and every such
six-shore avoiding the low anchor has order two.

This extends the [terminal-free arbitrary-boundary reduction](FULL-SUPPORT-PATCH-REDUCTION.md).
It does not prove full support for an arbitrary large patch, handle a
patch with several protected endpoints, or bound the whole core.

## 1. Input and exact measure losses

Let $`K\in\mathcal N`$ have $`\mu(K)\le\mu(T)-1`$, with the
[usual marked data and two auxiliaries](TERMINAL-FREE-SHORE-CLEANUP.md#1-the-invariant-at-completed-stages).
Let $`A`$ omit the cubic $`c`$ and contain exactly one of $`u,v,x,y`$.
Suppose every balanced nonzero $`\mathbf F_3`$ tuple on its individual
boundary incidences extends through $`K[A]`$. Put

```math
a=|A|,\qquad D=\delta_K(A),\qquad m(A)=|A|+|E(K[A])|.
```

The marked edge at that endpoint crosses $`A`$. There is no internal
marked edge. There is a member of $`\mathcal N`$ with the full
three-corner response and, before any final phase localization, measure
loss

```math
\begin{cases}
\dfrac72(a-1),&D\text{ odd},
\\[2pt]\dfrac72(a-2),&D\text{ even}.
\end{cases}\tag{OP1}
```

Both losses are nonnegative, and at least seven when the patch exceeds
the representative order. Consequently a least member has no such
full-support patch of odd order above one or even order above two.

Contract $`A`$ to $`s`$, discard its internal loops, and move the unique
marked endpoint and its incident temporary $`cu`$ or $`cv`$ edge to $`s`$.
Full support makes the marked response identical in both directions.
Every ordinary or auxiliary cut pulls back. The contraction loss is

```math
m(A)-1=\frac{7a-D-2}{2}.\tag{OP2}
```

The parity of $`D`$ equals that of $`a`$. If the endpoint is $`u`$,
then $`D\ge4`$; otherwise $`D\ge5`$, since every four-cut separates
$`c,u`$. Thus odd $`D\ge5`$ and even $`D\ge4`$.

## 2. A complete splitting block retains the endpoint

If $`D=5`$, contraction already returns a member of $`\mathcal N`$.
It has the original degree pattern, only the cubic-star three-cut and
both strong auxiliary bounds. Equation OP2 proves OP1 directly.

For $`D\ge6`$, detach the marked edge and one other old incidence onto
a new vertex $`w`$. Move any incident temporary edge with that endpoint.
Join $`w`$ to the remainder $`s'`$ by three parallel connectors.
The new vertex $`w`$ is quintic. The high/low detached counts are

```math
(3,2)\text{ at }u,\qquad
(3,1)\text{ at }v,\qquad
(2,1)\text{ at }x\text{ or }y.\tag{OP3}
```

The old high/low degrees at $`s`$ were respectively
$`(D+1,D)`$, $`(D+1,D-1)`$ and $`(D,D-1)`$.
Therefore the remainder has the same degree $`D+1`$ in both auxiliaries,
and all three differing labelled edges avoid it.

A mixed shore containing $`w`$ and excluding $`s'`$, with old survivor
part $`U`$, has cut

```math
\delta_{\rm old}(U)+a_i+3-2h_i,
\qquad0\le h_i\le a_i.\tag{OP4}
```

For nonempty proper $`U`$ this is at least the old high cut, and at
least the old low cut plus one. Extreme shores give high degree five or
six at $`w`$, low degree four or five there, and common degree $`D+1`$
at $`s'`$. Unmixed cuts pull back. Both strong bounds survive.
All expanded flows contract back, and three nonzero connector values
realize every required sum, so expansion itself preserves full response.

If $`D\ge7`$ is odd, remove the even remainder completely by
[nested five/four splitting](TWO-WIRE-RESPONSE-NORMALIZATION.md#7-complete-nested-54-splitting-with-a-bounded-edge-difference).
The net cost relative to the contracted graph is

```math
4-\left(\frac{D+1}{2}+1\right)=\frac{5-D}{2}.\tag{OP5}
```

If $`D\ge6`$ is even, the remainder has odd degree $`D+1`$.
Expand this unmarked tip once more, detaching two incidences onto a
quintic $`w_2`$ and adding three connectors. The new remainder has
common even degree $`D+2`$ and can be removed completely. The cost is

```math
8-\left(\frac{D+2}{2}+1\right)=6-\frac D2.\tag{OP6}
```

This second expansion has detached counts $`(2,2)`$, so OP4 again
preserves both auxiliaries. Complete the entire even-tip block before
any original-minimum or response test. Every other vertex has total
high-auxiliary degree five or six, including the retained quintics and
the cubic with its temporary edges. A new loop would lower its cut
degree below five, contrary to preserved survivor connectivity. The five
distinct designated survivors remain, so this guard is not vacuous.
All output degrees are exact.

The only possible degree-four endpoint is $`u`$: at $`v,x,y`$ the low
cut would be three. At $`u`$ the same detach-two expansion directly gives
two quintics, at cost four. Its high degrees are six and five, and its low
degrees five and five. Thus OP6 holds for $`D=4`$ without a split.

Combining OP2 with OP5 or OP6 gives OP1. The completed output has
$`|V(K)|-a+1`$ or $`|V(K)|-a+2`$ vertices, exactly one cubic and
quintics elsewhere. Its measure is no larger than $`\mu(K)`$.
The [anchored restoration](TWO-WIRE-RESPONSE-NORMALIZATION.md#4-no-proper-subset-of-the-three-corners-survives)
and [phase localization](TWO-WIRE-RESPONSE-NORMALIZATION.md#6-exact-response-preserving-three-cut-localization)
therefore apply at the completed checkpoint with the saved margin.
They recover all three corners and the sole cubic-star three-cut.
The [strong auxiliary pullback](TWO-WIRE-RESPONSE-NORMALIZATION.md#10-response-localization-retains-the-stronger-auxiliaries)
retains both cut bounds and the four marked endpoints. Localization only
decreases measure. No intermediate restoration call was required.

## 3. Every one-endpoint five-shore has full support

Let $`A`$ omit $`c`$, contain exactly one marked endpoint, and have
cut five. Every nonempty proper subshore has cut at least four: neither
the cubic star nor its complement can be contained in $`A`$.

For any balanced five-port type, close $`A`$ by the
[three-cubic path cap](LOW-CUT-STRUCTURE.md#5-a-five-cut-shore-without-a-cubic-is-a-singleton).
A mixed cut, complemented to contain one cap vertex, has size

```math
\delta_K(U)+3-2h\ge4+3-4=3.
```

Every such three-cut separates cap marks. The empty and full old-shore
cases give a cap star or a cut at least four; unmixed proper old cuts
have size at least four. The cap graph is connected and bridgeless and
is admissible for the original $`H`$ minimum with its three cap marks.

The complementary five-shore $`B`$ is connected, since two components
would each contribute at least three cut incidences. It contains at least
four designated vertices, so $`m(B)\ge7`$. The cap measure is

```math
m(A)+10=\mu(K)+5-m(B)\le\mu(K)-2<\mu(H).
```

Thus all five types extend, in both signs. OP1 strictly reduces every
nonsingleton such shore. In a least member of $`\mathcal N`$, every
five-shore omitting $`c`$ and containing at most one marked endpoint is
a singleton; the zero-endpoint case is the saved terminal-free theorem.

## 4. One-endpoint six-shores away from the low anchor have order two

Let $`K`$ be least in $`\mathcal N`$. Suppose $`A`$ omits $`c,u`$,
contains exactly one of $`v,x,y`$, and has cut six. Every nonempty
subshore has cut at least five, and Section 3 makes every five-subshore
a singleton. Singleton preimages therefore have threshold five and
nonsingleton preimages threshold at least six.

These are precisely the preimage hypotheses for the full-support part
of the [six-incidence proof](TERMINAL-FREE-SHORE-CLEANUP.md#3-six-incidences-force-a-connected-four-cubic-closure).
For completeness, $`K[A]`$ is connected and bridgeless: two component
cuts would sum to at least ten, and two sides of an internal bridge would
have cut sum $`6+2<10`$.

For any missing balanced six-tuple, criticalize its boundary problem
while retaining the six individual labels. The saved proof uses exactly
the five/six preimage thresholds, full boundary criticality and the
measure margin. It does not inspect whether an exterior leg is marked
in the ambient graph. Its zero/two-support exclusions and six-incidence
charge force parameters $`a=0,b=6`$ in that proof's notation. The cubic
closure has four connected tree cubics, ordinary degrees at least five
and at least six old vertices. The exact connected-four-cubic argument
then contradicts the original minima.

The complement contains at least four designated vertices and has
positive measure. The precise budget is

```math
\mu(Q)\le\mu(K)-m(B)-6,\qquad
\mu(J)=\mu(Q)+13\le\mu(K)+6\le\mu(T)+5,
```

within the saved proof's margin. Hence every balanced nonzero six-tuple
extends. OP1 yields $`|A|\le2`$ in the least member. Quintic parity
makes its positive order even, so $`|A|=2`$. The two vertices have
exactly two internal edges, from $`10-2e=6`$.

In the [six-support four-interface representative](SIX-SUPPORT-BUNDLE.md#4-at-most-four-interfaces-in-the-entire-chain),
this applies to any layer containing exactly one of $`v,x,y`$.
Only a layer containing at least two of those endpoints can still have
unbounded order by these arguments. Neither endpiece is bounded, and no
full-support assertion for multiple-endpoint patches is made.

## Written-proof review

The coordinating and independent five-flow researchers read and passed
the complete actual four-section proof. They reread the arbitrary-boundary
reduction and six-incidence dependency, checking common remainder stars,
both parity costs including the quartic case, loop guards, completed-stage
restoration, the one-endpoint cap and exact preimage thresholds. Both then
read and passed the complete saved proof, README summary and dependency
navigation. No numerical experiment,
formal verification or universal core bound is claimed.
