# The remaining four-cuts form a canonical chain

In the normalized two-pair response graph, every four-cut belongs to one
chain. Each layer between two distinct interfaces is connected, has even
order and has boundary size six or eight. Two interfaces share at most
one physical edge, and the chain has at most four runs with fixed marked
endpoint membership.

These conclusions organize the remaining four-cuts. They do not yet bound
layer orders or justify replacing a layer by another graph.

Use the final graph from the [reconstructed two-wire normalization](TWO-WIRE-RESPONSE-NORMALIZATION.md#11-the-exact-remaining-four-cut-placement).
It is loopless, its unique cubic is $`c`$, all other vertices are quintic,
and its ordinary marks $`g=uv`$, $`h=xy`$ have four distinct endpoints.
Its only three-cut is the cubic star, and

```math
\lambda(K+cu+cv)\ge5,\qquad\lambda(K-g-h+cu)\ge4.
```

It has exactly the normalized marked responses $`(+,+),(+,-),(-,+)`$.
This response assumption is not used again in the cut arguments below.
The saved cut calculation gives, for every four-cut, with $`\alpha`$
indicating separation of $`c,u`$ and $`\beta`$ separation of $`c,v`$,

```math
\alpha=1,\qquad j_g+j_h\le1,\qquad
j_g=\alpha\mathbin{\mathrm{xor}}\beta.
```

## 1. Canonical chain

Orient every four-cut by its shore containing $`u`$ and excluding $`c`$.
Any two such shores $`S,T`$ are nested. Otherwise their two nonempty
differences omit both $`c,u`$. Neither difference can have a cut below
three, a three-cut (the only one is the cubic star or its complement),
or a four-cut (every such cut separates $`c,u`$). Both differences
therefore have cut at least five. Posimodularity gives the contradiction

```math
\begin{aligned}
8&=\delta_K(S)+\delta_K(T)
\\ &=\delta_K(S\setminus T)+\delta_K(T\setminus S)
   +2e_K(S\cap T,V(K)\setminus(S\cup T))\ge10.
\end{aligned}
```

Thus the family, when nonempty, has a unique increasing order
$`S_1\subsetneq\cdots\subsetneq S_m`$. Each shore and its complement
are connected: two components would each have cut at least three,
making their total cut of size four impossible.

## 2. Connected layers of boundary six or eight

For any two distinct chain shores $`S\subsetneq T`$, put
$`L=T\setminus S`$. The exact cut identity is

```math
\delta_K(L)=\delta_K(S)+\delta_K(T)
 -2e_K(S,V(K)\setminus T)=8-2e_K(S,V(K)\setminus T).
```

The nonempty layer $`L`$ omits $`c,u`$, so its cut is at least five by
Section 1. Hence

```math
e_K(S,V(K)\setminus T)\le1,\qquad\delta_K(L)\in\{6,8\}.
```

The layer is connected. Two components would each omit $`c,u`$ and have
cut at least five, forcing a total cut of at least ten. All its vertices
are quintic, so the degree-sum identity makes its order even, in particular
at least two.

Equivalently, any two distinct chain interfaces share at most one physical
edge. An edge crosses a consecutive interval of interfaces; the intervals
of two distinct edges can overlap in at most one interface.

If a marked edge crosses all interfaces in a chain interval, it is the
sole edge permitted to run directly from an earlier shore to the exterior
of a later shore in that interval. Every intervening layer then has cut
six. Without such a common marked edge, a layer may have cut six or eight.

## 3. At most four runs of marked endpoint membership

Along increasing $`u`$-shores, each of $`v,x,y`$ changes membership only
from zero to one. While $`v`$ is outside, $`g`$ crosses, so
$`j_g+j_h\le1`$ forces $`x,y`$ to have identical membership. The only
allowed bit patterns $`(v,x,y)`$ are

```math
000,\quad011,\quad100,\quad101,\quad110,\quad111.
```

This follows directly from the two cut inequalities. A coordinatewise
increasing sequence of distinct allowed patterns has length at most
four: if it uses $`011`$, it has at most three patterns; otherwise,
after $`000`$ it enters $`100`$ and has at most two further individual
endpoint entries. Thus the chain has at most four maximal runs with
fixed memberships of all marked endpoints. A run crossed by $`g`$
occurs before $`v`$ enters; a run crossed by $`h`$, if present, occurs
after $`v`$ enters.

## 4. What a replacement must still preserve

This is a canonical decomposition into connected layers, not a bound on
their number or order. The layers are shores of the normalized graph.
The [original-six-shore extension](ORIGINAL-SIX-SHORE-EXTENSION.md) does
not apply without an actual pullback to an original $`T`$ shore.

A repeated boundary support alone does not justify deletion. A replacement
must preserve the full charged and marked support, repeated port owners,
protected labels and both augmented connectivity conditions. The finite
relation on the six balanced nonzero four-port states is a possible
interface object; it is not by itself a bounded-core theorem. The subsequent
[exact prefix replacement](FOUR-CUT-CHAIN-PUMPING.md) supplies the marked and
cut profiles needed for a strict splice, bounding the number of interfaces
while leaving their layer orders open.

## Written-proof review

On November 30, 2026, the coordinating researcher and the independent
five-flow researcher passed the complete actual scratch proof, including
connected layers, interface overlap, quintic parity and the four-run scope.
Both reviewers also passed the exact saved file, README and local
navigation. Scoped Markdown and whitespace checks passed. No numerical
test, formal verification or finite-order bound is claimed.
