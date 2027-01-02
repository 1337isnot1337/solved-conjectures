# Paired middle vertices have exact two-splice responses

**Partial research (2026-11-30).** Degree-two vertices in the complete
negative interface can occur in opposite-colour pairs in the middle region.
Their negative-shore memberships agree. Each of the two cross splices
preserves the same corrected unit-defect allocation. Their negative
families share exactly the projected old family and have disjoint additional
sectors, described below.

These are statements about a shared witness and its cut responses.
**They do not supply a common zero-divergence boundary tuple or a smaller
nonflow graph.** The nonpaired region and ordinary order remain uncontrolled.

## 1. Opposite-colour third neighbors form middle pairs

Use the bisection $`A`$, negative family $`\mathcal B(A)`$, extremal regions
$`R,W`$ and physical interface $`J_A`$ from the
[global interface proof](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#1-the-complete-physical-interface-has-maximum-degree-two).
Let $`L`$ be the vertices of degree two in $`J_A`$. Endpoints of an edge
outside $`J_A`$ have identical membership in every negative shore.

Let selected $`v\in L`$ have unselected third neighbor $`w`$. The edge
$`vw`$ is outside $`J_A`$. Intersect negative witnesses for the two
$`J_A`$ edges at $`v`$. The resulting negative shore $`S`$ contains
$`v,w`$ and excludes the other neighbors of $`v`$; thus $`v`$ is a leaf
of $`G[S]`$.

Let $`U`$ be the monochromatic unselected component containing $`w`$.
It and all its neighbors lie in $`S`$: an unselected vertex inside a
negative shore has no edge leaving it. Put $`s=|U|`$ and $`e=e_G(U)`$.
There is exactly one edge from $`v`$ to $`U`$ and none from $`v`$ to
$`S\setminus(U\cup\{v\})`$. Direct subtraction gives

```math
\sigma_A(S\setminus(U\cup\{v\}))=2s-3e-3\le-s. \tag{MI1}
```

Here $`e\ge s-1`$ by connectedness. The unit bound excludes $`s\ge2`$,
so $`U=\{w\}`$ and $`S\setminus\{v,w\}`$ is negative. It cannot be
empty, since its residual is $`-1`$. Both other neighbors of $`w`$
are selected and remain in this shore, so its two other edges belong to
$`J_A`$. Therefore $`w\in L`$, with the same unique non-interface edge
$`vw`$.

The pair lies in $`W\setminus R`$: one negative shore contains both
vertices and another omits both. Their memberships agree in every negative
shore. Complement symmetry gives the same result starting at an unselected
vertex of $`L`$.

## 2. No monochromatic third edge joins two degree-two vertices

Suppose selected $`v,w\in L`$ are adjacent outside $`J_A`$. Intersect
witnesses for all four of their interface incidences. Since their negative
memberships agree, the resulting negative shore contains their isolated
two-vertex edge component. Deleting it gives residual

```math
-1-4+3=-2,
```

which is impossible. For two unselected vertices, union the four witness
shores and add the pair: the new residual is $`-1+14-3\cdot5=-2`$.

Consequently $`G[L]`$ is bipartite in the old colouring. Its non-interface
edges form a matching of opposite-colour middle pairs. Every non-interface
edge from $`L`$ to its complement is monochromatic. These statements do
not concern interface edges at the ends of its paths.

Contract those opposite-colour pairs, retain the interface edges and their
degree-one endpoints, and orient each edge from unselected to selected.
The result is a DAG: the number of negative shores containing a vertex
is equal across a contracted pair and strictly increases along every
oriented interface edge. Each paired node has two entering and two leaving
arcs. The unpaired degree-two vertices are sources or sinks of charge two;
degree-one endpoints have charge one. Integral conservation decomposes the
arc multiset into directed source–sink paths.

The number of sources and sinks is not bounded. This explains why the
[extremal-region leaf argument](BOUNDED-SUPPORT-PATHS.md#4-leaves-of-the-negative-regions-have-same-colour-neighbors)
does not extend to all middle vertices; it supplies no width or order bound.

## 3. The two actual cross splices retain one allocation

Take one such pair, now called $`u,v`$, with $`u`$ selected and $`v`$
unselected. Write $`a_1,a_2`$ for the other neighbors of $`u`$ and
$`c_1,c_2`$ for those of $`v`$. The $`a_i`$ are unselected and the
$`c_j`$ selected. All four legs belong to $`J_A`$.

The original graph is simple and has girth at least twelve. Simplicity
separates each pair of neighbors, and absence of triangles excludes a
common neighbor of $`u,v`$. Thus all four ports have distinct owners.
An existing edge $`a_i c_j`$ would form a four-cycle through $`u,v`$,
so no added cross edge is a loop, a duplicate or an existing edge.
Put

```math
H=G-\{u,v\},\qquad
K_\pi=H+\{a_1c_{\pi(1)},a_2c_{\pi(2)}\},
```

where $`\pi`$ ranges over the two permutations of $`\{1,2\}`$.
The [saved cross-smoothing theorem](PLATEAU-COMPONENTS.md#cross-smoothing-gives-a-smaller-rigid-exact-five-graph)
gives connected simple cubic graphs of girth at least $`g(G)-2`$, with
at least one cyclically five-connected resolution. Its separate pure
four-port proposition supplies zero-divergence flows on both resolutions
in the actual minimum setting. Neither statement supplies a common
boundary tuple.

Choose the [corrected allocation](MIDDLE-REGION-RESIDUAL-EXCHANGE.md#1-a-corrected-integral-allocation)
with poles $`p\in R,q\in V\setminus W`$. They avoid $`u,v`$. All
four legs have allocation zero at $`u`$ or three at $`v`$; their outside
allocations are three at the $`a_i`$ and zero at the $`c_j`$. The internal
edge has allocations two at $`u`$ and one at $`v`$.

Restrict $`A`$ to $`V(H)`$, obtaining a bisection $`A_0`$. On each new
edge assign allocation three at $`a_i`$ and zero at $`c_{\pi(i)}`$.
All surviving totals remain unchanged. In both resolutions,

```math
\mathop{\mathrm{total}}_{x_\pi}
=d_{A_0}+\mathbf1_p-\mathbf1_q,
\qquad \sigma_\pi(T)\ge-1\quad\text{for every }T\subseteq V(H).
\tag{PS1}
```

This uses the same physical poles and retained-edge values. It does not
require applying minimality to either splice.

## 4. The complete common and exceptional negative sectors

For $`T\subseteq V(H)`$, put

```math
r=|\{a_1,a_2\}\cap T|,\qquad
s=|\{c_1,c_2\}\cap T|,
```

and let $`m_\pi`$ count added edges entirely inside $`T`$. Write
$`\sigma_G`$ for the old residual, including on these shores. Then

```math
\begin{aligned}
\sigma_\pi(T)&=\sigma_G(T)-3m_\pi,
\\ \sigma_G(T\cup\{u,v\})&=\sigma_G(T)+6-3(r+s).
\end{aligned} \tag{PS2}
```

Let $`\mathcal P`$ be the set of projections $`S\setminus\{u,v\}`$
of old negative shores, without multiplicities. Each old negative contains
both paired vertices or neither. If it contains neither, then $`r=0`$:
an unselected $`a_i`$ inside would force $`u`$ inside. Thus $`m_\pi=0`$
and its projection stays negative. If it contains both, its projection has
$`s=2`$, because all neighbors of the unselected $`v`$ were inside.
Now $`m_\pi=r`$ and PS2 again gives a negative projection. Hence

```math
\mathcal P\subseteq\mathcal B(K_\pi,A_0)\quad\text{for both }\pi.
\tag{PS3}
```

Conversely, a negative shore $`T`$ in a splice has zero corrected boundary
allocation. It cannot have an added edge's unselected $`a_i`$ endpoint
inside and its selected $`c_{\pi(i)}`$ endpoint outside. Therefore
$`m_\pi=r\le s`$. If $`r=0`$, then $`\sigma_G(T)=-1`$ and
$`T\in\mathcal P`$. If $`s=2`$, then
$`\sigma_G(T\cup\{u,v\})=-1`$, also giving membership in
$`\mathcal P`$. The only remaining case is

```math
r=s=m_\pi=1,\qquad \sigma_G(T)=2. \tag{PS4}
```

Conversely PS4 implies $`\sigma_\pi(T)=-1`$. Both old lifts have
residual two, so it is not a projection of an old negative. Let
$`\mathcal E_\pi`$ denote precisely PS4. The exact response is

```math
\begin{gathered}
\mathcal B(K_\pi,A_0)=\mathcal P\mathbin{\dot\cup}\mathcal E_\pi,
\\ \mathcal E_{\mathrm{id}}\cap\mathcal E_{(12)}=\varnothing,
\\ \mathcal B(K_{\mathrm{id}},A_0)\cap\mathcal B(K_{(12)},A_0)
=\mathcal P.
\end{gathered} \tag{PS5}
```

A shore containing exactly one $`a_i`$ and one $`c_j`$ has a whole
added edge in exactly one resolution, proving disjointness. The common
family $`\mathcal P`$ is nonempty. Thus the inherited bisection is not
itself feasible on either splice, despite those graphs being flowable.

The double fibres of the projection are exactly

```math
r=0,\qquad s=2,\qquad \sigma_G(T)=-1. \tag{PS6}
```

Both $`T`$ and $`T\cup\{u,v\}`$ are then old negative. Section 1's
leaf deletion supplies at least one such fibre. If $`\mathcal D`$
is this family, then

```math
|\mathcal B(A)|=|\mathcal P|+|\mathcal D|,
\qquad
|\mathcal B(K_\pi,A_0)|
=|\mathcal B(A)|-|\mathcal D|+|\mathcal E_\pi|. \tag{PS7}
```

No bound on either exceptional-family count follows from these identities.

## 5. The unresolved flow response is distinct

Use boundary values directed outward from the deleted pair. A nonzero
balanced tuple $`(\alpha_1,\alpha_2,\gamma_1,\gamma_2)`$ extends through
$`u-v`$ exactly when $`\alpha_1+\alpha_2\ne0`$. One cross wiring imposes
$`\gamma_1=-\alpha_1,\gamma_2=-\alpha_2`$; the other imposes
$`\gamma_2=-\alpha_1,\gamma_1=-\alpha_2`$. A tuple satisfying both has
$`\alpha_1=\alpha_2\ne0`$ and extends through the pair. In an actual
minimum counterexample no zero-divergence exterior flow can have this tuple.

The corrected witness does have a common tuple for both wirings:
$`(2,2,-2,-2)`$. It retains nonzero divergences at the poles $`p,q`$.
This charged response cannot be substituted for the zero-divergence sector.
The saved pure four-port obstruction is consistent with PS1–PS7.

Identical negative profiles therefore supply a response closed under the
unit-defect bound and the exact family decomposition above. They do not
give a response-preserving cubic replacement, a finite core, or a comparison
of the smaller graphs with the minimum of $`|\mathcal B(A)|`$ on the fixed
original graph. A simultaneous flow argument controlling the exceptional
sectors or removing the pole divergences remains necessary.

A separate [paired-patch replacement theorem](PAIRED-PATCH-RESPONSE-BOUND.md)
uses the two-in/two-out DAG structure to bound an entire paired patch in
terms of its boundary size. It preserves full flow support and low cuts
through a literal shorter-prefix splice. The nonpaired remainder remains
unbounded.

## Written-proof review

On November 30, 2026, the coordinating researcher and independent three-flow
researcher passed the complete actual middle-pair and PS1–PS7 drafts. They
checked the leaf subtraction, paired profiles and DAG, exact girth guards,
shared allocation, both residual identities, the disjoint exceptional
sectors, double fibres and charged-versus-zero-divergence distinction.
The saved cross-smoothing dependency was reread. Both reviewers also
passed the complete saved proof and its navigation on November 30, 2026.
No graph enumeration, numerical test or formal verification is claimed.
