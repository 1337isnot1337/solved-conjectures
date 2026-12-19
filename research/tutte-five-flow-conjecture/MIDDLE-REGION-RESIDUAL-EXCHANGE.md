# Residual paths group colour exchanges through the middle region

**Partial research (2026-11-30).** A residual path between the common
negative core and its exterior produces another unit-defect bisection,
even when the path enters the middle region. The colour changes form a
matching along the path. Exact formulas track every old and new negative
shore and the change in monochromatic edges. If no such path exists,
its blocking cut avoids every negative-cut interface.

This uses ordinary modular residual augmentation and the saved integral
allocation criterion. The additional conclusion tracks the whole bisection
and its cut families. **Neither existence of an improving path nor a bound
on the remaining core is proved.**

## 1. A corrected integral allocation

Let $`G`$ be the original simple cubic minimum counterexample to a
nowhere-zero 5-flow. For a bisection $`A`$, write

```math
\sigma_A(S)=7|S|-5|A\cap S|-3e_G(S),\qquad
d_A(v)=\begin{cases}2,&v\in A,\\7,&v\notin A.\end{cases}
```

Assume $`\sigma_A\ge-1`$ on every shore. Use the
[saved negative family](ONE-UNIT-CUT-OBSTRUCTION.md#2-all-negative-shores-uncross-at-once)
$`\mathcal B`$ and its extremal regions
$`R=\bigcap\mathcal B`$, $`W=\bigcup\mathcal B`$,
$`C=V(G)\setminus W`$. Choose a selected $`p\in R`$ and an
unselected $`q\in C`$. Boundary vertices of $`R,C`$ supply such choices.
Every negative shore contains $`p`$ and omits $`q`$.

For every shore $`S`$,

```math
\sigma_A(S)+\mathbf1[p\in S]-\mathbf1[q\in S]\ge0.       \tag{MP1}
```

The extra case is $`q\in S,p\notin S`$. Uncross $`S`$ with negative
$`R`$. Their intersection omits $`p`$ and their union contains $`q`$;
neither is negative. The graphic submodular identity gives
$`\sigma_A(S)\ge1`$. In all other cases the unit bound and the
location of negative shores suffice.

The [integral allocation criterion](ONE-UNIT-CUT-OBSTRUCTION.md#4-the-allocation-defect-and-the-missing-augmentation)
therefore supplies incidence values with

```math
\begin{gathered}
x(e,v)\in\{0,1,2,3\},\qquad x(e,u)+x(e,v)=3,\quad e=uv,
\\ \sum_{e\ni v}x(e,v)=d_A(v)+\mathbf1[v=p]-\mathbf1[v=q].
\end{gathered}                                                     \tag{MP2}
```

For completeness, send three integral units from each edge node to its
two endpoint nodes with those prescribed demands. The cut conditions are
MP1 and the total equality. Integral max flow gives MP2; no additional
integrality theorem is assumed.

Define the outward odd representative

```math
f(e,v)=2x(e,v)-3\in\{-3,-1,1,3\}.
```

The two representatives on an edge sum to zero. Ordinary vertex
divergences are $`-5`$ on $`A`$ and $`5`$ outside $`A`$; those at
$`p,q`$ are $`-3,3`$. For an old negative shore, the MP2 boundary
allocation sum is zero. Thus every boundary edge has allocation zero
at its inside endpoint, and outward representative $`-3`$.

## 2. A path through arbitrary regions preserves the unit bound

Let $`D_+`$ have an arc $`u\to v`$ on an edge precisely when
$`f(e,u)\ne-1`$. This is the ordinary residual graph for adding one
modulo five. Take any vertex-simple directed path $`\mathcal P`$
from $`p`$ to $`q`$. Add one along its directed edges modulo five,
then take the unique representatives in $`\{-3,-1,1,3\}`$.
Every current remains nonzero.

The allocation change at the tail of a traversed edge is

```math
\begin{cases}
+3,&\text{if the old outward }f=-3\text{, so }x=0,
\\ -2,&\text{if the old outward }f=1\text{ or }3\text{, so }x=2\text{ or }3.
\end{cases}                                                       \tag{MP3}
```

The head changes by the opposite amount. At an internal vertex the
total changes by zero or $`\pm5`$. Its new total lies between zero
and nine and is congruent to two modulo five, so it is again two or
seven. At $`p`$ the new total is one or six; at $`q`$ it is three or
eight. Hence a new bisection $`A'`$ satisfies

```math
\begin{aligned}
\sum_{e\ni v}x'(e,v)&=d_{A'}(v)-\mathbf1[v=p]+\mathbf1[v=q],
\\ \sigma_{A'}(S)&\ge\mathbf1[p\in S]-\mathbf1[q\in S]\ge-1.
\end{aligned}                                                     \tag{MP4}
```

The size of $`A'`$ follows from the total sum: the two corrections
cancel and $`\sum_v d_{A'}(v)=3|E(G)|`$. This closure does not require
every path edge to be bichromatic or every path vertex to change colour.
It also does not require the new bisection to be edge-supported.

The colour changes have an exact description. Let $`M`$ consist of
the path edges whose old outward representative along the path is
$`-3`$. These form a matching. Two consecutive such edges would give
outward values $`3,-3`$ at an ordinary internal vertex, forcing its
third value to equal its divergence $`\pm5`$, which is impossible.

Every edge of $`M`$ runs from an old selected vertex to an old
unselected vertex. An ordinary total-seven vertex cannot have an
allocation-zero incidence, and an ordinary total-two vertex cannot
have an allocation-three incidence. The endpoints $`p,q`$ already
have the required colours.

MP3 switches a vertex's colour exactly when it is an endpoint of an
edge of $`M`$. Writing its tail and head sets as $`P_M,Q_M`$ gives

```math
A'=(A\setminus P_M)\cup Q_M.                              \tag{MP5}
```

All other path vertices retain their colours. These unchanged segments
can enter $`W\setminus R`$ and connect several separate swaps. The
next calculation also proves that $`M`$ is nonempty.

## 3. Every old and new negative shore is tracked

For an old negative shore $`S`$, let $`r_S`$ count the path's entries
into $`S`$. It exits $`r_S+1`$ times. The old outward boundary value
is always $`-3`$. On an exit the new allocation into $`S`$ is three;
on an entry it is two. Other boundary allocations remain zero. Therefore

```math
\sigma_{A'}(S)=5r_S+4.                                    \tag{MP6}
```

Every old negative shore is repaired. Each of its cuts is crossed
outward by at least one edge of $`M`$ and inward by none. If
$`|M|=1`$, its tail belongs to $`R`$ and its head to $`C`$:
this is exactly the [single supporting-edge exchange](COLOUR-CHANGING-CORE-EXCHANGE.md).

Conversely, a new negative shore $`T`$ contains $`q`$ and omits
$`p`$, by MP4. Its updated boundary allocation is zero. If $`j_T`$
counts the path's exits from $`T`$, there are $`j_T+1`$ entries.
Reversing MP3 gives old allocation three on entries, two on exits,
and zero on untouched boundary edges. Thus

```math
\sigma_A(T)=5j_T+4.                                      \tag{MP7}
```

For **every** old negative $`S`$ and new negative $`T`$, each edge
between $`S\setminus T`$ and $`T\setminus S`$ lies on the path and
is traversed from the former to the latter. Indeed its old allocation
at the $`S`$ endpoint is zero, and its new allocation at the $`T`$
endpoint is zero. The edge total three forces a transfer of three
from $`T`$ to $`S`$, realized only by that directed MP3 transition.
This difference cut is consequently contained in $`M`$.

If $`c_{S,T}`$ counts those edges, uncrossing gives

```math
\sigma_A(S\cap T)+\sigma_A(S\cup T)=5j_T+3-3c_{S,T}.       \tag{MP8}
```

Both terms on the left are nonnegative: the intersection omits $`p`$
and the union contains $`q`$. The old sole-edge, zero-barrier identity
is the special case $`j_T=0,c_{S,T}=1`$. Neither equality is assumed
for a general path through the middle region.

## 4. The exact global potential test

Now minimize the total monochromatic edge count over **all** unit-defect
bisections, as in [the bounded-support-path theorem](BOUNDED-SUPPORT-PATHS.md#1-minimize-over-all-unit-defect-bisections).
For any path above, put $`X=V(M)`$, $`t=|M|`$, and
$`h_X=e_G(X)-t`$. This counts all induced edges other than $`M`$.
Let $`b_X`$ count monochromatic edges crossing $`\delta_G(X)`$.
Then

```math
\begin{aligned}
|\delta_G(X)|&=4t-2h_X,
\\ m(A')-m(A)&=4t-2(h_X+b_X),
\\ h_X+b_X&\le2t.
\end{aligned}                                                     \tag{MP9}
```

The last line follows from MP4 and the optimization domain. A residual
path violating it would contradict minimality. Every chord is counted,
including bichromatic chords. Unchanged path vertices are not in $`X`$.
For the earlier alternating support path, its $`t-1`$ links between
matching edges reduce MP9 to the saved AP3 inequality.

This supplies a nonlocal competitor and an exact cost test. It does
not prove that a suitable path exists or has negative cost.

## 5. The alternative when no residual path exists

If $`q`$ is not reachable from $`p`$ in $`D_+`$, let $`Z`$ be
the reachable shore. Every outward boundary representative is $`-1`$,
so every inside boundary allocation is one. Since $`p\in Z,q\notin Z`$,

```math
\begin{aligned}
\sigma_A(Z)&=\delta_G(Z)-1,
\\ \delta_G(Z)&=5(2|A\cap Z|-|Z|)-2\equiv3\pmod5.
\end{aligned}                                                     \tag{MP10}
```

For every old negative shore $`S`$, the cuts $`\delta_G(Z)`$
and $`\delta_G(S)`$ are disjoint: a shared edge would need
outward value $`-1`$ and either $`-3`$ or $`3`$. Equivalently,
the two endpoints of every edge of $`\delta_G(Z)`$ have the same
membership in every old negative shore. The barrier cuts inside the
regions distinguished by that family, rather than across its interfaces.

If $`p`$ is chosen on the boundary of $`R`$ and $`q`$ on the
boundary of $`C`$, a three-cut $`Z`$ is impossible. In the original
minimum graph, every three-cut is a vertex star. If $`Z=\{p\}`$,
all $`p`$ incidences would have allocation one, contradicting its
allocation-zero incidence across $`\delta_G(R)`$. If
$`Z=V(G)\setminus\{q\}`$, all $`q`$ incidences would have
allocation two, contradicting its allocation-three incidence across
$`\delta_G(W)`$. With these boundary endpoint choices,

```math
\delta_G(Z)\ge8.                                         \tag{MP11}
```

Eight remains possible. The argument neither bounds the order behind
that cut nor guarantees a residual path through it.

## 6. Residual reuse and the remaining augmentation

On a bichromatic selected/unselected edge, put
$`c_e=x(e,\text{unselected})`$. A path with $`c_e=3`$ on
selected-to-unselected steps and $`c_e\ge2`$ on the other steps
is a special $`D_+`$ path. Its transfers are $`3,2,\ldots,3`$,
and all its vertices change colour.

With the opposite thresholds, two internally vertex-disjoint paths
from $`p`$ to $`q`$ permit transfers $`2,3,\ldots,2`$ on each.
Internal totals change by $`\pm5`$, and the two endpoints by
$`\pm4`$, absorbing the original defects. The resulting totals
are two or seven everywhere, which would give a 5-flow. The direct
$`pq`$ edge must be used at most once; a vertex-Menger formulation
must handle that direct-arc exception separately.

This narrower two-route obstruction is ordinary residual augmentation.
In the adjacent private-flow case it is already covered by the saved
blocked residual paths. The additional bookkeeping here is MP4's
closure under arbitrary middle-region paths, the matching of colour
changes, and MP6–MP11 for their cut families and cost.

A theorem forcing an improving path, or controlling the blocking
middle regions, remains necessary. Neither the short-support-component
bound nor this path criterion gives a finite core or resolves the
five-flow conjecture.

The [global negative-interface forest](GLOBAL-NEGATIVE-INTERFACE-FOREST.md)
uses the same allocation to flip cycles in the union of all negative-cut
boundaries. That simultaneous move only removes negative shores, leaving
a nonempty physical interface forest. It uses a different potential from
the monochromatic minimum and does not bound the remaining paths.

## Written-proof review

On November 30, 2026, the coordinating researcher and the independent
three-flow researcher passed the complete actual MP1–MP11 draft.
Their reviews covered integral allocation, all representative changes,
the matching, whole-family cut identities, exact cost and the boundary
hypotheses of MP11. Residual-flow reuse and the missing existence and
improvement theorems were explicit. Both researchers then passed the
complete saved proof and its AP/README navigation at the reviewed file
hashes. The final change only records those review receipts. No graph
enumeration, numerical test or formal verification is claimed.
