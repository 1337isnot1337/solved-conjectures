# Simultaneous coherent paths in the exact original orientation fiber

**Reviewed partial research, December 1, 2026.**
The coherent states of an entire edge-disjoint path family have an
exact integral compression. One cut system decides whether those states
occur in a prescribed original integer fiber. A second version decides
whether they occur at the existing closest-state distance, with a chosen
transfer core held fixed. Neither attachment rank nor path disjointness
alone proves the cut inequalities.

Use the [joint physical closest-state source](UNUSED-PATH-PACKING-AND-FIBER-DETOURS.md#2-a-joint-refinement-preserving-the-original-selected-set)
and its [integer potentials](UNUSED-PATH-PACKING-AND-FIBER-DETOURS.md#3-two-integer-potentials-on-the-free-domain).
All fixed exterior edges and original owner incidences remain recorded.
The replacement graphs below encode orientations; no boundary-criticality
or ordinary reduced-graph minimum is asserted for them.

## 1. Compressing all coherent paths at once

Let $`H`$ be a finite loopless physical free multigraph. Parallel edges
are distinct. An actual orientation $`D`$ has prescribed outdegrees
$`d(v)`$. These are the original required outdegrees after subtracting
all fixed outgoing incidences. Let $`\mathcal P`$ be an edge-disjoint
family of nonempty simple paths with distinct ends on each path.
Different paths may share vertices. For $`P`$ write $`s_P,t_P`$ for
its ends and $`I_P`$ for its interior vertices. Put

```math
n(v)=\#\{P:v\in I_P\},\qquad d'(v)=d(v)-n(v).\tag{PC1}
```

Delete the physical edges of every path and add a separately labelled
edge $`s_Pt_P`$ for each path. Retain ALL original vertices, including
path interiors, and every other edge. Call this multigraph $`H'`$.
Orienting a path coherently contributes one outgoing incidence at each
of its interior vertices and one at its initial endpoint. Thus expansion
of its replacement edge is a bijection

```math
\{\text{orientations of }H'\text{ with outdegrees }d'\}
\longleftrightarrow
\{\text{orientations of }H\text{ with outdegrees }d
  \text{ in which every }P\text{ is directed}\}.\tag{PC2}
```

Shared path vertices cause no exception: each interior passage supplies
one outgoing unit, and all these contributions add. The replacement
does not delete the unused attachments at such a vertex. The equality
$`d'(V)=|E(H')|`$ follows by subtracting $`|P|-1`$ on both sides
for each path, where $`|P|`$ denotes its number of edges.

For a shore $`Y`$, let $`c_P(Y)`$ be the number of nonempty components
of the induced subgraph $`P[Y\cap V(P)]`$, with value zero for an empty
intersection. Define

```math
g_P(Y)=c_P(Y)-\mathbf1[Y\cap\{s_P,t_P\}\ne\varnothing].\tag{PC3}
```

This is nonnegative. If both endpoints belong to $`Y`$ but lie in
different path components, their contribution is one, not zero.
Since an induced subgraph of a path is a forest,

```math
\begin{aligned}
g_P(Y)&=|I_P\cap Y|+\mathbf1[s_P,t_P\in Y]-e_P(Y),
\\d'(Y)-e_{H'}(Y)
 &=\mathop{\mathrm{out}}_{D,H}(Y)-\sum_{P\in\mathcal P}g_P(Y).
\end{aligned}\tag{PC4}
```

Here $`\mathop{\mathrm{out}}_{D,H}(Y)`$ counts actual directed edges
leaving $`Y`$, with physical multiplicities. The whole family is
simultaneously coherent in the original fiber if and only if

```math
\boxed{\quad\mathop{\mathrm{out}}_{D,H}(Y)
       \ge\sum_{P\in\mathcal P}g_P(Y)
       \quad\text{for every }Y\subseteq V(H).\quad}\tag{PC5}
```

For completeness, the integral orientation criterion used here is
$`d'(Y)\ge e_{H'}(Y)`$ for every shore, together with
$`d'(V)=|E(H')|`$. Singleton cuts imply $`d'(v)\ge0`$.
Make a source-to-edge-node arc of capacity one for each physical or
replacement edge, arcs from that node to its two endpoint nodes of
capacity larger than $`|E(H')|`$, and a vertex-to-sink arc of capacity
$`d'(v)`$. Every finite minimum cut is encoded by a vertex shore
$`Y`$ and has capacity $`|E(H')|-e_{H'}(Y)+d'(Y)`$.
The inequalities give a full integral assignment of each edge to its
outgoing endpoint. This proves both sufficiency and actual integrality.

In particular, every outgoing-closed old shore must meet each mandatory
path in either nothing or one connected segment containing at least one
endpoint. This zero-cut condition is necessary; PC5 retains the additional
positive-capacity cuts and all simultaneous sums. **PC6**

## 2. The exact closest-state face, not a new distance minimum

Return to PT's jointly minimizing original states $`D_0,D_1`$ and fix
$`D_1`$. An orientation of a free physical edge $`e=uv`$ has cost
$`c_e(u)`$ or $`c_e(v)`$ according to its outgoing endpoint; the cost
is zero when it agrees with $`D_1`$ and one otherwise. Write $`\ell`$
for the existing minimum total physical distance. Every original path
has already been expanded, so this cost counts original edges.

For $`u\to v`$ in $`D_0`$, reversal has cost increment
$`r_e=c_e(v)-c_e(u)`$, equal to minus one on changed edges and
plus one otherwise. PT10 supplies an integer potential $`\pi`$ with
$`\pi(v)-\pi(u)\le r_e`$. Set

```math
\kappa_e=\min\{c_e(u)-\pi(u),c_e(v)-\pi(v)\},\qquad
L_e=\{x\in\{u,v\}:c_e(x)-\pi(x)=\kappa_e\}.\tag{PC7}
```

The actual outgoing endpoint in $`D_0`$ belongs to $`L_e`$.
For EVERY orientation $`D'`$ with the same prescribed original
outdegrees, cancellation of $`\sum_v d(v)\pi(v)`$ gives

```math
\mathop{\mathrm{cost}}(D')-\ell
 =\sum_{e\in E(H)}
  \bigl(c_e(\mathop{\mathrm{tail}}_{D'}e)
         -\pi(\mathop{\mathrm{tail}}_{D'}e)-\kappa_e\bigr)\ge0.
\tag{PC8}
```

Every summand is nonnegative. Consequently equality holds exactly when
each edge chooses its outgoing endpoint from $`L_e`$. This describes
the ENTIRE closest old-state face for fixed $`D_1`$. It uses no
assumption that the output selected set equals the old one: the old
side itself remains at the prescribed original $`A_0`$ throughout.

If a chosen transfer core $`F`$ must remain literal, replace $`L_e`$
by the singleton containing its $`D_0`$ tail for every $`e\in F`$.
Other chosen fixed edges may be treated identically. Call the resulting
allowed sets $`\widehat L_e`$. They are nonempty. Let $`T`$ be the
graph of edges whose allowed set still has both endpoints. All other
edges are frozen in their original $`D_0`$ directions. The permissible
states are exactly orientations of $`T`$ with the outdegrees inherited
from $`D_0|_T`$, together with those frozen edges. **PC9**

Thus no choice inside this face can create a previously missing directed
connection in $`T`$: for every shore, its outgoing count is always
$`d_T(Y)-e_T(Y)`$. The collection of zero-outgoing shores is invariant.
A vertex $`x`$ fails to reach $`y`$ exactly when some such shore contains
$`x`$ and avoids $`y`$. This proves invariance of the entire reachability
relation, not only of the original pole pair.

## 3. All mandatory directions and the canonical failed-shore certificate

Take an edge-disjoint physical path family as in Section 1, with any
additional specified direction on some paths. For each path, let
$`\Lambda_P\subseteq\{s_P,t_P\}`$ be its possible initial endpoint:
the coherent direction must respect every $`\widehat L_e`$ on that
path and any specified direction. If $`\Lambda_P`$ is empty, its
coherence is impossible in this face. Otherwise compress all paths
as before, assign allowed outgoing endpoints $`\Lambda_P`$ to their
replacement edges, and retain the allowed sets on all remaining edges.

The allowed-endpoint assignment criterion is

```math
d'(Y)\ge q'(Y):=
 \#\{e\in E(H'): \text{all allowed outgoing endpoints of }e
                          \text{ belong to }Y\}
\quad\text{for every }Y.\tag{PC10}
```

Its proof is the same integral network as in PC5, putting an edge-node
arc only to its allowed endpoints. Together with PC2 and PC8, PC10 is
necessary and sufficient for simultaneous coherence at EXACTLY the
existing physical distance, with the original selected set, poles,
fixed exterior and designated core unchanged.

There is an explicit comparison with the original face. Define

```math
\gamma_P(Y)=|I_P\cap Y|+\mathbf1[\Lambda_P\subseteq Y]
            -\sum_{e\in E(P)}\mathbf1[\widehat L_e\subseteq Y].
\tag{PC11}
```

The same expansion as in PC4 gives

```math
d'(Y)-q'(Y)
 =\mathop{\mathrm{out}}_{D_0,T}(Y)-\sum_P\gamma_P(Y).\tag{PC12}
```

These penalties are nonnegative. If $`\Lambda_P`$ has two endpoints,
all its physical edges are in $`T`$ and $`\gamma_P=g_P`$.
If $`\Lambda_P`$ is a singleton, orient $`P`$ in its required
coherent direction. Its total outgoing contribution on $`Y`$ is
$`|I_P\cap Y|+\mathbf1[\Lambda_P\subseteq Y]`$.
The frozen edges cancel from PC11, and a two-choice edge contributes
one exactly when it leaves $`Y`$ in that required direction. Thus
$`\gamma_P(Y)`$ counts those outward two-choice path edges.

The function $`d'(Y)-q'(Y)`$ is submodular: every indicator
$`\mathbf1[L\subseteq Y]`$ is supermodular for a nonempty set
$`L`$ of size one or two. If PC10 fails, its strictly negative
minimum has a nonempty family of minimizing shores, closed under union
and intersection. Their intersection and union are its unique smallest
and largest members. This is a canonical certificate for the WHOLE
mandatory family. It is not a choice of a different failed shore for
each individual path. **PC13**

## 4. Original return and the remaining forcing requirement

A solution to PC10 expands to an actual original orientation with every
outdegree unchanged. Hence every owner bit, the original selected set,
the complete negative family, its reachability extrema and its original
objective are unchanged by the LG/PS source identities. PC8 also retains
the existing distance to $`D_1`$. With $`F`$ frozen, its original
orientation, physical support and divergence remain exactly those of
the old core. This is an exact lifted return, not merely a modular one.
**PC14**

For example, use the PT5 vertex-disjoint unused paths: their edges are
outside $`F`$ and their interiors outside $`V(F)`$. Restrict to paths
in the free domain already directed in $`D_1`$, and prescribe those
same directions. If PC10 holds, all these paths become unchanged
and directed in the new minimizing pair. A shorter such path between
comparable core endpoints would then give PT12's literal improving
cycle, a contradiction. Accordingly any proposed family containing
such a short detour has either an empty $`\Lambda_P`$ or the full
negative cut certificate PC12--13. The statement requires that every
path lie in the actual free domain; recorded exterior edges are never
silently released. **PC15**

The original attachment bound guarantees many undirected paths. It
does not prove PC5 or PC10, that the other state's paths are directed,
or that comparable endpoints have a shorter outside connection.
The zero-cut lattice alone is insufficient: positive-capacity cuts
and their simultaneous penalties remain. No upper attachment rank,
original-objective decrease, finite weighted-state bound or original
graph-order bound has been obtained.

## Written-proof review

The author read the complete written proof and reopened the actual
PT1--16 physical source, potentials and detour return, the full DT1--13
transport/closest-state construction, and LG1--5 original owner and
minimum identities. All path-component penalties, endpoint constraints,
zero-cost equality terms and canonical cut claims were recomputed.
The coordinating and five-flow reviewers independently read and passed
the complete PC1--15 proof at
`3fc72d4c07805c501bd031627dda6df176741be1af0a520b16bda63e5fbfb9d4`.
The five-flow review reopened PT6--12 and the full PS3--5 original
integer fiber, retaining its earlier complete LG/DT audits. Both
reviews checked the shared-vertex and endpoint penalties, integral
assignment, exact closest face, canonical cut family and original
same-distance return. No numerical verification, formal verification
or full-conjecture proof is claimed.
