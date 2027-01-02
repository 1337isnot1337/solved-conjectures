# Two-cut restriction, original allocation costs and a physical branch response

**Reviewed partial research, December 1, 2026.** Every nontrivial two-edge cut of the common private/pair support permits an induced restriction preserving its absent affine boundary and full vertex-identification criticality. Choosing initial pair errors of magnitude two retains an actual corrected allocation on the original cubic graph through every such restriction. The complete negative-family count and all omitted physical costs remain explicit.

When both poles lie on the retained shore, a two-state exterior can instead be represented by a three-edge charged path. This keeps the original reference and the exact objective evaluated after its physical return. The two new vertices have an explicit partial pair-response source; full criticality may require at most two additional mergers, whose original physical lift is not established. No bound on accumulated charge, state costs, core order or original graph order follows.

Use the complete [original pair-response construction](PAIR-SUPPORTED-CRITICAL-RESTRICTION.md#3-every-original-pair-has-every-nonzero-error-magnitude), the [private support and fixed exterior](ANCHORED-PRIVATE-SUPPORT-RESTRICTION.md), the [full corrected allocation](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#2-one-integral-allocation-serves-the-entire-family), the [variable-pole joint minimum](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum), the [precise later objectives](POLE-REVERSAL-SURPLUS-EXCLUSION.md#1-refine-the-minimum-while-retaining-both-original-objectives), and the [distinct middle-first source](WEIGHTED-MIDDLE-POOL-RETURN.md#1-the-new-source-and-its-literal-boundary-profile). All of these retain the original simple cubic minimum and its literal physical edges. Sections 1–11 use induced graphs with recorded exteriors; Sections 12–16 introduce the stated charged comparison path. No minimality for an arbitrary affine graph is imported.

The [internal-release continuation](INTERNAL-RELEASE-AND-ORIGINAL-PAIR-ROWS.md)
allows every internal physical edge to vary while preserving this complete
cut response. It gives an exact fixed-bit path criterion, simultaneous
selected transport, and a two-unit return to two original pair references.
Their common exterior contribution remains in the full original objective.

## 1. The reusable source and the full fixed-current response sets

Let $`\Gamma`$ be a connected simple graph with at least three vertices.
Keep an absent balanced boundary b over $`\mathbb F_5`$, a nowhere-zero reference j
with Bj=b+c($`e_{p}`$-$`e_{q}`$), c≠0 and distinct p,q, one b-private witness $`\phi_f`$
for every physical edge f, and one nowhere-zero pair response $`\eta_{uv}`$
of boundary b+$`\kappa_{uv}`$ for every unordered vertex pair. Here $`\kappa_{uv}`$
is some nonzero multiple of $`e_{u}`$-$`e_{v}`$; no common magnitude is required.
All incidence columns are for one fixed orientation of the original
physical edges. Initially the fully reviewed PCF construction supplies
this data on the original cubic graph; its affine restriction preserves
precisely this data. **BC1**

Define $`X_{f}`$(f)=0 and $`X_{f}`$(a)=$`\phi_f`$(a)-$`j_{a}`$ for a≠f. Let U be the spanning
union of the supports of all $`X_{f}`$ and all $`\eta_{uv}`$-j. Every unused physical
edge a outside U has current $`j_{a}`$ in every pair response and in every
private witness except $`\phi_{a}`$, whose a current is zero. The unused edge
is still present in $`\Gamma`$. The literal equations are

```math
\begin{gathered}
BX_f=j_fa_f-c(e_p-e_q),
\\ B(\eta_{uv}-j)=\kappa_{uv}-c(e_p-e_q).
\end{gathered}\tag{BC2}
```

The reviewed APC/PCF private-column proof applies to this enlarged U:
it is connected and bridgeless. It needs only the equations, the
private diagonal zero, simplicity and at least three vertices. It
does not require the witnesses to optimize an agreement objective.

Suppose $`\delta_{U}`$(S)={$`e_{1}`$,$`e_{2}`$}, and let T=$`V(\Gamma)`$ minus S. Assume
|S|,|T|≥2. Both U[S] and U[T] are connected: otherwise two components
on a shore would each have at least two exiting U edges by bridgelessness,
contrary to the total cut size two. In particular each shore contains
an internal physical edge. **BC3**

Orient each crossing current using its fixed physical edge orientation,
and put $`\sigma_{i}`$=$`a_{e_i}(S)`$ in {1,-1}. On every other physical crossing
edge a keep its literal old value $`j_{a}`$. Define the effective boundary

```math
\overline b=b(S)-\sum_{a\in\delta_\Gamma(S)\setminus\{e_1,e_2\}}a_a(S)j_a.
```

The private witness $`\phi_{e_1}`$ is zero on $`e_{1}`$, nonzero on $`e_{2}`$ and
agrees with j on every unused crossing edge. Its shore equation gives

```math
\overline b=\sigma_2\phi_{e_1}(e_2)\ne0.\tag{BC4}
```

The same equation follows with the roles reversed. Thus the full set
of possible nonzero two-edge traces has EXACTLY THREE elements:

```math
P=\{(z_1,z_2)\in(\mathbb F_5^*)^2:\sigma_1z_1+\sigma_2z_2=\overline b\},\qquad |P|=3.\tag{BC5}
```

Indeed $`z_{1}`$ can be any of the five field values except 0 and
$`\sigma_1^{-1}`$$`\overline b`$, which are distinct; $`z_{2}`$ is then determined and
nonzero. This is the point where the field size and the actual
private-edge witnesses matter. The effective boundary cannot be zero.

For a state z in P, define z to lie in $`\mathcal R_S`$ if there is a nowhere-zero
assignment on ALL physical edges internal to S, with the two used cut
currents z and every other physical crossing current j, satisfying b
at every vertex of S. Also require every internal edge outside U to
keep its j value. Define $`\mathcal R_T`$ by the same rule on T, with the SAME
oriented cut-current coordinates z. The T sum equation is the negative
of the S sum equation. Every omitted physical incidence is therefore
specified, and both $`\mathcal R_S`$ and $`\mathcal R_T`$ are subsets of P. **BC6**

These are full shore response sets with the stated fixed-unused-edge
condition. They are not merely the traces occurring in a selected
finite family, and the two cut coordinates are not independent ports.

## 2. One shore has a unique physical response state

The sets $`\mathcal R_S`$ and $`\mathcal R_T`$ are disjoint. A common state would allow their
two actual internal assignments to be joined using those two cut
currents and all fixed unused crossing currents. This would be a
nowhere-zero b assignment on the whole physical $`\Gamma`$, which is absent.

Both sets are nonempty. Choose an internal physical private index f
in S, which exists by BC3. The restriction of $`\phi_f`$ to T is nowhere
zero, has boundary b there, and agrees with j on every unused edge
internal to T or crossing the cut. Its cut trace therefore lies in $`\mathcal R_T`$.
An internal private index in T similarly supplies an element of $`\mathcal R_S`$.
Consequently

```math
\mathcal R_S\ne\varnothing,\quad\mathcal R_T\ne\varnothing,\quad\mathcal R_S\cap\mathcal R_T=\varnothing,\quad |\mathcal R_S|+|\mathcal R_T|\le3.\tag{BC7}
```

At least one of them is a singleton. Relabel the shores if necessary
so that $`\mathcal R_T`$={z^0}. Fix ONE actual internal realization $`\zeta_{T}`$ of this
state. Together with z^0 on $`e_{1}`$,$`e_{2}`$ and j on the unused crossing edges,
this is a literal fixed exterior assignment on every physical edge
outside $`\Gamma[S]`$. It has boundary b at all vertices of T, is nowhere
zero, and retains j on every old-unused edge in that exterior. **BC8**

## 3. Every retained private and pair witness has the same exterior trace

For a private index f internal to S, the exterior T part of $`\phi_f`$
satisfies the definition of $`\mathcal R_T`$: its only zero is in S. Its trace is
therefore z^0. For a pair response $`\eta_{uv}`$ with u,v in S, its boundary
on T is b and all its currents are nonzero. Its unused currents are
j. It too has trace z^0.

Their T INTERIORS need not coincide. Replace each of those interiors
by the chosen $`\zeta_{T}`$; its trace is unchanged, so every physical vertex
equation remains valid. No atomicity assertion is required for this
replacement. What will be retained is the original actual assignment
on $`\Gamma[S]`$, together with the common fixed exterior of BC8. **BC9**

For v in S define

```math
b_S(v)=b(v)-\sum_{a\in\delta_\Gamma(S,T)}B_{v,a}\zeta_a,
```

where $`\zeta_{a}`$ is the fixed cut current from BC8. This is balanced:
the exterior has boundary b on T, so its total cut divergence on S
is -b(T). Thus $`\sum_{S}`$ $`b_{S}`$=b(S)+b(T)=0.

A nowhere-zero $`b_{S}`$ assignment on $`\Gamma[S]`$ would extend by the whole
fixed exterior to a nowhere-zero b assignment on $`\Gamma`$. Hence $`b_{S}`$
is absent. Every retained $`\phi_f`$ restricts to a $`b_{S}`$-private witness
with its unique zero f. Every retained pair response restricts to a
nowhere-zero assignment of boundary $`b_{S}`$+$`\kappa_{uv}`$. Identifying u,v
annihilates the pair error; all further vertex identifications push
the flow while retaining every nonloop physical current. Therefore
$`\Gamma[S]`$ is fully vertex-identification-critical for $`b_{S}`$. **BC10**

All original unused edges internal to S remain in this induced graph.
Their currents in every retained pair response are still their old j
values, and every retained private response has those same currents
except at its own distinguished zero if that index is unused.

## 4. Reanchor inside the retained shore and keep support monotone

Choose any distinct a,b in S, possible because |S|≥2, and take the
retained actual pair response $`\eta_{ab}`$ as the new reference j'. Its
nonzero error $`\kappa_{ab}`$ gives Bj'=$`b_{S}`$+c'($`e_{p}`$'-$`e_{q}`$') for distinct poles
p',q' in S and c'≠0. This reference can also be viewed on the old
whole graph by using $`\zeta_{T}`$ outside; it has exactly that pair error
and no error on an omitted vertex.

Keep all restricted private and pair responses. Let U' be their common
support relative to j', omitting each private index from its own
difference column as in BC2. On every old-unused physical edge inside
S, j' has the old j current; every pair response has that current,
and every private response except its own zero does as well. Hence

```math
U'\subseteq U[S].\tag{BC11}
```

If the retained graph has at least three vertices, it satisfies the
same reusable input BC1. In particular its recomputed U' is connected
and bridgeless. No old edge becomes used, and no old omitted edge is
discarded from the recorded exterior. This argument relocates the
poles using an ACTUAL pair response. It does not assume that an old
reference pole could be omitted while retaining its old reference.

## 5. Iteration and the exact terminal support

Whenever the current common support has a two-edge cut with both shores
of order at least two, apply BC3--11. Each step retains one of those
proper shores as an induced graph, so the number of vertices strictly
decreases. Recompute the common support from its retained private and
pair responses and its actual new reference. All fixed exterior
assignments compose: a solution at the last pushed boundary would
extend through every step to a solution at the initial absent boundary.
Every unused physical edge remains unused until it is omitted.

If a graph of two vertices is reached, connectedness and simplicity
give one physical edge. Its private witness is zero, so its pushed
boundary is zero. This is the legitimate two-vertex terminal source,
not a contradiction and not a case for the at-least-three-vertex
bridge proof.

Otherwise the final common support is connected and bridgeless, and
EVERY two-edge cut isolates one vertex. If the input was subcubic of
girth at least eleven, these properties remain true on the retained
induced physical graph. Its degree-two support vertices are independent:
if adjacent v,w both had degree two, their two-vertex shore would have
exactly two U boundary edges, hence be a forbidden nontrivial cut when
the graph has at least four vertices. A connected bridgeless simple
graph on three vertices would be a triangle, excluded by the girth.
Thus every degree-two support chain has at most TWO edges, including
chains incident to either current pole. **BC12**

The higher-degree support can still have unbounded order. The new
boundary can spread and the reference has changed. This abstract
restriction does not itself establish preservation of an original weak-set
minimum or the original cubic degree pattern on the reduced graph.
No general three-cut reduction or original-order contradiction is
proved here. The advance is a global all-two-cuts induced reduction
with exact full criticality and a monotone physical common support.

## 6. The source choice and its exact global lift

Let G be the original connected simple cubic minimum counterexample to a
nowhere-zero five-flow. Fix an orientation of every physical edge, with
incidence column $`a_{e}`$ having +1 at its tail and -1 at its head. All field
currents are over $`\mathbb F_5`$. The complete PCF construction supplies a nowhere-zero
response of boundary t($`e_{u}`$-$`e_{v}`$) for EVERY distinct pair u,v and every
t in $`\mathbb F_5^*`$. For nonadjacent pairs this uses the actual smaller bridgeless
reconnection and zero-boundary scaling. For adjacent u,v with edge f,
fill the f-private witness at f with the prescribed t in its oriented
coordinate. These initial operations take place at boundary zero. **ML1**

Choose just one response $`\eta_{uv}`$ for each unordered pair, whose error is
2($`e_{u}`$-$`e_{v}`$) or its negative, and keep one private $`\phi_f`$ for every edge.
Choose any actual original corrected allocation as reference; it can be
the original minimum under any of the saved objectives. In the outward
field currents j=2x-3 its boundary is 2($`e_{p}`$-$`e_{q}`$).

At a later stage keep the actual induced graph G[H], a nowhere-zero
assignment $`\zeta`$ on EVERY original edge outside E(G[H]), and the pushed
boundary

```math
b_H(v)=-\sum_{a\notin E(G[H])}B_{v,a}\zeta_a,\qquad v\in H.
```

The exterior has zero boundary at every omitted original vertex. Its
total boundary on H is therefore zero, so $`b_{H}`$ is balanced. Keep actual
restricted private witnesses and the same-magnitude pair responses

```math
B_H\phi_f=b_H,\qquad B_H\eta_{uv}=b_H+2(e_u-e_v),
```

allowing the order u,v to depend on the chosen pair. A reference j on
G[H] has boundary $`b_{H}`$+2($`e_{p}`$-$`e_{q}`$), with distinct p,q in H. Joining j
to $`\zeta`$ gives an actual nowhere-zero current J on G with

```math
B_GJ=2(e_p-e_q).\tag{ML2}
```

BC's singleton-exterior replacement preserves every retained pair error
literally. Reanchoring to one retained pair response therefore again
has magnitude two; reverse the order of its poles when needed. The new
exterior satisfies the old pushed boundary on the omitted current
shore, so, joined to the previously recorded exterior, it has zero
boundary on every omitted ORIGINAL vertex. These statements induct on
the number of restrictions. No affine response is rescaled. **ML3**

## 7. Every lifted reference is an original corrected allocation

For each nonzero field value use its unique odd integer representative
in {-3,-1,1,3}. Opposite edge ends have opposite representatives. If
J(v,e) is the outward representative, define

```math
x(v,e)=\frac{J(v,e)+3}{2}.
```

Then x lies in {0,1,2,3} and the two physical ends sum to three. At an
ordinary vertex the sum of three odd representatives is an odd integer
between -9 and 9 congruent to zero modulo five: it is -5 or 5. Its
allocation total is therefore 2 or 7. At p the sum is congruent to 2,
so it is -3 or 7 and its allocation total is 3 or 8. At q the sum is
congruent to -2, so it is -7 or 3 and its total is 1 or 6. Define A by
the lower of the two possibilities at every vertex. Thus

```math
\sum_{e\ni v}x(v,e)=d_A(v)+\mathbf1_{v=p}-\mathbf1_{v=q},\qquad
 d_A(v)=\begin{cases}2,&v\in A,\\7,&v\notin A.\end{cases}\tag{ML4}
```

Summing over the original cubic graph gives
7|V(G)|-5|A|=3|E(G)|=9|V(G)|/2, hence |A|=|V(G)|/2. The entire tuple
(A,p,q,x) belongs to the full GI/WF corrected-allocation class, with
either colour allowed at either pole. In particular no original owner
or colour hypothesis is inferred from a lower-degree reduced graph.

For every original shore S, summing ML4 gives

```math
\begin{gathered}
\sum_{\substack{e\in\delta_G(S)\\v\in S\cap e}}x(v,e)
=\sigma_A(S)+\mathbf1_{p\in S}-\mathbf1_{q\in S},
\\ \sigma_A(S)=\sum_{v\in S}d_A(v)-3e_G(S)\ge-1.
\end{gathered}\tag{ML5}
```

Its negative family is nonempty by the original nonflow assumption and
the saved balanced-valuation criterion. Let $`D_{x}`$ have arc v to w exactly
when x(v,vw)>0. Negative shores are exactly the outgoing-closed original
sets containing p and avoiding q. Thus their intersection is Reach(p),
their common exterior is Anc(q), and their middle is the complement
of these two sets. These are statements on ALL original vertices.

## 8. Unused retained edges and the literal boundary charge

Define the current common support U as in BC: take all $`\eta_{uv}`$-j, and
all $`X_{f}`$ with $`X_{f}`$(f)=0 and $`X_{f}`$(a)=$`\phi_f`$(a)-$`j_{a}`$ for a≠f. Every retained
edge outside U has current j in every pair response, and in every
private witness except its own zero. For an oriented edge f=uv, write
the chosen adjacent pair error as t $`a_{f}`$, t in {2,-2}. Subtracting t on
f from $`\eta_{uv}`$ would give boundary $`b_{H}`$. Since that boundary is absent,
the resulting assignment cannot remain nowhere zero. Every other edge
is already nonzero, so necessarily

```math
\eta_{uv}(f)=t.\tag{ML6}
```

If f is outside U, $`j_{f}`$=t=±2. These field values have odd representatives
-3 or 3, so the physical allocation on f is (0,3) or (3,0). Therefore
EVERY FLEXIBLE RETAINED edge lies in U. Previously omitted flexible
original edges can remain in the recorded exterior; the assertion does
not apply to all globally lifted flexible edges at once.

At a stage of at least three vertices, APC/PCF gives connected bridgeless
U. Hence 2≤$`\deg_{U}`$(v)≤$`\deg_{G[H]}(v)`$≤3. The unused retained edges form
a matching. The exact original boundary charge is

```math
\mathcal D(H)=\sum_{v\in H}(3-\deg_{G[H]}v)=3|H|-2|E(G[H])|=|\delta_G(H)|.\tag{ML7}
```

A retained vertex of physical degree three has $`b_{H}`$(v)=0. A retained
vertex of physical degree two has exactly one omitted nonzero original
incidence, so $`b_{H}`$(v)≠0. Thus, at these nontrivial stages, D(H) counts
exactly the degree-two vertices of the INDUCED physical graph, and these
are precisely the nonzero pushed-boundary vertices. It need not count
all degree-two vertices of U.

For a later deletion of B subset H the exact charge change is

```math
\mathcal D(H\setminus B)-\mathcal D(H)=|\delta_{G[H]}(B)|-\sum_{v\in B}(3-\deg_{G[H]}v).\tag{ML8}
```

The first term is the entire physical cut, including every unused
retained matching edge. A two-edge cut of U does not replace it by two.
Neither the sign of ML8 nor a bound on the accumulated charge follows.

Let $`a_{v}`$ be the sum of the fixed original exterior allocations at a
retained v. The exact internal demand is

```math
\sum_{\substack{e\in E(G[H])\\e\ni v}}x(v,e)=d_A(v)+\mathbf1_{v=p}-\mathbf1_{v=q}-a_v.\tag{ML9}
```

At a nonpole physical degree-two vertex, its one omitted incidence has
$`a_{v}`$ in {0,1,2,3}. The local interval [0,6] allows the low total precisely
when $`a_{v}`$≤2 and the high total precisely when $`a_{v}`$≥1. In particular
$`a_{v}`$=0 forces v in A, $`a_{v}`$=3 forces v outside A, and $`a_{v}`$=1 or 2 allows
both locally. No global feasibility is inferred from this interval.
At a nonpole vertex of U-degree two and physical degree three, its one
unused retained incidence is saturated by ML6; fixing that incidence
likewise fixes its colour. Both pole corrections remain in ML9.

## 9. Exact full-family and flexible-edge costs on a fixed exterior

Fix H and $`\zeta`$ from ML2 and decode all exterior allocations. Let $`D_{\rm ext}`$
have precisely the positive-allocation arcs on original edges outside
E(G[H]); it includes crossing edges with their actual ends. For S subset
H define

```math
\begin{gathered}
\mathcal O_\zeta(S)=\{T\subseteq V(G)\setminus H:S\cup T\text{ is outgoing-closed under }D_{\rm ext}\},
\\ w_\zeta(S)=|\mathcal O_\zeta(S)|.
\end{gathered}
```

For any feasible internal assignment, let $`D_{\rm in}`$ be its actual positive-
allocation digraph on H. Since all arcs are in $`D_{\rm in}`$ or $`D_{\rm ext}`$, the entire
original negative family, with no quotient of its members, is

```math
\begin{gathered}
\mathcal B(A)=\{S\cup T:p\in S,\ q\notin S,\ S\text{ closed under }D_{\rm in},\ T\in\mathcal O_\zeta(S)\},
\\ |\mathcal B(A)|=\sum_{\substack{S\subseteq H,\ p\in S,\ q\notin S\\S\text{ closed in }D_{\rm in}}}w_\zeta(S).
\end{gathered}\tag{ML10}
```

The first equality is exactly ML5. The decomposition S,T is unique,
which proves the counting identity. The weights retain every omitted
vertex and crossing incidence, may be large, and can vanish. They
cannot be replaced by unweighted counts of reduced negative shores.

The original flexible count has the separate exact identity

```math
|F_x|=|F_{\rm ext}(\zeta)|+|F_{\rm in}(x)|.\tag{ML11}
```

where the two edge sets partition the physical flexible edges of G.
For two choices with the same fixed exterior the difference is exactly
the internal difference. Across a change of exterior both terms must
be retained. Leaf matching deficiency and pole flexible degrees, when
the earlier objectives permit using them, must likewise be computed
on the original graph with every exterior attachment.

Consequently an original minimum of |B| is a lower comparison for ML10;
if that value is unchanged, an original GI minimum of |F| is a lower
comparison for ML11. Only when both earlier values are unchanged may
the saved third and fourth refinements be invoked. An original WF
minimum of |Z| is also a lower comparison for the globally lifted
tuple. None of these comparisons asserts attainment by a restriction.

## 10. The exact fixed-selected-set pole rectangle

Fix an actual original selected set $`A_0`$ and one lifted tuple from ML4.
Hold every edge outside the current U, including unused retained edges,
at its actual allocation. All original omitted vertices are ordinary
and their fixed allocations already attain $`d_{A_0}`$. For v in H let $`a_v^{\rm fix}`$
sum ALL fixed incidences, and put d(v)=$`d_{A_0}`$(v)-$`a_v^{\rm fix}`$. The free edges
are precisely U, each with endpoint allocations summing to three, and

```math
\begin{gathered}
\sum_{v\in H}d(v)=3|E(U)|,
\\ \lambda(Y)=\sum_{v\in Y}d(v)-3e_U(Y)
=\mathop{\mathrm{out}}_{x[U]}(Y)-\mathbf1_{p\in Y}+\mathbf1_{q\in Y}\ge-1.
\end{gathered}\tag{ML12}
```

Here $`\mathop{\mathrm{out}}_{x[U]}(Y)`$ is the sum of the actual allocations at the inside
ends of free cut edges, not the number of positive arcs. If lambda had
no negative shore, the integral edge-to-endpoint allocation criterion
would give free totals d. Extending all fixed edges would give an
uncorrected allocation for $`A_0`$ and hence an actual nowhere-zero five-
flow, impossible. The same criterion follows by replacing every free
edge by three unit supply slots in a bipartite matching problem.
Its necessary and sufficient inequalities are $`\sum_{Y}`$ d≥3e_U(Y), with
total 3|E(U)|; singleton and complement inequalities include all lower
and upper vertex bounds.

The negative lambda shores are exactly the sets closed under the free
positive-allocation digraph, containing p and avoiding q. Define

```math
R_U=\mathop{\mathrm{Reach}}_{D_x[U]}(p),\qquad C_U=\mathop{\mathrm{Anc}}_{D_x[U]}(q).
```

They are nonempty and disjoint. There is a free integral allocation
with totals d+1_r-1_s for distinct r,s in H if and only if

```math
r\in R_U,\qquad s\in C_U.\tag{ML13}
```

Necessity follows by testing every negative shore: it must contain r
and exclude s. For sufficiency test any Y. All cases are immediate
from lambda≥-1 and this containment property except r outside Y,
s inside Y. The intersection Y cap $`R_{U}`$ is a proper subset of $`R_{U}`$,
so is not negative; the union Y cup $`R_{U}`$ contains s, so is not negative.
The exact uncrossing identity gives

```math
\lambda(Y)-1=\lambda(Y\cap R_U)+\lambda(Y\cup R_U)+3e_U(Y\setminus R_U,R_U\setminus Y)\ge0.
```

Thus every corrected capacity is nonnegative, and the same integral
allocation criterion applies. The extension realizes exactly $`A_0`$ on
the ORIGINAL graph, with new poles r,s; in particular its entire
original negative family, R,C,Z and |B| are unchanged. Its flexible
count need not be unchanged. The new reference agrees with the old
one outside U, so the same private and magnitude-two pair family
recomputes a common support U' subset U. No new witnesses, scaling,
agreement normalization or presumed preservation of |F| is needed.

## 11. A two-cut restriction preserving the original primary minimum

Take a nontrivial two-edge cut of the current U, with shores S,T and
FULL response sets as in BC6. Suppose $`\mathcal R_T`$ is its singleton exterior
response and S meets BOTH $`R_{U}`$ and $`C_{U}`$ of ML13. Choose r in S cap $`R_{U}`$
and s in S cap $`C_{U}`$. ML13 supplies a same-$`A_0`$ reference with poles r,s.
Its recomputed support U' is a subgraph of U. Because U' is spanning
and bridgeless, its cut at S has at least two edges; hence exactly the
same two used cut edges remain. Unused cut values remain fixed. **ML14**

The new reference on T has boundary $`b_{H}`$, since both poles are in S.
Its cut state is therefore the unique full T state. Choose THIS actual
reference as the exterior realization in BC8. Every retained private
and pair response has that same cut state, so replace its T interior
by the new reference there, exactly as in BC9. This operation needs no
atomicity. Restriction to G[S] and pushing the boundary retains all
private witnesses, all magnitude-two pair responses, full vertex-
identification criticality and the fixed-original-exterior invariant.

For the restricted reference keep the new reference on S rather than
reanchoring again. Its poles already lie there. The joined reference on
the original graph has not changed during this restriction: it still
realizes $`A_0`$. Thus its complete negative family and its original |Z|
are retained with equality. If $`A_0`$ attained the primary |B| minimum or
the WF |Z| minimum, that ORIGINAL minimum is preserved. **ML15**

This does not preserve the original four-objective minimum without
the additional flexible-cost comparison. If the ML13 pole move also
has |$`F_{new}`$|≤|$`F_{old}`$| from an original GI joint minimizer, equality is
forced and the first two objectives are preserved. The later leaf
and pole objectives still require their own exact full-graph comparison.
As a special case, if the original poles already lie in S, choose
r=p,s=q and make no allocation change at all. Then the restriction
uses the original reference exterior and preserves every original
objective literally, while changing only its recorded presentation.

The obstruction is explicit: a singleton exterior may force a retained
shore missing one of the free cores, or a feasible pole move may incur
flexible-edge cost. BC still gives an abstract induced restriction in
that case, and ML2--11 still describe its exact original lift and costs.
No theorem here forces the core intersection, a favorable cost, bounded
boundary charge, or bounded original graph order. **ML16**

## 12. The complete physical cut response

Use the actual subcubic induced source $`\Gamma`$=G[H] from ML/BC: an absent
balanced $`\mathbb F_5`$ boundary b, a nowhere-zero reference j with boundary
b+2($`e_{p}`$-$`e_{q}`$), every b-private $`\phi_f`$, and one actual nowhere-zero response
of error ±2($`e_{u}`$-$`e_{v}`$) for each vertex pair. The common support U is
formed from all pair differences and all private differences with each
private diagonal omitted. It is spanning, connected and bridgeless.
All currents on unused physical edges are fixed at j, except the zero
at a private index itself. The complete original exterior is recorded.

Let S contain p,q, let B=H minus S, and suppose |S|,|B|≥2 and
$`\delta_{U}`$(S)={$`e_{1}`$,$`e_{2}`$}. Both U shores are connected by bridgelessness.
Orient the two cut coordinates outward from S. Let $`v_{i}`$ in S and $`w_{i}`$
in B be the physical endpoints of $`e_{i}`$. The vertices $`v_{1}`$,$`v_{2}`$ are distinct:
if both were v, U[S] connectivity would require an internal edge at v,
and subcubic degree leaves exactly one such edge. It would be a bridge
separating S minus {v} in U, impossible. The same proof gives $`w_{1}`$≠$`w_{2}`$.
Every unused physical cut current still has its literal old value. **GP1**

Let $`F_{v}`$ be the divergence at v in S from those fixed unused cut edges,
and set $`\overline b`$=b(S)-$`\sum_{S}`$ $`F_{v}`$. The $`e_{1}`$-private witness has first cut value
zero and a nonzero second value, so $`\overline b`$≠0. The full possible nonzero
traces therefore have the form

```math
(z,\overline b-z),\qquad z\in P=\mathbb F_5\setminus\{0,\overline b\},\qquad |P|=3.
```

Define $`\mathcal R_S`$,$`\mathcal R_B`$ as the FULL shore response sets with boundary b, fixing
every internal and crossing unused physical edge at j. Both are nonempty
by an internal private index on the opposite shore, and they are disjoint
by the literal gluing contradiction. The old reference realizes an $`\mathcal R_B`$
state, since B is pole-free. Hence $`|\mathcal R_B|`$ is one or two. **GP2**

If $`|\mathcal R_B|`$=1, BC removes B using its old reference exterior, preserving
the entire original lifted reference and all its objectives. Assume
from now on that $`|\mathcal R_B|`$=2. Then $`\mathcal R_S`$={$`z_{0}`$}, where $`z_{0}`$ is the remaining
member of P, and

```math
\mathcal R_B=\mathbb F_5\setminus\{0,\overline b,z_0\}.\tag{GP3}
```

For each r in $`\mathcal R_B`$ choose one complete actual realization $`\sigma_{r}`$ on B
and all incident edges, including every fixed unused incidence. At the
reference state $`r_{0}`$ choose $`\sigma_{r_0}`$ to be exactly the old reference
there. These are whole physical assignments, not independent port data.

## 13. The charged path and the exact return

Delete B and all its incident physical edges. Keep every edge of $`\Gamma[S]`$,
including unused edges. Add fresh distinct vertices a,b and the oriented
path

```math
v_1\xrightarrow{h_1}a\xrightarrow{h_2}b\xrightarrow{h_3}v_2.
```

Call this graph $`\Gamma'`$. It is simple and connected. Every retained
degree is no greater than its old degree, and the new degrees are two.
Its order drops strictly when |B|>2 and is unchanged when |B|=2.
No inherited girth assertion is made. Define its boundary b' by

```math
b'(v)=b(v)-F_v\ (v\in S),\qquad b'(a)=-z_0,\qquad b'(b)=z_0-\overline b.\tag{GP4}
```

It is balanced: $`\sum_{S}`$ b'=$`\overline b`$ and the two new values sum to -$`\overline b`$.
The two new values are nonzero because $`z_{0}`$ is in P.
Whenever the extra divergence is supported on S, the two new vertex
equations force the path currents to be

```math
(h_1,h_2,h_3)=(z,z-z_0,z-\overline b).\tag{GP5}
```

All three are nonzero exactly when z lies in $`\mathcal R_B`$. At the retained ends
their outward contributions are z and $`\overline b`$-z, exactly the two old cut
currents. Thus every nowhere-zero assignment of boundary b'+kappa,
with kappa supported on S, lifts through $`\sigma_{z}`$ to an actual assignment
on $`\Gamma`$ of boundary b+kappa. Every omitted unused crossing or B-internal
edge has its recorded value; retained edges keep
their actual $`\Gamma'`$ currents. Conversely a source assignment with the same
fixed unused currents and branch state in $`\mathcal R_B`$ descends, even if its B
interior was a different realization of that same state. **GP6**

In particular b' is absent. The new reference uses old j on $`\Gamma[S]`$
and path state $`r_{0}`$. It has error 2($`e_{p}`$-$`e_{q}`$) and lifts EXACTLY to old j.
The construction also composes with every previously recorded original
exterior. There is no free one-edge replacement: the third forbidden
parameter $`z_{0}`$ is enforced by the actual middle edge $`h_{2}`$.

## 14. Every new edge has a genuine private witness

Each old private index f internal to S has a nonzero b assignment on B,
so its cut state is in $`\mathcal R_B`$. Descending gives a b'-private witness at f.
Every old retained-pair response similarly descends with its same error.

For $`h_{1}`$, restrict the old $`e_{1}`$-private witness to S. Its used cut trace
is (0,$`\overline b`$). Put path currents (0,-$`z_{0}`$,-$`\overline b`$). All old retained edges
and the last two path edges are nonzero; the sole zero is $`h_{1}`$.
For $`h_{3}`$ use the old $`e_{2}`$-private witness and path currents
($`\overline b`$,$`\overline b`$-$`z_{0}`$,0). Again there is exactly one zero.
For $`h_{2}`$ use a full S realization of its actual state $`z_{0}`$ and path
currents ($`z_{0}`$,0,$`z_{0}`$-$`\overline b`$). Thus EVERY edge of $`\Gamma'`$ has a private
witness, including all three new edges. **GP7**

These new private witnesses do not themselves lift by GP6: their path
parameter is one of the forbidden values. In particular a zero at $`h_{2}`$
does not assert an original private edge inside B.
Every old unused retained edge remains fixed in these new private
witnesses, apart from its own private zero, and in all descended pairs.

The same $`h_{2}`$-private witness, with $`h_{2}`$ filled by any t in $`\mathbb F_5^*`$, has error
t($`e_{a}`$-$`e_{b}`$). Thus the new/new pair is fully available. Filling any other
private edge likewise gives every error magnitude at its endpoints.
Both new vertices also have an actual pair response with BOTH attachment
vertices: the adjacent cases use the corresponding private edge. For
a,$`v_{2}`$, starting from the $`h_{2}`$-private witness, put t on $`h_{2}`$ and add t to
$`h_{3}`$. This has error t($`e_{a}`$-$`e_{v_2}`$); choose t in {2,-2} avoiding the one
value that would zero $`h_{3}`$. For b,$`v_{1}`$ use t on $`h_{2}`$ and add t to $`h_{1}`$,
giving t($`e_{v_1}`$-$`e_{b}`$), again avoiding at most one value. **GP8**

## 15. What every actual cross-cut pair row supplies

Fix v in S and w in B. Write its chosen old pair response with error
t($`e_{v}`$-$`e_{w}`$), t in {2,-2}, and let its outward used cut trace be ($`z_{1}`$,$`z_{2}`$).
The fixed unused cut values and shore equation give

```math
z_1,z_2\ne0,\qquad z_1+z_2=\overline b+t.\tag{GP9}
```

Keep that response on $`\Gamma[S]`$. Put $`h_{1}`$=$`z_{1}`$ and $`h_{3}`$=-$`z_{2}`$. There are two
possible placements of its compensating error on the new vertices:

```math
\begin{array}{c|c}
\text{error}&\text{middle current}\\\hline
t(e_v-e_a)&h_2=\overline b-z_0-z_2
\\ t(e_v-e_b)&h_2=z_1-z_0
\end{array}\tag{GP10}
```

For the first choice, the a divergence is -$`z_{0}`$-t and the b divergence
is $`z_{0}`$-$`\overline b`$; for the second these are -$`z_{0}`$ and $`z_{0}`$-$`\overline b`$-t. All retained
vertex equations hold because their two outward cut contributions are
still $`z_{1}`$,$`z_{2}`$. The only possible new zero is the displayed middle value.
These two middle values cannot both be zero, since that would make
$`z_{1}`$+$`z_{2}`$=$`\overline b`$ contrary to t≠0. Therefore EVERY actual cross-cut pair
row supplies at least one of the two new/retained responses.

More precisely, if $`\Gamma'`$ has no nonzero pair response between a and
a fixed v in S, EVERY chosen old row between v and ANY w in B must have
$`z_{2}`$=$`\overline b`$-$`z_{0}`$. If the pair b,v is unavailable, every such row must have
$`z_{1}`$=$`z_{0}`$. Both failures cannot occur for the same v. These are simultaneous
constraints on the actual common-source rows; they do not force either
individual middle value in GP10 to be nonzero. **GP11**

No all-four-magnitude enlargement of the old common support is used.
Indeed including all adjacent magnitudes would force every physical
edge into that support, because the edge's current in a response at
its own endpoints must equal the response magnitude. One cannot import
such rows into an earlier fixed-unused exterior without checking it.

## 16. The exact original minimum and remaining merger obstruction

Restrict the reference class on $`\Gamma'`$ to nowhere-zero assignments with
error ±2($`e_{r}`$-$`e_{s}`$) at distinct r,s in S. GP5--6 gives a canonical actual
lift of EVERY such reference to the previous source and hence to G.
By ML the result is an original corrected-allocation tuple. Evaluate
any original objective on that whole lifted tuple, including every
omitted vertex and edge. If the old reference attained an original
minimum, every such lifted cost is at least that minimum, while the
new reference $`r_{0}`$ lifts to the old one exactly. Thus the minimum of
this PULLED-BACK objective over this reference class is exactly the
old original minimum. No unweighted reduced objective is substituted.

This applies to the negative-family/middle objectives, the flexible
count, and later lexicographic refinements on their legitimate domains.
It does not assign independent constant costs to the two ports. The
two $`\sigma_{r}`$ assignments retain every original current, and the full
family and flexible costs are computed as in ML10--11 after composing
the actual return. There is no proved bound on these state costs. **GP12**

For comparison, take a vertex partition of $`\Gamma'`$ maximal under
coarsening among those whose pushed boundary is still absent. Such a
partition exists because the finite collection contains the discrete
one. Its quotient is fully vertex-identification-critical.
No part can contain two vertices of S, since that pair quotient is
already flowable and all its coarsenings are flowable. No part can contain
both a,b, by GP8. Consequently each nontrivial part is exactly one of
the new vertices together with ONE retained vertex. There are at most
two such mergers, with distinct retained partners if both occur.

Any such merged pair must itself be unavailable. In particular it is
nonadjacent, since every edge has a private witness, and neither
attachment vertex can be a partner, by GP8. The quotient has maximum
degree at most five before deleting any resulting loops: each merger
combines a degree-two new vertex with a degree-at-most-three retained
vertex. This proves a bounded description of the EXTRA quotient
identifications, not a bound on the remaining graph. **GP13**

This quotient operation is not covered by the physical lift GP6.
Splitting a merged vertex may leave separate errors at a or b; those
errors invalidate the ordinary two-state equations GP5. A quotient
reference therefore need not lift through either canonical $`\sigma_{r}`$,
nor give only two original pole errors. Full ordinary criticality after
these mergers cannot be combined with the original minimum from GP12
without an additional physical argument. The frozen-opposite-port
constraints in GP11 identify that remaining argument precisely.

Finally let $`\mathcal D(\Gamma)=3|V(\Gamma)|-2|E(\Gamma)|`$. The new path has two
vertices and three edges, so its net contribution to D is zero.
Exact edge counting gives

```math
\mathcal D(\Gamma')-\mathcal D(\Gamma)=|\delta_\Gamma(B)|-\sum_{v\in B}(3-\deg_\Gamma(v)).\tag{GP14}
```

The cut is the ENTIRE physical cut, not the two-edge used-support cut.
Charge need not decrease. Nor is $`\Gamma'`$ asserted to retain the original
girth, the same selected bits at its new vertices, or an original-order
minimal-counterexample property. The proved advance is a finite physical
branch response with an exact original-minimum baseline and the explicit
partial pair source GP7--11; finite-core forcing remains open.

## Written-proof review and remaining scope

The author and two independent flow reviewers each read and passed the complete BC1–12, ML1–16 and GP1–14 arguments. The BC reviews reopened the full APC/PCF private and pair sources. The ML reviews checked the original GI allocation and complete negative family, the exact objective hierarchy, every pole total and the capacity-three pole rectangle. The GP reviews checked all three forbidden path parameters, actual new-edge private witnesses, both cross-cut error placements, the original-pole return and the at-most-two merger restriction.

The complete mathematical scratch hashes are BC `fc9b1ba19b6b5855e48997b76ba94a2eecab9ee5db8c67e8df1effc8ca4ba765`, ML `c28397308415cf396b42834eac03292da98502ef6b831ccd21bcda5b0f6435d7`, and GP `a1a2f6029329537efbd1fb8e49fcaf442707b874cf141b16073f607b59524a65`. The three-flow PF argument supplied the pole-rectangle proof pattern, and its EC argument motivated the exact objective evaluated after physical return. Their capacity-one and one-edge conclusions are not imported into the capacity-three or three-edge source.

The author, coordinating reviewer and independent three-flow reviewer each read and passed the entire saved proof and both navigation diffs. The final seven command-only markup corrections were also read and checked; all mathematical claims remain those of the reviewed drafts. No external theorem, formal verification, forced cost decrease or finite-core/order theorem is claimed. The separate fixed-allocation branch-switch continuation is not included here.
