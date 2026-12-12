# Freely paired paths in the original common orientation fiber

**Reviewed partial research, December 1, 2026.** The full original minority profile gives
an integral packing statement when the terminal pairing is free. After
removing at most four exceptional vertices, the maximum number of
vertex-disjoint directed terminal paths, with any specified bipartition
of their ends, is the SAME in every orientation of the common original
integer fiber. One complete cut formula determines it. This does not
give a lower bound for that maximum from the undirected attachment rank.

## 1. The actual source supplies safe terminal degrees

Use the whole changed support $`K`$ and the two actual orientations
$`D_0,\widehat D_1`$ of
[CC1--13](FULL-CHANGE-SUPPORT-AND-COMMON-PATHS.md). Their unchanged
physical edges are $`U=E(G)\setminus K`$. Let $`p,q`$ be the old
prescribed-error poles and let $`v_1,v_2`$ be the exterior ends of the
two changing ports. Coincidences are allowed. Put

```math
X=\{p,q,v_1,v_2\},\qquad H=(V(G)\setminus X,U[V(G)\setminus X]),
\qquad A=V(K)\setminus X. \tag{DP1}
```

Keep every original edge incident with $`X`$ fixed, as well as every
edge of $`K`$. Let $`d(v)`$ be the actual outgoing total of
$`D_0|_H=\widehat D_1|_H`$. Orientations of
$`H`$ with totals $`d`$ give exactly the permitted common changes on
these free edges. No physical attachment is discarded from the global
lift. **DP2**

Every vertex of $`H`$ is an original nonpole. The
[actual LG3 table](ORIGINAL-MINIMUM-AND-TWO-STATE-COMPRESSION.md#1-the-global-lift-and-every-poleowner-case) gives
minority degree at most one in $`D_0`$. Removing fixed incidences cannot
increase either directional degree, so every orientation in this fiber
satisfies

```math
\min\{d(v),\deg_H(v)-d(v)\}\le1. \tag{DP3}
```

The terminals satisfy a stronger property: each $`a\in A`$ is either
one-directional in $`H`$, or has degree at most two there. Here is the
complete source check. A neutral vertex of $`K`$ has used degree two,
one incoming and one outgoing. Its original minority is exhausted,
so all unused edges have the same direction. At a changed-color vertex
of $`W=P\cup Q`$, CC6 gives used degree three or five. In the latter
case there is no unused edge. In the former case the used edges are
co-oriented. An original degree-five vertex has unused degree two and
one edge in each direction: its original outgoing total changes between
one and four. An original owner has degree four and only one unused
edge. The exterior ends and old poles were placed in $`X`$. Removing
edges incident with $`X`$ preserves all these conclusions. Thus

```math
\boxed{a\in A\ \Longrightarrow
 d(a)\in\{0,\deg_H(a)\}\ \text{or}\ \deg_H(a)\le2.} \tag{DP4}
```

Both DP3 and DP4 depend only on the fixed totals and physical degrees.
They therefore hold in EVERY orientation of the stated fiber, not
only the initial reference. Isolated vertices cause no exception.

## 2. A global integral packing formula

Fix any subset $`S\subseteq A`$. An admissible path is a nonempty
directed path beginning in $`S`$, ending in $`A\setminus S`$, and
having no other vertex in $`A`$. Its ends are distinct. Write
$`\nu_D(S)`$ for the largest number of pairwise vertex-disjoint
admissible paths in an orientation $`D`$ of the fixed fiber.

Give each directed physical edge of $`D`$ capacity one. Add a new
source with one capacity-one arc to each $`a\in S`$, and add one
capacity-one arc from each $`a\in A\setminus S`$ to a new sink.
An integral maximum flow exists. At a nonterminal the selected incoming
and outgoing totals are equal; DP3 makes each at most one. At a terminal
having both directions, DP4 gives one incoming and one outgoing edge.
Injecting a unit exhausts its outgoing slot and leaves no incoming unit,
and extracting a unit similarly leaves no outgoing unit.
A one-directional terminal cannot be both an endpoint
and a transit vertex either. The source and sink terminal sets are
disjoint. Consequently an integral flow is a union of physically
vertex-disjoint directed source-to-sink paths and directed cycles, once
the two artificial vertices and their arcs are removed. Delete the
cycles. **DP5**

A remaining path may pass through terminals whose artificial arcs are
unused. List its terminals in their path order. The list begins in
$`S`$ and ends in $`A\setminus S`$, so some consecutive pair has
those two types in that order. Retain the segment between that pair.
This gives an admissible path, and doing this independently preserves
both the number of paths and vertex-disjointness. Conversely any
admissible packing supplies an integral flow. No prescribed matching
of individual terminal pairs is imposed. **DP6**

The capacity of a cut encoded by $`Y\subseteq V(H)`$ is

```math
\mathop{\mathrm{out}}_D(Y)+|S\setminus Y|
                +|(A\setminus S)\cap Y|.
```

The finite integral max-flow/min-cut argument therefore proves

```math
\boxed{\nu_D(S)=\min_{Y\subseteq V(H)}
 \bigl[d(Y)-e_H(Y)+|S\setminus Y|+|(A\setminus S)\cap Y|\bigr].}
\tag{DP7}
```

We used the exact identity
$`\mathop{\mathrm{out}}_D(Y)=d(Y)-e_H(Y)`$, with all retained
physical multiplicities. In particular the right side is independent
of $`D`$. Reorienting the common fiber cannot increase this packing
number even if the admissible paths themselves and their pairing are
chosen again. It can change their lengths and their individual pairs.
**DP8**

Maximizing DP7 over the finitely many $`S\subseteq A`$ gives the
maximum number of vertex-disjoint directed $`A`$-paths with freely
chosen ends and directions. Every such packing determines a suitable
$`S`$ by placing its initial ends there and its final ends outside.
This maximum too is invariant throughout the common fiber. No
interchange of the maximum over $`S`$ and the minimum over $`Y`$
is asserted. **DP9**

## 3. Whole-cut certificates and the remaining source gate

For a fixed $`S`$, if the value in DP7 is less than an integer $`r`$,
one actual shore $`Y`$ certifies it, with the sum of its outgoing
capacity and misclassified terminals at most $`r-1`$. The complete
minimizer family is closed under union and intersection: its objective
is an outgoing-cut function plus a modular terminal function, hence
submodular. Both the value and this family are independent of the
chosen realization of the integer fiber. For value zero this reduces
to an outgoing-closed shore with $`Y\cap A=S`$. **DP10**

The undirected packing in CC11 loses at most $`|X|\le4`$ paths
on deleting $`X`$, since those paths were vertex-disjoint. Its remaining
paths have ends in $`A`$ and interiors outside $`A`$, and lie in $`H`$.
Hence the SAME original graph supplies at least

```math
\max\left\{0,\left\lceil\frac{5k+6z+2}{32}\right\rceil-4\right\}
\tag{DP11}
```

undirected $`A`$-paths. DP7 does not convert this count into a directed
count. The cut formula does not bound the number of incoming physical
attachments; it charges outgoing capacity and the stated terminal terms.
An original-source lower bound for the right side, for some terminal
bipartition $`S`$, remains necessary. Neither physical disjointness nor
the original minority bound alone supplies it.

Every orientation returned here keeps the original $`A_0`$, its poles
and complete negative family, because every original outgoing total
is unchanged. It also keeps the second state's literal CC3 boundary
and the exact change support $`K`$. As in CC13, this enlarged common
fiber need not keep the earlier singleton exterior realization. No
new closest-state minimum, short path, comparable endpoint pair,
strict objective descent or original-order bound is asserted. **DP12**

## Written-proof review

The author and independent five-flow reviewer read and passed the complete
DP1--12 proof at
`4fd6cac6cbb8d8947d743212d12a1463f2842bbc763e77dd157aa8cabc88fc90`.
Both reopened the actual CC source and LG3 original minority table.
The five-flow reviewer checked all of LG1--4 and CC1--11/13, including
the safe terminal cases, endpoint versus transit exclusion, consecutive
terminal trimming, full minimizing-shore family and four-vertex loss.
The original selected set and former exterior/closest-state limitations
remain explicit. The elementary integral network construction is given
in the proof. No external packing theorem, numerical certificate or
Lean verification is used.
