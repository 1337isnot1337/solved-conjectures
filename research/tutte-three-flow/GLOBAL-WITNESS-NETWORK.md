# A global four-colour network for the three-corner response

This is a structural continuation of the
[exact three-corner core](THREE-CORNER-CORE.md). It gives simultaneous
expansions, an exact bipartite factor problem and a family retaining all
charged contraction sectors. These constructions preserve the full
marked support. They do not give a finite-core or order bound, and no
marked-minimality argument is applied to the additional cubic vertices.

Let $`T`$ have one cubic vertex $`r`$, quintic vertices elsewhere and
distinct oriented ordinary edges $`g,h`$. Its nowhere-zero
$`\mathbf F_3`$-flows have exactly the normalized support

```math
\mathcal R(T)=\{(++),(+-),(-+)\},\qquad b_r=1.
```

The construction below only needs this response and these degrees. The
stronger cut and endpoint properties of the minimum core remain
available, but are not inferred for its expanded graphs.

## 1. Four witness columns and two vertex types

Choose normalized flows $`f_0,f_1,f_2`$ realizing the three corners in
the displayed order. Orient every edge so that $`f_0=1`$. The column
of an edge across these witnesses is one of

```math
z_0=(1,1,1),\quad z_1=(1,1,-1),\quad
z_2=(1,-1,1),\quad z_3=(1,-1,-1).
```

Call its index its colour. The $`r`$-star has colour zero, $`g`$ has
colour one and $`h`$ has colour two. Put $`c=(1,-1,-1,1)`$. The three
witness rows have rank three over $`\mathbf F_3`$, and their kernel
is spanned by $`c`$. Therefore every vertex's conservation coefficient
row, grouped by colour and reduced modulo three, is either zero or
$`\lambda c`$ for $`\lambda\in\{1,-1\}`$.

Colour three and a nonzero coefficient row must both occur. If every
row were zero, any independent nonzero scalar assignment $`t_i`$ to
the four colours would conserve, including $`t_0=1,t_1=t_2=-1`$, which gives the missing
corner. If colour three were absent, the zero fourth coefficient would
force every row to be zero. This argument concerns assignments constant
on witness-colour classes; it does not identify those edge values in
every flow of $`T`$.

At a nonzero-row quintic all four colours occur, and one colour $`j`$
occurs twice. Its two incidences have the same outward sign
$`-\lambda c_j`$ in $`f_0`$; each single colour $`i`$ has sign
$`\lambda c_i`$. Indeed, all four coefficients are nonzero, so the
multiplicities are $`2+1+1+1`$, and opposite signs at the doubled
colour would give a zero coefficient. The unique minority colour in
$`f_0`$ is the other member of $`\{0,3\}`$ or $`\{1,2\}`$ containing
$`j`$.

At a zero-row quintic the incidences split into a same-colour,
same-sign triple and a same-colour cancelling pair. The two colours
may agree. Each nonempty colour group with zero coefficient needs at
least two incidences, so the only partitions of five are $`3+2`$ and
$`5`$. A triple has equal signs and a pair has opposite signs. In the
one-colour case, pair the unique minority with one majority incidence.
These decompositions hold simultaneously in all three witnesses,
because a fixed colour rescales all its incidences by the same sign.

## 2. Simultaneous expansion and full lifting

At each nonzero-row quintic $`v`$ with duplicated colour $`j`$, replace
$`v`$ by a cubic $`c_v`$ carrying the two $`j`$ legs and a quartic
$`d_v`$ carrying the other three legs. Join them by an edge of colour
$`j`$. In each witness give this edge the same outward-from-$`c_v`$
value as the two old legs. The cubic conserves because three equal
values sum to zero. The quartic's four outward values are

```math
\lambda c_i z_i,\qquad i=0,1,2,3,
```

evaluated in that witness, so it conserves too.

At a zero-row quintic, separate its cancelling pair at a degree-two
vertex and retain its uniform triple at a cubic $`c_v`$, without a
joining edge. Each witness descends, and every flow on these two pieces
conserves at the old quintic when they are identified again. The
nonzero-row internal edges form a matching $`M`$ saturating the
quartics, with distinct cubic partners. Save this matching and all
zero-row identification data. The unmatched cubics are $`r`$ and the
zero-row cubic pieces.

Suppress degree-two vertices into maximal wire paths. A component
consisting entirely of degree-two vertices is an independent flow
cycle. It cannot contain both marks, since their values would then be
proportional in all three witnesses. If it contains exactly one mark,
fix a witness in which the other mark is negative. Reversing this
independent cycle while keeping $`b_r=1`$ produces the forbidden
corner. Thus such circles are unmarked and may be set aside with a
fixed nonzero flow. Marked paths retain their oriented values, and
the two marks cannot coalesce on one wire: that would impose
$`g=\pm h`$ in all three witnesses.

Call the remaining cubic/quartic multigraph $`H_4`$. Every quartic has
one edge of each colour and every cubic is monochromatic. All its
flows lift to $`T`$ preserving $`r,g,h`$, while all three witnesses
descend. Hence its **full** normalized marked support is exactly
$`\mathcal R(T)`$.

More generally, restore any subset of the old vertices: contract any
subset of $`M`$ and restore any subset of the zero-row identifications,
undoing wire suppression where necessary. Every intermediate flow maps
to $`T`$ by the remaining restorations, and every witness still exists.
Consequently every partial restoration has exactly the same support.
Restoration may add flows but cannot add the fourth marked state.

This stability includes charged sectors. After contracting an edge of
$`M`$, its value in the cubic/quartic expansion is uniquely the negative
sum on the cubic's two old legs. That value may be zero. Thus contracting
a subset permits arbitrary $`\mathbf F_3`$ values, including zero, on
those matching edges; it does not require all of them to be zero.
Discarding these sectors would discard part of the original condition.

The expanded graphs need not belong to any of the minimum classes
$`R,P,T`$: their numbers of cubic vertices and their small cuts change.

## 3. The expanded graph is bipartite

Take the componentwise product $`\nu=f_0f_1f_2`$ of the witnessed edge
orientations. Its value on colour $`i`$ is $`c_i`$. At a quartic the
product of the three outward witness values at each incidence is

```math
(\lambda c_i)^3\prod_{k=0}^2(z_i)_k
=\lambda c_i^2=\lambda.
```

Every quartic is therefore a source or a sink in this orientation.
Each cubic also has a uniform product phase. Along a suppressed
degree-two path the product transports consistently, with opposite
values at its ends. Every edge of $`H_4`$ consequently joins a product
source to a product sink. In particular $`H_4`$ is bipartite and
loopless; parallel edges cause no problem. The product phase at
$`r`$ is $`1`$, and the values on the oriented $`g,h`$ are $`-1`$.

## 4. An exact factor problem

Every nonzero assignment on $`H_4`$ is obtained from $`\nu`$ by reversing
an edge set $`F`$. It is a flow exactly when

```math
\deg_F(v)=2\quad\text{at each quartic},\qquad
\deg_F(v)\in\{0,3\}\quad\text{at each cubic}.
```

A quartic source or sink conserves precisely after two reversals; a
cubic conserves after none or all three. This is a bijection for all
flows, not merely the chosen witnesses. The forbidden corner would
be supplied by a factor satisfying

```math
F\cap\delta(r)=\varnothing,\qquad g\notin F,\qquad h\notin F.
```

The three whole colour-pair unions $`\{1,2\},\{1,3\},\{2,3\}`$ are
factors giving respectively the three known normalized corners. Their
complements give the global negatives.

Deleting the quartics gives an equivalent four-partite Boolean
description. Each connected monochromatic cubic piece has all its
edges selected or all unselected, so it contributes one Boolean
variable, of its colour, at all its quartic ports. A direct
quartic--quartic edge contributes a separate variable. Every quartic
sees four variables of different colours satisfying

```math
x_0+x_1+x_2+x_3=2\quad\text{over the integers}.
```

The forbidden state pins the variables carrying $`r,g,h`$, of colours
zero, one and two, to zero. This description is exact for $`H_4`$;
variables with the same colour are not all identified. Restoring
$`M`$ and the zero-row identifications relaxes some of these constraints,
yet the three-corner support survives every partial restoration.

A bare exact-2-in-4 instance can forbid three zero pins, so it alone
cannot establish the desired flow. A structural exchange or compression
theorem must also use the saved graphical incidence and restoration
data.

## 5. Minimum-overlap terminal networks

Choose the three witnesses to minimize the number of colour-three
edges. On each connected component of the colours $`\{1,3\}`$, the
restriction of $`f_0`$ is an $`\mathbf F_3`$-circulation. Reverse a
component avoiding $`g`$ in $`f_0`$, then reorient its edges to make
the new first witness equal to one. Its colours change from one to
two and from three to zero. All marked data remain fixed, so a
colour-three edge on that component would contradict the minimum.
Every colour-three edge thus belongs to the $`\{1,3\}`$ component
containing $`g`$. The symmetric $`\{2,3\}`$ argument roots every such
edge at $`h`$.

On a $`\{0,3\}`$ component avoiding $`r`$, restrict $`f_1`$ instead.
Reversal changes zero to two and three to one, preserving all marked
data. Hence every colour-three edge also belongs to the
$`\{0,3\}`$ component containing $`r`$.

The same reversals apply to directed cycles. In $`\{0,3\}`$ oriented
by $`f_1`$, a directed cycle cannot traverse the source or sink $`r`$;
therefore no such cycle contains a colour-three edge. In the
$`\{1,3\}`$ and $`\{2,3\}`$ networks oriented by $`f_0`$, any directed
cycle containing colour three must contain $`g`$ or $`h`$, respectively.

These are simultaneous global switching constraints, not a width bound.
After the zero-row split, degree-three vertices in a pair network are
sources or sinks. Large undirected routing networks can remain without
directed cycles. Extracting a few terminal paths would lose incidence
and charged-state information.

## 6. A uniform matching and all charged switch sectors

There is a variant with one matching edge for **every** old quintic.
At a zero-row vertex choose two legs of the uniform triple for $`c_v`$,
and put the remaining triple leg and cancelling pair at $`d_v`$. Join
them with the nonzero cubic phase used above. The new quartic has two
opposite equal-colour pairs, possibly all of one colour, and all three
witnesses descend.

Call this expansion $`E`$. Its internal matching $`M`$ saturates every
quartic and every new cubic; only $`r`$ is unmatched. Contracting all
of $`M`$ returns $`T`$ without separate zero-row identifications. Every
partial contraction again has exactly the three-corner support.

Proper four-colour quartics are product sources or sinks. The paired
quartics have two incoming and two outgoing product-oriented edges.
A legal flip set at a paired quartic selects equally many incoming and
outgoing edges: none, all four, or one of each. Each choice is constant
on the pairs of one of the two directed incoming-to-outgoing pairings.
Conversely, either pairing transports every legal nonzero wire flow.

Thus the full support of $`E`$ with every matching edge nonzero is the
union of the supports obtained by independently routing its paired
quartics through those two pairings. After smoothing paths, the
non-circular part of each routed graph is bipartite, with source/sink
cubics and proper quartics, and has the factor description above.
**This union preserves support, not counting multiplicity:** the
none-selected and all-selected flip states fit both pairings.

Retain all circle components and marked positions in each route. A
particular route may lose witnesses, put one mark on a circle, or put
both marks on the same wire. Its support is a subset of the three
corners, and only the union is asserted to equal all three. The
colour-preserving routing at every paired quartic gives the first
expansion and does retain all three witnesses.

Routing does not include the zero matching values permitted by
contraction. For $`Z\subseteq M`$ these have a separate exact
description. At each $`c_vd_v\in Z`$, remove $`c_v`$ and that edge,
smooth the two old legs of $`c_v`$ into a wire, and let $`d_v`$ become
cubic on its other three legs. Leave every matching edge outside
$`Z`$ in place. Call the result $`E_Z`$, keeping marked positions and
all circles.

A flow of $`E_Z`$ is precisely a flow assignment on $`E`$ with zero
values exactly on the matching edges in $`Z`$ and nonzero values on
all other edges. At $`c_v`$, zero forces its two old legs opposite;
at $`d_v`$, zero forces the remaining three legs uniform. Conversely
these conditions give the unique zero-edge lift. A flow of $`T`$
uniquely determines every internal matching value by its pair sum, so

```math
\mathcal R(T)=\bigcup_{Z\subseteq M}\mathcal R(E_Z).
```

For a partial contraction of $`S\subseteq M`$, take the union over
$`Z\subseteq S`$. Every $`E_Z`$ excludes the fourth state and
$`E_{\varnothing}`$ already realizes all three allowed states. The
partition by exact $`Z`$ is disjoint at the assignment level, before
optional suppression of independent circles. In contrast to the
routing union, it does not double-count assignments. For nonempty
$`Z`$, the graph $`E_Z`$ need not be bipartite in the product orientation
or retain a witness. No flowability claim is made for individual
charged sectors.

The structural compression target therefore retains this entire
matching-zero family and its partial-contraction responses. An equality
variable for a monochromatic cubic component describes its nonzero
slice only; replacing the component on that basis alone need not
preserve these charged sectors. No bounded graphical representative
or finite irreducible-core theorem is proved here.

## Verification and scope

On November 30, 2026, the coordinating agent and an independent
five-flow agent passed actual-file reviews of the complete integrated
argument and README. Their reviews include the four-column quotient,
expansion and mark retention, factor bijection, terminal-network
switching, uniform matching and every charged zero-set sector. The
support-only routing union is distinguished from the disjoint
assignment partition. Scoped Markdown and diff checks passed; no
graph census or numerical test was used. This is a written structural
reduction toward the open target, without formal verification or a
finite-order conclusion.
