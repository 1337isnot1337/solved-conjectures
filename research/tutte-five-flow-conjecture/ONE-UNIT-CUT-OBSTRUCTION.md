# A single-unit defect and its coupled cut cores

For each edge of an original minimum five-flow counterexample, a private
integer flow gives a bisection whose every balanced-valuation residual is
at least $`-1`$. Its negative shores are closed under intersection and
union, with no edges between their difference regions. The two endpoint
directions in the same witness have residual-four cores whose intersection
has residual zero and whose union has residual five; the deleted edge is
their sole difference-crossing edge.

A prescribed integer representative strengthens the single-defect result
to every ordered pair of vertices. The resulting bisection places those
vertices in opposite colours and localizes every negative shore between
them. The coupled residual-four identity above uses the original adjacent
private-flow witness; it is not inferred for the different all-pair witnesses.

These are global constraints on the entire cut family. They do not supply
an augmentation or an order bound. In particular, contracting a saturated
region produces a demand-zero vertex, so preserving the original allowed
vertex demands requires additional boundary information.

## 1. A private integer flow leaves at most one unit of deficit

Let $`G`$ be the original vertex-minimum bridgeless graph without a
nowhere-zero integer five-flow, after the [saved reductions](README.md#target-and-sources)
to a loopless simple cubic, three-edge-connected graph. Put $`n=|V(G)|`$.
Its cyclic-six and girth hypotheses remain available but are unnecessary
for the following inequalities.

Use the [saved balanced-valuation residual](TENSOR-SECTIONS.md#a-graphic-cut-exchange-outside-residuals-zero-through-two):

```math
\sigma_P(S)=7|S|-5|P\cap S|-3e_G(S)
=\frac{3|\delta_G(S)|-5(2|P\cap S|-|S|)}2.
```

A set $`P`$ is feasible if every residual is nonnegative. The whole-set
inequality gives $`|P|\le n/2`$. At equality, the inequalities for both
complementary shores are precisely Jaeger's balanced-valuation criterion
for a five-flow, in the form stated in
[Li et al., Theorem 2.5](https://www.lijiaao-dm-nk.com/pdf/pub/Jiaao01_Paritysub-5-flow_GC2015.pdf).

Fix an edge $`e=uv`$. Three-edge-connectivity makes $`G-e`$ bridgeless.
Suppress its two degree-two vertices. The resulting smaller bridgeless
multigraph has an integer five-flow by the original minimum. Unsuppress
and orient each edge in its positive direction, obtaining values in
$`\{1,2,3,4\}`$ on $`G-e`$. Each of $`u,v`$ has one edge in and one out;
every other vertex has outdegree one or two.

Write $`b_x=d^+(x)-d^-(x)`$. Then $`b_u=b_v=0`$, all other $`b_x`$ are
$`\pm1`$, and $`\sum_xb_x=0`$. If a shore has $`a`$ outgoing and $`c`$
incoming edges, conservation gives $`a\le4c`$ and $`c\le4a`$. Hence

```math
5|b(S)|\le3|\delta_{G-e}(S)|.
```

Let $`P=\{x:b_x=1\}`$. It has size $`n/2-1`$ and omits $`u,v`$.
Put $`z(S)=|S\cap\{u,v\}|`$ and let $`\epsilon(S)`$ indicate that
exactly one endpoint lies in $`S`$. Since

```math
2|P\cap S|-|S|=b(S)-z(S),\qquad
|\delta_G(S)|=|\delta_{G-e}(S)|+\epsilon(S),
```

we obtain

```math
\sigma_P(S)\ge\frac{3\epsilon(S)+5z(S)}2. \tag{U1}
```

Thus $`P`$ is feasible, with lower bounds $`0,4,5`$ according as a shore
contains zero, one, or two endpoints. The bisection $`A=P\cup\{u\}`$
satisfies

```math
\sigma_A(S)=\sigma_P(S)-5\mathbf1[u\in S]\ge-1. \tag{U2}
```

Every negative shore therefore has residual exactly $`-1`$, contains
$`u`$, and omits $`v`$. At least one exists, since a feasible bisection
would give a five-flow on $`G`$.

## 2. All negative shores uncross at once

Let $`\mathcal B=\{S:\sigma_A(S)=-1\}`$. The exact graphic identity is

```math
\sigma_A(S)+\sigma_A(T)-\sigma_A(S\cap T)-\sigma_A(S\cup T)
=3e_G(S\setminus T,T\setminus S). \tag{U3}
```

For $`S,T\in\mathcal B`$, the first sum is $`-2`$, while both remaining
residuals are at least $`-1`$. Equality is forced throughout:

```math
S\cap T,S\cup T\in\mathcal B,
\qquad e_G(S\setminus T,T\setminus S)=0. \tag{U4}
```

Consequently the common core $`R=\bigcap\mathcal B`$ and maximal shore
$`W=\bigcup\mathcal B`$ belong to $`\mathcal B`$, with

```math
u\in R\subseteq W,\qquad v\notin W. \tag{U5}
```

The induced graph $`G[R]`$ is connected. Otherwise its residual adds over
several components, each a proper subset of $`R`$ and hence nonnegative
by minimality, contradicting $`\sigma_A(R)=-1`$.

The induced graph $`G[V(G)\setminus W]`$ is also connected. If its
components were $`C_1,\ldots,C_j`$ with $`j\ge2`$, each proper shore
$`W\cup C_i`$ would have residual at least zero by maximality. Thus
$`\Delta_i=\sigma_A(W\cup C_i)-\sigma_A(W)\ge1`$. The components
have no edges between them, so these increments add to
$`\sigma_A(V(G))-\sigma_A(W)=1`$, a contradiction.

Every vertex of $`R`$ incident with its boundary belongs to $`A`$.
Indeed, for an unselected $`x\in R`$, minimality gives

```math
0\le\sigma_A(R\setminus\{x\})=-1-7+3d_R(x),
```

so $`d_R(x)=3`$. Conversely every vertex outside $`W`$ adjacent to $`W`$
is unselected: a selected such $`x`$ would give

```math
\sigma_A(W\cup\{x\})=-1+2-3d_W(x)\le-2,
```

contrary to U2. These statements concern the whole negative-shore family.

For $`S\in\mathcal B`$, write $`b_A(S)=2|A\cap S|-|S|`$. Then
$`3|\delta_G(S)|-5b_A(S)=-2`$, so for an integer $`m\ge1`$,

```math
|\delta_G(S)|=5m+1,\qquad b_A(S)=3m+1. \tag{U6}
```

These are saturating cuts for the same private integer flow: outgoing
boundary currents are all one and incoming currents all four. The edge
$`e`$ crosses every such shore. The case $`m=1`$ is a five-edge cut in
$`G-e`$ and a six-edge cut in $`G`$, which cyclic-six connectivity permits.
There is no bound on $`m`$ here.

## 3. The two endpoint cores share a zero-residual barrier

Keep the same $`P`$ and the same private flow. Since adding any vertex
would give a bisection, $`P`$ is inclusionwise maximal feasible. U1 and
maximality force the minimum residual among shores containing $`u`$ to
be exactly four; the same holds for $`v`$.

Let $`\mathcal C_u`$ and $`\mathcal C_v`$ be these two residual-four
families. No member contains both endpoints. Each family is closed under
intersection and union: both operations retain its endpoint, so U1 and
U3 force equality. Let $`R_u,R_v`$ be their minimal members. In particular
$`R_u`$ is the common core $`R`$ of Section 2.

For any $`S\in\mathcal C_u`$ and $`T\in\mathcal C_v`$, the edge
$`uv`$ joins their difference regions. Their intersection has residual
at least zero and their union at least five. Therefore

```math
8=\sigma_P(S\cap T)+\sigma_P(S\cup T)
  +3e_G(S\setminus T,T\setminus S)\ge0+5+3.
```

Every bound is attained, giving

```math
\sigma_P(S\cap T)=0,\qquad \sigma_P(S\cup T)=5,
\qquad E_G(S\setminus T,T\setminus S)=\{uv\}. \tag{U7}
```

In particular $`I=R_u\cap R_v`$ is a common zero-residual region, and
$`U=R_u\cup R_v`$ has residual five. In $`G-e`$ there is no edge between
the difference regions. Whenever $`I`$ or $`U`$ is proper and nonempty,
it is saturated by the same private flow: outgoing currents are one and
incoming currents four, and its cut size is divisible by five. The edge
$`e`$ does not cross either shore. The cases $`I=\varnothing`$ and
$`U=V(G)`$ are allowed.

## 4. The allocation defect and the missing augmentation

An edge of $`G-e`$ directed from $`x`$ to $`y`$ with current $`f`$ can
allocate $`f-1`$ of three units to $`x`$ and $`4-f`$ to $`y`$. Both
allocations lie in $`\{0,1,2,3\}`$. Conservation gives total allocation
two at an ordinary outdegree-two vertex and seven at an outdegree-one
vertex. Each of $`u,v`$ receives three.

Give $`e`$, oriented $`u\to v`$, formal current zero and allocation
$`(-1,4)`$. Every vertex now has its desired total two on $`A`$ and
seven outside $`A`$. Only this edge is illegal, by one unit at each end.
Replacing its allocation by $`(0,3)`$ makes every edge legal but leaves
totals three at $`u`$ and six at $`v`$.

For fixed vertex totals, a residual unit-path augmentation is the usual
allocation repair; the negative shores certify its failure here. Changing
the bisection changes some totals by five. The saved cardinality-preserving
exchange lemma does not supply such a simultaneous repair.

The common region $`I`$ makes the contraction issue precise. It omits
$`u,v`$, so its desired totals agree for $`P`$ and $`A`$. Its residual
zero means their sum is $`3e_G(I)`$. In a legal allocation on the incident
edges meeting those totals, every boundary edge must allocate zero to
$`I`$. Contracting its internal allocation therefore gives a vertex of
demand zero, rather than two or seven. Allowing changes of colour inside
$`I`$ changes the external demand by multiples of five and retains an
internal boundary-response constraint. Forgetting that constraint is
not an exact reduction.

There is also an elementary bound on monochromatic pieces of $`A`$.
For a connected component $`C`$ of $`G[A]`$, U2 gives
$`2|C|-3e_G(C)\ge-1`$. For a component of $`G[V(G)\setminus A]`$,
apply U2 to the complementary shore to get the same inequality. Since
$`e_G(C)\ge|C|-1`$, each component is a tree on at most four vertices.
A selected four-vertex tree is a negative shore and contains $`u`$;
an unselected four-vertex tree has a negative complement and contains
$`v`$. Thus each colour has at most one four-vertex component, and every
other component has at most three vertices. This weak-bisection consequence
does not bound the quotient's width or make mixed-shore inequalities
automatic.

The remaining target is an augmentation across these coupled regions that
creates no new negative shore, or a replacement preserving the complete
charged response. Neither is established here.

The [colour-changing exchange](COLOUR-CHANGING-CORE-EXCHANGE.md) supplies one
exact move: swapping the ends of an edge from the common negative core to
the exterior of all negative shores preserves the one-unit residual bound.
It identifies the entire new negative family and an extremal restriction
on monochromatic incidences, but does not yet remove the obstruction.

## 5. A balanced unit defect for every prescribed pair

For every ordered pair of distinct vertices $`u,v`$, there is a nonzero
integer preflow on all original edges, of absolute value at most four,
whose current divergence is $`-1`$ at $`u`$, $`+1`$ at $`v`$, and zero
elsewhere. In its positive orientation every cubic has outdegree one or
two, with $`u`$ of outdegree one and $`v`$ of outdegree two. The latter
endpoint conditions are part of the assertion.

**One prescribed integer representative.** Let $`r`$ be a nowhere-zero
$`\mathbf F_5`$-flow on an oriented graph, represented by entries in
$`\{1,2,3,4\}`$, and let $`B`$ be its incidence matrix. The polytope

```math
Bz=Br/5,\qquad 0\le z\le1 \tag{A1}
```

contains $`r/5`$ and is integral. For a direct proof, the fractional edges
at a vertex of this polytope cannot contain an undirected cycle: a small
signed cycle perturbation would preserve all constraints. They therefore
form a forest. A leaf of that forest would contradict integrality of the
divergence after removing the integral edges. Thus every polytope vertex
is integral.

If a specified edge $`h`$ has $`r_h=1`$, minimize $`z_h`$. An integral
optimum is at most the feasible value $`1/5`$, hence equals zero.
Consequently $`f=r-5z`$ is an integer five-flow with $`f_h=1`$ exactly.
This step prescribes one representative, without imposing simultaneous
conditions on other edges.

**Balanced splitting at a nonadjacent pair.** Suppose first that $`u,v`$
are nonadjacent. Identify them to a degree-six tip $`s`$ in $`J`$, keeping
the three incidence labels from each original vertex. The graph remains
three-edge-connected. Require connectivity three between all surviving
vertices and zero at the tip.

There is an admissible pair of two $`u`$-labelled incidences. Otherwise
their three distinct neighbors form a nonadmissible set. Lau–Yung,
[*Efficient Edge Splitting-Off Algorithms Maintaining All-Pairs
Edge-Connectivities*](https://cs.uwaterloo.ca/~lapchi/papers/splitting-off.pdf),
SIAM J. Comput. 42(3) (2013), Lemma 3.1, gives a dangerous shore $`X`$
avoiding $`s`$ with $`|\delta_J(X)|\le4`$. Its hypotheses hold: the tip
has degree six, no incident bridge, and maximum requirement three.
Parallel copies to a common neighbor are interchangeable for admissibility.
The whole set $`J-s`$ is not dangerous; its cut has size six. Restoring
$`u`$ inside $`X`$ makes all three of its incidences internal, so

```math
|\delta_G(X\cup\{u\})|=|\delta_J(X)|-3\le1, \tag{A2}
```

contrary to three-edge-connectivity, since $`v`$ remains outside.

Split this within-$`u`$ pair first, then completely split the tip while
preserving the survivor requirements. The cited paper's Theorems 1.1–1.2
and Section 1.1 supply this completion. There remain one $`u`$-labelled
and three $`v`$-labelled incidences, so every complete pairing has one
within-$`v`$ pair and one mixed pair. Denote the mixed new edge by $`h`$.

The resulting graph $`L`$ is a three-edge-connected cubic graph on
$`n-2`$ vertices. No split loop can occur: losing two incidences at a
cubic survivor would leave cut at most one, violating the preserved
connectivity. Thus $`h`$ is nonloop; parallel edges are allowed.
Original minimality gives an integer five-flow on $`L`$. Reduce it
modulo five and scale so that $`h`$ has residue one from its $`u`$-side
neighbor to its $`v`$-side neighbor. A1 supplies an integer lift with
$`h=1`$ exactly.

Lift the two within-vertex pairs through their original vertices, and
lift $`h`$ along the path through $`u`$, a new virtual edge $`uv`$, and
$`v`$. This is an integer five-flow on $`G+uv`$. Each degree-four endpoint
has outdegree two: each of its two paired paths enters and leaves once.
The virtual edge points $`u\to v`$ with current one.

Delete the virtual edge. Every original edge still has a nonzero integer
current of absolute value at most four. The current divergences are

```math
\partial f(u)=-1,\qquad \partial f(v)=1, \tag{A3}
```

and all others vanish. The endpoint outdegrees become one and two,
respectively. For adjacent $`u,v`$, use the private flow on $`G-uv`$ from
Section 1 and restore its original edge with current one directed
$`v\to u`$. This has exactly the same divergence and outdegree pattern.
The construction therefore covers every ordered pair.

**Exact cut inequalities.** Let $`A`$ be the outdegree-two vertices in
this positive orientation. Counting all outgoing edges shows that it is
a bisection, with $`v\in A`$ and $`u\notin A`$. For a shore with $`a`$
outgoing and $`c`$ incoming edges, its current divergence is
$`D(S)=\mathbf1[v\in S]-\mathbf1[u\in S]`$. The current bounds give

```math
D(S)\ge a-4c=\frac{5(a-c)-3(a+c)}2,
```

and hence

```math
\sigma_A(S)\ge\mathbf1[u\in S]-\mathbf1[v\in S]. \tag{A4}
```

Every residual is at least $`-1`$, and each negative shore contains $`v`$
but not $`u`$. There is at least one by the balanced-valuation criterion.
Thus the uncrossing, connected extremal shores and weak-bisection
conclusions of Sections 2 and 4 apply with any prescribed endpoints.
Equivalently $`P=A\setminus\{v\}`$ is feasible, has size $`n/2-1`$, and

```math
\sigma_P(S)\ge\mathbf1[u\in S]+4\mathbf1[v\in S]. \tag{A5}
```

Maximality makes the strong endpoint's minimum residual exactly four.
The other endpoint has only the lower bound one here. Section 3's
simultaneous residual-four identity is not asserted for this witness.
In allocation terms, deleting the virtual unit edge leaves totals six
at $`u`$ and three at $`v`$, while all ordinary totals are two or seven.

The split, prescribed representative and endpoint balance occur in one
construction. Witnesses for different pairs may disagree everywhere else;
no simultaneous global repair or full boundary-support claim follows.

## Written-proof review

On November 30, 2026, the coordinating researcher and independent
three-flow researcher passed the complete actual scratch proof, including
the same-witness quantifiers, connected extremal shores, U7, the exact
one-unit allocation and the weak-bisection consequence. The note reuses
the saved balanced-valuation characterization and original minimum class.
Both reviewers subsequently passed the complete saved note, README and
dependency navigation, including the demand-zero contraction paragraph.
Scoped Markdown and whitespace checks passed. No numerical test,
finite-order bound, or five-flow proof is claimed.

Both reviewers subsequently passed the complete actual Section 5 scratch
and the primary Lau–Yung statements used there. The checks include the
integral-polytope argument, dangerous-shore restoration, completion parity,
loop guard and exact endpoint signs. Both reviewers then passed the final
amended note, lead and README summary. Scoped Markdown and whitespace
checks passed.
