# The four cubic vertices cannot induce a connected tree

In the [closed seven-shore construction](SEVEN-SHORE-CRITICAL-DESCENT.md),
a four-cubic closure cannot have its four cubic vertices induce a connected
tree. An arbitrary-degree normalization returns the path placement to the
smaller phase minimum. For the claw placement, the same normalization makes
a published tame-canvas theorem applicable; the retained seven incidences
then contradict its degree bound.

Consequently the five-support terminal closure from the exceptional descent
has an isolated old zero-boundary cubic beside its added three-vertex path.
Its supported degree-two alternative is excluded. The disconnected placements
and ordinary order remain unresolved.

## 1. Exact input and measure

Keep the original distinct minima $`H,R,P,T`$ from the
[three-corner construction](THREE-CORNER-CORE.md#1-keep-the-three-minimum-classes-separate).
The source is an original ordinary seven-shore $`Z`$ of $`T`$. Its infeasible
fully partition-critical quotient is $`(Q,\beta)`$, with seven individual
nonzero incidences and $`b`$ supported vertices. The closure parameters satisfy

```math
(a,b)\in\{(1,5),(0,6),(0,7)\}.
```

For $`b=5,6`$ no final identification occurs. A four-cubic closure with
$`b=7`$ has precisely one fusion of a tree vertex with an old vertex of $`Q`$.
Write $`J`$ for the closure. It is simple, three-vertex-connected and fully
zero-boundary partition-critical, with only cubic-star three-cuts. Its
[low-cut structure](LOW-CUT-STRUCTURE.md) gives a quartic-singleton or
adjacent-cubic-pair shore for every four-cut, and makes every cubic-free
five-shore a quintic singleton. Other degrees may be arbitrary and at least
four.

Suppose its four cubic vertices induce a tree $`C_0`$. It is $`P_4`$ or
$`K_{1,3}`$, and $`\delta_J(C_0)=6`$. Put $`B=V(J)\setminus C_0`$.
Then $`|B|\ge4`$: for $`b=5`$, at most one old vertex is cubic and
$`|V(Q)|\ge5`$; for $`b=6`$, all six supported old vertices are in $`B`$;
for $`b=7`$, the fused vertex is noncubic and $`|V(Q)|\ge7`$.

The source bound is $`\mu(Q)\le\mu(T)-8`$. The tree closure costs
$`3b-5`$, and a final identification decreases measure by at least one.
Thus in all these four-cubic cases,

```math
\mu(J)\le\mu(T)+7.
```

Replacing $`C_0`$ by two disjoint new cubic stars retains its six external
edges, deletes four vertices and three internal edges, and adds two vertices.
The resulting graph $`K`$ therefore satisfies

```math
\mu(K)=\mu(J)-5\le\mu(T)+2
\le\mu(P)-4\le\mu(H)-38.
```

This compares with the actual minimum $`P`$, not only its upper bound in
terms of $`H`$.

## 2. Every two-star replacement is admissible

Partition the six old ports into two labelled triples and attach them to
new cubic vertices $`r,t`$. The graph $`J[B]`$ is connected: otherwise its
at least two components would be cubic-free shores of cut at least four,
contradicting $`\delta_J(B)=6`$. Hence $`K`$ is connected.

Cuts not separating $`r,t`$ are old cuts on shores $`U\subseteq B`$.
They have size at least four, and any such four-cut is a quartic star.
Neither $`U`$ nor its complement can be an adjacent pair of cubics, since
the complement contains all four old cubics. Every old five-shore inside
$`B`$ is a quintic singleton.

A cut separating $`r,t`$ has a shore $`U\cup\{r\}`$ and size

```math
\delta_J(U)+3-2h,
```

where $`h\le3`$ counts the $`r`$-ports entering $`U`$. The extreme
$`U=\varnothing,B`$ gives a new cubic star. For nonempty proper $`U`$,
size at most two requires $`h=3`$ and $`\delta_J(U)=4`$ or five. Then
$`U`$ is the corresponding quartic or quintic singleton. Let $`k\ge3`$
count its total old ports. The nonempty opposite subshore satisfies

```math
\delta_J(B\setminus U)=\delta_J(U)+6-2k.
```

If $`\delta_J(U)=4`$, then $`k=3`$ makes the opposite subshore another
quartic singleton, contradicting $`|B|\ge4`$; larger $`k`$ gives a cut
of size at most two. If $`\delta_J(U)=5`$, then $`k=3`$ similarly makes
the opposite subshore a quintic singleton, while larger $`k`$ gives a
cubic-free cut of size at most three. All these alternatives are impossible.

Thus $`K`$ is three-edge-connected, every three-cut separates $`r,t`$,
and every four-cut not separating them is a quartic star. Marking $`r,t`$
makes it admissible for the [original minimum](MARKED-CORE.md#the-counterexample-class-and-source-scope).
Its measure is smaller than $`\mu(H)`$, so it has a nowhere-zero 3-flow.
This holds for every triple partition.

## 3. Normalize all ordinary degrees simultaneously

Suppose every nowhere-zero flow of such a $`K`$ satisfies
$`b_r=\sigma b_t`$, for fixed $`\sigma\in\{1,-1\}`$. Add two identifiable
temporary $`rt`$ edges, obtaining $`K^+`$. It is at least four-edge-connected.
Every pair in

```math
O=\{r,t\}\cup\{\text{ordinary vertices of odd degree}\}
```

has local edge-connectivity at least five. A cut separating the cubics gains
two edges, and every other cut below five can only isolate an even quartic.
The number of ordinary odd vertices is even.

Apply [Mader's local-connectivity theorem](MARKED-CORE.md#there-are-exactly-three-cubic-marks)
to remove every even ordinary vertex completely, and then reduce each odd
ordinary vertex to degree five. Preserve all local connectivities between
the other surviving vertices at each step. Delete loops as they occur,
retaining their inverse-splitting histories; this changes no cut.

During an even-tip completion, every pair of other surviving vertices
retains connectivity at least four. An incident bridge would separate two
of them or isolate the current tip by one edge, impossible because its
nonloop degree is even. Thus all positive even degrees, including two,
can be processed. The vertices $`r,t`$ always survive.

Every odd surviving vertex has nonloop degree at least five, by its retained
connectivity to another member of $`O`$. Before processing an odd tip,
delete its existing loops, then split until its nonloop degree is five.
Splitting there cannot create a loop on that same vertex. At intermediate
degrees at least five, an incident bridge would again separate two other
survivors or isolate the current vertex by one edge. Later loops at an
already reduced degree-five vertex would contradict its retained local
connectivity. The splitting theorem therefore applies throughout.

The result $`K^{+\prime}`$ is loopless, quintic and five-edge-connected on
$`O`$. The two temporary edges never participate in a split. If ordinary
odd vertices exist, there are at least two, so $`|O|\ge4`$. No third
$`rt`$ edge is possible: it would make the proper cut around $`\{r,t\}`$
have size at most four. Delete the two temporary edges. The resulting $`S`$
has two nonadjacent cubics, quintics elsewhere, every three-cut separating
the cubics, and every ordinary shore of cut at least five.

The graph $`S`$ is flowable by $`H`$-minimality and satisfies
$`\mu(S)\le\mu(K)`$. Every nowhere-zero $`S`$-flow lifts to $`K`$ with
both cubic phases unchanged. Assign zero only to the two untouched
temporary edges, invert the splits, restore deleted loop circulations with
nonzero values, and remove those two zero edges. Every original $`K`$-edge
remains nonzero.

The [saved phase cleanup](MARKED-CORE.md#a-fixed-star-cap-phase-reduces-to-a-nonadjacent-two-cubic-core)
localizes three-cuts and excludes four-cuts, returning a graph in the
[exact minimum class](MARKED-CORE.md#a-least-phase--phase-core-has-no-nontrivial-five-cut)
of $`P`$ with measure at most $`\mu(K)\lt\mu(P)`$. This is a contradiction.
The cleanup's five-unit conversions fit the bound
$`\mu(K)\le\mu(H)-38`$.

If there are no ordinary odd vertices, $`K^{+\prime}`$ consists of five
parallel $`rt`$ edges. Removing the temporary two leaves three parallel
edges. Their nowhere-zero 3-flows have opposite cubic phases and lift to
$`K`$ by the same argument. Hence $`\sigma=1`$ is impossible even here.

An equal-phase $`K`$ is therefore impossible. An opposite-phase $`K`$ can
survive this argument only when all ordinary vertices are even. This uses
the existing phase cleanup; it does not assume a general phase-to-edge
conversion.

## 4. Exclude the path placement

The cubic $`P_4`$ has one boundary type up to negation: a balanced
three-plus/three-minus type $`P_0`$. Its two bipartition classes supply
three ports each. Since $`J`$ is nonflow, $`J[B]`$ does not extend $`P_0`$.
Replace the path by two stars on those triples. They allow exactly $`P_0`$
and the uniform type. Every flow of $`K`$ must therefore use the uniform
type, making the two cubic phases equal. Section 3 gives a contradiction,
including the alternative with no ordinary odd survivors.

## 5. Exclude the claw using a tame canvas

All six ports of a cubic claw have the same value. Thus $`J[B]`$ has no
uniform nowhere-zero boundary extension. Choose any triple partition for
$`K`$. Every flow uses its balanced type and has opposite cubic phases.
Section 3 forces every vertex of $`B`$ to have even degree in $`J`$.

Contract the claw to a tip $`z`$ of degree six, with zero boundary at every
vertex, and prescribe the uniform six-edge preflow $`\psi`$. It does not
extend: an extension would expand the claw and flow $`J`$. Every nontrivial
tip-respecting partition does extend $`\psi`$. Make the same partition of
$`B`$ in $`J`$, keep the four claw vertices untouched, and use full partition
criticality. Globally negate the flow if necessary to obtain the prescribed
uniform sign. The resulting canvas is nontrivial and $`\psi`$-critical.
Every vertex other than $`z`$ is even and has degree at least four.

The primary input is Árnadóttir, Dvořák, Lidický, Moore, Smith-Roberge and
Šámal, [*Flow-critical graphs*, arXiv:2502.01451v3](https://arxiv.org/html/2502.01451v3).
Their Definition 1.11 assigns $`|\tau(v)|=0`$ to an even zero-boundary vertex.
Definitions 1.13–1.14 therefore make this a flow-critical tame canvas.
Theorem 1.15 bounds every non-tip degree by $`\deg(z)-2=4`$. Consequently
every vertex of $`B`$ would be quartic.

The seven-incidence reconstruction contradicts this. An unfused old vertex
$`x`$, with original preimage $`S_x`$, incidence count $`k_x`$ and supported
indicator $`\epsilon_x`$, has degree

```math
\deg_J(x)=\delta_T(S_x)-k_x+\epsilon_x.
```

If it is quartic, $`\delta_T(S_x)\ge5`$ gives
$`k_x-\epsilon_x\ge1`$. Every such difference is nonnegative and

```math
\sum_x(k_x-\epsilon_x)=7-b\le2.
```

Thus at most two unfused old vertices can be quartic. In the $`b=7`$ fusion
case the fused vertex has degree at least six by the retained incidence
saturation argument. Every vertex of $`B`$ is old or that one fusion vertex.
Hence $`B`$ contains at most two quartics, contrary to $`|B|\ge4`$ and the
tame-canvas conclusion.

The external theorem is applied only after checking its tameness and
tip-respecting criticality hypotheses. No critical-density conjecture is
used.

## 6. Remaining scope

The four cubic vertices of a reconstructed four-cubic closure cannot induce
a connected tree. In particular, the five-support terminal closure from
the exceptional seven-shore descent cannot use its supported degree-two
candidate: that candidate attaches to the added $`P_3`$ and makes a connected
four-cubic tree. Its old candidate is instead a zero-boundary cubic,
isolated from the $`P_3`$.

The argument does not exclude this disconnected placement, the disconnected
placements after a $`b=7`$ fusion, or a five-cubic closure having only standard
four-cuts. No ordinary-order bound follows.

## Verification and scope

On November 30, 2026, the coordinating and independent five-flow reviewers
passed the complete actual scratch proof, including the arbitrary-degree
normalization, exact return to the original phase minimum, and seven-incidence
degree comparison. Both independently read the actual primary canvas
definitions and Theorem 1.15, and checked the fixed-preflow application.
Both reviewers then passed the final integrated file, README summary and
dependency navigation. No enumeration or numerical test is used.
