# Saturated nonzero forests and the remaining original cyclic core

**Reviewed structural continuation, December 1, 2026.** A saturated
nonzero midpoint forest contracts to a smaller simple cubic graph with
an exact list-flow obstruction. Every forbidden value retains its
physical private witness, and every contracted edge comes from a path
of at most four original edges. A single nonzero tree is impossible.
In the six-edge equality case, the residual induced shore is cyclic
and has an original cut of size six, seven or nine. The remaining
list obstruction and the core order are not bounded by this argument.
The six-deficit continuation proves that every individual cut admits
every net residue, while the entire deficient support is a forest or
one five- or six-cycle. An exact small countermodel shows why full cut
feasibility and all private witnesses alone do not imply list repair;
that countermodel violates the source's weighted girth restriction.
An inflation continuation constructs arbitrarily high-girth examples
with a deficient-support forest and full cut feasibility. It identifies
two failures of the source hypotheses: the introduced internal edges have no
zero-private list witnesses, and the two deficient centers have an
adjacency forbidden by the actual source.

## 1. Actual source and saturated forest hypothesis

Retain [AF1–4 and their global midpoint source](MIDPOINT-AFFINE-COVER-AND-SIX-EDGE-BOUND.md#1-the-global-midpoint-and-its-private-points).
Thus $`G`$ is the original simple cubic minimum counterexample,
cyclically six-edge-connected and of girth at least eleven. The
[original target and sources](README.md#target-and-sources) remain in
force. Let $`B`$ be a connected induced physical shore. The literal
global midpoint circulation $`M`$ has zero set $`Z\subseteq E(G[B])`$
and is nonzero on every original edge outside $`E(G[B])`$. Set
$`m=M|_{E(G[B])}`$, $`R=E(G[B])\setminus Z`$ and $`q=|R|>0`$.
Both current poles, viewed in
$`G`$, lie outside $`B`$. Every internal edge $`f`$ has the actual
private circulating difference $`c^f`$ with zero boundary, and
$`M+c^f`$ has exactly its zero $`f`$ on $`B`$. In particular,
$`G[B]`$ is bridgeless, has minimum internal degree two, and contains
a cycle. These are the already proved AF source statements.

Assume that $`R`$ is a forest and that its boundary bound is saturated:

```math
|\delta_G(B)|=q. \tag{SF1}
```

The $`q=6`$ equality case of
[AF11](MIDPOINT-AFFINE-COVER-AND-SIX-EDGE-BOUND.md#5-the-six-edge-equality-case-is-an-original-cyclic-cut)
satisfies precisely these assumptions. No small-cut assertion is made
for a changed-support graph in place of $`G`$.

## 2. Exact cubic contraction, including isolated forest vertices

Let $`n=|B|`$ and $`z=|Z|`$. Contract all components of the spanning
$`R`$-forest, including isolated vertices, to form $`Q`$ with its
labelled $`Z`$ edges. It is connected and has $`n-q`$ vertices. The
original cubic degree identity and SF1 give

```math
3n=2(q+z)+q,\qquad 3(n-q)=2z. \tag{SF2}
```

Since $`Z`$ is nonempty, $`Q`$ has at least two vertices: its positive
order is even by SF2. As in
[AF5](MIDPOINT-AFFINE-COVER-AND-SIX-EDGE-BOUND.md#3-contracting-the-nonzero-forest-controls-the-physical-boundary),
$`c^g|_Z`$ for $`g\in R`$ is a nowhere-zero circulation on $`Q`$, so
$`Q`$ has no bridge. A private row indexed by one edge of a two-cut
would leave exactly one nonzero cut current. Thus $`Q`$ has no two-edge
cut. Every $`Q`$ vertex has at least three nonloop incidences. SF2
gives average total degree exactly three. Therefore $`Q`$ is cubic
and has no loops; all its cuts have size at least three.

Let $`C`$ be a nontrivial $`R`$-tree with $`r_C`$ edges. Its $`Q`$
vertex has exactly three incident $`Z`$ edges and no $`Z`$ loop.
Cubic degree on its original $`r_C+1`$ vertices gives

```math
b_C=r_C,\qquad z_C=3, \tag{SF3}
```

where $`b_C`$ counts all original edges from $`C`$ to $`G-B`$. An
isolated vertex of the $`R`$-forest has three $`Z`$ incidences and no
original boundary edge. Thus every original boundary vertex lies in
a nontrivial $`C`$.

Every boundary vertex of $`B`$ has internal degree two. Consequently
the $`b_C=r_C`$ boundary incidences meet $`r_C`$ distinct vertices of
$`C`$, leaving exactly one boundary-free vertex $`v_C`$. The other
vertices of $`C`$ have $`R`$-degree at most two. Its leaves have one
$`R`$ edge, one $`Z`$ edge and one original boundary edge:
$`R`$-degree one at a boundary-free vertex would give exactly two zero
incidences of $`M`$ and is impossible. Thus $`v_C`$ has $`R`$-degree
two or three, and $`C`$ consists of two or three arms from $`v_C`$ to
its $`Z`$ ports. In the two-arm case the third $`Z`$ port is at
$`v_C`$ itself. There is no extra arm without a $`Z`$ port.

**SF4.** Suppressing every original boundary vertex in $`G[B]`$
therefore gives exactly $`Q`$. Its vertices are the $`v_C`$ and the
isolated $`R`$-forest vertices. Each suppressed $`Q`$ edge is one
physical path containing exactly one $`Z`$ edge and otherwise $`R`$
edges. These paths have distinct interiors; all removed incidences
are the recorded original cut edges.

## 3. Private rows bound every path and preserve its exact list

Orient a suppressed path consistently. Every internal circulation on
$`B`$ has a common signed value $`t`$ on that path, since its internal
vertices have degree two and its original boundary differences are
zero. The midpoint values $`m_e`$ along it include exactly one zero.

All these $`m_e`$ are distinct. Otherwise the private row for one of
two equal positions would make both positions zero, since its
difference has the same $`t`$ there. This is the literal private-row
argument, not an assumed independence of affine coordinates.

**SF5.** Choose a $`Z`$-private index on a different $`Q`$ edge; such
an edge exists because a connected cubic $`Q`$ of order at least two
has at least three edges. On the current path this private difference
has $`t\ne0`$ and avoids all $`-m_e`$ with $`e\in R`$. Hence the
distinct nonzero forbidden values occupy at most three of the four
nonzero residues. Every path consequently has length at most four.

For each $`Q`$ edge $`a`$ let
$`F_a=\{-m_e:e\in R\text{ on its path}\}`$ and
$`A_a=\mathbb F_5^*\setminus F_a`$. Then

```math
1\le |A_a|=4-|F_a|\le4,\qquad \sum_a|F_a|=q. \tag{SF6}
```

A circulation $`t`$ on $`Q`$ taking every edge value in $`A_a`$ would
extend constantly along the paths to a circulation on $`B`$; adding
$`m`$ would produce a nowhere-zero middle response and then a
nowhere-zero flow on $`G`$ with the original exterior. Thus no such
list flow exists.

**SF7.** Every forbidden value in every $`F_a`$ has its actual
unique-violation witness: use the private index of the corresponding
$`R`$ edge. Every $`Q`$ edge also has its actual single-zero witness:
use the unique $`Z`$ edge on its path. All other $`Q`$ edge values
then lie in their lists. For the single-zero witness, zero on the
named $`Q`$ edge is allowed only in that witness. These assertions
retain the entire original fixed boundary. They do not assert that
one may discard the lists.

**SF8.** Parallel $`Q`$ edges are possible only when $`Q`$ consists
of two vertices and three parallel edges: two parallel edges at any
other cubic pair would give a two-edge cut. That two-vertex case is
impossible here. Its three suppressed paths have length at most four
by SF5, and two of them form a physical cycle of length at most eight,
contrary to girth eleven. Thus $`Q`$ is a smaller simple bridgeless
cubic graph. Original minimum order gives it an ordinary nowhere-zero
5-flow. The lists in SF6–7 are the precise additional obstruction.

## 4. A single nonzero tree is impossible

Let $`a`$ be the number of nontrivial $`R`$-trees. Each has at least
two edges: a one-edge tree has two boundary leaves but SF3 gives
$`b_C=1`$. Hence

```math
1\le a\le\lfloor q/2\rfloor,\qquad |V(R)|=q+a. \tag{SF9}
```

**SF10.** If $`a=1`$, put $`X=B\setminus V(R)`$. This set is
nonempty by SF8: all other $`Q`$ vertices are isolated $`R`$-forest
vertices. It has exactly the three $`Z`$ edges from the unique
$`R`$-tree as its original cut, and no original edge to $`G-B`$.
Every three-edge cut in the original cubic cyclically six-connected
graph is a vertex star. Indeed one shore must be a forest; its cubic
forest ledger $`v+2c=3`$ makes it one vertex. The complement of $`X`$
contains the $`R`$-tree and both current poles, so cannot be that
singleton. Thus $`X`$ is one vertex. Then $`Q`$ has two vertices,
contradicting SF8. Therefore $`a\ge2`$.

This excludes every one-tree saturated configuration in the stated
source, independently of $`q`$. The private bounds on full suppressed
paths, rather than a bound for an arbitrary affine cover, are essential.

## 5. The residual induced shore and its original cuts

Let $`X=B\setminus V(R)`$, and let $`e`$ count $`Z`$ edges joining
two distinct nontrivial $`R`$-trees. There are no $`Z`$ edges within
one tree by SF2–3. All original neighbors of $`X`$ outside $`X`$ lie
in $`V(R)`$. Summing the three $`Z`$ incidences at the $`a`$ tree
vertices gives the exact physical cut formula

```math
|\delta_G(X)|=3a-2e. \tag{SF11}
```

If $`X`$ is nonempty and is a forest with $`c_X`$ components, then

```math
|X|+2c_X=3a-2e,\qquad |B|=q+4a-2e-2c_X. \tag{SF12}
```

In particular $`|B|>q+4a-2`$ forces $`X`$ to contain a cycle. If the
full original $`G-B`$ contains a cycle as well, so does $`G-X`$.
Original cyclic connectivity then gives $`3a-2e\ge6`$. This conclusion
uses all original incidences, not only the internal support or current
retained shore.

Here is a useful uniform girth estimate for the hypotheses above.
Exactly $`q`$ vertices of $`G[B]`$ have degree two; all others have
degree three. Let $`P_\ell`$ count oriented nonbacktracking paths of
length $`\ell`$. For $`1\le\ell\le5`$, reversing a path ending at one
of the $`q`$ degree-two vertices gives at most $`2^\ell`$ choices. Thus

```math
\begin{aligned}
P_1&=3n-q,\qquad P_{\ell+1}\ge2P_\ell-q2^\ell,
\\ P_\ell&\ge(3n-q\ell)2^{\ell-1}.
\end{aligned}\tag{SF13}
```

Girth eleven makes every such walk a path and permits at most one
path of length at most five for each ordered pair of distinct vertices.
Summing SF13 gives

```math
n(n-1)\ge93n-129q,\qquad n^2-94n+129q\ge0. \tag{SF14}
```

The same proof at girth at least $`2t+1`$ gives
$`n^2-(3\cdot2^t-2)n+q((t-1)2^t+1)\ge0`$. This is a lower bound
for a cyclic shore, not an upper bound on its order.

## 6. Consequences for the six-edge equality source

For $`q=6`$, AF11 already shows that $`G-B`$ contains a cycle. Also
$`B`$ is bridgeless and has a degree-three vertex, because $`n\ge11`$
and exactly six vertices have degree two. The theta argument in AF11
gives $`n\ge16`$. The polynomial $`n^2-94n+774`$ is negative on all
integers 16 through 84; SF14 therefore gives $`n\ge85`$. The cubic
degree sum makes $`n`$ even, hence $`n\ge86`$. Since $`a\le3`$, we
have $`n>q+4a-2`$. Thus $`X`$ is cyclic, and SF10–11 give

```math
2\le a\le3,\qquad 6\le|\delta_G(X)|=3a-2e. \tag{SF15}
```

Accordingly two nonzero trees have no $`Z`$ edge between them and
expose another original cyclic six-edge cut around $`X`$. Three
nonzero trees have at most one such edge, exposing an original cyclic
nine- or seven-edge cut. Every tree vertex in the smaller cubic $`Q`$
retains its exact punctured three-port lists from SF6–7.

This does not eliminate either multi-tree possibility. General
six-port tensor nonnegativity and cactus comparisons are
[already known to be insufficient](README.md#1-six-terminal-gluing-and-the-partition-space)
without additional graph realizability. No ordinary unweighted
replacement, inherited two-state source on $`X`$, original-objective
decrease, or graph-order bound is asserted.

## 7. The six forbidden values retain their physical placement

Retain the actual $`q=6`$ source of SF1–15. Orient the edges of $`Q`$
arbitrarily and write

```math
A_e=\mathbb F_5^*\setminus F_e,\qquad
f_e=|F_e|,\qquad D=\{e:f_e>0\}.
```

**LC1.** Each $`Q`$ edge is the actual suppressed path of length
$`1+f_e`$, and

```math
0\le f_e\le3,\qquad \sum_e f_e=6.
```

Let $`W`$ be the two or three $`Q`$ vertices belonging to nontrivial
$`R`$-trees. An edge of $`D`$ has an endpoint in $`W`$. A tree $`C`$
contributes one forbidden value for each original $`R`$ edge in the
corresponding arm; contributions from both endpoints of one $`Q`$ edge
are distinct by SF5. Thus $`f_e`$ is exactly the sum of its two arm
lengths, with length zero at an isolated $`R`$ vertex or a zero arm.
Every $`C`$ has at least two positive arms.

**LC2.** The deficient support has at least four edges. If $`|W|=2`$,
SF15 says that these vertices are nonadjacent. Their at least two
positive arms each therefore lie on at least four distinct $`Q`$
edges. If $`|W|=3`$, all three $`R`$-trees have two edges and exactly
two positive arms. SF15 permits at most one $`Q`$ edge between tree
vertices. At most one pair of these six positive arms can merge into
a single edge, so $`|D|\ge5`$. No assertion that all edges incident
with $`W`$ are deficient is used.

**LC3.** Every $`Q`$ vertex $`v`$ has incident deficit at most four:

```math
\sum_{e\ni v}f_e\le4.
```

At a vertex outside $`W`$, $`Q`$'s simplicity allows at most one
incident edge to each tree vertex. Every positive arm of $`C`$ has
length at most $`r_C-1`$, since another arm is positive. The incident
sum is therefore at most $`\sum_C(r_C-1)=6-|W|\le4`$. At a tree
vertex, if $`|W|=2`$ there is no other tree neighbor, so its incident
sum is $`r_C\le4`$. If $`|W|=3`$, its own contribution is two and at
most one neighboring tree contributes one further arm of length one.
Its incident sum is then at most three. All these are counts of actual
original $`R`$ edges, not arbitrary choices of list cardinalities.

## 8. Every cut of the contracted graph has full residue flexibility

**LC4.** For nonempty subsets $`A,B`$ of $`\mathbb F_5`$,

```math
|A+B|\ge\min(5,|A|+|B|-1).
```

Here is a direct proof sufficient for this note. If $`|A|+|B|\ge6`$,
$`A`$ intersects $`t-B`$ for every $`t`$, so $`A+B=\mathbb F_5`$.
If one set is a singleton, the bound is immediate. In the remaining
cases with sum at most five, one set has two elements. Translate and
scale it to $`\{0,1\}`$; the other set is nonempty and proper. It
cannot be invariant under translation by one, so its union with its
translate grows by at least one. This proves the displayed inequality
in every case. Induction gives

```math
|A_1+\cdots+A_k|\ge\min\left(5,1+\sum_i(|A_i|-1)\right).
```

**LC5.** For every nonempty proper $`Y\subset V(Q)`$, orient each cut
edge out of $`Y`$ and use its signed list $`\varepsilon_e A_e`$. Then

```math
\sum_{e\in\delta_Q(Y)}\varepsilon_e A_e=\mathbb F_5.
```

Indeed $`k=|\delta_Q(Y)|\ge3`$. If $`k=3`$, LC2 leaves some positive
deficit outside this cut, so $`F=\sum_{e\in\delta_Q(Y)}f_e\le5`$.
Thus $`\sum_{e\in\delta_Q(Y)}(|A_e|-1)=3k-F\ge4`$. If $`k\ge4`$,
the global bound $`F\le6`$ gives $`3k-F\ge6`$. Apply LC4. In
particular zero net flow is feasible across every cut, but the
statement is stronger: all five prescribed net residues are feasible
on that cut. Choices on different cuts need not be restrictions of
one circulation.

## 9. The full deficient support is a forest or one cycle

**LC6.** Every simple $`Q`$ cycle $`C`$ lifts through the distinct
suppressed paths to a simple original $`G`$ cycle. Hence

```math
|C|+\sum_{e\in C}f_e\ge11.
```

In particular $`Q`$ has girth at least five, since the total deficit
is six. This is a weighted cycle restriction; it does not claim
$`Q`$ has the original girth eleven.

**LC7.** If the support $`D`$ contains a cycle, it consists precisely
of that cycle, with no other deficient edge. More exactly it is either
a five-cycle whose deficits are $`2,1,1,1,1`$, or a six-cycle whose
deficits are all one.

Indeed $`|D|\le6`$, and any cycle in it has at least five edges by
LC6. For a five-cycle LC6 requires deficit at least six on the cycle,
exhausting the total, and positivity of each deficit gives the stated
pattern. For a six-cycle its six positive deficits already exhaust
the total. This proves that there are no other edges in $`D`$; no
separate assumption on cycle disjointness or block structure is needed.

**LC8.** In the cyclic alternative there are three nontrivial
$`R`$-trees, each with two edges. If there were only two tree
vertices, $`D`$ would be covered by two nonadjacent vertices. Every
cycle in such a bipartite graph would have length at most four,
contrary to LC6. With three two-edge trees, each tree has exactly
two positive arms. All of them are used by the cycle. The six-cycle
alternates tree and isolated-$`R`$ vertices; the five-cycle has one
tree–tree edge carrying the two distinct forbidden values. These
statements retain the actual physical arm assignment, not merely an
abstract degree sequence.

If one separately invokes an original girth lower bound of twelve,
LC6 excludes the five-cycle and leaves only the alternating six-cycle.
The source used unconditionally in this note is the reviewed
girth-eleven source; no fresh external girth computation is imported.

## 10. A cut-only or private-witness repair theorem is insufficient

**LC9.** Take $`Q=K_4`$ on vertices $`0,1,2,3`$, with every edge
oriented from its smaller to its larger endpoint. In edge order
$`(01,02,03,12,13,23)`$, put

```math
(A_{01},A_{02},A_{03},A_{12},A_{13},A_{23})
=\bigl(\{1,3\},\mathbb F_5^*,\{2,3,4\},
        \{1,3\},\mathbb F_5^*,\{1,2,3\}\bigr).
```

Its forbidden sets are respectively
$`\{2,4\},\varnothing,\{1\},\{2,4\},\varnothing,\{4\}`$.
The total deficit is six on four
distinct edges. The four vertex incident deficits are $`3,4,3,2`$,
all at most four. Every proper cut has size three or four. A three-cut
has deficit at most four, and a four-cut at most six. LC4 proves that
every cut has full residue flexibility exactly as in LC5.

**LC10.** Nevertheless no list flow exists. Every circulation is
uniquely

```math
(x,y,-x-y,z,x-z,y+z),\qquad x,y,z\in\mathbb F_5.
```

The first and fourth lists require $`x,z\in\{1,3\}`$; the fifth
coordinate is nonzero, so $`(x,z)=(1,3)`$ or $`(3,1)`$. In the first
case the third list requires $`y\in\{1,2\}`$, while the sixth list
excludes both values. In the second case the third list requires
$`y\in\{3,4\}`$, while the sixth list excludes both values. This
exhausts the possibilities.

**LC11.** Every forbidden value, including every coordinate zero, has
a literal private circulation satisfying all the other edge lists.
The table displays one witness for each of the twelve constraints;
coordinates use the fixed edge order above.

| Named edge | Value | Circulation |
| --- | --- | --- |
| $`01`$ | $`0`$ | $`(0,1,4,1,4,2)`$ |
| $`01`$ | $`2`$ | $`(2,1,2,1,1,2)`$ |
| $`01`$ | $`4`$ | $`(4,2,4,1,3,3)`$ |
| $`02`$ | $`0`$ | $`(1,0,4,3,3,3)`$ |
| $`03`$ | $`0`$ | $`(1,4,0,3,3,2)`$ |
| $`03`$ | $`1`$ | $`(1,3,1,3,3,1)`$ |
| $`12`$ | $`0`$ | $`(1,1,3,0,1,1)`$ |
| $`12`$ | $`2`$ | $`(1,1,3,2,4,3)`$ |
| $`12`$ | $`4`$ | $`(1,2,2,4,2,1)`$ |
| $`13`$ | $`0`$ | $`(1,1,3,1,0,2)`$ |
| $`23`$ | $`0`$ | $`(1,2,2,3,3,0)`$ |
| $`23`$ | $`4`$ | $`(1,1,3,3,3,4)`$ |

Substitution into LC10 checks conservation; direct inspection checks
all other lists. The named nonzero-forbidden witnesses are ordinary
nowhere-zero flows. Thus the six central and six translated coordinate
hyperplanes form an essential irredundant affine cover of the actual
three-dimensional cycle space of this simple bridgeless cubic graph.
The coordinate normals span its dual since $`x,y,z`$ are among them.
This is an exact countermodel, not an inferred numerical infeasibility.

**LC12.** The countermodel violates the actual weighted girth
restriction: its deficient support is a four-cycle with total deficit
six, lifting to length ten. It is therefore not a counterexample to
the SF source or to the five-flow conjecture. It shows that six
forbidden values, at least four deficient edges, incident deficit at
most four, all private rows and full feasibility on every individual
cut cannot by themselves force simultaneous repair. Any successful
continuation must use more of the physical cycle restrictions, actual
arm placement, or joint response relations. No graph-order bound follows.

## 11. Explicit cubic blocks of arbitrarily high girth

The following construction requires no graph-existence theorem or
numerical search. Fix an integer $`g\ge12`$. Let $`\mathcal B_g`$
be the finite set of words of length at most $`g`$ in letters
$`1,2,3`$, with no consecutive equal letters, including the empty
word. Join words when one is obtained from the other by adding or
removing its first letter, and color the edge by that letter. This
is the radius-$`g`$ ball in the three-colored cubic tree.

**IB1.** For each color $`i`$, define a permutation $`\sigma_i`$
of $`\mathcal B_g`$ by swapping the endpoints of every color-$`i`$
edge in the ball and fixing the vertices with no such edge. These
are involutions. For any nonempty reduced word of length at most
$`g`$ in these involutions, its successive prefixes move the empty
word along a tree path of that length. Thus the permutation represented
by that word is not the identity. Reversing the order of composition
does not change this conclusion, since the reversed word is reduced too.

Let $`K_g`$ be the subgroup of
$`\mathop{\mathrm{Sym}}(\mathcal B_g)\times\mathbb Z/2\mathbb Z`$
generated by $`\tau_i=(\sigma_i,1)`$. Define $`H_g`$ to be the
undirected Cayley graph with vertices $`K_g`$ and color-$`i`$ edges
$`\{h,h\tau_i\}`$. This is a completely specified finite construction:
one may list the words, form the three permutations, and close the
finite set of permutation/parity pairs under multiplication.

The three generators are distinct nonidentity involutions, since
they send the empty word to three different neighbors. Therefore
$`H_g`$ is simple, connected and cubic, with one incident edge of
each color. The parity coordinate makes it bipartite. A simple cycle
has a reduced color word representing the identity; IB1 excludes every
such word of length at most $`g`$. Hence its girth exceeds $`g`$.
Each color is a perfect matching. **IB2**

**IB3.** The edge-connectivity of $`H_g`$ is three. Here is a short
proof for this particular vertex-transitive cubic graph. Let $`\lambda`$
be its minimum nontrivial cut size, and choose a smallest shore $`X`$
attaining it. Taking the smaller of complementary shores gives
$`|X|\le|V(H_g)|/2`$. Every left translate of $`X`$ has the same
size and cut value. If a translate $`Y`$ intersects $`X`$ without
being equal, their intersection is nonempty and smaller, while their
union is proper. Cut submodularity gives

```math
|\delta(X\cap Y)|+|\delta(X\cup Y)|
\le |\delta(X)|+|\delta(Y)|=2\lambda.
```

Both cuts on the left are at least $`\lambda`$, so the smaller
intersection also attains $`\lambda`$, a contradiction. Translates
are therefore disjoint or equal. For any $`x,y\in X`$, left
multiplication by $`yx^{-1}`$ sends $`x`$ to $`y`$, so its translate
of $`X`$ equals $`X`$. The set stabilizer acts transitively on $`X`$.
Every vertex of $`X`$ consequently has the same positive number $`r`$
of edges leaving it, and $`\lambda=r|X|`$. If $`\lambda\le2`$,
then $`|X|\le2`$. A singleton in a simple cubic graph has cut three,
and a two-vertex set has cut at least four, a contradiction. Cubicity
supplies the upper bound $`\lambda\le3`$.

Delete the identity vertex $`v`$ from $`H_g`$ and regard its three
former neighbors as separately labeled ports. The fragment $`P_g=H_g-v`$
is connected. Indeed a cut vertex in a bridgeless cubic graph would
leave a component joined to it by a single edge, which would be a
bridge; IB3 rules this out. Distinct ports have distance at least
$`g-2`$ within $`P_g`$: a shorter path together with their two edges
to $`v`$ would violate the girth bound of $`H_g`$. **IB4**

**IB5.** Every balanced nonzero triple over $`\mathbb F_5`$ extends
through $`P_g`$ with all internal currents nonzero. Orient all edges
of $`H_g`$ from parity zero to parity one. For a prescribed inward
port triple $`(a_1,a_2,a_3)`$, where each $`a_i\ne0`$ and
$`a_1+a_2+a_3=0`$, assign current $`a_i`$ to every color-$`i`$
edge. Conservation holds at every vertex, with opposite signs in the
two bipartition classes. Deleting $`v`$ gives exactly the requested
triple. This is an explicit extension, not an inference from ordinary
flowability alone. No extension with a zero port is asserted here.

## 12. A forest list obstruction at arbitrarily high girth

**IB6.** Start with the labeled $`K_4`$ and its six lists from LC9.
Replace vertices $`1`$ and $`3`$ by disjoint copies of $`P_g`$, matching
their three labeled ports to the three original incident edges. Keep
vertices $`0,2`$ unchanged. Each old edge becomes one connector between
its retained endpoint or labeled ports; keep its original list. Give
every introduced internal edge the full list $`\mathbb F_5^*`$.
Denote the resulting graph and lists by $`Q_g^*,A^*`$.

The graph is simple and cubic. Ports within a copy are distinct, and
the original $`K_4`$ has no parallel edges or loops, so no connector
creates one. Each port regains exactly the one incidence lost on
deleting $`v`$; all other degrees are unchanged.

**IB7.** Substituting $`P_g`$ for a vertex of any simple
three-edge-connected cubic graph preserves three-edge-connectivity.
To prove this, suppose the new graph had a cut of size at most two.
If it does not split the inserted fragment, contract the fragment and
obtain the same cut in the old graph. Otherwise let $`p`$ of its three
ports lie on one of the two nonempty fragment shores, and let $`b`$
be the number of internal edges between those shores. Applying IB3
to both shores in $`H_g`$ gives

```math
b+p\ge3,\qquad b+(3-p)\ge3,
\qquad b\ge\max(p,3-p)\ge2.
```

Thus $`b=2`$ uses the whole supposed cut, and no other edge crosses.
The old graph minus its replaced vertex is connected: as in IB4,
bridgelessness and cubic degree exclude a cut vertex. Hence every
outside vertex lies on the same side. All ports must lie on that side
too, since their connector edges do not cross. The other nonempty
fragment shore has no port, and IB3 forces $`b\ge3`$, a contradiction.
Apply this argument successively to the replacements at $`1,3`$.

**IB8.** The girth of $`Q_g^*`$ is at least $`g`$. A cycle wholly
inside an inserted fragment has this property by IB2. Any other cycle
uses connectors. It meets each inserted fragment in either zero or
two of its three port edges, since a cycle crosses a cut evenly.
Consequently its projection is a cycle of the original $`K_4`$ and
uses at least three connectors. Every $`K_4`$ cycle visits $`1`$ or
$`3`$, because the two retained vertices induce just one edge. A
traversal of an inserted fragment joins distinct ports and has length
at least $`g-2`$ by IB4. The original cycle therefore has length at
least $`g+1`$. As $`g`$ is arbitrary, these are arbitrarily high-girth
examples and in particular have unbounded order.

The graph has ordinary nowhere-zero $`5`$-flows: take any nonzero-forbidden
private row in LC11, which is an ordinary nowhere-zero circulation on
$`K_4`$, and extend its balanced nonzero triples at $`1,3`$ using IB5.
But it has no list flow. A purported list flow, summed over each
inserted fragment, would induce a circulation on the six connectors,
obeying exactly the six impossible lists of LC9–10. **IB9**

## 13. What the inflated example retains and what it loses

**IB10.** Its four deficient edges are the connectors $`01,03,12,23`$.
They form two disjoint two-edge stars, centered at the retained vertices
$`0,2`$. In particular the deficient support is a forest with vertex
cover number two. The deficits are still $`2,1,2,1`$, so the total is
six. The two centers each have incident deficit three; every other
vertex has incident deficit at most two. Every edge still has a
nonempty list, and every proper cut has full residue flexibility:
IB7 gives cut size at least three; any three-edge cut misses at least
one deficient edge and has deficit at most five, while a larger cut
has deficit at most six. Apply LC4 exactly as in LC5.

The weighted cycle condition from LC6 holds as well, since the
unweighted girth is already at least $`g\ge12`$. These examples
therefore rule out a theorem asserting list repair from simple cubic
three-edge-connectivity, ordinary flowability, six deficits on a forest
covered by two vertices, bounded incident deficit, weighted girth and
individual cut feasibility alone.

**IB11.** All six nonzero-forbidden private witnesses persist. Each
corresponding LC11 row is nonzero on every connector, and at vertices
$`1,3`$ its balanced nonzero triple extends by IB5. Every introduced
internal edge is then nonzero, and the only violated list entry is
the named connector value. The connector $`02`$ also has its
zero-private witness: the LC11 row $`(1,0,4,3,3,3)`$ has nonzero
triples at both inflated vertices, so it extends in the same way.
No claim about the remaining connector-zero witnesses is needed.

In sharp contrast, **no introduced internal edge has a zero-private
list witness**. Such a witness would have all connectors in their
lists and all currents zero-free except for that internal edge.
Conservation still holds when one current is zero. Summing over the
two fragments would therefore give the impossible $`K_4`$ list flow
again. This is the precise failure of the actual SF full private family.

**IB12.** There is also a separate placement failure: the two deficient
centers are adjacent through the unmarked connector $`02`$. SF15
forbids this adjacency when there are two nontrivial $`R`$-trees in
the six-edge equality source. Thus the countermodel does not discard
this gate silently. These are two failures of the source hypotheses,
not an assertion that all other original-source hypotheses hold. In
particular no original minimum or cyclic-cut source is supplied.
It is neither a realization of the full original source nor a
counterexample to the five-flow conjecture. Its purpose
is to distinguish the missing global private-criticality and arm
placement from forest shape, high girth and cut inequalities.

More generally, if contracting a collection of unmarked internal edges
preserves the marked lists and leaves a graph with no list flow, then
no contracted edge can have a zero-private witness in the original
list graph: that zero disappears on contraction and the remaining
assignment would give a forbidden list flow. This elementary contraction
test explains why the inflation cannot preserve full private criticality.

Conversely, the actual SF list graph has the following necessary
property: **contracting any nonempty set of unmarked edges yields a
flow in all surviving lists**. Choose a contracted edge and push
forward its zero-private list witness. Its unique zero disappears;
every surviving edge obeys its list, and summing conservation over
each contracted vertex set proves conservation in the quotient.
Here only the chosen edges are removed; any surviving loops retain
their lists and currents. Thus the full private family supplies a
contraction condition which the inflated examples explicitly fail.
This condition by itself is not a list-repair or order bound.

## Review record

The author, coordinating reviewer and independent three-flow reviewer
each read the entire SF1–15 proof and its saved mathematical conversion.
The author and three-flow reviewer also read the complete local
navigation addition. The independent reviews retain
their actual AF/SE/ML source reads. The saved proof passed scoped
Markdown, repair-idempotence and exact source-heading checks. No
external theorem beyond the retained original minimum, connectivity
and girth source is imported. This is not a formal verification or
a resolution of the five-flow conjecture.

The author, coordinating reviewer and three-flow reviewer each read
the entire frozen LC1–12 proof. The author and three-flow reviewer also
read the complete saved continuation, revised lead, review text and
navigation; the committed SF1–15 body was verified unchanged. Scoped
Markdown, repair-idempotence and Pandoc checks passed. A finite search suggested LC9,
but LC9–11 contain the full hand-checkable proof and private witnesses;
no numerical optimization bound is used.

The author, coordinating reviewer and independent three-flow reviewer
each read the complete saved IB1–12 inflation continuation and the
navigation change, including the contraction corollary and precise
source limits. The SF1–15 and LC1–12 mathematical body was verified
unchanged. Scoped Markdown, repair-idempotence, exact source-heading
and Pandoc checks passed. The finite colored-tree permutation construction
and cut-atom argument were supplied by the three-flow collaborator.
The displayed proofs use them explicitly; no finite graph search,
unproved high-girth existence theorem or full-source countermodel is
claimed.
