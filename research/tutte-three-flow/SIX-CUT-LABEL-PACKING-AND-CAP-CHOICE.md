# A cap with no cyclic cut through seven, or one triangle

In the retained conditional seven-owner class, a forbidden five-cubic
path cap can be chosen with no cyclic cut of size at most seven unless
the five majority owners induce $`K_2\vee\overline K_3`$ in the exposed
graph. In that exceptional case a choice leaves exactly one cyclic
seven-cut: a triangle containing one cubic and two quintic vertices,
together with its complementary shore.

Every chosen cap is still nonflow and fully partition-critical. The
argument uses cut uncrossing, degree bounds and a symbolic assignment
of the seven ports. The [phase-return continuation](EXCEPTIONAL-MAJORITY-PHASE-RETURN.md)
excludes the exceptional majority pattern, so a cap with no cyclic cut
through seven exists in this retained source. Its order remains unbounded
by these arguments.
The [original conditional gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates)
and the missing boundary vectors remain open.

## 1. The retained cut profile and the pair terminology

Use the [rigid exposed graph](GAMMA-BOUNDARY-RIGIDITY.md)
$`\Gamma`$. It is simple, has seven charged owners $`W`$ of degree
four, and all other vertices have degree five. Its
[order is at least nine](GAMMA-BOUNDARY-RIGIDITY.md#8-the-precise-canvas-input-still-fails-tameness).
The missing boundary has majority set $`M`$ of size five and minority
owners $`c,e`$. For a shore $`X`$ with both sides of size at least
two, put $`k=|X\cap W|`$. The
[strengthened cut profile](GAMMA-BOUNDARY-RIGIDITY.md#7-the-strengthened-cut-profile)
gives

```math
\delta_\Gamma(X)\ge\max\{5,8-k,1+k\}. \tag{SP1}
```

A singleton owner has cut four; a singleton nonowner has cut five.
In particular, nontrivial shores with zero, one or two owners have
cuts at least eight, seven or six, respectively.

Call a two-owner set a *bad pair* when it is the owner set of a
$`\Gamma`$ six-cut shore. A majority pair is *good* when its owners
are nonadjacent and it is not bad. Every nonadjacent bad-pair shore
has at least three vertices: a two-vertex nonadjacent owner shore has
cut eight.

For two shores $`U,V`$, write
$`I=U\cap V`$, $`X=U\setminus V`$,
$`Y=V\setminus U`$, and
$`O=V(\Gamma)\setminus(U\cup V)`$.
We use the exact identities

```math
\begin{aligned}
\delta(U)+\delta(V)&=\delta(X)+\delta(Y)+2e(I,O),
\\ \delta(U)+\delta(V)&=\delta(I)+\delta(O)+2e(X,Y).
\end{aligned} \tag{SP2}
```

All cuts and edge counts in these identities are in $`\Gamma`$.

## 2. Nonadjacent bad pairs form disjoint chains

Suppose six-cut shores $`U,V`$ have owner pairs $`\{a,b\}`$ and
$`\{b,c\}`$. All four corners are nonempty. The differences each
have one owner. If both were nonsingleton, their cuts would total at
least fourteen, contradicting SP2's total twelve. Say $`X=\{a\}`$,
of cut four.

The outside corner contains the other four owners and has cut at least
five. The second identity bounds $`\delta(I)\le7`$. If $`I`$ were
nonsingleton, its one owner would require cut at least seven. But

```math
6=\delta(U)=\delta(I)+4-2e(a,I)
```

makes $`\delta(I)`$ even, hence at least eight. Therefore
$`I=\{b\}`$, $`U=\{a,b\}`$, and $`6=8-2e(a,b)`$ forces
$`ab`$ to be an edge. Thus two overlapping distinct bad pairs
cannot both be nonadjacent. The nonadjacent bad pairs form a matching
on $`W`$: there are at most three globally and at most two within
$`M`$.

For a fixed owner pair, its six-cut shores form a chain. If two were
incomparable, their differences would be nonempty and unlabelled.
Each has cut five if singleton and at least eight otherwise. SP2
forces both to be singleton quintics. The intersection has two owners
and the outside five, so both cuts are at least six. The second
identity forces both to equal six and $`e(X,Y)=0`$. Then

```math
\delta(U)=\delta(I)+\delta(X)-2e(I,X)=6+5-2e(I,X)
```

cannot equal six. This fixed-pair chain assertion also permits an
adjacent pair.

Shore chains belonging to different nonadjacent bad pairs are disjoint.
Their owner pairs are disjoint by the first argument. If their
intersection were nonsingleton, its unlabelled cut at least eight
and the outside's three-owner cut at least five would violate SP2.
If the intersection were a singleton, its degree would be five.
The differences have two owners each, so SP2 forces both cuts to
equal six and $`e(I,O)=0`$. Again
$`\delta(U)=5+6-2e(I,X)`$ is odd, a contradiction.
These statements organize the shores without bounding their chain
lengths or orders.

## 3. Bad pairs have low total majority degree

Let $`\{a,b\}\subset M`$ be a nonadjacent bad pair, represented by
a six-shore $`U`$, and put $`I=U\setminus\{a,b\}`$.
This set is nonempty. Since its vertices are unlabelled quintics,
degree parity in

```math
6=8+5|I|-2|E_\Gamma(U)|
```

makes $`|I|`$ even and at least two. SP1 gives $`\delta(I)\ge8`$,
so

```math
6=8+\delta(I)-2e(I,\{a,b\}),\qquad e(I,\{a,b\})\ge5. \tag{SD1}
```

At most three of the owners' eight incidences leave $`U`$. All other
majority owners lie outside, and therefore

```math
d_{\Gamma[M]}(a)+d_{\Gamma[M]}(b)\le3. \tag{SD2}
```

Let $`\mathcal F`$ be the nonedge graph on the five vertices $`M`$,
let $`\mathcal P`$ be its bad-pair matching, and let
$`\mathcal A=\mathcal F\setminus\mathcal P`$ be the graph of good
pairs. For $`ab\in\mathcal P`$, SD2 and the matching property imply

```math
d_{\mathcal F}(a)+d_{\mathcal F}(b)\ge5,\qquad
d_{\mathcal A}(a)+d_{\mathcal A}(b)\ge3. \tag{SD3}
```

Suppose $`\mathcal A`$ has no matching of size two. Any nonempty
simple graph with this property is a star or a triangle, allowing
stars with one or two edges. Indeed, after choosing intersecting
edges $`ab,ac`$, any edge avoiding $`a`$ must be $`bc`$, which
then prevents a fourth edge.

If $`\mathcal A`$ is a triangle, an edge not in it has endpoint
degree sum at most two, so SD3 excludes every $`\mathcal P`$ edge.
If $`\mathcal A`$ is a star with center $`x`$, a
$`\mathcal P`$ edge cannot join $`x`$ to an existing leaf.
An edge avoiding $`x`$ has endpoint degree sum at most two.
The only possible edge under SD3 joins $`x`$ to a vertex outside
the star, when $`x`$ already has at least three leaves. On five
vertices this makes $`\mathcal F`$ the full four-edge star;
any further $`\mathcal P`$ edge is again excluded by SD3.
Its four leaves induce an owner $`K_4`$ with cut four, impossible.
If $`\mathcal A`$ is empty, any $`\mathcal P`$ edge contradicts
SD3. Thus in every remaining failure of a two-matching,
$`\mathcal P`$ is empty.

The complementary shore of $`M`$ contains the two minority owners
and at least four vertices. SP1 gives $`\delta(M)\ge6`$, whence

```math
|E(\Gamma[M])|=\frac{20-\delta(M)}2\le7.
```

Thus $`\mathcal F`$ has at least three edges. A star again leaves
four owners inducing $`K_4`$. The sole remaining possibility is
$`\mathcal F`$ exactly a triangle, or

```math
\Gamma[M]=K_2\vee\overline K_3. \tag{SD4}
```

Outside SD4 there are two disjoint good majority pairs. Here the join
notation means that the two clique vertices are adjacent to all
three independent vertices.

## 4. Six-cut triple extensions cannot block both minority assignments

Let $`U,V`$ be six-shores with distinct three-owner sets $`A,B`$.
If $`|A\cap B|=2`$, the two differences have one owner each.
SP2 forces at least one difference to be a singleton owner, since
otherwise its first two terms would total at least fourteen. Say
$`X=\{a\}`$. The intersection has two owners and cut at least six;
the outside has three and cut at least five. The second identity
bounds $`\delta(I)\le7`$. Since
$`6=\delta(I)+4-2e(a,I)`$ makes it even, $`\delta(I)=6`$.
The shared owner pair is bad.

If $`|A\cap B|=1`$, each difference has two owners. Their cuts are
at least six, so the first identity forces both to equal six. Both
two-owner difference sets are bad. Also the intersection must be a
singleton owner: its nonsingleton lower bound seven and the outside's
two-owner lower bound six would violate the second identity.

Fix two disjoint good majority pairs $`L,R`$ and the remaining
center $`d`$. Consider

```math
\begin{array}{cc}
L\cup\{c\}&L\cup\{e\}
\\ R\cup\{c\}&R\cup\{e\}.
\end{array} \tag{CG1}
```

At most one cell in each row is a six-cut label set, since two would
make the shared pair $`L`$ or $`R`$ bad. At most one in each column
is such a set, since two would make both difference pairs bad.
The obstructed cells form a matching in a two-by-two array.
One of the two opposite-diagonal assignments consequently avoids them
all. Assign the two minority owners to the cap sides using that
diagonal. Neither internal path edge can support a six-cut attachment
triple.

## 5. Five-cut triples restrict adjacencies and pair placement

Let $`\delta(V)=5`$ and $`V\cap W=A`$, with $`|A|=3`$.
For $`a\in A`$, the shore $`V\setminus\{a\}`$ contains two owners
and has cut at least six. Hence

```math
\delta(V\setminus\{a\})=9-2e(a,V(\Gamma)\setminus V)\ge6,
\qquad e(a,V(\Gamma)\setminus V)\le1. \tag{CG2}
```

For an owner $`b`$ outside $`V`$, the shore $`V\cup\{b\}`$
and its complement have four and three owners. Thus

```math
\delta(V\cup\{b\})=9-2e(b,V)\ge5,\qquad e(b,V)\le2. \tag{CG3}
```

A nonadjacent bad pair cannot straddle $`A`$. Let a six-shore
$`U`$ have one owner in $`A`$ and one outside. Its intersection
with $`V`$ has one owner, and the outside corner three.
The second cut identity, now of total eleven, forces the intersection
to be a singleton: otherwise its cut at least seven and the outside
cut at least five are too large. The differences have one and two
owners, so the first identity likewise forces $`U\setminus V`$
to be a singleton. Thus $`U`$ consists of its two owners, and cut
six forces them adjacent. This is a contradiction. In particular,
every nonedge crossing a global five-cut triple is good.

Two further placement facts follow. If the bad pair lies inside
$`A`$, then $`U\subseteq V`$. Otherwise $`X=U\setminus V`$
is nonempty and unlabelled. The second identity forces
$`\delta(I)=6`$, $`\delta(O)=5`$ and $`e(X,Y)=0`$.
The equality $`6=6+\delta(X)-2e(I,X)`$ makes $`\delta(X)`$
even. It cannot be a singleton quintic, so its cut is at least eight.
The other difference has one owner and cut at least four, contradicting
the total eleven. If the bad pair is disjoint from $`A`$, then
$`U,V`$ are disjoint. Otherwise the intersection is an unlabelled
singleton by the second identity and the outside's two-owner lower
bound six. The differences have cuts at least six and five, so the
first identity forces equality, making
$`\delta(U)=5+6-2e(I,X)`$ odd.

By the [global packing theorem](FIVE-CUBIC-SIX-CUT-CHAINS.md#6-all-three-label-five-cut-sets-are-pairwise-disjoint),
there are at most two five-cut triple sets, and they are disjoint.

## 6. Good endpoint pairs can satisfy every five-cut requirement

Use the sufficient rules from the
[simultaneous cap-cost proof](FIVE-CUBIC-SIX-CUT-CHAINS.md#8-a-simultaneous-choice-raises-every-five-cut-contribution-to-eight).
For a global triple $`A`$, they require:

- With no minority in $`A`$, put the center in $`A`$ and its other
  two owners on opposite ends.
- With one minority, put the center outside its two majority owners
  and split those owners between the ends.
- With two minorities, put the center outside its sole majority owner.

These rules make every five-cut cap contribution at least three.

If a global triple $`A`$ has no minority, let $`D=M\setminus A`$,
of size two. In the bipartite nonedge graph between $`A`$ and $`D`$,
CG2 gives every vertex of $`A`$ a nonneighbor in $`D`$; CG3 gives
each vertex of $`D`$ a nonneighbor in $`A`$. There is a matching
covering $`D`$. Otherwise the two nonempty neighborhoods of its
vertices would be the same singleton, leaving the other two vertices
of $`A`$ with no nonedge. Use this matching for $`L,R`$ and the
unused vertex of $`A`$ for the center. All cross pairs are good.
If there is a second global triple, it has either one or two minorities.
In the first case its two majority owners are exactly $`D`$ and are
split; in the second its majority owner lies in $`D`$ and is not the
center. Thus both sets' rules hold.

If there are two one-minority triples, their majority parts $`A_0,B_0`$
are disjoint two-sets. Put the center at the remaining majority owner.
CG2 on both shores makes the two-by-two cross-nonedge graph have
minimum degree at least one, so it has a perfect matching. Use it for
$`L,R`$. Each pair is good by Section 5, and each end receives a
majority owner from each triple.

If there is only one one-minority triple, its majority part $`A_0`$
has two vertices and $`D=M\setminus A_0`$ has three. Each vertex
of $`A_0`$ has at least two nonneighbors in $`D`$ by CG2, so a
matching covers $`A_0`$. These cross pairs are good, and the unused
vertex of $`D`$ is the center.

Finally, suppose the sole global triple has both minorities and one
majority owner $`a`$. Put $`D=M\setminus\{a\}`$.
CG2 gives $`a`$ at least three nonneighbors in $`D`$, all good by
Section 5. There is a good pair entirely in $`D`$. Otherwise every
nonedge there would belong to the bad-pair matching. The four owners
cannot induce $`K_4`$, so choose a nonedge $`xy`$.
Any other nonedges are disjoint from $`xy`$; hence each of $`x,y`$
is adjacent to the other two vertices of $`D`$. Their total majority
degree is at least four, contradicting SD2 for the bad pair $`xy`$.
Choose a good edge in $`D`$, then a good edge from $`a`$ disjoint
from it, possible among $`a`$'s three good neighbors. The remaining
vertex is the center, which differs from $`a`$ as required.

These exhaust the at-most-two disjoint triples. Every construction
satisfies the rules regardless of which minority is assigned to which
cap side. The zero/one-minority rules use majority separation; the
two-minority rule only constrains the center.

## 7. The cap dichotomy

If a global five-cut triple exists, Section 6 supplies two disjoint
good pairs and a center satisfying every cap-cost rule. If none exists,
Section 3 supplies such pairs unless

```math
\Gamma[M]=K_2\vee\overline K_3. \tag{CG4}
```

When no five-cut triple exists, the cap-cost requirements are empty.
Outside CG4, choose the minority assignment by Section 4, retaining all
the rules just imposed.
The cap represents the original missing boundary and is therefore
nonflow and [fully partition-critical](SEVEN-OWNER-BOUNDARY-RESPONSE.md#8-an-opposite-pair-coupling-excludes-every-proper-cap-quotient).

The [cyclic-cut guards and cost formula](FIVE-CUBIC-SIX-CUT-CHAINS.md#8-a-simultaneous-choice-raises-every-five-cut-contribution-to-eight)
make any cyclic cut of size at most seven satisfy exactly

```math
\delta_\Gamma(U)=6,\qquad
\delta_{P_5}(F)=1,\qquad p(U,F)=0. \tag{CG5}
```

Here the attachment count $`p(U,F)`$ is as in the cited cut formula.
An end path edge would require a two-owner six-cut on $`L`$ or
$`R`$, excluded by their good status. An internal path edge would
require an assigned three-owner six-cut from CG1, excluded by the
minority assignment. Outside CG4 the selected cap has no cyclic cut
of size at most seven.

The exception has no nontrivial five-cut of $`\Gamma`$.
Each of its two clique owners has all four neighbors among the majority
owners. A five-cut triple containing one could include at most two of
those neighbors, whereas CG2 requires at least three inside.
If the triple avoids both clique owners but contains an independent
majority owner, that owner has two neighbors outside, again impossible.
A three-owner set cannot consist only of the two minority owners.

## 8. The exception has one cyclic-seven triangle

Write the clique owners in CG4 as $`u,v`$, the independent majority
owners as $`a,b,c`$, and the minority owners as $`p,q`$.
Choose the majority center $`u`$ and the end pairs

```math
L=\{v,a\},\qquad R=\{b,c\}. \tag{EX1}
```

The pair $`R`$ is good: it is nonadjacent, and its total majority
degree four is too large for a bad pair by SD2.
Neither $`L\cup\{p\}`$ nor $`L\cup\{q\}`$ is a six-cut label set.
If $`V`$ had that triple, $`v`$ would have its neighbors $`u,b,c`$
outside, so

```math
\delta(V\setminus\{v\})=6+4-2e(v,V(\Gamma)\setminus V)\le4.
```

The remaining shore has two owners and should have cut at least six.
At most one of $`R\cup\{p\},R\cup\{q\}`$ is a six-cut label set,
by Section 4's shared-pair argument. Put the other minority on the
right and the remaining one on the left. The right end and both
internal path interfaces cannot support cyclic-seven cuts.

The pair $`\{v,a\}`$ has a six-cut because its owners are adjacent.
It is its only six-shore. If $`U`$ were a larger six-shore with that
owner set, $`I=U\setminus\{v,a\}`$ would be nonempty and unlabelled.
Degree parity makes $`|I|`$ even and at least two; SP1 gives
$`\delta(I)\ge8`$. Thus

```math
6=6+\delta(I)-2e(I,\{v,a\}),\qquad e(I,\{v,a\})\ge4. \tag{EX2}
```

But $`v`$ has no unlabelled neighbor and $`a`$ has at most two.
This is impossible.

The sole remaining shore in the cap is therefore
$`\{t_1,v,a\}`$, a triangle of cut size $`3+5+5-6=7`$.
Its complement is cyclic. If $`n=|V(\Gamma)|\ge9`$, deleting
$`v,a`$ leaves

```math
|E|=\frac{5n-21}2,\qquad |V|=n-2,\qquad
|E|-|V|+1=\frac{3n-15}2>0.
```

This complementary exposed graph is connected: otherwise its six-edge
boundary would split among at least two components, each with boundary
at least four. The cap complement retains its cycle.
Thus precisely this triangle and its complementary shore give the
only cyclic cut of size at most seven.

## 9. Exact remaining scope

The selected cap has five cubic vertices inducing a path and every
ordinary vertex quintic. It is nonflow and fully partition-critical.
It can be chosen with either no cyclic cut through seven or the single
triangle in Section 8. The [phase-return continuation](EXCEPTIONAL-MAJORITY-PHASE-RETURN.md)
excludes the exceptional majority pattern, leaving the first alternative.

None of these statements bounds the orders of the remaining regions,
produces either missing boundary vector, or closes an upstream gate.
The [prefix bound](ORIGINAL-SIX-CHAIN-PREFIX-BOUND.md) is a separate
finite bound on six-cut chain length; it does not supply a region-order
bound. No graph census or finite-core conclusion is used here.

## Written-proof review

The coordinating and independent Mahler reviewers passed the complete
actual SP pair-packing proof, SD degree and placement arguments, CG
simultaneous cap choice and EX exceptional-triangle proof. They reopened
the saved cut profile, cyclic-cut classification, cap-cost rules and
critical-cap consequence. The complete bad-pair dependency is included
above. Both reviewers also passed the complete actual saved proof and
all three navigation diffs at the reviewed hashes. The final change
records only these completed reviews. Scoped Markdown, dependency targets
and whitespace checks passed. No numerical test, formal verification or
conjecture resolution is claimed.
