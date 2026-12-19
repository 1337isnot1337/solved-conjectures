# An exact reduction to cuts in a graph of pairs

**Partial result for [Conjecture 1.11](https://arxiv.org/pdf/2607.23754v2#page=8) of Adenwalla, Braunfeld, Hons, Sylvester and Zamaraev.** The original problem asks whether every hereditary set-defined digraph class that is not $\chi$-bounded contains shift digraphs of unbounded chromatic number or symmetrized shift digraphs of unbounded chromatic number. We give an equivalent problem for one fixed three-coordinate test. A negative answer for this test would disprove the full conjecture.

## The cut problem

Consider finitely many triples $(a,b,c)$ of elements of a finite linearly ordered set $V$, always with $a\lt b\lt c$. For each triple put the two edges $ab,ac$ into a simple graph $H$ on $V$. Given a binary map $x$ on $V$, put the edges of this triple into $H_x$ exactly when $x(b)\ne x(c)$. Take unions, so an edge need only be contributed once. Write

```math
K=\max_{x:V\to\{0,1\}}\chi(H_x).
```

**Question.** Is $\chi(H)$ bounded in terms of $K$? Below we prove this when $K\le2$. In general it suffices to find graphs of unbounded chromatic number where every cut retains bounded chromatic number to get a counterexample to Conjecture 1.11.

## The three-coordinate test

The digraph $D$ has the triples as vertices. Put in

* a single arc from $(a,b,c)$ to $(a',b',c')$ if $b=a'$, and
* both arcs between them if $c=a'$.

Apply the rules to every ordered pair. Both rules go from a smaller first coordinate to a larger one before symmetrization, so no pair receives both types. The Boolean function in the source definition is the disjunction of $x_2=y_1$, $x_3=y_1$ and $x_1=y_3$. Passing to an arbitrary subfamily of triples gives exactly the induced subdigraph. We refer to the single arcs as type $B$ and the pairs of opposite arcs as type $C$.

Let $P$ and $Q$ be the two graphs of edges $ab$ and $ac$, respectively, on $V$. They are defined for any subfamily, always using only its triples. The corresponding projections to ordered pairs give shift relations. They can have repeated pairs. We use two elementary facts about these relations.

1. A proper $r$-colouring of the triples under the $B$ relation gives a proper $2^r$-colouring of $P$. Give a label $v\in V$ the set of colours on all triples whose first coordinate is $v$. For every $ab$ the colour on a corresponding triple belongs to the set at $a$ and does not belong to that at $b$. Conversely, given a proper colouring of $P$, the colour at $a$ colours the triple properly under $B$. We may choose just one triple per edge of $P$ and the first bound still applies. The analogous facts hold for $Q$ and type $C$. This is the standard arc colouring comparison, also given in [Nguyen and Walczak, Lemma 3.1](https://arxiv.org/pdf/2609.40192#page=4).
2. The type $B$ graph has no edges exactly when the first-coordinate set and second-coordinate set are disjoint. Equivalently, there is a binary map sending all first coordinates to zero and all second coordinates to one. Again, the same holds with the third coordinate in place of the second for type $C$.

Write $s=\chi(H)$ and $z=\chi(D)$, always ignoring directions for the chromatic number. The first-coordinate colouring and the first fact show

```math
z\le s\le \chi(P)\chi(Q)\le 4^z.
```

Also $\omega(D)\le5$. Each of the two relations separately has triangle-free underlying graph, since a shift triangle would have a smallest starting value from which the two other pairs would need the same start. In a two-colouring of the edges of a six-clique one colour has a triangle.

## Quantitative equivalence

Let $u$ be the maximum chromatic number among induced shift digraphs and induced symmetrized shift digraphs in $D$. We have

```math
u\le K,\qquad K\le 2^{1+2u}.
```

Indeed, an induced shift digraph contains no opposite pair of arcs, so the third coordinates are disjoint from the first coordinates. Choose $x$ separating these two sets, with all first coordinates zero. Within the graph $P$ of this subfamily, edges with both ends of value zero belong to $H_x$. Vertices of value one are independent in $P$. In fact the shifts themselves admit a colouring with just $K$ colours. Give every triple the colour of its first coordinate in a proper colouring of $H_x$. A type $B$ arc has $b=a'$, hence $x(b)=0$ and $x(c)=1$, so $ab$ is retained. The same proof for a symmetrized shift uses the absence of single arcs and interchanges the two projections.

Conversely fix $x$. On a side of its cut, say value zero, a retained edge within the side must arise either from a triple of bit pattern $001$ or one of pattern $010$. For $001$ there are no $C$ edges among these triples. Choosing one triple per distinct pair $ab$ produces an induced shift digraph, so the $P$ graph in this part has chromatic number at most $2^u$. The pattern $010$ gives the same bound on the $Q$ graph by choosing one representative of each $ac$. The ordered pair of those colourings suffices on the zero side. Use the complementary patterns on the one side and disjoint palettes across sides.

Thus a family has $s$ unbounded and $K$ bounded if and only if its digraphs, closed under induced subdigraphs and isomorphism, contradict Conjecture 1.11. Repetitions in a projection do not amount to extra shift vertices in the proof. Representatives are taken after the unwanted relation has been eliminated.

## Why the first possible cut bound is three

The following proof works even without the order restriction, as long as a triple has three distinct entries. Suppose $H$ is not bipartite. Choose a minimal subfamily of triples whose two-edge graphs have nonbipartite union. On the same ground set form a graph $R$ by putting in edge $bc$ for each chosen triple, allowing parallel edges. We show that $R$ has no simple cycle of length at least three.

A proper binary colouring of the chosen union would have to give $b$ and $c$ the same colour for every triple. Therefore it would be constant on each connected component of $R$. Conversely it suffices to colour the following quotient properly with two colours. Its vertices are the components of $R$, and each triple contributes an edge from the component of $a$ to the component containing $b,c$. Loops are possible.

The quotient has an odd cycle, possibly a loop. If $R$ had a simple cycle of length at least three, its corresponding triples would contribute at least three edges incident to one common quotient vertex. At most two of those individual edges occur on the chosen odd cycle. Delete a triple whose edge does not occur there. Its pair edge belonged to a cycle in $R$, so the components are unchanged. The same odd cycle persists in the quotient, contradicting minimality.

A bipartition of $R$ therefore retains the entire minimal obstruction in $H_x$. In particular $K\le2$ implies $\chi(H)\le2$. For larger palettes a properly coloured pair of edges $ab,ac$ no longer forces the same colour at $b$ and $c$.

## Strict loss at three

There is already a difference between the two parameters at $K=3$. On five ordered points take the four triples
```math
(1,2,4),\quad(1,3,5),\quad(2,3,4),\quad(3,4,5).
```

The graph $H$ contains the complete graph on the first four points and the fifth point has only two neighbours. No cut retains all of the last three triples, since their pairs form a triangle. Omitting any one of the three loses at least one edge on the first four points. Thus each $H_x$ is three-colourable. The bipartite threshold proved above gives $K=3$.

The [finite diagnostic](check.py) checks all 1,042 increasing-triple families on three, four or five ordered points. For the lower estimate on $K$ it uses the chromatic number of shift witnesses obtained by separating the unwanted coordinate and keeping one representative per pair. These already suffice in both inequalities for $K$. The only strict gap in this range is $(s,K)=(4,3)$. This finite example does not bound the ratio in larger families.

## A sufficient condition for the cut problem to yield a counterexample

For a three-uniform hypergraph, its shadow is the graph on all pairs in a hyperedge. For each vertex subset take the graph on pairs that occur as intersections of the subset with a hyperedge. Suppose all these graphs are $r$-colourable. On each side of a cut, the induced part of $H_x$ is a subgraph of that intersection graph, in any ordering. Hence $K\le2r$.

If shadows of such hypergraphs have unbounded chromatic number for fixed $r$, one may always order the vertices to make $\chi(H)$ unbounded as well. In one order $H$ covers the pairs involving the least vertex in each hyperedge. In reverse order it covers those involving the greatest vertex. Together they cover the shadow, so their chromatic numbers multiply to at least the chromatic number of the shadow. Thus this hypergraph construction would also suffice to disprove Conjecture 1.11.

## Scope

The [order bound](order.md) forces superexponential size in the chromatic number of the pair graph at fixed cut parameter. It gives a doubly logarithmic chromatic bound on this digraph family under a uniform bound on its induced shifts.

The [source and search record](https://github.com/1337isnot1337/solved-conjectures/issues/1864) distinguishes the induced shift question from the [induced-forest result](../gyarfas-sumner/set-defined/PROOF.md). The latter theorem does not require the subdigraphs in this question. The cut condition for arbitrary $K$ and the general conjecture remain unresolved here. No formal check or independent review is claimed.
