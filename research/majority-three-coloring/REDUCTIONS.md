# Removing vertices while preserving majority three-colorability

These reductions concern the [integral question](https://arxiv.org/pdf/1608.03040v1). They need no computation and need not preserve equitability. A vertex of outdegree $d$ may have at most $\lfloor d/2\rfloor$ successors of its color. We say that $a$ beats $b$ when $a\to b$ is an arc. Digraphs are finite and loopless, with opposite arcs allowed but no repeated arcs. All parities refer to the original outdegrees.

## Reversing one arc before coloring

Delete a set $S$ of one or two vertices. Call an outside vertex a blocker if it has odd outdegree and beats exactly one member of $S$, called its target.

**Lemma.** Suppose there are at most two blockers. If there are two, require exactly one arc between them, say $a\to b$, and reverse it after deleting $S$. Every majority three-coloring of the resulting graph extends, with the original orientation restored, to one of the original graph. The construction preserves the tournament class and never increases maximum outdegree.

**Proof.** Keep the colors outside $S$, planning to use different colors on $S$ if there are two vertices. A vertex beating both recovers one unit of allowance and at most one matching successor. An even-outdegree vertex beating just one also recovers one unit of allowance. A vertex beating neither is unaffected.

A single blocker can forbid only its own color at its target. With two blockers, restoring the graph gives $a$ two new successors, namely $b$ and its target, and one more unit of allowance. Vertex $b$ replaces a win against $a$ by a win against its target, at unchanged allowance.

* If $a,b$ have different colors, $a$ is safe since only its target can add a match.
* If they have the same color, $b$ is safe since its lost successor was a match.

In either case at most one extra prohibition remains across all of $S$. Each vertex of $S$ also has at most one color forbidden by its own row, namely a color occurring on more than half its full outdegree among its outside successors. Its possible successor in $S$ will have a different color. Give any vertex with an extra prohibition its color first, then choose a different allowed color for the other, if present. This proves the lemma.

## Replacing a pair by one vertex

Let $x,y$ be distinct. Suppose every outside vertex beating $y$ but not $x$ has even outdegree. Replace $x,y$ by a single vertex $p$. Keep all arcs between outside vertices and use the rules

* $u\to p$ exactly when $u$ beats $x$ but not $y$,
* $p\to u$ exactly when $x$ beats $u$.

Again maximum outdegree cannot increase. Given a valid coloring of this smaller digraph, give $x$ the color of $p$. At $y$ avoid that color and the possible forbidden color from its own outside successors. Vertex $x$ has exactly as many matches as $p$ had, with at least its allowance. A vertex beating only $x$ sees no change of successor color. A vertex beating both, or beating only $y$, recovers one unit of allowance for at most one new match. Thus every valid coloring lifts.

If $x$ has at most $\lfloor d^+(x)/2\rfloor$ successors other than $y$, its own row is automatically safe. We can then choose **any** outgoing row at $p$ and need validity only away from $p$.

In a tournament with at least two vertices take any $x$ of outdegree at most two. For outdegree zero take any other vertex as $y$, for one take the sole successor, and for two take the successor beating the other one. No outside vertex beats $y$ alone, since every other successor of $x$ loses to $y$. The automatic case applies. Orient the remaining pairs at $p$ to make the smaller graph a tournament.

## Consequences for a smallest counterexample

In the general digraph class, for every ordered pair $x,y$ of distinct vertices there must be an odd-outdegree vertex outside the pair beating $y$ but not $x$. In particular each vertex has at least two odd-outdegree predecessors. The same statements hold for a smallest counterexample among digraphs with maximum outdegree at most a fixed bound.

In the tournament class, a smallest counterexample would satisfy all of the following.

1. Every outdegree is at least three by the pair replacement. By [the tournament bound](ONE.md), some odd outdegree is at most 19 or at least two vertices have outdegree 21.
2. Every vertex has at least three odd-outdegree predecessors by the singleton case of the lemma.
3. For any pair at least three odd-outdegree vertices outside it beat exactly one member, by the two-vertex case.

For example, if there are $r$ odd-outdegree vertices in such an $n$-vertex tournament, record each vertex's predecessors among those $r$ by a binary word. These $n$ words and the zero word are at mutual Hamming distance at least three. Their radius-one balls are disjoint, so $(n+1)(r+1)\le2^r$.

These are necessary conditions at **minimum order**. A sequence of reductions certifies colorability whenever it reaches a known colorable graph. A reducible configuration alone leaves the smaller graph to be colored.
