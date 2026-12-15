# Removing vertices while preserving majority three-colorability

These reductions concern the [integral question](https://arxiv.org/pdf/1608.03040v1). The first two arguments are by hand. The third uses a finite check. The reductions need not preserve equitability. A vertex of outdegree $d$ may have at most $\lfloor d/2\rfloor$ successors of its color. We say that $a$ beats $b$ when $a\to b$ is an arc. Digraphs are finite and loopless, with opposite arcs allowed but no repeated arcs. All parities refer to the original outdegrees.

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

If $x$ has at most $\lfloor d^+(x)/2\rfloor$ successors other than $y$, its own row is automatically safe. We can then choose **any** outgoing row at $p$ and need validity only away from $p$. This freedom can increase the maximum outdegree, so use the original rule in a degree-bounded class.

In a tournament with at least two vertices take any $x$ of outdegree at most two. For outdegree zero take any other vertex as $y$, for one take the sole successor, and for two take the successor beating the other one. No outside vertex beats $y$ alone, since every other successor of $x$ loses to $y$. The automatic case applies. Orient the remaining pairs at $p$ to make the smaller graph a tournament.

## An induced deletion at three vertices of outdegree three

**Lemma.** In a tournament let $S$ consist of any three vertices of outdegree three. Let $L$ be the union of their out-neighborhoods outside $S$. Some $R\subseteq L$ with $|R|\le2$ has the following property. Every majority three-coloring of the induced tournament obtained by deleting $S\cup R$ extends to the original tournament. We may use three different colors on $S$ and distinct colors on $R$, reusing colors across the two sets.

**Proof.** Number the vertices of $S$ by $0,1,2$. For $v\in L$ write $M(v)$ for the nonempty set of members of $S$ beating $v$. There are only six incidences, since three of the nine wins from $S$ are internal. The external win counts in order are $(1,2,3)$ for a transitive triple numbered from winner to loser, and $(2,2,2)$ for a directed triangle.

Consider a choice of $R$ and a valid coloring after deletion. Restoring $t$ successors to a remaining vertex increases its allowance by at least $\lfloor t/2\rfloor$.

* Every vertex outside $S\cup L$ beats all three members of $S$, adding one match. If it also beats a member of $R$, at most one more match is added and its allowance increases by at least two.
* At each $v\in L\setminus R$ require at most half its restored successors to match its color. These successors are $S\setminus M(v)$ and the members of $R$ beaten by $v$.
* At $i\in S$ require at most one match among the vertices $v\in L$ with $i\in M(v)$. There are no internal matches.
* At $r\in R$ the restriction below suffices.

Suppose $r$ has $h$ wins outside $S\cup R$, $t$ wins in $S$ and $w$ in $R$. There is no match in $R$ and at most one in $S$. If $t=0$ or $t+w\ge2$, avoid the possible color occurring on more than half of the $h$ exterior wins. When $t=0$ this suffices directly. When $t+w\ge2$ the allowance is at least $\lfloor h/2\rfloor+1$.

For $t=1,w=0$ put $k=\lfloor(h+1)/2\rfloor$. If no exterior color occurs more than $k$ times, avoid the color of the sole successor in $S$. Otherwise avoid the unique exterior color occurring more than $k$ times. Each other color occurs at most $h-k-1\le k-1$ times, leaving room for one new match. Thus the restriction can always be to avoid a single fixed color, or in this last type of row to avoid the color assigned to a specified vertex of $S$. If there is no restriction we may forbid an arbitrary fixed color.

Run `python3 check_lift.py` with assertions enabled for the remaining [finite check](check_lift.py). The program enumerates sorted lists of nonempty three-bit masks with the specified column sums, retaining repetitions as distinct vertices. For each list it enumerates every orientation on $L$. For each orientation it seeks one $R$ that works for **every** coloring of $L\setminus R$ and **every** tuple of the indicated restrictions on $R$. It tests all permutations on $S$ and injections on $R$ against the requirements above. When $L\setminus R$ is nonempty its first color can be fixed by symmetry. At fixed masks and $R$, only the arcs within $L$ pointing into $R$ affect these tests, so the program reuses answers for those data.

A suitable deletion exists in all 36,112 orientations on the ten transitive layouts and all 36,322 orientations on the sixteen cyclic layouts. This proves the lemma.

## Consequences for a smallest counterexample

In the general digraph class, for every ordered pair $x,y$ of distinct vertices there must be an odd-outdegree vertex outside the pair beating $y$ but not $x$. In particular each vertex has at least two odd-outdegree predecessors. The same statements hold for a smallest counterexample among digraphs with maximum outdegree at most a fixed bound.

The following intermediate conditions were derived for a smallest tournament counterexample. The [subsequent proof](TOURNAMENT.md) rules it out, using a stronger reduction for [two vertices with three wins](TOURNAMENT.md#two-vertices-with-three-wins-each).

1. Every outdegree is at least three by the pair replacement. By [the tournament bound](ONE.md), some odd outdegree is at most 19 or at least two vertices have outdegree 21.
2. Every vertex has at least three odd-outdegree predecessors by the singleton case of the lemma.
3. For any pair at least three odd-outdegree vertices outside it beat exactly one member, by the two-vertex case.
4. At most two vertices have outdegree three by the induced deletion above.

For example, if there are $r$ odd-outdegree vertices in such an $n$-vertex tournament, record each vertex's predecessors among those $r$ by a binary word. These $n$ words and the zero word are at mutual Hamming distance at least three. Their radius-one balls are disjoint, so $(n+1)(r+1)\le2^r$.

These are necessary conditions at **minimum order**. A sequence of reductions certifies colorability whenever it reaches a known colorable graph. A reducible configuration alone leaves the smaller graph to be colored.
