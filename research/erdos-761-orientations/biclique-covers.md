# An orientation bound from local biclique covers

**Partial result for Erdős 761.** Let $G$ be a finite simple graph with chromatic number $s\ge2$. Suppose complete bipartite subgraphs cover its edges and each vertex belongs to at most $d$ of the subgraphs. They can overlap, and they need not be induced. There is an orientation of $G$ in which any vertex colouring with no monochromatic directed four-cycle needs at least

```math
\frac{s}{L(s,d(t-1))}\quad\text{colours},\qquad
t=\lceil 8\log_2(2s)\rceil,\qquad
L(s,b)=\left\lceil e(b+1)\big((b+1)\ln(2s)+1\big)\right\rceil.
```

In particular the maximum dichromatic number of $G$ is at least a constant times $s/(d^2\log^3(2s))$. This gives the conjectured divergence for every fixed local biclique cover number, even as degrees and order vary. The proof uses one tournament on the colours of an ordinary optimal colouring. Using the same tournament in every biclique makes orientation choices agree at overlapping edges.

## Two finite lemmas

**Tournament.** There exists a tournament on $s$ labels such that every two disjoint sets of $t$ labels have a directed four-cycle alternating between them. If $2t>s$ the condition is empty. Otherwise orient each pair independently and fairly. For any two designated sets the bipartite tournament between them has no directed four-cycle only if it is acyclic. Indeed, in a shortest directed cycle of length at least six, the edge between vertices one and four shortens the cycle in either direction. There are at most $(2t)!$ acyclic orientations on the chosen sets, since a linear order determines one. The probability of any failure is at most

```math
s^{2t}(2t)!2^{-t^2}\le (2s)^{4t}2^{-t^2}<1.
```

**Separating sets.** For labels in $[s]$ and an integer $b\ge1$, there is a family of at most $L(s,b)$ subsets such that whenever $a$ is a label and $B$ consists of at most $b$ other labels, some subset contains $a$ and avoids $B$. Form each subset by including labels independently with probability $1/(b+1)$. It serves a particular request with probability at least $1/(e(b+1))$. There are at most $(2s)^{b+1}$ requests, by writing the excluded labels in padded lists. The expected number of unserved requests is at most $e^{-1}$.

Consequently, if a graph has an orientation and a proper $s$-colouring in which each vertex sees at most $b$ distinct colours among its out-neighbours, it has an ordinary proper colouring with at most $L(s,b)$ colours. Give each vertex an index of a set containing its own label and avoiding its out-neighbours' labels. Across every arc the tail's index excludes the head's label and the head's index includes it. This second orientation encodes an ordinary colouring and can be chosen independently on each class below.

## Proof of the bound

Fix a proper $s$-colouring. Orient each edge by the tournament arc between its two labels. Suppose that $q$ vertex classes avoid monochromatic directed four-cycles. Fix one such class $X$. At each covering biclique, the labels used by $X$ on opposite sides are disjoint by properness. If both sides use at least $t$ labels, take one vertex for each of $t$ labels on each side. The tournament lemma supplies a forbidden directed four-cycle among these vertices.

Thus each biclique has a side on which $X$ uses at most $t-1$ labels. Mark one such side. For each edge in $G[X]$, choose any covering biclique and direct it toward its marked side in an auxiliary orientation. Every vertex has out-neighbours with at most $d(t-1)$ labels, since all its outgoing edges are accounted for by its incident bicliques. The separating-sets lemma gives a proper colouring of $G[X]$ with at most $L(s,d(t-1))$ colours. Using disjoint palettes on the $q$ classes gives $s\le qL(s,d(t-1))$.

## Remaining obstruction

The hypothesis can cost too much even on graphs of large chromatic number. In a graph of girth at least five every biclique is a star. Assign each covered edge to one covering star and charge it to its leaf endpoint (choose a centre for each one-edge star). Every vertex receives at most $d$ charges. Hence $|E|\le d|V|$, also on every subgraph by restricting the cover. An $s$-critical subgraph has minimum degree at least $s-1$, forcing $d\ge(s-1)/2$. The local-cover estimate alone therefore gives no growing bound in that regime. Finding a common orientation argument for the remaining high-chromatic graphs is open. [Original problem and reservation](https://github.com/1337isnot1337/solved-conjectures/issues/69)
