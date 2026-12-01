# Orientations of underlying line digraphs

**Partial theorem for Erdős 761.** Let $D$ be any finite loopless digraph. Write $s$ for the ordinary chromatic number of its underlying simple graph. Let $H$ be the simple graph on the arcs of $D$ in which two distinct arcs are adjacent if they can be traversed consecutively in either order. There is an orientation of $H$ for which every vertex colouring without a monochromatic directed four-cycle uses at least

```math
\log_2 s-O(\log\log(2s))
```

colours as $s$ grows. The ordinary chromatic number of $H$ is at most $\log_2 s+O(\log\log(2s))$. Thus the maximum dichromatic number is asymptotic to the ordinary chromatic number on **all** underlying line digraphs of unbounded chromatic number. The estimates are uniform in the order, degrees, and number of parallel arcs of $D$. Opposite arcs are allowed.

Earlier arguments in the repository used a complete ordered alphabet for shift graphs or a special distribution of degrees in another family of line digraphs. Here both the orientation and the correction of exceptional arcs depend on distinct colours in an optimal colouring of the base. [Earlier results](../../docs/erdos-neumann-lara-research.md)

## Orientation at the base vertices

Assume $s\ge2$ and fix a proper base labelling $h:V(D)\to[s]$. Take $t=\lceil8\log_2(2s)\rceil$. Use the tournament on $[s]$ from the [tournament lemma](biclique-covers.md). At a junction $v$, on a consecutive pair $u\to v$, $v\to w$ with $h(u)\ne h(w)$, orient its edge in $H$ from the incoming arc to the outgoing arc if the label tournament points from $h(u)$ to $h(w)$, and oppositely otherwise. An edge appearing at two junctions must consist of reciprocal arcs, in which case the two outside endpoints at either junction are the same vertex. Thus no edge receives conflicting instructions. Orient all unspecified edges arbitrarily.

Suppose a colouring of $H$ with $q$ colours avoids monochromatic directed four-cycles. For each junction $v$ and colour $i$, consider the two sets of base labels on the other endpoints of incoming and outgoing arcs of colour $i$. If both have size at least $2t$, select $t$ labels on each side with the two selected sets disjoint. Choose one corresponding arc per label. These arcs are distinct and on their complete bipartite graph the orientation is exactly that of the tournament across the two label sets. This would give a monochromatic directed four-cycle.

## Recovering a proper colouring of the base

Write $P(v)$ for the set of arc colours appearing on outgoing arcs of $v$ with at least $2t$ distinct head labels. A base arc $u\to v$ whose colour is in $P(u)$ and outside $P(v)$ joins different palettes. Consider just the arcs for which $P(u)=P(v)$, and charge each such arc as follows.

- If its colour $i$ is outside $P(u)$, charge it to $u$. At most $2t-1$ head labels occur on outgoing arcs of colour $i$ there.
- Otherwise $i\in P(v)$, and we charge it to $v$. At most $2t-1$ tail labels occur on incoming arcs of that colour there by the four-cycle argument.

For each underlying edge within a palette class choose one of its arcs and give the edge an auxiliary direction pointing away from the charged endpoint. At any vertex the out-neighbours have at most $b=2q(2t-1)$ distinct base labels. The [separating-sets lemma](biclique-covers.md) supplies a proper colouring with $L(s,b)$ colours in each palette class. Consequently

```math
s\le 2^q L(s,2q(2t-1)).
```

If $q\ge \log_2 s$ the lower bound already holds. Otherwise $b=O((\log s)^2)$ and $L(s,b)=O((\log s)^5)$, yielding $q\ge\log_2 s-5\log_2\log_2 s-O(1)$ for $s\ge4$.

For the upper bound assign to the $s$ base labels distinct subsets of $[m]$ of the same size, where $m$ is the least integer with $\binom{m}{\lfloor m/2\rfloor}\ge s$. Give each arc an element of the tail subset outside the head subset. Consecutive arcs receive different colours. The elementary estimate $\binom{m}{\lfloor m/2\rfloor}\ge 2^m/(m+1)$ gives the asserted upper bound. In particular $\chi(H)\to\infty$ implies $s\to\infty$.

## What a transfer to general graphs would require

This theorem constructs an orientation on the **arcs** of a base graph. A directed four-cycle at one junction can come from a star in the base, which has no orientation with a directed cycle. A direct projection of the certificate onto base vertices therefore fails. Establishing that large ordinary chromatic number forces a suitable orientation on those base vertices is precisely the part of the original problem still open.
