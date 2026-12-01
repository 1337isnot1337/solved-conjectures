# Several orientations can share an acyclic set of arbitrarily high chromatic number

**Limit of a uniform induced-subgraph strategy.** Fix positive integers $m,h$ and a real $\epsilon>0$. There is a finite graph $G$ with fractional chromatic number at most $2+\epsilon$ such that, for **every** choice of $m$ orientations of its edges, there is one vertex set $X$ with $\chi(G[X])\ge h$ inducing an acyclic digraph in each orientation. Neither the set nor the orientations need be related to a prescribed optimal colouring.

In particular an argument for Erdős 761 cannot simply choose a bounded list of orientations so that every simultaneously acyclic set has bounded ordinary chromatic number. High chromatic number of one such set says nothing about covering the whole graph by a bounded number of acyclic sets. In fact the graphs used below have unbounded maximum dichromatic number by the [line-digraph bound](line-digraphs.md).

## The finite shift graphs

For $k\ge2$ let $S_k(N)$ have as vertices the increasing $k$-tuples in $[N]$. For each increasing $(k+1)$-tuple join its first $k$ entries to its last $k$ entries. The natural direction sends the former vertex to the latter and strictly increases the first entry. Put $S_1(N)=K_N$ with the increasing direction.

For fixed $k$, the chromatic number of $S_k(N)$ tends to infinity with $N$. Indeed, its vertices are the natural arcs of $S_{k-1}(N)$. In a proper colouring with $q$ colours, the sets of colours used on the natural incoming and outgoing arcs at any junction are disjoint. Assigning to each junction the set of colours on outgoing arcs properly colours $S_{k-1}(N)$ with at most $2^q$ colours. On an arc the colour of that arc belongs to the tail set and is excluded from the head set. Iterate down to $K_N$. [Earlier shift-graph estimates](../../docs/erdos-neumann-lara-research.md#finite-shift-graphs)

## Fractional colouring

Give the elements of $[N]$ distinct random priorities by a uniform permutation. At a $(k-1)$-tuple use the parity of the position of its least-priority entry as a bit. Complement every bit together with probability one half. Select a vertex of $S_k(N)$ if its natural arc goes from bit zero to bit one. The selected set is independent because two consecutive selected arcs would require opposite bits at their common junction.

For any $k$-tuple, its least-priority entry is strictly interior with probability $(k-2)/k$. In that event it is the least-priority entry of both overlapping $(k-1)$-tuples, at positions differing by one. The bit complement then selects the natural arc with probability one half. Thus each vertex is selected with probability at least $(k-2)/(2k)$. Scaling this finite distribution of independent sets gives a fractional colouring of weight at most $2k/(k-2)$ for $k>2$. Choose $k$ large enough to meet the desired fractional bound.

## Simultaneous restriction

Choose $n$ with $\chi(S_k(n))\ge h$. By the finite hypergraph Ramsey theorem, choose $N$ so that every colouring of the $(k+1)$-subsets of $[N]$ with $2^m$ colours has a monochromatic $n$-element subset. Given any $m$ orientations of $S_k(N)$, colour each $(k+1)$-subset by the vector of comparisons of its unique shift edge with the natural direction. On an $n$-element homogeneous alphabet, each of the orientations agrees everywhere with the natural direction or everywhere with its reverse. All are acyclic on the same induced copy of $S_k(n)$, as claimed. This uses the ordinary finite Ramsey theorem; Soukup treats different, infinite-cardinal orientation guarantees for shift graphs. [Soukup](https://arxiv.org/abs/1608.06981)
