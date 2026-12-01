# Independent terminal sets and deletion to a proper colouring at large girth

**Partial results for Erdős 761.** Fix $q\ge2$ and girth at least $g\ge3$. Put $r=\lfloor(g-1)/2\rfloor$. The following bounds concern every orientation of the original host.

1. Suppose deleting an independent set $T$ leaves an ordinarily $q$-colourable graph. If $(q+1)|T|<((3q-1)/(q+1))^r$, **every prescribed assignment** of the $q$ hues on $T$ extends to a partition of the entire graph into $q$ induced forests. This partition works for every orientation.
2. Write $\tau_q(G)$ for the fewest vertices whose deletion leaves a properly $q$-colourable graph. If $G$ has an orientation requiring more than $q$ acyclic colours, then $\tau_q(G)\ge 3^r/(6(r+1))$. The deleted set here may have internal edges.

For fixed $q$, the minimum size of an independent terminal set forced to use all $q$ hues by a single orientation of a $q$-partite graph is $\exp(\Theta_q(g))$. The minimum $\tau_q$ among graphs of girth at least $g$ with an orientation requiring more than $q$ hues is also $\exp(\Theta_q(g))$. The constants in the exponents are not determined.

## Prescribing an independent set

We use the irregular Moore bound. In the weaker form needed here, every nonempty graph of average degree at least $d\ge2$ and girth at least $g$ has at least $(d-1)^r$ vertices. [Alon, Hoory and Linial, Theorem 1](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf)

Let $d_q=4q/(q+1)$. In any graph of maximum average degree strictly less than $d_q$, every precolouring of an independent set extends to $q$ induced forests. Consider a smallest induced subgraph on which extension fails, retaining the precolours of its surviving terminals. Each terminal must have degree at least two, since otherwise its prescribed hue extends a forest colouring. Each nonterminal must have degree at least $2q$, since otherwise one hue has at most one neighbour. If $a$ vertices are terminals and $b$ are nonterminals, the degree sum gives $e\ge a+qb$ edges, and independence of the terminals gives $e\ge2a$. The convex combination with weights $2/(q+1)$ and $(q-1)/(q+1)$ gives $e\ge2q(a+b)/(q+1)$, contradicting the maximum average degree.

Start with $T$ and repeatedly add any vertex with at least two neighbours already present. Write $t=|T|$ and take $t>0$, as the empty case follows from the given proper colouring. If this procedure ever reaches $(q+1)t$ vertices, the new vertices have contributed at least $2qt$ distinct edges. The induced graph has average degree at least $d_q$, contradicting the Moore bound and the assumed size. The procedure therefore stops with a set $S$ smaller than $(q+1)t$. Every subgraph of $G[S]$ also has too few vertices to attain average degree $d_q$, so the precolouring extends to $q$ forests inside $S$.

Outside $S$ retain a proper colouring of $G-T$. In each colour class every outside vertex has at most one neighbour inside and none of its own colour outside. Adding these vertices preserves all the forests. In particular, all of $T$ can receive one colour. A terminal set forced to use all $q$ colours in a $q$-partite host must consequently have size at least $((3q-1)/(q+1))^r/(q+1)$.

## An unrestricted deletion set

Take any $T$ for which $G-T$ is properly $q$-colourable, and put $L=4(r+1)$. Suppose $0<t<3^r/(6(r+1))$. Use the same process of adding vertices with two earlier neighbours. If it reaches $Lt$ vertices, its average degree is at least $4-4/L$. The Moore bound then requires at least
```math
(3-4/L)^r=3^r\left(1-\frac{1}{3(r+1)}\right)^r \ge \frac{2}{3}3^r>Lt
```
vertices, a contradiction. The inequality follows from Bernoulli's inequality. The final set $S$ has size less than $Lt<3^r$, so every subgraph of $G[S]$ has average degree less than four. Successively delete vertices of degree at most three and reinsert them in reverse order. One of two hues always has at most one neighbour on reinsertion, giving two induced forests on $S$. Extend to the whole graph with the same proper colouring outside $S$ as before. This proves assertion 2 by contraposition, including $t=0$ by proper colourability.

## Exponential upper bounds

We give the size estimate for a sparse oriented blow-up of a fixed finite simple graph $B$ with $b$ vertices. Fix $d=128q^2$ and take $N$ divisible by $4q$, between $16(bd)^g$ and $16(bd)^g+4q$. Replace each base vertex by an independent set of $N$ clones. Across adjacent fibres, include each pair independently with probability $d/N$ and direct each included edge independently and uniformly. Across nonadjacent fibres include no edges.

Put $k=N/(4q)$. With positive probability the following two properties hold simultaneously.

- Across every base edge, every pair of $k$-subsets in its two fibres has an arc in each direction. The probability of a failure is at most $2|E(B)|4^N \exp(-dN/(32q^2))<1/4$ for the base graphs used below. This follows by testing both directions for each fixed pair of subsets.
- Fewer than $N/2$ cycles of length less than $g$ occur in the underlying graph. The expected count is at most $\sum_{\ell=3}^{g-1}(bd)^\ell < (bd)^g$, by counting ordered candidates for simple cycles. Markov's inequality gives failure probability at most $1/8$.

Delete one vertex from each short cycle, taking the union of the deletions. Each fibre retains at least $N/2$ vertices. In any $q$-dicolouring, assign to each base vertex a most frequent hue of its remaining fibre. This gives an ordinary proper colouring of $B$. Indeed, if adjacent fibres chose the same hue, each would contain at least $2k$ vertices of that hue. Take a topological order of the common colour class. At the first prefix containing $k$ of these vertices from one fibre, at least $k$ from the other fibre are still later. An arc from the later set to the earlier set contradicts the topological order. The first property supplies such an arc between the surviving sets.

For the terminal bound, use a base clique $a_1,\ldots,a_q$ and independent vertices $t_1,\ldots,t_q$ where $t_i$ is adjacent to every clique vertex except $a_i$. This base graph is $q$-colourable, and every proper $q$-colouring gives $t_i$ the hue of $a_i$. The union of the surviving $t_i$ fibres is independent and has all $q$ hues in every $q$-dicolouring. The proper base colouring lifts, so such dicolourings exist. The number of terminals is at most $qN=\exp(O_q(g))$.

For the deletion bound, use $B=K_{q+1}$. A $q$-dicolouring would give an impossible proper $q$-colouring of the base clique. The lifted graph has at most $(q+1)N=\exp(O_q(g))$ vertices, and deleting one full fibre makes it properly $q$-colourable. These bounds establish the stated exponential orders.

The independent sets proposed in the [ordered-cut criterion](ordered-cut-multiplicities.md) can therefore be forced to use every hue even at arbitrarily large girth. Their required size grows exponentially in $g$ if their supporting graph is $q$-partite. Neither extremal result gives an orientation of an arbitrary graph of large ordinary chromatic number.
