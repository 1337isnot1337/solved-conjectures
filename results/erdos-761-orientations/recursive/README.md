# Common acyclic sets at the minimum possible degeneracy

**Partial theorem for [Erdős 761](https://www.erdosproblems.com/761), 12 December 2026.** For every finite simple graph $F$ with $s=\chi(F)\ge 2$, and all positive integers $m,g$, there is a finite simple graph $G$ with the following properties.

* There is a homomorphism $G\to F$, and $G$ has girth greater than $g$.
* Its chromatic number is $s$ and its degeneracy is exactly $s-1$.
* Given **any** $m$ orientations of $G$, there is a single vertex set $W$ with $\chi(G[W])=s$ whose induced digraph is acyclic in every one of the orientations.

Here the degeneracy of a graph is the least $d$ for which every nonempty subgraph has a vertex of degree at most $d$. The value $s-1$ is optimal by greedy colouring. The same minimum holds for $G[W]$. For example, choosing $F$ to be a Kneser graph on the $r$-subsets of a $(2r+s-2)$-set gives fractional chromatic number at most $2+(s-2)/r$ by the fractional colouring by ground elements. This uses [Lovász's theorem](https://www.sciencedirect.com/science/article/pii/0097316578900225) for $\chi(F)$.

The conclusion concerns a **single set**. An orientation with no cover by a small number of such sets could still exist, as required by the [Erdős–Neumann-Lara conjecture](https://www.renyi.hu/~p_erdos/1980-30.pdf#page=15). Even for arbitrarily large $s$, the theorem allows a choice of $m$ depending on $s$. Hence the [maximum-degree argument](../../../docs/erdos-neumann-lara-research.md) cannot be turned into a logarithmic **degeneracy** bound on the chromatic number of common acyclic sets by using more orientations depending only on degeneracy.

## Why sparse copies need a different argument

The earlier [common-copy construction](https://github.com/1337isnot1337/solved-conjectures/blob/7d472aa68e2629af6a2fdeb19497c25cd44d4d6e/research/erdos-761-orientations/full-chromatic-acyclic-sets.md) uses large complete links. The [optimal degeneracy construction](https://github.com/1337isnot1337/solved-conjectures/blob/7d472aa68e2629af6a2fdeb19497c25cd44d4d6e/research/erdos-761-orientations/optimal-degeneracy.md) has a different goal and uses two neighbours per colour to *prevent* insertion. Here we use one neighbour per colour. Each new vertex joins different old copies. We keep only the new vertices that can be inserted in all the chosen orders. We have to choose those orders **before** seeing a proposed proper colouring of the retained graph.

There are two steps. First we ensure that the direction patterns on selected links persist after passing to large colour classes. Then a finite grid provides $m$ simultaneous orders with enough choices to realise whichever pattern the proper colouring demands.

## A sparse choice of links

Take finitely many indices $i$ and a finite list of requests. A request specifies a nonempty tuple of distinct indices in increasing order. Different requests may use the same tuple. Give each index $N$ copies. For any fixed $0<\epsilon<1$ and arbitrarily large $N$ we can give each request a family of links, one copy from each of its indices per link, such that

1. every product of subsets of the indicated copy sets, each of size at least $\epsilon N$, contains a link of that request,
2. the bipartite incidence graph of individual copies and individual links has girth greater than $2g$.

Indeed, if the largest arity is $b$, use $M=\lceil CN\rceil$ independent uniform links per request. For a fixed product the mean number of hits is at least $M\epsilon^b$. The Chernoff bound gives failure probability at most $\exp(-M\epsilon^b/8)$ for getting fewer than $M\epsilon^b/2$ hits. There are at most $2^{bN}$ products per request. Choose $C$ sufficiently large. For fixed $2\le a\le g$, an incidence cycle of length $2a$ has $a$ distinct link labels and $a$ distinct copies. There are $O(N^{2a})$ choices. Each selected link must contain two specified copies, of probability at most $N^{-2}$, independently between links. Thus the expected number of short cycles is bounded independently of $N$. With positive probability all products have the promised number of hits and there are fewer than $\sqrt N$ short cycles. Remove a link of each short cycle. This proves both claims.

We need a version with labels. Let the number of requests be $B$, and suppose each link can receive one of at most $P$ labels. First allow the selection at every index of a set of at least $\alpha N$ copies. Fix $0<\beta\le1$. By taking $\epsilon$ small enough in advance, we can then shrink the selected sets to nonempty sets $C_i$ and choose one label per request so that **every** product of subsets of relative size at least $\beta$ in the final sets contains a link of that request of the chosen label.

Process the requests in order. At step $j$ use the threshold $\gamma_j$ defined backwards by

```math
\gamma_j=\beta\prod_{\ell=j+1}^B\gamma_\ell^{P},
\qquad 0\lt\epsilon\lt\alpha\prod_{\ell=1}^B\gamma_\ell^{P}.
```

If no label meets every product of relative sizes at least $\gamma_j$ in the current sets, take a label that occurs and restrict to a product missing it. This costs a factor at most $1/\gamma_j$ in each affected set and eliminates that label. There can be fewer than $P$ such restrictions for this request, since the sets still have size at least $\epsilon N$ and so contain a link. Record the successful label. The choice of $\gamma_j$ ensures that all products required at the end were large enough at the time that label was recorded.

## Increasing the number of colours witnessed over the roles

We may suppose $s\ge3$, since a single edge works for $s=2$. Put $q=s-1$. At each stage we have a graph $H$ labelled by a homomorphism $\phi:H\to F$, of degeneracy at most $q$ and girth greater than $g$. For every $m$ orientations we require a common acyclic set $U$ meeting every role in $F$ such that every proper $q$-colouring $c$ of $H[U]$ has

```math
\sum_{v\in V(F)} |L(v)| \ge t,\qquad L(v)=\{c(x):x\in U,\ \phi(x)=v\}.
```

This requirement allows there to be no proper $q$-colouring of $H[U]$. Start with an independent vertex for every role and $t=|V(F)|$. We show how to increase $t$ by one.

Write $h=|V(H)|$. Use a large finite ordered set of indices. At each index put $N$ disjoint copies of $H$. For each increasing tuple $i_1,\ldots,i_k$ with $1\le k\le q$ and each type

```math
(v,x_1,\ldots,x_k),\qquad v\in V(F),\quad x_a\in V(H),\quad \phi(x_a)\in N_F(v),
```

make a separate request. The $x_a$ can repeat. For each link of this request add a new vertex of role $v$ adjacent to the copy of $x_a$ in the selected copy at index $i_a$, for every $a$. There are no other new edges.

The new graph still maps to $F$ and is $q$-degenerate by removing the new vertices first. A simple cycle through new vertices contracts within the old copies to a nonempty closed trail in the incidence graph. Each new vertex on that cycle uses two distinct copies and different new vertices represent distinct links. Thus no incidence edge repeats. The incidence girth bound and the girth within each copy give the required girth.

Fix any $m$ orientations of this graph. Within each copy choose a common acyclic witness supplied by the preceding stage. At each index keep copies with the same witness, retaining a fraction at least $\alpha=2^{-h}$. Label each link by the $mk$ edge directions at its new vertex, in orientation and tuple order. Apply the labelled version above with $P=2^{mq}$ and $\beta=q^{-h}$. The sets $C_i$ and the selected direction words are now fixed.

By finite Ramsey, take as many ordered indices as specified below with the **same witness** $U$ and the same selected direction word for each type independently of the increasing tuple. Indeed, at each arity colour tuples by the finite vector of selected words for all its types, including the witness at arity one. Apply Ramsey successively for the finitely many arities. All bounds on the colours depend on $H,F,m$ alone, so the number of indices can be chosen before $N$ and before the orientations.

## Ordering the copies

Use $L^{m+1}$ such indices and identify them in increasing order with the grid $[L]^{m+1}$ in lexicographic order, with coordinates numbered $0$ through $m$. Choose $L$ so that any colouring of the grid by at most $q^h$ colours contains a monochromatic product of $q$-element sets, one per coordinate. For completeness, in one dimension this is pigeonhole. For the induction choose side length $A$ sufficient in the first dimensions, then take enough last-coordinate slices to obtain $q$ with identical colour patterns on the $A$-grid, again by pigeonhole. Increase all sides to the larger size.

In orientation $j$, for $1\le j\le m$, order the selected indices by coordinate $j$, breaking ties arbitrarily. Within each index keep the witness in all copies in $C_i$, placing copies consecutively and using a topological order of the witness inside each. Include every new vertex with neighbours all in the retained witnesses that can be inserted in **each** of the $m$ orders. This means that within each order all its in-neighbours precede all its out-neighbours. New vertices are independent, so all these insertions can be made together. The resulting common acyclic set $W$ meets every role.

Assume a proper $q$-colouring of $W$. At each selected index some one pattern of colours on $U$ occurs in at least a $\beta$ fraction of its copies in $C_i$. Colour the index by this pattern and take a monochromatic grid product as above. The common pattern gives sets $L(v)$ of total size at least $t$. Some role $v$ satisfies

```math
L(v)\subseteq \bigcup_{w\in N_F(v)}L(w).
```

Otherwise choosing at every role a colour absent from its neighbours' lists gives a proper $q$-colouring of $F$. For each of the $k=|L(v)|$ colours pick a witness vertex $x_a$ of that colour over a neighbour of $v$, in the common pattern.

Consider the selected direction word for this type. Choose $k$ grid points in the monochromatic product as follows. Assign strictly increasing coordinate $0$ values in tuple order. Independently for each $j\ge1$ assign distinct coordinate $j$ values with all positions directing into the new vertex before all positions directing out of it, according to the word. This is possible since $k\le q$. The indices are in increasing order and the word is admissible for insertion in every order.

The persistence of the chosen word gives an actual link between copies with the common colouring pattern at these indices. Its new vertex belongs to $W$ and sees every colour of $L(v)$. Its colour therefore adds a previously absent colour at role $v$, without losing any of the old ones. This proves the induction step.

After reaching $t=q|V(F)|+1$, the witness has no proper $q$-colouring. The map to $F$ gives the reverse chromatic bound, completing the proof.

## Scope and source checks

This is a limit on one way to attack [the ordinary problem](https://github.com/1337isnot1337/solved-conjectures/issues/69), not a proposed resolution or a new catalogue entry. [Aboulker, Havet, Pirot and Schabanel](https://doi.org/10.37236/12862) study the relation between the ordinary and dichromatic parameters. The [list theorem](https://arxiv.org/abs/2603.01020) imposes a different requirement on the colours. The question of [acyclic subgraphs of large chromatic number](https://arxiv.org/abs/1811.05734) permits deleting arcs, whereas all induced edges on our witness must be kept. The [prior screen](https://github.com/1337isnot1337/solved-conjectures/blob/7d472aa68e2629af6a2fdeb19497c25cd44d4d6e/research/erdos-761-orientations/prior-art.md) and [updated search notes](https://github.com/1337isnot1337/solved-conjectures/issues/69#issuecomment-7652229513) concern the full target. Further bounded searches on induced acyclic sets, oriented Ramsey properties, degeneracy and girth did not locate this simultaneous statement. No independent review or formal verification is claimed.
