# Unavoidable hypergraphs in the dense range

**Written proof, 12 December 2026.** This proves [Bucić, Draganić, Sudakov and Tran, Conjecture 6.2](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28), the dense part of a problem of Chung and Erdős. The new cases are the higher uniformities. [Sources and audit](sources.md) · [Issue 1731](https://github.com/1337isnot1337/solved-conjectures/issues/1731) · [Finite checks](check.py)

## Statement

An r-uniform hypergraph is $`(n,e)`$-unavoidable if it occurs as a subhypergraph of **every** r-uniform hypergraph on n vertices with e edges. All hypergraphs are simple, and copies need not be induced. Let $`\mathrm{un}_r(n,e)`$ be the largest number of edges of such an unavoidable hypergraph.

For every fixed integer $`r\ge2`$ and fixed $`\epsilon>0`$, in the range $`n^{r-1}\ll e\ll n^{r-\epsilon}`$,
```math
 \boxed{\displaystyle
 \mathrm{un}_r(n,e)\asymp
 \min\left\{\frac{e^{r/(r-1)}}{n^{r-1+1/(r-1)}},\ e^{1/r}\right\}.}
```
More explicitly the two-sided estimate holds for $`c_0 n^{r-1}\le e\le C_0 n^{r-\epsilon}`$ with fixed positive $`c_0,C_0`$, with constants allowed to depend on these and on $`r,\epsilon`$. This settles the stated conjecture. The other ranges of the more general Question 6.1, exact values and leading constants are outside this claim.

## Lean verification

[`UnavoidableDense.dense`](../../lean/Conjectures/UnavoidableDense.lean) proves both bounds in Conjecture 6.2. It fixes the two comparison constants before quantifying over all sufficiently large orders and every edge count in the stated range.

The [lower bound](../../lean/Conjectures/UnavoidablePartite.lean) constructs one pattern for each order and edge count. The embedding may depend on the host. For the upper bound, removing isolated vertices preserves the edge count. The [three test hosts](../../lean/Conjectures/UnavoidableHosts.lean) bound the number of remaining vertices. [Counting hosts that contain a fixed copy](../../lean/Conjectures/UnavoidableUpper.lean) then bounds the number of edges.

The [local verification](https://github.com/1337isnot1337/solved-conjectures/issues/1731#issuecomment-7876345830) rebuilt all 15 modules, audited their declarations and replayed them with the pinned Lean kernel. The results below on Question 6.1 and other density ranges have separate written proofs.

## Growth exponent for arbitrary uniformity and density

The [entropy formula](entropy.md) determines $`\log_n\mathrm{un}_r(n,e)`$ up to $`o(1)`$ uniformly in the edge count, for every fixed $`r\ge3`$. For $`e\le\binom nr/2`$, one tree attains the lower bound $`c_r n^{B_r(\log_n e)}`$. The exponent is characterized by an optimization on entropy vectors of r variables. See the [exact type-class checks](entropy_check.py). An exponent formula alone leaves the order up to constants open in general.

## The first growing interval and uniformities five through seven

For every fixed $`r\ge5`$ with $`k=\lfloor r/2\rfloor`$ the [first interval](first.md) satisfies
```math
 \mathrm{un}_r(n,e)\asymp_r\max\{1,(e/n^k)^{1/(r-k)}\}
 \qquad (1\le e\le n^{k+1}).
```
The obstruction in even uniformities uses two independent polynomial systems. The known four-uniform answer has a different form. The lower bound uses Bradač, Bucić and Sudakov's sunflower theorem.

The [five-uniform theorem](five.md) gives the order for **all edge counts** in uniformity five. In the interval from $`n^3`$ to $`n^4`$ the transitions occur at $`n^{7/2}`$ and $`n^{11/3}`$. Between them the order is $`e/n^3`$. See the [finite checks](first_check.py) of the two polynomial blocks and the five-position tree.

The [six-uniform theorem](six.md) gives the order for **all edge counts** in uniformity six. Throughout $`n^4\le e\le n^5`$ the order is $`\min\{e^{5/6}/n^3,(e/n)^{1/5}\}`$. This supplement uses a [computer-assisted six-position lemma](six_order.py). The proof of Conjecture 6.2 itself does not require that computation.

The [seven-uniform theorem](uniform-seven.md) gives the order for **all edge counts** in uniformity seven. An extra transition crosses the threshold at $`n^5`$. Between $`n^{53/11}`$ and $`n^{41/8}`$ the order is $`(e/n^4)^{5/9}`$. Three restrictions on triples and a [starting pair lemma](seven-start.md) account for this phase. The latter lemma also enters the eight-uniform argument.

## Results below the dense range

For all fixed $`r\ge8`$ we determine the order over the [entire adjacent interval](interval.md). Set $`K_j=(e/n^j)^{1/(r-j)}`$. Then
```math
 \mathrm{un}_r(n,e)\asymp_r
 \min\{K_1,\max\{K_2,(e/n^{r-2})^{1/2}K_3\}\}
 \qquad(n^{r-2}\le e\le n^{r-1}).
```
The [upper bound](interval-upper.md) works for $`r\ge7`$. The [intermediate construction](middle.md), [shorter block](seven.md) and [six-position continuation](six-after.md) cover uniformities nine through fifteen and the first phase in eight. The [remaining phases in eight](eight-finish.md) use a two-point closure check. The cases with seven positions left after the initial block use [exact real arithmetic](seven_order.py). The [construction from sixteen onward](interval-order.md) uses a [closure lemma](interval-ends.md) to choose both ends of the tree. See the [exact tests](interval_check.py) for the two transitions.


The [one-centre tree](sparse.md) gives a sharp order throughout part of the next interval in [Question 6.1](https://github.com/1337isnot1337/solved-conjectures/issues/1815). Put $`r=q+1`$ with $`q\ge6`$ and $`p=\lceil q/2\rceil+1`$. Then
```math
 \mathrm{un}_r(n,e)\asymp_r(e/n)^{1/q}
 \qquad(n^{r-q/(p+1)}\le e\le n^{r-1}).
```
In particular, for any fixed $`0\lt\epsilon\lt1`$ and sufficiently large fixed r the estimate reaches down to $`n^{r-2+\epsilon}`$. The new argument uses a block of levels with a single child and a rule for choosing positions according to their conditional probabilities. The full Question 6.1 remains open.

## The lower bound

We use the unions of generalized stars suggested immediately after the conjecture. A tree encodes the pattern. The root has no label. Every other node is a vertex, and every path from the root to a leaf gives one edge of the pattern. To control the probability that two distinct vertices receive the same image, we need pointwise bounds on later coordinates of a random edge given earlier coordinates. The bounds depend on how many nodes can branch off between the two levels.

1. The [ordering lemma](ordering.md) gives the required sequence of positions for a supermodular function on the r coordinates.
2. The [embedding argument](embedding.md) constructs this function from conditional probabilities on an edge. It selects a common order on a positive proportion of the edges of each host and removes prefixes that have lost too many extensions. The ordered classes and the embedding may depend on the host. The tree itself is fixed by the parameters. A random labelling followed by pruning embeds that tree with the claimed number of edges.

## The upper bound

We give the details of the examples from the authors' [Theorem 5.10](https://arxiv.org/pdf/2011.12944v2#page=20) in general uniformity. Let H be unavoidable with v nonisolated vertices and h edges. Ignore isolated vertices. Any n-vertex host with at least e edges contains H, by first trimming to e.

* A clique on $`O(e^{1/r})`$ vertices with the rest isolated gives $`v=O(e^{1/r})`$.
* Let $`s=\lceil C(e/n)^{1/(r-1)}\rceil`$ with C a sufficiently large fixed constant. Use $`\lfloor n/s\rfloor`$ disjoint cliques of order s. There are at least e edges since $`s=o(n)`$ and we may take $`s\ge 2r`$. Thus each connected component of H has at most s vertices, taking connectivity by chains of intersecting edges.
* On the other hand take all edges with one vertex in a fixed set of $`\lceil C'e/n^{r-1}\rceil`$ points and the others in its complement. This set has size $`o(n)`$ and for large enough fixed $`C'`$ the host has at least e edges. Consequently H has $`O(e/n^{r-1})`$ nonempty components since each must meet this set.

The last two bounds together give $`v=O(e^{r/(r-1)}/n^{r-1+1/(r-1)})`$.

Finally, put $`N=\binom nr`$ and choose e edges uniformly without replacement. A fixed injection of the vertices of H gives a copy with probability at most $`(e/N)^h`$. Since a copy must always exist, $`1\le n^v(e/N)^h`$. Thus $`h\le v\log n/\log(N/e)=O_\epsilon(v)`$ for large n. Combining the two estimates on v proves the matching upper bound.
