# The order in uniformity five for all edge counts

The next uniformity after [Bucić, Draganić, Sudakov and Tran, Theorem 1.1](https://arxiv.org/pdf/2011.12944v2#page=2) admits the following answer to their Question 6.1. This combines the [dense theorem](README.md), the [near-complete theorem](https://github.com/1337isnot1337/solved-conjectures/blob/d6882b7c09c4ad837bcdcacd22d200387345ec0c/research/unavoidable-near-complete/README.md), earlier published estimates and a new five-position construction.

Write $`N=\binom n5`$ and $`L=\log n/\log(N/e)`$, interpreting L as infinity at $`e=N`$. For $`1\le e\le N`$,
```math
 \mathrm{un}_5(n,e)\asymp
 \begin{cases}
 1 & e\le n^2,
 \\ (e/n^2)^{1/3} & n^2\le e\le n^{7/2},
 \\ e/n^3 & n^{7/2}\le e\le n^{11/3},
 \\ (e/n)^{1/4} & n^{11/3}\le e\le n^4,
 \\ \min\{N,L e^{5/4}/n^{17/4},L e^{1/5}\} & n^4\le e\le N .
 \end{cases}
```
At zero the value is zero. The constants are uniform. The statement gives the order up to factors independent of n and e.

## Lower bound below the dense range

The [first interval](first.md) gives both bounds through $`n^3`$. Its sunflower lower bound continues through $`n^{7/2}`$, since the published extremal bound for a five-uniform sunflower with kernel size two and k petals is $`O(n^2 k^3)`$.

For $`n^{7/2}\le e\le n^4`$ write
```math
 \lambda=\log_n(n^5/e),\quad 1\le\lambda\le3/2,\qquad
 T=\max\{\lambda/4,\lambda-1\},\qquad a=(1-T)/2.
```
Take the [tree](embedding.md) with rates $`(0,a,0,a,0)`$. Its size has order $`n^{1-T}=\min\{(e/n)^{1/4},e/n^3\}`$. We show that the tree occurs in every host.

As in the [normalization for the interval construction](interval-order.md), let W be a nondecreasing supermodular function on the five positions V, zero at the empty set with total $`\lambda`$ and increments at most one. We need a first position z and a pair P for the last two positions with
```math
 W(x\mid z)\le\lambda/2\quad(x\ne z),\qquad
 W(y\mid z)\le\lambda/4,\quad
 W(y\mid V\setminus P)\le\lambda/2\quad(y\in P).
```
Indeed any interval of the order containing exactly one positive rate allows increments up to $`1-a\ge\lambda/2`$. An interval containing both allows increments up to $`T\ge\lambda/4`$. By supermodularity it suffices to check the indicated longest prefixes. With any order of the other two positions the [conditional sampling and pruning](embedding.md) now apply.

### Finding the first position

Call an arc from x to y heavy if $`W(y\mid x)>\lambda/2`$. We seek a z with no outgoing heavy arc and with at least two low neighbours, meaning $`W(y\mid z)\le\lambda/4`$.

If there are no heavy arcs, draw the arcs with $`W(y\mid x)>\lambda/4`$. No vertex can reach all five by directed paths. A listing starting there, with each later vertex entered from an earlier one, would give four increments greater than $`\lambda/4`$. If every outdegree were at least three, each vertex would reach exactly four vertices including itself. Each member of such a reachable set would have arcs to the other three, and the fifth vertex would have an arc into it. That vertex would reach all five. This contradiction gives the desired z.

Otherwise let x to y be a heavy arc. The pair has weight greater than $`\lambda/2`$. At most one of the remaining three positions can have increment greater than $`\lambda/4`$ over y, as is seen by adjoining all three to the pair. Thus y works unless the reverse arc is heavy. In this last case none of the other three can have any outgoing heavy arc. An arc into the pair would start a path of two heavy arcs on distinct vertices, and an arc within the other three would yield two disjoint heavy pairs. Each would cost more than $`\lambda`$. Apply the [one-position selection fact](interval-select.md) to the other three after fixing the heavy pair. The remaining weight is less than $`\lambda/2`$, so some z has both remaining increments at most $`\lambda/4`$. Dropping the conditioning pair can only lower these increments.

### Choosing the last two

With exactly two low neighbours take them for P. The other two neighbours cost more than $`\lambda/2`$ together over z, so the remaining weight is less than $`\lambda/2`$. With at least three low neighbours fix all positions except three of them. Apply the one-position selection fact on those three with threshold $`\lambda/2`$, leaving the desired pair. This proves the lower bound.

## Upper bound below the dense range

Use the [ordering and degree bounds](first.md) with $`r=5`$. The argument works for $`n^3\le e\le n^4`$ and every $`1\le j\le4`$. A vertex determines its predecessors up to bounded choice in the increasing order of each edge of an unavoidable H. Any j fixed vertices lie in
```math
 O\left(\max\{1,(e/n^j)^{1/(5-j)}\}\right)
```
edges of H, using the same field size rounded down from $`\eta\min\{n,(n^5/e)^{1/(5-j)}\}`$. In particular a four-set lies in boundedly many edges.

Suppose $`n^3\le e\le n^{11/3}`$ and put $`D=e/n^3`$, so $`1\le D\le n^{2/3}`$. A star forces a common vertex. Move it to the first position in the order. Take a matching of $`\lceil C D\rceil`$ pairs on special vertices and form a host by adjoining every triple of ordinary vertices to every matched pair. Here and below C can be a large fixed constant as the special sets have size $`o(n)`$. There are at least e host edges.

If the common vertex is special its mate is common, which suffices. Otherwise group the H edges by the positions $`2\le i\lt j\le5`$ of the matched pair in this embedding.

* If $`j\ge4`$, the pair determines its two endpoints and the later one determines all earlier positions up to bounded choice. Each pair thus accounts for boundedly many possible first four vertices, and hence boundedly many edges. There are $`O(D)`$ pairs.
* If $`j=3`$, each vertex in position two determines the one in position three. Now also embed H using a clique on $`\lceil C\sqrt D\rceil`$ special vertices in place of the matching. In this second embedding every edge has a special vertex in position two or later. In the group under consideration such a vertex, in its position, determines the first three up to bounded choice. This follows from the intrinsic order for later positions and from the first embedding for position two. Each fixed triple is in $`O(\sqrt D)`$ edges by the j equal to three estimate. Thus this group also contributes $`O(D)`$.

Summing proves an upper bound $`O(\max\{(e/n^2)^{1/3},D\})`$ in this interval. The terms meet at $`n^{7/2}`$.

For $`n^{11/3}\le e\le\binom{n-1}4`$ use the star and the bound through one vertex. This suffices up to $`n^4`$ by monotonicity and the dense estimate at $`n^4`$, since the two edge counts are within a constant factor.

## Completing the dense range

For $`n^4\le e\le n^{5-\epsilon}`$ with any fixed small $`\epsilon>0`$, L is bounded above and below by positive constants. Apply [Conjecture 6.2 as proved here](README.md).

Choose $`\epsilon`$ sufficiently small that [Theorem A.3 of Bucić et al.](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=30) applies from $`n^{5-\epsilon}`$ and its small class size is at least two before rounding. Up to $`N/2`$ it gives a fixed disjoint union of complete partite systems with
```math
 \gg (e/n)^{1/5}\, n^{1/5}
 \frac{\log n}{\log(n^5/e)}
 \asymp L e^{1/5}
```
edges. The two logarithmic denominators are comparable since $`N/e\ge2`$. Here $`e^{1/5}`$ is smaller than $`e^{5/4}/n^{17/4}`$. Conversely a clique on $`O(e^{1/5})`$ vertices bounds the number v of nonisolated vertices of H. A uniform e-edge host contains a fixed h-edge pattern with probability at most $`n^v(e/N)^h`$, giving $`h\le v L`$.

Above $`N/2`$ the same formula capped at N follows from the [near-complete proof](https://github.com/1337isnot1337/solved-conjectures/blob/d6882b7c09c4ad837bcdcacd22d200387345ec0c/research/unavoidable-near-complete/proof.md), since $`\log(N/e)\asymp(N-e)/N`$ for $`N/2\le e\lt N`$. At N every edge is present.
