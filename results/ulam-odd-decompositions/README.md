# Ulam decompositions of two hypergraphs of odd uniformity

**Written proof, 12 December 2026.** [Chung, Erdős and Graham, Theorem 4](https://fanchung.ucsd.edu/ron/papers/82_05_hypergraph_decomposition.pdf#page=10) gave different exponents for odd uniformity. We determine the order for every fixed odd uniformity at least five, including the logarithmic factor. We also determine the order of the largest common piece guaranteed at each edge count. [Source and proof audit](sources.md) · [Issue 1515](https://github.com/1337isnot1337/solved-conjectures/issues/1515) · [Finite checks](check.py)

## Theorems

Let $`r=2d+1`$ for a fixed integer $`d\ge2`$ and put $`q=d+1`$. For two simple r-uniform hypergraphs on n vertices with the same number of edges, partition their edges into corresponding isomorphic pieces. Each piece may have its own vertex bijection and need not be induced. Write $`U_2(n,r)`$ for the largest possible minimum number of pieces over all such pairs and all edge counts. Then
```math
 U_2(n,2d+1)=\Theta_d\left(\frac{n^{d+d/(2d+1)}}{(\log n)^{(d+1)/(2d+1)}}\right).
```
For example $`U_2(n,5)=\Theta(n^{12/5}/(\log n)^{3/5})`$.

For $`1\le m\le\binom nr`$, let $`g(n,m)`$ be the minimum over such pairs with m edges each of the largest number of edges in an isomorphic pair of subhypergraphs. Put
```math
 L=\log n,\qquad t=(m/n^d)^{1/q},\qquad
 D=1+\max\{0,\log(nL/t^r)\}.
```
Uniformly in m, for n sufficiently large,
```math
 g(n,m)\asymp_d \max\left\{1,\frac{tL}{D},\frac{m^2}{n^r}\right\}.
```
The constants may depend on d. Exact finite values, leading constants and the problem with three or more inputs of these uniformities are outside these claims. [Chung's problem list](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/HypergraphDecomposition.html) asks the broader question for general parameters.

**Lean proof.** [`Ulam.Odd.decompositions`](../../lean/Conjectures/UlamOddResult.lean) proves the partition order for every fixed d ≥ 2. In the same file, `Ulam.Odd.common_pieces` proves the estimate for all feasible positive edge counts simultaneously. `Ulam.Odd.five_uniform` gives the stated special case for r = 5. See the [Lean checks](sources.md#lean-checks).

## Lower bounds on the guaranteed common piece

One edge always works. A random bijection gives expected overlap $`m^2/\binom nr`$. Also each system has a sunflower with d-point kernel and $`\gg t`$ petals, by [Bradač, Bucić and Sudakov, Theorem 2](https://arxiv.org/pdf/2110.11319v2#page=3) and the single-edge bound for small t. Matching two such sunflowers after trimming gives $`g(n,m)\gg t`$. This suffices for the middle term when $`t\le n^{1/r-\epsilon}`$ for any fixed positive $`\epsilon\lt1/r`$, since then $`D\ge r\epsilon L`$. For $`t\ge(nL)^{1/r}`$ the random bound suffices, as
```math
 m^2/n^r=t^{2q}/n=t\,t^r/n\ge tL.
```

The [structural reduction](reduction.md) proves the middle term in the remaining interval with $`\epsilon=1/(20000r^2)`$. If the two systems admit many edges with the same fixed intersection pattern, we already have a common piece. Otherwise we obtain either a small set meeting most edges in at least q vertices or two complementary lists of sunflower kernel sizes. The [alignment lemma](alignment.md) applies to a projection in the first case and to links in the second. It gains the logarithmic factor by counting ways to change a random map to increase its overlap. No assumption of independent hits is needed.

## Examples bounding the common piece from above

We use the polynomial blocks and fixed kernel from the [earlier handoff](https://github.com/1337isnot1337/solved-conjectures/issues/1515#issuecomment-7635814448), varying the block size across the edge counts. First suppose $`m\le\binom{n-d}{q}`$. Put $`T=\max(1,t)`$, take $`s=\lceil C_0 T\rceil`$ with a sufficiently large fixed $`C_0`$, and let b be the largest power of two at most $`n/s`$. Then $`b>n/(2s)`$ and $`b\ge s`$ for large n since $`s=O(n^{1/q})`$ and $`q\ge3`$.

Choose s elements X of the field with b elements. On $`X\times\mathbb F_b`$ take as blocks the graphs over X of all polynomials of degree less than d. Distinct blocks meet in fewer than d points by the root bound. On each block take the complete r-graph. Add isolated points to reach n vertices. The total edge count is
```math
 b^d\binom sr\gg_d n^d s^q\ge m
```
for large enough $`C_0`$, with the constant in the first bound independent of $`C_0`$ once $`s\ge2r`$. Keep any m edges.

In the other system all edges contain the same d-set, with a uniformly random m-edge q-graph on the remaining points as its link. Every nonempty common piece lies in one block of the first system, since all its edges share at least d points. Thus we need only bound the number of link edges on any s points. For a fixed s-set the mean is
```math
 \mu=m\binom sq/\binom{n-d}q\le C_2 T^{2q}/n .
```
For any positive integer u the probability of at least u edges there is at most $`(e\mu/u)^u`$, by a union bound over u-subsets of possible edges and sampling without replacement.

Write $`D_T=1+\max\{0,\log(nL/T^r)\}`$. If $`T^r\le nL`$, take $`u=\lceil C_3 TL/D_T\rceil`$. Then
```math
 \log(u/(e\mu))\ge D_T-1-\log D_T+\log(C_3/(e C_2))\ge D_T/2
```
for sufficiently large fixed $`C_3`$. Hence the failure probability on a fixed set is at most $`\exp(-C_3 TL/2)`$. When $`T^r\ge nL`$, take $`u=\lceil C_3 T^{2q}/n\rceil`$. Then $`u\ge C_3 TL`$ and $`\log(u/(e\mu))\ge1`$ after increasing the constant. In each case the union bound over at most $`n^s`$ choices succeeds. For $`t\lt1`$, $`TL/D_T=O(1)`$. This proves the desired upper bound throughout this range of m.

Finally let $`m>\binom{n-d}q`$. In the first system place m edges on the smallest possible number w of vertices, so $`w=O(m^{1/r})`$. In the second choose m edges uniformly from the complete r-graph on n points. The mean on any w vertices is $`O(m^2/n^r)`$, and
```math
 \frac{m^2/n^r}{w}\gg m^{2-1/r}/n^r\gg n^{1-q/r}\gg L.
```
The same tail estimate at a sufficiently large constant times $`m^2/n^r`$, rounded up, beats the $`n^w`$ choices. This finishes the examples.

## From overlap to decompositions

Set $`t_0=(nL)^{1/r}`$ and $`m_0=n^d t_0^q`$. Taking $`m=\lfloor m_0\rfloor`$, the examples force at least
```math
 \gg m_0/(t_0 L)=n^d t_0^d/L
```
pieces, since every piece has $`O(t_0 L)`$ edges.

Conversely, repeatedly delete a largest common piece, using the remaining edge count to choose the applicable bound. Group steps by their edge count **before** deletion. In each range $`[2^j m_0,2^{j+1}m_0)`$ for $`j\ge0`$, random overlap gives at most $`O(2^{-j}n^r/m_0)`$ steps. In each range $`[2^{-j-1}m_0,2^{-j}m_0)`$ for $`j\ge0`$, we have $`D=O(1+j)`$ and $`t\asymp 2^{-j/q}t_0`$, so the number of steps is at most
```math
 O\left((1+j)2^{-jd/q}\frac{m_0}{t_0 L}\right).
```
Each count follows by dividing the upper endpoint by a lower bound on the deletion size, including the last step leaving that range. Both series converge and $`n^r/m_0=m_0/(t_0 L)`$. This proves the asserted order.
