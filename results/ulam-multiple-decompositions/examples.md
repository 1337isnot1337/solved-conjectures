# Examples for any number of inputs at least three

Here $`k\ge3`$ and $`r\ge4`$ are fixed. Set
```math
 j=\lfloor(r-1)/k\rfloor,\quad q=r-j,\quad
 p=\left(\frac{\log n}{n^{r-1}}\right)^{q/(kq-1)},\quad t=np^{1/q}.
```
We prove
```math
 U_k(n,r)\gg p^{1-k}.
```
When $`k\ge r`$, we have $`j=0`$ and p is the critical value in the [main theorem](README.md). For an example with fewer inputs, $`U_3(n,4)\gg n^{9/4}/(\log n)^{3/4}`$.

## The systems

One host has j fixed vertices in all its edges. Its link is a random q-graph on the remaining vertices, with edges present independently with probability $`n^j p`$. This tends to zero since
```math
 (r-1)q-j(kq-1)=(r-1-kj)q+j>0.
```
For j zero this is just a random r-graph of density p.

A second host uses r vertex classes. Let b be the largest power of two at most $`n/(2rt)`$, and take b disjoint groups of size $`\lceil t\rceil`$ in each class. This uses at most n vertices for large n, and b tends to infinity. Label the groups in each class by the field of order b. Fix r distinct field elements in order. Evaluate each polynomial of degree below j at these elements. Use the resulting word to select one group in each class and put in the complete r-partite block on the selected groups. When j is zero use just the zero word.

Different words agree in fewer than j positions, by the polynomial root bound. Thus the blocks have disjoint edge sets and any j vertices lying in an edge identify its block. The latter property holds also for the sole block at j zero. Add isolated vertices to reach n. This host has
```math
 b^j\lceil t\rceil^r\asymp n^j t^q=n^r p
```
edges. The use of groups allows t larger than the field order.

The remaining $`k-2`$ hosts are independent random r-graphs on n points with edge probability p, also independent of the first. With probability tending to one each random host has at least $`c n^r p`$ edges for some fixed $`c>0`$, by its mean and variance.

## Bounding all common pieces

In a nonempty common piece, the j fixed vertices have images in one block of the second host. This confines the whole piece to that block. There are at most $`n^{O(t)}`$ choices of the block, the j positions and maps of its vertices into all other hosts. It suffices to consider injections on the entire block since any partial injection extends.

For such a choice, count the edges of the block through the j positions which map into edges in all hosts. There are $`O(t^q)`$ candidates. Distinct candidate edges have distinct images in every host and distinct q-set images in the first link. Thus the hits are independent and their total mean is at most
```math
 C t^q n^j p^{k-1}= C n^r p^k=C t\log n.
```
If the maps fail to match the j positions to the fixed vertices we disregard the choice. For $`u=\lceil C' t\log n\rceil`$ the probability of at least u hits for a valid choice is bounded by
```math
 \left(\frac{\exp(1) C t\log n}{u}\right)^u
```
by counting u-subsets of hits. A sufficiently large fixed $`C'`$ makes the union bound tend to zero.

Trim all inputs to the same number of edges, a sufficiently small positive constant times $`n^r p`$ rounded down. No common piece grows under trimming. Hence at least $`\gg n^r p/(t\log n)=p^{1-k}`$ pieces are necessary.
