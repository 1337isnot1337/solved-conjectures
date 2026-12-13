# A common piece in several triple systems

This is the intermediate estimate used in [the proof for fixed k ≥ 4](many.md). Let K = k−1. Take k systems on n vertices with m triples each. Throughout this proof set
```math
 L=\log n,\quad p_*=(L/n^2)^{1/(K+2/3)},\quad
 p=m/n^3,\quad s=m^{1/3}=np^{1/3},\quad
 \mu=s^2p^K,\quad W=1+\log(L/\mu).
```
We assume $`p_*/L^2\le p\le p_*`$. Thus $`L^{1-2(K+2/3)}\le\mu\le L`$. Constants may depend on k. To track the polynomial margins put
```math
 \lambda=\frac6{3k-1},\qquad a=\frac1{1000 k^2},\qquad b=\frac{a}{100k}.
```
Then $`p=n^{-\lambda+o(1)}`$, $`s=n^{1-\lambda/3+o(1)}`$ and λ ≤ 6/11.

**Proposition.** There is a common piece with at least a constant times sL/W edges.

We will use triples with designated roles x,y,z in disjoint vertex classes. These can always be obtained at a cost of a constant factor once roles have been assigned to the edges. Colour the vertices independently with three colours and keep edges whose three roles receive the prescribed colours. A given edge survives with probability 1/27. Each class may then be padded to n with unused vertices. A correspondence of edges between the three classes uses no padding on those edges and gives a common piece in the original systems.

## One exceptional system

Call a system concentrated if a set of at most $`\lceil n^{1-b}\rceil`$ vertices meets at least m/4 triples. If two are concentrated, designate y on those triples in the small set, assign the other roles arbitrarily, and pass to disjoint classes. Map the two small y classes into each other by a random bijection after padding to the stated size. Align all other classes by uniform independent bijections on n points, including the y classes of the remaining systems to the n-point space containing this small set.

The expected common count is at least a constant times
```math
 n^b m p^K=n^b s\mu\gg sL.
```
Indeed the first two systems overlap in expectation at least a constant times m² divided by $`n^2\lceil n^{1-b}\rceil`$. Each additional system contributes a factor at least a constant times p.

We may thus name one system A, taking the concentrated one if present, and write $`R_1,\ldots,R_K`$ for the others. In each R delete all triples incident with a vertex of degree greater than $`4n^2p n^b`$. By the degree sum there are fewer than $`n^{1-b}`$ such vertices, so more than 3m/4 edges remain. In the sequel every R has this maximum degree bound. We use codegree to mean the number of triples containing a given pair.

## If A has many edges through low degree vertices

Suppose at least m/2 edges in A have some endpoint of degree at most s²/L. Use that endpoint as y. In each R we can designate roles so that at least a constant times m triples have xz codegree at most $`n^{1-a}`$. Indeed the graph of higher codegree pairs has maximum degree at most $`8np n^{a+b}`$ by summing codegrees at a point. The number of triples with all pairs in this graph is at most
```math
 n(8np n^{a+b})^2=o(m).
```
Take one low codegree pair on each remaining triple as xz. Pass to disjoint classes in all systems. Retain at least a constant times m triples in each.

Align the x classes and separately the z classes by independent uniform bijections to common n-point sets. Keep y vertices unaligned for now. A witness consists of one triple per system whose x images all agree and whose z images all agree. Denote the number of witnesses by Z. A witness uses one y vertex per system. Write $`D_i(u)`$ for the number of witnesses using u as y in system i, where i runs over A and the K other systems.

We claim
```math
 \mathbb E\sum_{i,u}D_i(u)^2\ll \frac{(\mathbb E Z)^2}{s L}.
```
Here is a count including both coincident and distinct witnesses. Call the number of retained edges in system i $`m_i`$, so
```math
 \mathbb E Z=n^{-2K}\prod_i m_i .
```
Choose two triples independently and uniformly from each system. For each of x,z, equality between the two chosen vertices must have the same truth value in every system. For a specified equality pattern with h equal coordinates among x,z, the probability that both witnesses align, divided by $`n^{-4K}`$, is at most $`(1+o(1)) n^{hK}`$. An unequal coordinate uses two distinct images sampled without replacement. Fix the system i in which the two y vertices must agree.

- For h = 0 the chance of agreeing on y in system i is at most its largest y degree divided by $`m_i`$. This is $`O(1/(sL))`$ for A and $`O(n^{-1+b})`$ for each R.
- For h = 1 the chance in i of sharing y and the specified coordinate is at most $`n/m_i`$. In every other R the chance of sharing that coordinate is $`O(n^{-1+b})`$. If A is another system its bound is $`O(n^2/m)`$. Including the alignment ratio, this gives at most
```math
 O\left(\frac{n^{Kb}}{n^2p^2}\right)=o(1/(sL)).
```
Indeed $`5\lambda/3+Kb\lt 1`$ for k ≥ 4.
- For h = 2 the two triples in i must coincide, with probability $`1/m_i`$. The chance of sharing xz in any other system is $`O(n/m)`$, improved by a factor $`n^{-a}`$ in any R. At least one such R is available. Thus our bound including the alignment ratio is
```math
 O\left(\frac{n^{-a}}{mp^K}\right)=O\left(\frac{n^{-a}}{s\mu}\right)=o(1/(sL)).
```

This proves the claim. By Cauchy–Schwarz some outcome with Z positive has
```math
 Z^2\Big/\sum_{i,u}D_i(u)^2\gg sL.
```
For example take the maximum such ratio and bound $`(\mathbb E Z)^2`$ by this maximum times the expected denominator. Join two witnesses in a graph when they use the same y vertex in any system. The sum over witnesses of one plus their degrees is at most the denominator. A random ordering keeping vertices first in their closed neighbourhoods, followed by Cauchy–Schwarz, gives an independent set at least as large as the ratio. Its y tuples give consistent injections, proving the proposition in this case.

## If A is supported on few vertices

Otherwise retain in A only the edges whose three vertices all have degree greater than s²/L. This leaves at least m/2 edges on a set of at most 3sL vertices. We dispose of two more cases before applying the moment estimate.

**Many high codegree pairs in every R.** Suppose that in each R at least m/8 edges contain a pair of codegree at least $`n^{1-a}`$. The graph of such pairs has at least m/(8n) edges, hence a matching of size at least m/(16n²). In A, the pairs of codegree at least $`s/(100L^2)`$ on the retained set number at least a constant times s²/L. Indeed smaller codegrees sum to less than m/4 and the largest is at most 3sL. There is a matching of such pairs of size at least a constant times s/L².

Choose
```math
 q=\lceil n^{Ka} L^3\rceil
```
pairs in each matching, which the bounds allow. For each pair discard all completions among the 2q chosen endpoints in its system. This costs at most half its completions for large n. Identify the pairs in order and align the remaining n−2q points by independent random bijections. The expected number of triples shared through these pairs is at least a constant times
```math
 q(s/L^2)n^{-Ka}\ge sL .
```
Every counted triple uses only one selected pair and the same bijections work for all pairs.

We may therefore assume that some R has fewer than m/8 such edges. In that R delete all of them. Thus one R now has every codegree at most $`n^{1-a}`$.

**Two large incident codegrees in every R.** Write $`B=n\sqrt p`$. Suppose that in each current R at least m/8 triples have two pairs of codegree at least $`B n^{-a}`$. In each such triple mark the vertex where these pairs meet. Some vertex is marked on at least m/(8n) triples. In its link all of the marked edges are supported on at most $`8B n^{a+b}`$ vertices by the maximum degree bound and the sum of codegrees at that vertex.

Let $`N=\lceil 8B n^{a+b}\rceil`$. Pad these link graphs to N. Some link of A has at least a constant times s²/L edges on at most 3sL vertices. After padding it to the ceiling of 3sL, take an N-point subset of at least its average density. This is possible since N = o(s). Align these link graphs on N vertices by random bijections and identify the centres. The expected common size is at least a constant times
```math
 (N^2/L^3)n^{-2K(a+b)}\gg sL,
```
since $`B^2/s=np^{2/3}`$. Padding points lie on no common edges.

## Preparing the final links

One R consequently has fewer than m/8 edges of the last type. In that system designate y so that both xy and yz have codegree at most $`B n^{-a}`$ whenever possible. Only triples with two larger codegrees can prevent this choice. Keep the successful triples.

In each other R we can designate y so that both xy and yz have codegree at most $`B n^{2b}`$ with a loss of o(m) edges. In fact at a vertex v there are at most $`2\deg(v)/(Bn^{2b})`$ partners of larger codegree. The number of triples having two such pairs at a vertex is bounded by
```math
 \sum_v\left(\frac{2\deg(v)}{Bn^{2b}}\right)^2
 \le\frac{4\max_v\deg(v)\sum_v\deg(v)}{B^2n^{4b}}
 =O(m n^{-3b}).
```

In A designate y to have retained degree at most 12s². At most s/4 vertices exceed that degree, so the triples on which this choice fails number less than m/4. In all systems assign x,z in either order and pass to disjoint classes. Discard y vertices with fewer than $`c s^2/L`$ edges in A and fewer than $`c B^2`$ in each R. The numbers of y vertices are at most 3sL and n respectively, so for small enough fixed c we keep at least a constant times m triples in each.

The [link alignment lemma](moments.md) now applies. Its two special systems, one for the xz codegree and one for xy and yz, may be different. It gives a common piece of size at least a constant times sL/W. This completes the proposition.
