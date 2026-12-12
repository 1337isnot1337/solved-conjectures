# Positive-density palettes in transitive colorings

[Question](README.md) · [Application to two triangles](all-cayley.md) · [Issue 809](https://github.com/1337isnot1337/solved-conjectures/issues/809)

Suppose $n=6d+1$ tends to infinity and the edges of $K_n$ have six colors, each of degree $d$ at every vertex. A finite group $G$ of order coprime to six acts transitively on vertices and preserves each color. Different orders may use different groups.

**Lemma.** For any partition of the six colors into three nonempty groups there are $\Omega(n^3)$ triangles with one edge from each group, with an absolute implied constant.

## A cut estimate

Fix a vertex $v$ and work in $G$ itself, with $N=|G|$. For a union of $b$ colors let $S$ consist of the elements $g$ for which $v,gv$ are distinct and joined in this union. The set is inverse-closed and has size $bdN/n$. The graph of this union lifts under $x\mapsto xv$ to the Cayley graph with edges $x,xs$ for $s\in S$.

Fix $\epsilon=1/1000$. Either $b=1$ and all but at most $\epsilon N$ elements of $S$ lie in an index-five subgroup, or the following holds for every fixed $0\lt\rho\lt1/2$. There is an $\eta=\eta(\rho)>0$ such that for all sufficiently large orders every cut with both sides of size at least $\rho N$ has at least $\eta N^2$ crossing edges.

Indeed, if this estimate fails outside the first case, take a sequence of cuts $X,G\setminus X$ of the given sizes with $o(N^2)$ crossing edges. Then
```math
\sum_{s\in S}|X\mathbin{\triangle}Xs|=o(N^2).
```
Discarding $o(N)$ elements leaves an inverse-closed $T\subseteq S$ with $|X\mathbin{\triangle}Xt|=o(N)$ uniformly for $t\in T$. Its generated subgroup has index at most six since $|T|\ge(1/6-o(1))N$. A proper subgroup could only have index five by coprimality. That would force $b=1$ and the first case. Thus $T$ generates $G$.

The Cayley graph of $T$ has bounded diameter. Along a shortest path the vertices three steps apart or more have disjoint neighborhoods, each of size $|T|$. Consequently every element of $G$ is a product of a bounded number of elements of $T$. By the triangle inequality for symmetric difference and invariance under right translation, $|X\mathbin{\triangle}Xg|=o(N)$ uniformly for all $g$. This is impossible since the average equals $2|X|(N-|X|)/N$.

## Sampling connected graphs

Take $m$ independent uniform group elements and look at the induced graphs on the sample positions. For a color union satisfying the cut estimate, its graph on this sample is connected with probability tending to one as $m$ grows, uniformly in sufficiently large orders.

To see this, the full graph has minimum degree at least $N/7$. Take $\rho=1/16$ in the cut estimate and decrease $\eta$ if necessary to be at most one. From any $x$, start with its neighborhood. As long as at least $\rho N$ vertices are still outside, add the outside vertices with at least $\eta N/2$ neighbors in the current set. At least $\eta N/2$ vertices are added each time by the cut estimate. After a bounded number of steps every remaining vertex has at least $N/7-\rho N$ neighbors in the set.

Thus for any endpoints $x,y$ a walk of some bounded length between them occurs with probability bounded below by a positive constant when its intermediate vertices are sampled independently and uniformly. More explicitly, start with length one and probability one on the neighbors of $x$. If reached vertices have witnesses of lengths at most $L$ and probabilities at least $p$, then among $\delta N$ reached neighbors of a new vertex at least $\delta N/L$ share a length. Sampling the final intermediate vertex there gives probability at least $p\delta/L$ for that length plus one. All bounds depend only on the cut estimate. Splitting the other $m-2$ sample positions into disjoint blocks of bounded length gives an exponentially small disconnection probability for each fixed pair of positions. Take a union bound over the pairs.

In the exceptional single-color case the five left cosets each have internal minimum degree at least $(1/6-\epsilon-o(1))N$. Any two vertices of the same coset have at least $N/10$ common neighbors there for large $n$. Thus the sample is connected within each coset with high probability by the same union bound. Each coset has $(1/5+o(1))m$ sample positions by concentration.

## The three group sizes

If the lemma failed, pass to a sequence on which the probability of a transversal triangle tends to zero. Choose $m\to\infty$ slowly enough that $m^2/n=o(1)$ and the expected number of transversal triangles in the sample is $o(1)$. With probability tending to one all projected vertices are distinct and no such triangle occurs. Also every original color degree in the sample is $(1/6+o(1))m$ simultaneously at all vertices by binomial concentration conditional on the vertex and a union bound. We can impose all the connectivity conclusions above simultaneously.

Merge by the prescribed groups. By [Gallai's partition theorem, Theorem A](https://www.renyi.hu/~simonyi/galcol.pdf), the resulting complete graph splits into at least two parts with monochromatic interfaces and at most two colors on those interfaces. Any missing merged color is disconnected on the sample. Hence it is an exceptional singleton, ruling out group sizes $2,2,2$. Every part is a union of its sampled cosets, so its relative size is within $o(1)$ of a positive multiple of $1/5$.

* For $1,1,4$ the other singleton cannot join any two parts, since a part is larger than its entire degree. The two singletons together are then disconnected, contradicting the cut estimate and connectivity for their union.
* For $1,2,3$ no part can contain three cosets, since a vertex outside would see the part in a single color of degree at most $(1/2+o(1))m$. A part containing two cosets could be joined to other parts only in the largest color. Its vertices would have at least $(3/5-o(1))m$ neighbors in that color. This leaves five parts of one coset each. Every part must have a neighbor part in the middle color of degree $(1/3+o(1))m$, since the part is too small to accommodate it internally. Two such neighbors would exceed that degree. A perfect matching on five parts is impossible.

This proves the lemma.

## Application to the list of palettes

Pass to a subsequence where all twenty rainbow triangle palette densities converge. Call those with positive limits the support. If the number of rainbow pairs of disjoint triangles is $o(n^6)$, the support has no complementary pair, since pairs of triangles meeting in a vertex number only $O(n^5)$. It meets every three-group test by the lemma.

It is also not a star. On three independent uniform vertices, ignoring collisions of probability $o(1)$, two specified edges have independent asymptotically uniform colors by balance. By a union bound the probability of a rainbow triangle is at least $1/2-o(1)$. The probability of exactly one edge in a given color is at most $3(1/6-1/36)+o(1)=5/12+o(1)$, by specifying that edge and requiring one further edge to avoid its color.

Complete the support to one choice from each complementary pair. By the [enumeration](palettes.py) there are three possibilities up to relabeling. The [four-vertex integer score](README.md#two-palette-classes-suffice) excludes the case of sorted color frequencies $(4,4,4,4,6,8)$. The [five-vertex score](../erdos-pyber-tuza-rainbow-six-cycle/FIVE-VERTEX-PALETTE-CERTIFICATE.md) excludes $(5,5,5,5,5,5)$. Here is the limiting argument for both. Put independent uniform colors on sampled edges whose two sampled endpoints coincide. Given one endpoint, the color to a fresh independent endpoint is then exactly uniform. Thus the expectation identities in both certificates apply, including the conditional independence in the subtracted square. Any fixed sample of four or five vertices contains a rainbow palette outside the completion with probability $o(1)$. Both scores are bounded functions on a fixed finite set, so their expectations are at least $12-o(1)$ and $72-o(1)$, respectively, in the two proposed cases. These contradict zero and the upper bound $-164735/9$.

The only remaining possibility is containment in
```math
\mathcal B=\{012,013,014,023,025,045,124,125,135,234\}.
```
The [five-point argument](all-cayley.md) excludes this case under the same group hypothesis.
