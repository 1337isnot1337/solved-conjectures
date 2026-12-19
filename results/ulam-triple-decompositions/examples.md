# Matching examples for every edge count

Use the [common-piece function](overlap.md). Write L = log n, t = √(m/n), and
```math
 D_+=1+\max(0,\log(nL/t^3)).
```
For 1 ≤ m ≤ the number of triples on n points, we construct two m-edge systems in which every common piece has at most a constant times
```math
 1+t^4/n+tL/D_+
```
edges. The main example adjusts the scale in the clique and random link construction of [Chung, Erdős and Graham, Theorem 1](https://fanchung.ucsd.edu/ron/papers/82_05_hypergraph_decomposition.pdf).

## The first system

Let s be the smaller of n and the ceiling of 6 max(1,t). Take disjoint complete triple systems on s points, as many as fit. Keep any m of their triples. There are enough. This is clear for s = n. Otherwise we have at least n/(2s) copies and each contains at least s³/12 triples since s ≥ 6. Every degree in the resulting system is O(1+t²).

## Two end ranges

When t ≤ 1 choose the second system with all m edges through one point. Every common piece has bounded size by the degree bound in the first system.

When t ≥ √n/4 put
```math
 h=\left\lceil\frac{nm}{\binom n3}\right\rceil .
```
At least an h/n fraction of all triples meet a fixed h-set, by considering the first point of a random ordered triple. Take any m of these triples. Every common piece must be covered by at most h points. Since h = O(m/n²) in this range and the first system has maximum degree O(t²), any common piece has O(t⁴/n) edges.

## A random link

It remains to consider 1 ≤ t ≤ √n/4, where n is sufficiently large. On n−1 points take a random graph with independent edge probability 8t²/n. Its expected size is asymptotic to 4m and its variance is at most its mean. With probability tending to one it has at least m edges.

For a sufficiently large absolute constant C put
```math
 q=C\max(t^4/n,t L/D_+).
```
Every given s-set spans a binomial number of edges of mean μ ≤ 200t⁴/n, since s ≤ 7t. The binomial upper tail at q is bounded by
```math
 (e\mu/q)^q\le\exp(-q D_+/2).
```
Indeed for t³ ≤ nL we have
```math
 \frac q{e\mu}\ge\frac{C}{200e}\,\frac{e^{D_+-1}}{D_+}.
```
Its logarithm is at least D₊/2 for all D₊ ≥ 1 by choosing C large enough. For t³ ≥ nL we have D₊ = 1 and q/(eμ) ≥ C/(200e), which also suffices. The tail bound follows, for example, by counting subsets of the edges of size the ceiling of q.

The union bound over at most n to the power s choices tends to zero since qD₊ ≥ CtL and s ≤ 7t. Fix a graph satisfying both conditions. Keep exactly m edges and adjoin the same new vertex to each of them to make the second triple system.

Any nonempty common piece has a point in all its edges. In the first system these edges must therefore lie in a single s-point component of the original union of complete systems. In the second system their underlying graph edges consequently use at most s points. They number at most q, giving the desired bound.
