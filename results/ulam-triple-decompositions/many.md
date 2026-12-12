# Three or more triple systems

Let $`U_k(n,3)`$ be as in the [main theorem](README.md). Here k ≥ 3 is fixed. All constants in the estimates may depend on k. We prove
```math
 U_3(n,3)=\Theta(n^{3/2}),\qquad
 U_k(n,3)=\Theta\left((n^2/\log n)^{3(k-1)/(3k-1)}\right)
 \quad(k\ge 4).
```

Two different obstructions give the two orders. In the first, one system forces every edge of a common piece through a single point and another forces the edges to be otherwise disjoint. In the second, a clique limits the number of vertices whose images we have to consider in k−1 independent random systems.

## Common pieces at the ends of the range

Let m be the current common edge count. The following three bounds apply to arbitrary inputs.

1. By the [star argument](overlap.md) all k inputs contain the same star of size at least $`\frac12\sqrt{m/n}`$.
2. By independent random bijections the expected common edge count is
```math
 m\left(m/\binom n3\right)^{k-1}\ge m (m/n^3)^{k-1}.
```
3. For a sufficiently large absolute constant C and m ≥ Cn², there is a common piece of size at least a constant times
```math
 \min\left(m^{3/2}/n^{5/2},\ m^{1/3}\right).
```

The third bound is from the work on unavoidable hypergraphs of [Chung and Erdős](https://users.renyi.hu/~p_erdos/1987-23.pdf), using the proof in [Bucić, Draganić, Sudakov and Tran, Theorem 5.2](https://arxiv.org/pdf/2011.12944#page=13). Here are the parameters explicitly. Put
```math
 b=\lfloor m/(C n^2)\rfloor,\qquad h=\lfloor\sqrt{n/b}\rfloor.
```
A generalized star has a centre whose link consists of h disjoint ordinary stars with b edges each. The theorem, with its parameters s and k both set to b, guarantees at least a constant times
```math
 \min\left(b,\sqrt{bn}/h,\ b^{1/3} n^{2/3}/(hb)\right)
```
vertex-disjoint copies in every input. Its hypotheses hold since b ≥ h²b²/n and C is sufficiently large. The second term is at least b. All three terms are at least one, so rounding costs at most a constant factor. Multiplying by hb gives the third bound. The same disjoint union occurs in all k systems.

We remove a largest common piece at each step. In any interval of starting counts from M to 2M, if each removal has size at least B, there are at most 2M/B such steps. A step leaving the interval consumes some of the edges present on entry, so it is already included. We may truncate intervals at the endpoints of each range below.

For m ≤ Cn², the first bound gives $`O(\sqrt{Mn})`$ steps per dyadic interval, totalling O(n to the power 3/2). From Cn² to $`n^{15/7}`$ the third bound gives $`O(n^{5/2}/\sqrt M)`$ steps per interval, with the same total bound. From $`n^{15/7}`$ up to any x above this threshold, it gives $`O(M^{2/3})`$ per interval, totalling $`O(x^{2/3})`$. Finally above any y the second bound gives at most
```math
 O\left((n^3/y)^{k-1}\right)
```
steps in total, by summing a decreasing geometric series.

## Three systems

Take x = y = $`n^{9/4}`$. Both contributions are of order at most $`n^{3/2}`$. This proves the upper bound.

For the lower bound let m be the floor of n²/100. Take the following systems, discarding surplus edges arbitrarily.

- All triples through one fixed point.
- The disjoint union of as many cliques on the ceiling of √n points as fit, with any leftover points isolated.
- Three disjoint copies of the cyclic group of order the floor of n/3, with triples (a,b,a+b) in the three parts and any leftover points isolated.

For large n all three have enough edges. In particular the second has asymptotically n²/6 and the third has asymptotically n²/9. Any common piece with at least one edge has a point in all its triples by the first system. It is confined to one clique by the second. By the third, no pair lies in two triples, so the edges are disjoint outside their common point. It follows that each piece has O(√n) edges, proving the lower bound.

## At least four systems

Let K = k−1 and L = log n. Introduce the scales
```math
 p_*=(L/n^2)^{1/(K+2/3)},\qquad
 m_*=n^3p_*,\qquad s_*=m_*^{1/3}.
```
In particular $`s_*^2p_*^K=L`$. The proposed order can be written three ways,
```math
 F=p_*^{-K}=s_*^2/L=(n^2/L)^{3(k-1)/(3k-1)}.
```

For a lower bound let m be the floor of m∗. Keep m triples of a clique on the ceiling of 3s∗ vertices in the first system. For each other system choose all triples independently with probability 12p∗, independently between systems as well. With probability tending to one each has at least m edges, by the mean and variance of a binomial variable.

Fix injections from the clique to each of the K other vertex sets. The number of clique triples present in every image has a binomial distribution with mean at most a constant times
```math
 s_*^3 p_*^K=s_*L.
```
This uses distinct image triples for distinct clique triples in each injection. For any A large enough in terms of k, the probability of at least A s∗L successes is at most $`\exp(-A s_* L)`$ by the binomial upper tail. There are at most $`n^{4Ks_*}`$ choices of injections. Taking A larger than 4K as well, we can fix the systems so that no injections give this many successes. Trim each to m edges. Every common piece extends to such injections, so it has size O(s∗L). Thus at least a constant times F pieces are necessary.

For the upper bound, use the end ranges above with x = m∗/L² and y = m∗. For fixed k ≥ 4 we have x larger than $`n^{15/7}`$ for all sufficiently large n. The total contribution is O(F), since
```math
 n^{3/2}=o(F),\qquad x^{2/3}=s_*^2/L^{4/3},\qquad
 (n^3/y)^K=F.
```

For the remaining interval put
```math
 p=m/n^3,\quad s=m^{1/3},\quad \mu=s^2p^K,\quad W=1+\log(L/\mu).
```
The [intermediate estimate](simultaneous.md) guarantees a common piece of at least a constant times sL/W edges. In the range
```math
 2^{-j-1}m_*\le m\le 2^{-j}m_*,\qquad j\ge0,
```
we have $`W\le 1+(K+2/3)(j+1)\log 2`$. The number of steps beginning in this range and in the remaining interval is therefore at most
```math
 O\left((j+1)2^{-2j/3} F\right).
```
Summing over j proves the result.
