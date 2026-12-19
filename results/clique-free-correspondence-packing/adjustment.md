# A support bound for the local adjustment and its random realization

We use OpenAI's [Correspondence coloring graphs with a forbidden clique, October 5, 2026](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Correspondence-Coloring-Graphs-with-a-Forbidden-Clique-October-5-2026/correspondence-coloring-forbidden-clique.pdf), Sections 2–3. We need one extra conclusion from the proof of Lemma 2.1. We explain the change because the application to packing may have far more neighboring parts than the application in that paper.

## 1. Input with a bound on total support weight

Fix $r\ge4$. Let $H$ be a finite $K_r$-free graph partitioned so that a vertex has at most one neighbor in any one part. Give its vertices positive weights $x_i\le1$. Write
```math
 S_i=\sum_{j\sim i}x_j,\qquad
 t_i=x_i\sum_{j\sim i}x_j\sum_{a\sim i,\ a\sim j}x_a .
```
Assume $S_i\le\Lambda$ for a sufficiently large $\Lambda$ depending on $r$. Write $f(m)=m\log m-m+1$ with $f(0)=1$, and set
```math
 \ell=\log(8\Lambda),\quad R=\lceil4\ell\rceil+10,\qquad
 U=\exp(A\ell^2),\quad P=\lceil\exp(40\ell^2)\rceil.
```

For constants $A>0,B\ge1$ depending only on $r$, we have a finite collection of operations $a$, each with rate $\rho_a\ge0$ and nonempty listed support $J_a$. Each support is contained in a ball of radius $R$ in $H$, meets each part at most $P$ times and satisfies the **additional bound**
```math
 \sum_{i\in J_a}x_i\le P.
\tag{1}
```
The two kinds of operation are as follows.

* A multiplier operation has numbers $m_{ai}\in[0,U]$ equal to one outside $J_a$. Its cost at $i$ is
```math
 G_{ai}=x_i f(m_{ai})+
 x_i\sum_{j\sim i}x_j(m_{ai}-1)(m_{aj}-1).
```
* A drop at $v$ has support consisting of $v$ alone. Its cost at $v$ is $x_v(\Lambda-S_v)$, at a neighbor $i$ is $-x_v x_i$, and elsewhere is zero.

With these conventions the conclusion is
```math
 t_i+\sum_a \rho_a G_{ai}\le Bx_i S_i,\qquad
 \sum_{a:\ i\in J_a}\rho_a\le\Lambda^4 .
\tag{2}
```

**Deduction of (1).** In the proof of Lemma 2.1 of the cited paper, restrict the multiplier supports from the start to satisfy (1). Our $x_i$ are the paper's $w_i$. The compactness and cone separation in Section 2.1 still hold, since we remove only entire support choices from a finite list. The dual assumption (2.6) of the paper then tests the restricted multiplier operations and all drops. The drop argument through its (2.13) is unchanged. The rescaled inequality (2.16) is available for the restricted supports.

The only multiplier tests needed from that inequality are the ones in the proof of the paper's Lemma 2.3. At a fixed price level $b$ the rescaled weights $q_i$ in (2.11) satisfy $q_i\ge w_i$ on all good vertices. Low and middle weights are unchanged and high weights increase. The listed support in that proof is the union of two sets $S,D$ of good vertices, each of $q$-weight at most $e^h$, where $h\le20\ell^2$. Thus
```math
 w(S\cup D)\le q(S)+q(D)\le2e^{20\ell^2}\le P .
```
The disjoint subsets used to handle overlap satisfy the same bound. The local cross estimate therefore holds with exactly its original hypotheses. Its transfer in Corollary 2.4 uses images whose weights can only be smaller than those of their preimages. Proposition 2.5 and the argument of Section 3 use the local cross estimate and the level bounds, without further multiplier tests. They yield the same dual conclusion (2.7). Separation now gives (2) with the restricted supports. A drop also satisfies (1) since $x_v\le1$. This is a deduction from the proof of the cited lemma, whose displayed statement alone does not impose (1).

## 2. Independent flags for the operations

In the [packing proof](PROOF.md) we take $\Lambda=\log d$ and $0\lt\tau\le 2\theta$ with $\theta=d^{-1/40}$. Here $P,U$ and any fixed product of powers of them and $\Lambda$ are $d^{o(1)}$. All error estimates in this section are uniform in the graph, the weights and the number of operations.

Write $\delta_i$ for the sum of rates of drops at $i$. Give every operation a separate independent flag of probability $\tau\rho_a$. It touches $i$ just when $i\in J_a$. At a vertex $i$ define $M_i$ to be zero if at least two touching flags are set. If exactly one is set, use its multiplier $m_{ai}$ or zero for a drop. If none is set, choose a deterministic value $b_i$ so that
```math
 \mathbb E M_i=1-\tau\delta_i .
\tag{3}
```
This choice is made before observing the flags. Indeed, if $p_0$ is the probability that none is set and $p_a$ the probability that just $a$ is set among touching flags, then
```math
 b_i=\frac{1-\tau\delta_i-\sum_{a\ \mathrm{multiplier}:\ i\in J_a}p_a m_{ai}}{p_0}.
```
The total probability sum at $i$ is at most $\tau\Lambda^4$, so $p_0\ge1-\tau\Lambda^4$ and $b_i=1+O(\tau d^{o(1)})$. In particular the values are nonnegative and bounded by $2U$ for large $d$.

We will use
```math
\begin{aligned}
 \mathbb E f(M_i)&\le
 \tau\left(\delta_i+\sum_{a\ \mathrm{multiplier}}\rho_a f(m_{ai})\right)
 +O(\theta^2 d^{o(1)}),
 \\ \mathbb E M_i M_j&=1+\tau\left(
 -\delta_i-\delta_j+
 \sum_{a\ \mathrm{multiplier}}\rho_a(m_{ai}-1)(m_{aj}-1)\right)
 +O(\theta^2 d^{o(1)})\quad (i\sim j).
\end{aligned}
\tag{4}
```

For the first estimate, $f(b_i)=O((b_i-1)^2)$ and the chance of multiple flags is at most $(\tau\Lambda^4)^2$. For the second, expand the product about one. The linear terms are exact by (3). In the product of deviations, take the union of flags touching either endpoint. No flag gives a second-order term and at least two set flags have probability at most $(2\tau\Lambda^4)^2$. With exactly one set flag touching only one endpoint, the other deviation is $O(\tau d^{o(1)})$, so these cases also contribute only a second-order error. A flag touching both endpoints is a multiplier. Its probability of being the only set flag in the union differs from $\tau\rho_a$ by at most $2\tau^2\rho_a\Lambda^4$. The rate bound in (2) controls the sum of those errors and proves (4).
