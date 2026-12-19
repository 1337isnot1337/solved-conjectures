# Simultaneous Ulam decompositions in higher uniformity

**Lean status:** none.

**Partial result, 12 December 2026.** This addresses [Chung, Erdős and Graham (1982), Theorem 5](https://fanchung.ucsd.edu/ron/papers/82_05_hypergraph_decomposition.pdf#page=11). The worst-case order is determined here for $`2k\ge r+9`$ or $`12k\ge11(r-2)`$ with at least three inputs in uniformities at least four. The [general lower bound](examples.md) also applies with fewer inputs. The matching upper bound remains open here for $`3\le k\lt\min\{(r+9)/2,11(r-2)/12\}`$ in uniformities at least six. [Proof audit and tests](sources.md) · [Issue 1721](https://github.com/1337isnot1337/solved-conjectures/issues/1721)

## Theorem

Take k simple r-uniform hypergraphs, each with n vertices and the same number of edges. Partition each edge set into pieces so that corresponding pieces in all k systems are isomorphic. Copies need not be induced. Bijections can vary from piece to piece. Let $`U_k(n,r)`$ be the largest possible minimum number of pieces over all such lists of inputs and all edge counts.

For all fixed $`k\ge r\ge4`$,
```math
 U_k(n,r)\asymp_{k,r}
 \left(\frac{n^{r-1}}{\log n}\right)^{r(k-1)/(rk-1)} .
```
For the [earlier three-uniform result](https://github.com/1337isnot1337/solved-conjectures/pull/1519), the analogous formula holds for $`k\ge4`$. The three-input case in triples behaves differently. We use the triple paper's idea of leaving one coordinate unaligned and the [switching argument for two odd-uniform systems](https://github.com/1337isnot1337/solved-conjectures/blob/5665a5ee335ce1d80449e6a3a7a84dab2af68403/research/ulam-triple-decompositions/odd/alignment.md).

The [three-input argument for four-sets](four.md) also gives
```math
 U_3(n,4)\asymp n^{9/4}/(\log n)^{3/4}.
```
Together with the two-input even case in [the original Theorem 3](https://fanchung.ucsd.edu/ron/papers/82_05_hypergraph_decomposition.pdf#page=10), this handles every fixed input count in uniformity four.

The [extension to one fewer input than positions](one-less.md) proves for every fixed $`q\ge4`$ that
```math
 U_q(n,q+1)\asymp n^{q^2/(q+1)} /(\log n)^{q/(q+1)}.
```
The proof combines an [asymmetric tree](strip-order.md) for the [sparser range](strip-cost.md) with [choices of rows](one-less-rows.md) using projections onto pairs and triples and a [separate link argument](one-less-links.md). The four-uniform formula above agrees at q equal to three.

For three five-uniform systems the [computer-assisted proof](five.md) gives
```math
 U_3(n,5)\asymp n^{32/11}/(\log n)^{8/11}.
```
Here only the [ordering lemma in the sparse estimate](five-sparse.md) uses computer assistance. The [critical alignment](five-rows.md) is analytic. Together with the [two-input odd-uniform proof](https://github.com/1337isnot1337/solved-conjectures/pull/1723), this determines the order in uniformity five for every fixed number of inputs.

With [two fewer inputs than positions](two.md), for every fixed $`q\ge6`$,
```math
 U_{q-1}(n,q+1)\asymp
 n^{q-1-1/(q^2-q-1)}/(\log n)^{q(q-2)/(q^2-q-1)} .
```
The [sparse estimate](two-sparse.md) chooses one of two trees using singleton weights. The [row argument](two-rows.md) controls several simultaneous constraints by finding a shared position of nearly maximal triples in a different input.

For [four systems of six-sets](six.md) we get
```math
 U_4(n,6)\asymp n^{75/19}/(\log n)^{15/19}.
```
The [six-position choices near the transition](six-choices.md) and the [critical row and link bounds](six-rows.md) are analytic. The remaining part of the sparse estimate uses a [computer-assisted ordering lemma](six_order.py). The two-fewer-input formula therefore also holds at q equal to five, and agrees with the five-uniform result at q equal to four.

The [growing-gap argument](band.md) extends these results. Taken together, for all fixed $`r=q+1\ge4`$ and $`3\le k\le q`$ with $`12k\ge11(q-1)`$ we have
```math
 U_k(n,q+1)\asymp_{k,q}
 \left(\frac{n^q}{\log n}\right)^{q(k-1)/(kq-1)}.
```
Indeed for $`a=q-k\ge2`$ the condition is $`q\ge12(a-1)+1`$, equivalent to $`q^2>12((a-1)q+1)`$. The new proof uses a [one-centre tree](https://github.com/1337isnot1337/solved-conjectures/blob/bb4cecb301b4f2c2ea5a06fb36045612f568ad19/research/unavoidable-hypergraphs/sparse.md), a [row selection](band-rows.md) limiting the number of [column constraints](band-columns.md) and a separate [link argument](band-links.md).

The [half-range proof](half.md) gives the same formula whenever $`2k\ge q+10`$ and $`k\le q`$. The new cases start at q equal to 16. Below 16 the inequality on k already implies $`12k\ge11(q-1)`$ by integrality. A [cost per position](half-small.md) permits avoiding every small obstruction simultaneously. With a suitable row, the [smallest remaining obstruction](half-large.md) excludes every larger one. The [case of equality at one column](half-links.md) uses the same idea in links.

## The critical edge count when k is at least r

Throughout the upper bound for k at least r let
```math
 L=\log n,\quad K=k-1,\quad p=m/n^r,\quad t=m^{1/r},\qquad
 p_*=(L/n^{r-1})^{r/(rk-1)},\quad m_*=n^r p_*,\quad t_*=m_*^{1/r}.
```
Here m denotes the common number of edges remaining. We have
```math
 n^r p_*^k=t_*L,\qquad
 p_*^{1-k}=\frac{m_*}{t_*L}=n^{\alpha+o(1)},\qquad
 \alpha=\frac{r(r-1)(k-1)}{rk-1}.
```
The [examples](examples.md) give the lower bound $`\gg p_*^{1-k}`$.

For the upper bound, a common piece means isomorphic subhypergraphs of the k current systems. Always remove a largest common piece. We group the steps by the value of m **before** deletion. In each interval the number of steps is at most its upper endpoint divided by a lower bound on the deletion size. This includes the last step that leaves the interval.

* For $`m\ge m_*`$, independent random bijections give expected overlap at least $`n^r p^k`$. In the range $`2^j m_*\le m\lt 2^{j+1}m_*`$, this costs at most $`2^{1-j(k-1)}p_*^{1-k}`$ steps. Sum over $`j\ge0`$.
* For $`m\lt m_*/L^2`$ the [sparse estimates](sparse.md) cost $`O(p_*^{1-k})`$ steps in total.
* For $`m_*/L^2\le m\le m_*`$ put
```math
 W=1+\log\left(\frac{tL}{n^r p^k}\right)
   =1+(k-1/r)\log(m_*/m).
```
  We prove below that there is a common piece with $`\gg tL/W`$ edges. This gives
```math
 O\left((1+j)2^{-j(1-1/r)}p_*^{1-k}\right)
```
  steps for $`2^{-j-1}m_*\le m\lt 2^{-j}m_*`$ in this range. The sum converges.

## Proof of the critical estimate

Suppose it fails. Then there is a sequence with n tending to infinity, $`m_*/L^2\le m\le m_*`$, in which the maximum common size is $`o(tL/W)`$. All asymptotic statements in the next three arguments concern this sequence or a subsequence. Put
```math
 \lambda=\frac{r(r-1)}{rk-1},\quad
 \delta=\lambda/r\le1/(r+1),\quad a=1-\delta,\quad
 h=t L .
```
Thus $`p=n^{-\lambda+o(1)}`$, $`t=n^{a+o(1)}`$ and $`n^r p^k=n^{a+o(1)}`$.

1. The [projection estimates](projections.md) leave one possible exceptional input A. Aligning large common pieces of smaller projections gives bounds on products of degrees. These use the [dense unavoidable hypergraph theorem](https://github.com/1337isnot1337/solved-conjectures/tree/c337a363c3125a9d9aa78808b6692eeec7ad0e0f/research/unavoidable-hypergraphs).
2. If many edges of A have an endpoint of degree at most $`m/h`$, the [row selection and matching argument](matching.md) gives a common piece of order at least h. The equality case $`k=r`$ requires handling two possible sizes of obstructions, pairs and triples of positions.
3. Otherwise many edges in A are supported on $`O(h)`$ vertices. The [switching and concentration argument](switches.md) gives the full $`tL/W`$ bound, including the logarithmic improvement on t.

Both alternatives contradict the assumed sequence. This proves the critical estimate and the theorem.
