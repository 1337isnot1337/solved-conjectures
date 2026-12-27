# A logarithmic Ramsey limit for growing samples under cut convergence

OpenAI Codex and Cinna Davis, 26 December 2026

A fixed graphon $`W`$ gives a limit $`L(W)`$ for the largest monochromatic clique divided by the natural logarithm of the sample size. How close must a finite coloring be to $`W`$ for a random induced subgraph of growing order $`m`$ to have the same limit? Ordinary cut error at most $`m^{-4+o(1)}`$ suffices. To rule out larger cliques alone we can allow more error. For a fixed finite-step target the upper bound holds at $`o((\log m)^2/m^2)`$, and a planted clique shows why the little-oh matters.

The fixed-graphon theorem and the earlier qualitative statement for restrictions are at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/sampling.md>.

## The sampling laws

Use natural logarithms and put $`\ell=\log m`$. A graphon is a symmetric measurable function on the unit square with values in $`[0,1]`$. For the color under consideration, let $`P`$ be the fixed target and $`Q=Q_m`$ the sampling kernel. We use either of two experiments.

* Draw $`m`$ independent uniform labels. Given the labels, include each edge independently with probability $`Q(x_i,x_j)`$.
* Choose a uniform $`m`$-subset of a deterministic graph on $`N\ge m`$ vertices. Here $`Q`$ is its adjacency graphon, with equal cells for the vertices. Take zero on the diagonal cells for red and use the exact complement for blue.

In the second experiment we may order the sample uniformly and mark each vertex by an independent uniform label in its cell. Use the same mark wherever that vertex occurs. Any $`s`$ specified positions have the independent label law conditioned on distinct host cells among those $`s`$ positions. On this event the edge products agree with the deterministic graph. This holds also when an alignment splits the cells into measurable pieces. In particular, nonnegative expectations on $`s=O(\ell)`$ positions increase by a factor of at most

```math
 \frac{N^s}{(N)_s}=1+O(s^2/N),\qquad
 (N)_s=N(N-1)\cdots(N-s+1).
```

We use this bound only for the positions in a count. It works even at $`m=N`$.

In a common representation write

```math
 \delta=\|Q-P\|_\square,\qquad
 \|F\|_\square=\sup_{A,B}\left|\int_{A\times B} F(x,y)\,dx\,dy\right|,
```

with the supremum over measurable sets. Every rate below can be imposed on the cut distance, the infimum over common measure-preserving pullbacks. Choose a representation within $`m^{-5}`$ of the infimum. The sample laws and finite tuple costs are unchanged under the pullbacks. Construct any fixed target sets in the original representation and pull them back as well.

As in the fixed-graphon theorem, put

```math
 e_k(P)=\mathop{\mathrm{ess\,inf}}_{x_1,\ldots,x_k}
 \frac1{\binom k2}\sum_{i\lt j}-\log P(x_i,x_j),\qquad
 d=e(P)=\lim_{k\to\infty} e_k(P),\qquad c(P)=2/d.
```

We take $`-\log 0=\infty`$, $`2/0=\infty`$ and $`2/\infty=0`$. The pair averages increase in essential infimum by averaging over deletions of a vertex. Replacing $`1/\binom k2`$ by $`2/k^2`$ gives the same limit. A color $`P`$ is **admissible** if there is a countable measurable partition up to null sets and a single $`b>0`$ with $`P\ge b`$ almost everywhere on every part square. Probabilities between parts may vanish.

## Transfer theorem

Write $`\omega_m`$ for the clique number of the sampled color. An upper bound with coefficient $`c`$ means $`\Pr(\omega_m\ge u\ell)\to0`$ for every fixed finite $`u>c`$. A lower bound means $`\Pr(\omega_m\ge a\ell)\to1`$ for every fixed $`0<a<c`$. These statements are along each sequence $`m\to\infty`$.

| Target for one color | Sufficient ordinary cut error | Conclusion |
| --- | --- | --- |
| Any fixed admissible $`P`$ | $`\delta\le m^{-4+o(1)}`$ | Lower bound with coefficient $`c(P)`$ |
| Any fixed $`P`$ | $`\delta\le m^{-5/2+o(1)}`$ | Upper bound with coefficient $`c(P)`$ |
| Any fixed finite-step $`P`$ | $`\delta=o(\ell^2/m^2)`$ | Upper bound with coefficient $`c(P)`$ |

The $`o(1)`$ in an exponent may have either sign. In the last row, if the kernel being approximated is merely bounded above by a fixed finite-step graphon $`F`$, the upper bound holds with coefficient $`c(F)`$. In particular the constant envelope $`p\in(0,1)`$ gives $`2/\log(1/p)`$.

For red target $`W`$ and blue target $`1-W`$, let $`H_m`$ be the larger clique number. The same cut error controls both colors.

1. At $`\delta\le m^{-4+o(1)}`$, every fixed $`W`$ satisfies $`H_m/\ell\xrightarrow{\Pr}L(W)=\max\{c(W),c(1-W)\}`$. Each admissible color also converges individually to its coefficient. A limit of infinity means divergence in probability.
2. The upper bound for $`H_m`$ with coefficient $`L(W)`$ holds at $`\delta\le m^{-5/2+o(1)}`$, and at $`\delta=o(\ell^2/m^2)`$ for finite-step $`W`$. A bound by an envelope for just one color controls that color alone.
3. If there is no countable partition with $`b\le W\le1-b`$ almost everywhere on every part square for some common $`b>0`$, then $`L(W)=\infty`$ and $`H_m/\ell\to\infty`$ in probability under $`\delta=o(1)`$ alone.

Indeed, two individual partitions can be intersected. When both exist we combine the one-color bounds. The last case is proved below. An individual color without the partition hypothesis can oscillate even for an unchanged graphon.

For instance, if a sequence of hosts has cut distance $`O(N^{-\gamma})`$ from $`W`$ for fixed $`\gamma>0`$, the two-sided conclusion holds for every growing $`m\le\min(N,N^{\gamma/4})`$. In particular the sample has homogeneous number at least $`(2/\log 2-\epsilon)\ell`$ with probability tending to one for every fixed $`\epsilon>0`$, by the fixed-graphon inequality for $`L(W)`$. No such cut rate for arbitrary Ramsey extremizers is established here. The existence of the limit in Erdős's question (4), printed page 10, remains open in this work. See <https://users.renyi.hu/~p_erdos/1981-32.pdf#page=2>.

The upper bounds and the examples at the finite-step boundary are proved at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/transfer-upper.md>. Sources and comparisons are at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/transfer-sources.md>.

## When the two colors have no common partition

Fix $`0<b<1/2`$. The indicator of $`\{W<b\}\cup\{W>1-b\}`$ has positive clique density at every order. Otherwise the countable partition theorem of Doležal, Hladký and Máthé would supply the missing partition. See Theorem 2.3 at <https://arxiv.org/pdf/1510.02335v3#page=3>. Finite Ramsey and a finite choice of indices now give, for each $`k`$, a positive-measure set of $`k`$-tuples on which all pairs have probability below $`b`$ in one color. The other color has pair cost at most $`-\log(1-b)`$. Taking an unbounded sequence of $`k`$ with the same color and then letting $`b`$ decrease proves $`\min(e(W),e(1-W))=0`$.

For any small fixed $`\theta>0`$, take $`b`$ small and $`k`$ large. By dyadic differentiation at a typical such tuple, disjoint equal intervals around its coordinates have a union $`V`$ of fixed positive measure where the mean of the sparse color on $`V^2`$ is below $`\theta/2`$. Indeed, the off-diagonal rectangles have means at most $`b`$ plus an arbitrarily small error, and the diagonal rectangles occupy fraction $`1/k`$. Cut convergence preserves this mean up to $`o(1)`$.

The sampled count in $`V`$ divided by $`m`$ converges in probability to $`|V|`$. The fraction of all ordered distinct pairs in $`V`$ joined in the sparse color, with denominator $`m(m-1)`$, converges to the integral of that color on $`V^2`$. In either variance, overlapping indices cost $`O(1/m)`$ and in a finite host the law of at most four marks differs from independence in total variation by at most $`6/N`$. Thus the induced graph there has linear order and density at most $`\theta`$ with high probability.

Erdős and Szemerédi's density theorem gives a homogeneous set of order at least $`C(\theta)\log n`$ in such an $`n`$-vertex graph, with $`C(\theta)\to\infty`$ as $`\theta\downarrow0`$. See Theorem 2 at <https://users.renyi.hu/~p_erdos/1972-08.pdf#page=2>. To use the density formulation in Bukh and Sudakov, Theorem 2.1 at <https://www.ias.edu/sites/default/files/math/csdm/05-06/bsudakov_induced_subgraphs_of_ramsey_graphs.pdf#page=3>, one can adjoin a disjoint graph on $`\lceil\sqrt\theta\,n\rceil`$ vertices of density between $`1/3`$ and $`2/3`$ and homogeneous number $`O(\log n)`$ with an absolute constant. A fair random graph supplies it by concentration and a first moment. The enlarged density lies between constant multiples of $`\theta`$, and the homogeneous number increases by at most the added graph's homogeneous number. This also handles zero density. Taking $`\theta`$ sufficiently small proves the claimed divergence.

## The lower bound for an admissible color

Fix $`0<a<u<2/d`$ and $`t=\lfloor u\ell\rfloor`$. Admissibility gives $`d\le\log(1/b)<\infty`$ by using any part of positive measure. Choose $`D_*>d`$ and $`0<\sigma<1`$ with $`uD_*<2-2\sigma`$. Set

```math
 R=m^{2-\sigma},\quad
 \alpha=\beta=\sigma/4,\quad q=1+\alpha,\quad
 \eta=\sigma^2/128,\quad 0<\zeta<\eta(1-a/u).
```

The proof assigns a region to each of $`t`$ positions, called slots. We weight successful edges by constants $`r_{ij}\ge1`$. For the target these weights make the product large enough to count, while every individual weighted probability stays at most one on its assigned rectangle. For the sampled graph a fractional moment controls the cost of overlapping two counts.

### Rectangles for a finite pattern

Suppose a positive-measure set of $`k`$-tuples in specified partition parts $`A_1,\ldots,A_k`$ satisfies $`P(x_i,x_j)\ge q^0_{ij}>0`$ on every pair. Fix $`\xi>0`$. For each pair use a finite increasing grid from $`q^0_{ij}`$ to one with successive ratios at most $`e^\xi`$. Choose a coordinatewise maximal pattern $`q_{ij}`$ still attained as lower bounds on a set $`E`$ of positive measure. Let $`p_{ij}`$ be the next grid value, or one at the top.

For any fixed $`\tau>0`$ there are disjoint sets $`V_i\subseteq A_i`$ of positive measure such that on $`V_i\times V_j`$ for $`i\ne j`$,

```math
 P\le p_{ij}\quad\text{a.e.},\qquad
 \frac{|\{P\lt q_{ij}\}\cap(V_i\times V_j)|}{|V_i||V_j|}<\tau .
```

To see this, take a typical $`y\in E`$ and put

```math
 B_i(y)=A_i\cap\bigcap_{h\ne i}\{x:P(x,y_h)\ge q_{ih}\}.
```

For a pair below the top of its grid, raising its threshold to $`p_{ij}`$ gives a null event. For almost every choice of the other $`k-2`$ coordinates, its two-variable section is null. With those other coordinates from $`y`$, the section contains every pair in $`B_i(y)\times B_j(y)`$ meeting the raised threshold. This proves the upper bound there. For the lower tests, $`y_i`$ is almost surely a density point of $`B_i(y)`$ by Fubini, since this set is defined without $`y_i`$. Each $`(y_i,y_j)`$ is also a density point of the corresponding lower relation. Intersect the $`B_i(y)`$ with disjoint sufficiently small dyadic intervals of equal length about the $`y_i`$. The resulting $`V_i`$ have both asserted properties.

### Choosing the slot counts

Choose a large diagonal penalty $`H>0`$ and small $`\xi>0`$ with

```math
 \frac u2\left(\xi+\log(1/b)D_*/H\right)<\zeta/2 .
```

Take a sufficiently large fixed $`k\ge2`$ so that an initial feasible pattern as above has

```math
 \frac{2}{k^2}\sum_{i\lt j}-\log q^0_{ij}+H/k\lt D_*.
```

This follows from the definition of $`d`$, using countably many choices of parts and positive rational thresholds approximating the pair values from below. Use the maximal grid pattern. Form a matrix $`A`$ with diagonal $`H`$ and off-diagonal entries $`-\log p_{ij}`$. A minimizer $`z`$ of $`z^TAz`$ on the probability simplex satisfies

```math
 z^TAz\lt D_*,\qquad (Az)_i=z^TAz\quad(z_i>0),\qquad
 \sum_i z_i^2\le D_*/H.
```

Use the uniform vector for the first inequality, vary mass between positive coordinates for the second, and retain the diagonal terms for the third. Round $`tz_i`$ to integers $`n_i`$ summing to $`t`$ with bounded errors and no slots on zero coordinates. Slots in group $`i`$ use region $`V_i`$. For slots $`v,w`$ in distinct groups $`i,j`$ take $`r_{vw}=1/p_{ij}`$, and within a group take $`r_{vw}=1`$. The penalty $`H`$ was used only to choose $`z`$. The logarithm of each row product is at most $`tD_*+O(1)`$, so

```math
 \prod_{w\ne v}r_{vw}\le R .
 \tag{1}
```

All weights have a common fixed upper bound, since the initial pattern is finite with positive thresholds.

For each slot $`v`$ in group $`i`$ use the unnormalized measure $`d\mu_v=\mathbf1_{V_i}\,dx`$, including when $`v`$ is isolated. Put $`C_{vw}=r_{vw}P`$ and $`D_{vw}=r_{vw}Q`$. Write $`I_S(F)`$ for the integral of the product of pair factors $`F_{vw}`$ on a set $`S`$ of slots against $`\mu_S=\bigotimes_{v\in S}\mu_v`$. The empty product and integral are one. On the restricted spaces we have

```math
 0\le C_{vw}\le1,\quad 0\le D_{vw}\le r_{vw},\quad
 \|D_{vw}-C_{vw}\|_{\square,\mu_v,\mu_w}\le\delta r_{vw}.
 \tag{2}
```

Indeed, the two vertex restrictions simply intersect a cut rectangle with another rectangle.

We next choose the localization error $`\tau`$ so that

```math
 I_{[t]}(C)\ge m^{-\zeta t}.
 \tag{3}
```

Here is the block argument from the fixed-graphon proof. For $`c_0=1/(2k^k)`$, Nikiforov's Theorem 1 gives $`a_0>0`$ such that any sufficiently large graph on $`n`$ vertices with at least $`c_0 n^k`$ unordered $`k`$-cliques contains a complete $`k`$-partite graph with all sides at least $`a_0\log n`$. See <https://arxiv.org/pdf/math/0703554#page=1>. Choose a fixed integer $`B`$ with $`B a_0\zeta/6>u`$, then take $`\tau<1/(16k^2 B^2)`$ in the rectangle construction.

Draw $`M=\lfloor m^{\zeta/6}\rfloor`$ independent labels. With probability tending to one each $`V_i`$ supplies $`D_0=\lfloor\lambda M\rfloor`$ disjoint blocks of $`B`$ labels for sufficiently small fixed $`\lambda>0`$. Select the blocks by region membership alone. Conditional on membership the labels are independent and uniform in their regions. Join blocks from different groups when all their cross pairs pass the lower threshold. A transversal fails with probability at most $`1/16`$ by a union bound. With probability at least $`7/8`$ at least half of the $`D_0^k`$ transversals pass, by Markov's inequality. Apply the theorem with $`n=kD_0`$. Different sides of the resulting complete multipartite graph use disjoint collections of groups, so each side uses exactly one group. Expanding its blocks supplies at least $`B a_0\log(kD_0)\ge t`$ labels in each group. Trim to the prescribed counts.

The probability of finding a legal injection is therefore at least $`1/2`$ eventually. There are at most $`M^t`$ injections, so the measure of the legal tuples is at least $`m^{-\zeta t/3}`$. Each cross factor on these tuples is at least $`e^{-\xi}`$ and almost every within-group factor is at least $`b`$. Hence

```math
 I_{[t]}(C)\ge m^{-\zeta t/3}
 \exp\left(-\xi t^2/2-\tfrac12\log(1/b)\sum_i n_i^2\right).
```

Since $`\sum_i n_i^2\le t^2D_*/H+O(t)`$, the choice of $`H,\xi`$ proves (3).

### A relative comparison after deleting slots

Now assume $`\delta\le m^{-4+o(1)}`$. Maximize $`m^{\eta|S|} I_S(F)`$ over all subsets of the $`t`$ slots and all choices of $`C`$ or $`D`$ on each pair. Fix a maximizing set $`S`$ and product, let $`s=|S|`$, and denote the integral by $`T`$. For every $`B\subseteq S`$ and every mixed product,

```math
 I_B(F)\le L_B:=T m^{\eta(s-|B|)} .
```

Change the maximizing product one pair at a time to either pure product. With all other labels fixed, the tests at a changed pair $`ij`$ are nonnegative and bounded by $`R/r_{ij}`$ at both ends, by (1). Integrating level sets gives the cut estimate for such tests. The integral on the remaining slots is at most $`L_{S\setminus\{i,j\}}`$. Thus

```math
 \max\{|I_S(C)-T|,|I_S(D)-T|\}
 \le t^2\delta R^2 m^{2\eta}T=o(T).
 \tag{4}
```

In particular $`T\le1+o(1)`$ and $`m^{\eta s}T\ge m^{(\eta-\zeta)t}`$ by (3), giving $`s\ge a\ell`$ eventually. The relative error in (4) will matter because $`T`$ may be very small.

### A fractional moment for extensions

Write $`D_J`$ for the product of all $`D`$ factors on pairs within $`J`$. For disjoint $`J,B\subseteq S`$ define

```math
 F_{J,B}(x_J)=\int D_B\prod_{i\in J,\,j\in B}D_{ij}\,d\mu_B,\qquad
 H(J,B)=\int D_J F_{J,B}^{\,q}\,d\mu_J .
```

We claim that

```math
 M_*=\max_{J,B} H(J,B)/L_B^q\le1+o(1).
 \tag{5}
```

When $`J`$ is empty the ratio is at most one. Otherwise remove $`i\in J`$, write $`K=J\setminus\{i\}`$, and put $`w=\prod_{j\in K}D_{ij}`$, $`F=F_{J,B}`$, $`G=F_{K,B}`$. Since $`F\le RG`$,

```math
 F^q\le G^q+q(RG)^\alpha(F-G)_+ .
```

This includes $`G=0`$. We estimate the two terms after integration against $`D_Kw`$.

For the first, change the factors in $`w`$ to $`C`$ one at a time. Once all are changed, dropping them and integrating $`x_i`$ gives at most $`H(K,B)`$. At a change $`ij`$ with $`j\in K`$ the test at $`i`$ costs at most $`R/r_{ij}`$. At $`j`$ the remaining incident factors from $`D_K`$ multiply $`G^q`$. Bound the $`j`$-to-$`B`$ factors inside $`G`$ by their weights. By (1) the whole test at $`j`$ is at most

```math
 (R/r_{ij})^q F_{K\setminus\{j\},B}^q .
```

Here the incident weights within $`K`$ can also be raised to power $`q`$ since they are at least one. Applying (2) and then integrating the other labels bounds the error per change by $`\delta R^{2+\alpha}H(K\setminus\{j\},B)`$.

For the second term fix $`x_K`$ and integrate $`w(F-G)_+`$ in $`x_i`$. Use the indicator of $`F>G`$ as a test at $`i`$. It is independent of every integration variable in $`B`$ because $`F`$ already integrates them out. In $`F`$ change only the $`i`$-to-$`B`$ factors to $`C`$. The final extension is at most $`G`$. At a changed pair $`ij`$ both endpoint tests cost at most $`R/r_{ij}`$, including $`w`$ at $`i`$. Therefore

```math
 \int w(F-G)_+\,d\mu_i
 \le\delta R^2\sum_{j\in B}F_{K,B\setminus\{j\}} .
```

Multiply by $`qR^\alpha G^\alpha`$ and integrate against $`D_K\,d\mu_K`$. Hölder bounds the integral of $`F_{K,B\setminus\{j\}}G^\alpha`$ against that measure by

```math
 H(K,B\setminus\{j\})^{1/q} H(K,B)^{\alpha/q}.
```

After division by $`L_B^q`$ deleting a slot of $`B`$ costs $`m^\eta`$ in this last bound. Iterate the leading term $`H(K,B)`$ down to the empty set. At each of at most $`t`$ steps there are at most $`t`$ error terms. Thus

```math
 M_*\le1+qt^2\delta R^{2+\alpha}m^\eta M_* .
```

The coefficient of $`M_*`$ has exponent at most $`-2\sigma+(2-\sigma)\alpha+\eta+o(1)<0`$ in base $`m`$. The maximum is finite at every order, proving (5).

### Counting overlapping injections

For each injection of $`S`$ into the sample positions, let its weight be the clique indicator times the indicators of the assigned regions times $`\prod_{i<j\in S}r_{ij}`$. Keep that weight as $`Y`$ only if

```math
 F_{J,S\setminus J}(x_J)\le T m^{\beta |J|}
 \qquad(\varnothing\ne J\subseteq S),
 \tag{6}
```

and set $`Y=0`$ otherwise. Work first with independent labels. For $`h=|J|`$, the expected weight lost to that one test is at most

```math
 (Tm^{\beta h})^{-\alpha}H(J,S\setminus J)
 \le(1+o(1))T m^{-(\alpha\beta-q\eta)h}.
```

Since $`\alpha\beta>q\eta`$, summing with $`\binom sh\le s^h`$ costs $`o(T)`$. Hence $`\mathbb E Y=(1+o(1))T`$ by (4).

For two injections sharing $`h>0`$ positions, expose the labels and internal edge uniforms of the first. The shared slots of the second form a set $`J`$ in its own ordering. Their internal multipliers have product at most $`R^{h/2}`$ by (1). A failed region test or a failed test (6) on $`J`$ makes its weight zero. Otherwise drop the shared success indicators and all remaining truncations. Integrating over the fresh variables gives at most $`Tm^{\beta h}`$ by (6), before the shared multipliers. This bound holds for every identification of the shared slots.

For a fixed first injection, the fraction of second injections sharing exactly $`h`$ positions is at most $`\binom sh(s)_h/(m)_h`$. Disjoint injections are independent. For the sum of the retained weights, the contribution of overlapping pairs to the second moment divided by the square of the mean is at most

```math
 (1+o(1))\sum_{h=1}^s
 \left(\frac{s^2}{m-s}m^{1-\sigma/2+\beta}\right)^h=o(1).
```

The sum is positive with probability tending to one, so there is a clique of order $`s\ge a\ell`$.

For a deterministic host the entire second moment has the same upper bound up to a factor $`1+O(s^2/N)`$, by applying the distinct-cell comparison to each pair of injections, including disjoint pairs. For the first moment we need a relative bound on weight lost to collisions. If $`E_{ij}`$ is equality of the host cells of slots $`i,j`$, retain (6) on that pair and integrate the other slots. With $`r_{\max}`$ the fixed upper bound on all the multipliers, this gives

```math
 \mathbb E_{\rm iid}[Y\mathbf1_{E_{ij}}]
 \le Tm^{2\beta}\int_{E_{ij}}D_{ij}\,d\mu_i\,d\mu_j
 \le Tm^{2\beta}r_{\max}/N .
```

The unrestricted pair has collision probability $`1/N`$, and the slot measures are unnormalized restrictions. Summing over pairs costs $`o(T)`$ since $`2\beta<1`$ and $`N\ge m`$. Conditioning the injection on distinct cells thus leaves its expectation $`(1+o(1))T`$. The second moment argument proves the same lower bound without replacement.
