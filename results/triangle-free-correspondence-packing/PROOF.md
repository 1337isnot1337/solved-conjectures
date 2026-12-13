# Packing correspondence colorings of triangle-free graphs

**Theorem.** For every fixed $C>1$ and all sufficiently large $d$, let $k=\lceil Cd/\log d\rceil$, with natural logarithms. Let a finite triangle-free graph $H$ of maximum degree at most $d$ be partitioned into parts of size $k$, with the edges between any two parts forming a matching. Then $H$ admits a partition into $k$ independent transversals. Each transversal contains exactly one vertex from every part.

In particular, take a $k$-fold correspondence cover of a triangle-free base graph of maximum degree at most $d$. Ignore edges internal to parts, which cannot affect a transversal. Each remaining triangle would project to a triangle of the base, and each vertex has at most one neighbor in each adjacent part. Thus the theorem applies. Consequently the correspondence packing number of the base is at most $(1+o(1))d/\log d$ uniformly over these graphs, as asserted in [Conjecture 12 of Cambie, Cames van Batenburg, Davies and Kang](https://arxiv.org/pdf/2110.05230v2#page=8). This also applies to list packing by using equal-color conflicts. More generally, the theorem requires triangle-freeness and the degree bound only on the cover with internal edges removed. It therefore gives the triangle-free case of Conjecture 15 with leading constant one. We prove a sufficient common integer size for each degree bound, without assuming monotonicity of the packing property.

For clarity, one can take a single sequence of sizes with ratio tending to one. For $C=1+1/a$ choose increasing integer thresholds $d_a$ tending to infinity above which the theorem holds, for $a=1,2,\ldots$. On $d_a\le d\lt d_{a+1}$ use the size for this $C$. The rounding contributes at most $\log d/d$ to the ratio.

## 1. Model and strategy

Think of each part as a set of local colors. Discard edges internal to parts. Make one square **board** of order $k$ per part, with rows the transversal indices and columns the local colors. For each edge of $H$, join its endpoint columns in the same row across boards by a **conflict**, once for each row. We need a perfect matching of cells in each board with no conflicts among selected cells. This is equivalent to the theorem.

The graph on cells formed by conflicts alone consists of $k$ copies of $H$. It is triangle-free of maximum degree at most $d$. Between two boards the conflicts form a matching of cells. The graph on boards in which an edge means at least one conflict can have triangles. Its maximum degree is at most $kd$, since there are $k$ colors in a part. For the local lemmas we may use $kd\le d^3$ for large $d$.

Call a row or column a resource. In each round, propose cells independently and accept proposals that meet no other proposal in a resource or conflict. Remove the accepted resources. Multiply the weights of cells surviving the conflict test by the inverse survival probabilities. We want the growth in the logarithm of any surviving weight to stay below $\log k$ with room to spare. This requires controlling the total weight at the conflict neighbors of each cell, called its load.

One proposal can affect many terms of a load when there are many four-cycles. We group some of the cells in common neighborhoods. Members of a group skip ordinary proposals in that round. Instead their weights occasionally receive a shared random multiplier. Most such updates erase the group. A rare large increase erases opposing cells that would see too much of it. The multiplier law lets us control both the cost in erased mass and the upward variance by the drop in weighted conflicts. A counter at **each end** of the conflicts keeps track of the remaining effects of the groups.

The proof uses the [group construction and multiplier estimates](groups.md), [one-round calculations](estimates.md), [simultaneous concentration](concentration.md), [flow criterion](flow.md) and [completion lemma](completion.md). The rounds begin with all weights $1/k$. In the flow argument we use only the deterministic sharp flow estimate. The rectangle bound needed as its input is proved with the group multipliers in the concentration argument.

## 2. Parameters and state

Choose $0\lt\eta\lt1/30$ so small that
```math
 \frac{(1+\eta)^2}{C(1-\eta)}\lt1-5\eta.
```
Fix $0\lt\alpha\lt\eta^4/10^5$. Put
```math
\begin{aligned}
 r&=\log d,& R_0&=d/k,& R&=(1+\eta)R_0,& \mu&=d^{-\eta},
 \\ L&=r^8,& B&=\lceil8+100/\alpha\rceil,& U&=r^B,& K&=\lfloor\eta r/\log U\rfloor,
 \\ \theta&=r^{-100B},& \beta&=\theta r^5,& E&=\theta r^{-12},& p_t&=(1-\theta)^t .
\end{aligned}
```
Stop at the first $T$ with $p_T\le r^{-4}$. We have $p_T\ge r^{-4}/2$, $T=O(\theta^{-1}\log r)$ and $TE=o(p_T)$. All constants are fixed before $d$ tends to infinity. The number of boards need not be bounded in terms of $d$.

At the beginning of a round write $p=p_t$. Each remaining resource $s$ has a number $\pi_s$ starting at one. This will be its predicted survival factor, allowing for skipped proposals. Each positive cell $i$ has an integer counter $n_i$ starting at zero. With $s,t'$ its two resources, use the normalized weights
```math
 x_i=\frac{w_i}{\pi_s\pi_{t'}},\qquad u_{si}=\pi_s x_i.
```
Here $w_i$ is its original-scale weight. Zero weights stay zero and are omitted in all sums. Let $N(i)$ be the positive conflict neighbors of $i$. Write
```math
 H_i=\sum_{j\in N(i)}x_j,\quad
 W_s=\sum_{i\in s}u_{si},\quad
 Y_s=\sum_{i\in s}u_{si}H_i,\quad
 Q_s=\sum_{i\in s}u_{si}(H_i-R_0)_+^2 .
```
For bookkeeping use
```math
 J_s=\sum_{i\in s}u_{si}n_i,\qquad
 B_s=\sum_{i\in s}u_{si}\sum_{j\in N(i)}x_j(K+1-n_j).
```
Thus $J_s$ counts multiplications at the first endpoint, while $B_s$ measures remaining allowances at the second.

The hypotheses at each step are
```math
 p\le\pi_s\le2p,\quad 0\le n_i\le K,\quad
 x_i\le\mu,\quad H_i\le R,\quad W_s\le2,
\tag{1}
```
and the existence of a doubly stochastic matrix on each remaining board, with entries $D_i$ satisfying
```math
 D_i\le\frac{w_i}{p(1-\eta)}.
\tag{2}
```

These hold initially with uniform matrices. Indeed each cell has at most $d$ conflict neighbors.

## 3. A round

Use a maximal disjoint family $\mathcal S$ from [the group construction, §1](groups.md), with union $G$, for the current positive cells. Write $h_i(S)=\sum_{j\in S\cap N(i)}x_j$. Draw the independent group multipliers $Z_S$ of [§§2–3](groups.md), with update probability $\beta$. A cell in group $S$ gets factor $Z_S$, and an ungrouped cell gets factor one. Set the resulting factor to zero if any $S$ has $Z_S h_i(S)>R$. Call the final factor $M_i$. Write $b_i$ for the indicator that its own group was updated, zero for ungrouped cells. Use $n_i+b_i$ as the new counter.

Independently of the group changes, propose each positive cell with probability
```math
 q_i=\theta D_i\mathbf1_{\{i\notin G\}},\qquad
 q_s=\sum_{i\in s}q_i,\qquad
 P_i=\prod_{j\in N(i)}(1-q_j).
```
All draws use the pre-round data. The proposals do not test the new multipliers. A cell proposed now may be selected even if the group changes erase its weight for future rounds.

Accept each proposal for which no other proposal shares a resource or conflicts with it. Remove both resources of every accepted proposal. Set $\pi_s^+=\pi_s(1-q_s)$ on remaining resources and give a remaining cell the provisional new weight
```math
 w_i^*=w_i M_i\frac{\mathbf1_{\{\text{no proposal in }N(i)\}}}{P_i},
 \qquad x_i^*=\frac{w_i^*}{\pi_s^+\pi_{t'}^+}.
```
Let $`H_i^*`$ be the load in these weights on the remaining boards. Remove the weight of each cell whose new counter exceeds $K$, then of each other cell with $`H_i^*>R`$. Both tests use the same pre-deletion state. At a surviving resource $s$ let $k_s,\ell_s$ be the two respective masses removed, each measured with weights $`\pi_s^+x_i^*`$. The final weights are denoted by $w_i^+,x_i^+$.

Selections within a round form compatible partial matchings. An earlier accepted proposal kills every conflicting cell, even though rejected proposals can also kill cells. These deletions persist, so selections from all rounds are compatible.

## 4. Round bounds

For use in the estimates define
```math
 A_s=\sum_{i\in s\cap G}u_{si},\qquad
 I_s=\sum_{i\in s}u_{si}h_i(G),\qquad
 D_s'=\sum_{i\in s}u_{si}d_i,
 \qquad d_i=\beta\sum_{S\in\mathcal S}h_i(S)\psi(h_i(S)).
```
Here $`\psi(h)=\mathbb E[X\mathbf1_{\{hX>R\}}]`$ for the mean-one multiplier conditional on a group update. Thus $D_s'$ measures the expected loss of incident conflict weight from opposing group updates, before any other deletions.

**Round lemma.** Under (1)–(2), the random choices can be made so that at each surviving resource

```math
\begin{aligned}
 W_s^+&\le W_s+E,
 \\ W_s^+&\ge W_s-\alpha D_s'/R-k_s-\ell_s-E,
 \\ Y_s^+&\le Y_s-\tfrac12(D_s'+\beta r^{1/4} A_s)+E,
 \\ J_s^++(K+1)k_s&\le J_s+\beta A_s+E,
 \\ B_s^++\beta I_s&\le B_s+E,
 \\ Q_s^++(\eta R_0)^2\ell_s
 &\le Q_s+10\alpha R D_s'+c\theta(r^{7/4}+R^2 I_s)+E
\end{aligned}
\tag{3}
```
with a fixed $c$. Also, for every board, the sum of $1/(k\pi_s)$ over its remaining rows changes by at most $E$. For every rectangle $X$ of remaining rows and columns in that board, writing $h$ for the longer side,
```math
 w^+(X)\le w(X)+Eh.
\tag{4}
```

**Proof.** The [one-round calculations](estimates.md) bound the means of statistics that ignore survival of the resource being tested. The [concentration argument](concentration.md) enforces all inequalities together and restores the resources of rejected proposals. In particular the estimates do not assume that accepted proposals are independent.

## 5. Summing the bounds

Consider any successful prefix of rounds and any resource $s$ still present at its end. It was present throughout that prefix. All sums here run over that prefix, using the data from each round. Initially $W_s=1$, $Y_s\le R_0$, $B_s\le(K+1)R_0$, and $Q_s=J_s=0$. Nonnegativity and (3) give
```math
 \sum D_s'\le3R,\qquad
 \sum \beta A_s\le3R/r^{1/4},\qquad
 \sum \beta I_s\le(K+1)R_0+TE .
\tag{5}
```
In particular
```math
 \sum k_s\le\frac{3R/r^{1/4}+TE}{K+1}=o(1).
```

For the variance term,
```math
 \sum\theta(r^{7/4}+R^2 I_s)
 \le T\theta r^{7/4}+R^2 r^{-5}\big((K+1)R_0+TE\big)
 =o(r^2).
```
This is why we counted multiplications at the second endpoint as well. Hence
```math
 \sum\ell_s\le\frac{30\alpha R^2+o(r^2)}{(\eta R_0)^2}
 \le 40\alpha/\eta^2+o(1).
```
Together these estimates imply
```math
 1-\eta/10\le W_s\le1+TE.
\tag{6}
```

We also control the difference between $\pi_s$ and the nominal $p$. In any round, using (1)–(2) and $\pi_{t'}\le1$,
```math
 0\le\theta-q_s=\theta\sum_{i\in s\cap G}D_i
 \le \frac{2\theta A_s}{1-\eta}.
```
The sum is $O(r^{-5}R/r^{1/4})=o(1)$ by (5). Since each factor $1-q_s$ is at least $1-\theta$, taking logarithms shows uniformly at the end of every prefix
```math
 p\le\pi_s\le (1+o(1))p.
\tag{7}
```
Here and below $p$ at the end of a prefix refers to the new time. These estimates use only the hypotheses at the starts of the rounds in the prefix.

## 6. Weight growth and renewed feasibility

For a cell still positive at the end of the prefix, sum the logarithms of its growth factors. Its group multipliers cost at most $K\log U\le\eta r$. In each round (using that round's $p$), by (2) and (7),
```math
 \log(1/P_i)
 \le (1+o(1))\sum_{j\in N(i)}q_j
 \le \frac{1+\eta}{1-\eta}\theta p R.
```
The last bound holds for sufficiently large $d$ because $w_j\le (1+o(1))p^2 x_j$ and $H_i\le R$. Now $\sum_{t\lt T}\theta p_t\le1$. Thus
```math
 \log(k w_i)\le\eta r+\frac{1+\eta}{1-\eta}R
 \le (1-4\eta)r.
```
Since $p_T\ge r^{-4}/2$ and $k\ge Cd/r$, this gives $x_i\le d^{-\eta}$ with room to spare. Counter and load pruning preserve the other cell bounds in (1). The resource bounds follow from (6)–(7).

To restore (2), let $m$ be the current order of any board. The row estimate in the round lemma gives $\sum_s 1/(k\pi_s)=1+O(TE)$ over its rows, hence $m/k=(1+o(1))p$. For each resource, $w(s)\ge p W_s$. For any rectangle with sides $x,y$, iteration of (4) on these same surviving sets gives
```math
 w(X)\le xy/k+TE\max(x,y).
```
Apply the [flow criterion](flow.md) to $\widehat w=(k/m)w$. Its resource sums are at least $1-\eta/8$ and the additive coefficient in the rectangle upper bound is $TEk/m=o(1)$. For large $d$ it therefore dominates $1-\eta/2$ times a doubly stochastic matrix. Since $(m/k)(1-\eta/2)\ge p(1-\eta)$, this gives (2). The criterion also supplies
```math
 \widehat w(X)\ge\tfrac14\min(x,y)\qquad(x+y>m).
\tag{8}
```
This proves inductively that the rounds can continue to $T$.

## 7. Completion

At $T$, use $\widehat w$ with the order of each individual board. By (7),
```math
 \widehat w_i=(1+o(1))p_T x_i\le d^{-\eta/2}.
```
For each resource $s$, its total in these weights is at most two by (6)–(7), and every positive cell has neighbor sum at most $(1+o(1))p_T R$. Consequently
```math
 \sum_{i\in s}\widehat w_i\sum_{j\in N(i)}\widehat w_j
 =O(r^{-3})=o(1/\log d).
```
Together with (8) these are exactly the hypotheses of the [completion lemma](completion.md) with its parameter $A=3$. It gives a perfect matching of positive cells in every remaining board with no conflicts. Adjoining the previously accepted cells proves the theorem.
