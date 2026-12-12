# Simultaneous bounds for the packing rounds

This completes the [round lemma](PROOF.md) using the [one-round calculations](estimates.md). We use provisional retention to obtain concentration, then bound the change from restoring resources when a proposal is rejected. The round parameters are as in [§2 of the main proof](PROOF.md). Recall that $U=r^B$, $\theta=U^{-100}$, $E=\theta r^{-12}$ and $\mu=d^{-\eta}$. In particular $\mu$ is smaller than every fixed inverse power of $U$ as $d$ tends to infinity.

## 1. Oscillation bounds

Fix a board and a resource $s$ on it. In the provisional statistics, changing a single random coordinate can directly affect some first-endpoint terms $i\in s$ and some neighbor terms $j\in N(i)$. Use the sets of all possibly affected cells, independent of the outcomes. For any of the five statistics an upper bound on this change is
```math
 U^{10}\left(
 \sum_{i\in s\ \mathrm{affected}} u_{si}
 +\sum_{i\in s}u_{si}\sum_{j\in N(i)\ \mathrm{affected}} x_j
 \right).
\tag{1}
```
A cell is affected if its own multiplier, counter update, conflict survival factor or tested resource retention can change. The second sum covers the effects on a load even when the first factor is unchanged. To see (1), each multiplier is bounded by $U$, each proposal factor by two, each counter term by $K+1$, and a provisional or restored load by $2UR$. On this range $\Phi$ is $4UR$-Lipschitz. Bounding the changes of the first and second factors separately gives (1) for large $r$. The same bounds apply to any intermediate restoration of resources.

**Proposal flags.** Consider a flag at $z$ with $q_z>0$. It affects conflict survival on the fixed board at most once, at cost at most $\mu$ inside the parentheses. It tests the other resource of at most one $i\in s$, since retention of $s$ itself is ignored. Among second endpoints it affects through conflict survival a set of total $x$-weight at most $H_z\le R$. Through resource retention it affects second endpoints on its two resources, of total weight at most $4/p$ by (1) of the main proof. Every second endpoint has at most one partner on the fixed board, whose $u_{si}$ is at most $\mu$.

Let $c_z$ be the bound (1) for this flag. Thus $\max c_z\le U^{15}\mu$. Summing instead by affected cells gives
```math
 \sum_z q_z c_z\le U^{15}\theta .
\tag{2}
```
Indeed for each cell the sum of flag probabilities testing it is at most $5\theta R+2\theta$, and $W_s\le2$, $Y_s\le2R$. For the row statistic use $1/(k p(1-\theta))$ for a flag on the board and zero elsewhere. This satisfies the same bounds since $1/k\le\mu$ and the sum of proposal probabilities on the board is at most $k\theta$.

**Group draws.** A draw at $S$ can affect members of $S$ and cells $a$ with $h_a(S)\ge R/U$. The group is in a single neighborhood and has $x(S)\le R$. On any fixed board at most one cell belongs to $S$ and the sum of $h_a(S)$ over that board is at most $x(S)$ by the matching property. Thus at most $1+U$ first endpoints can be affected. For the second endpoints use the bound on the entire affected set
```math
 \sum_{a:\ h_a(S)\ge R/U}x_a
 \le\frac U R\sum_{j\in S}x_j H_j\le UR .
```
As before each second endpoint has at most one partner on the fixed board. The group oscillation bounds $c_S$ in (1) therefore satisfy
```math
 \max c_S\le U^{15}\mu,\qquad \sum_S c_S\le U^{15}.
\tag{3}
```
The second assertion follows since a cell can be affected by at most $1+U$ groups, using $\sum_S h_a(S)\le R$. Group draws do not affect the row statistic.

Expose the independent variables one by one. For a flag the difference of the conditional expectations is $(X_z-q_z)$ times a predictable coefficient of absolute value at most $c_z$. For a group coordinate it has absolute value at most $c_S$. Thus the differences are bounded by $U^{15}\mu$ and the sum of conditional variances is at most
```math
 \sum_z q_z c_z^2+\sum_S c_S^2\le 2U^{30}\mu .
```
Freedman's martingale inequality gives a deviation at most $E/20$ in either direction except with probability smaller than every inverse power of $d$. Indeed the exponent is at least $1/(\mu U^{O(1)})$.

## 2. Restoring rejected proposals

A provisionally omitted resource that actually survives has at least one rejected proposal. For a provisional statistic give each flag $z$ a charge $a_z$ from the **retention part only** of (1), or the row-statistic bound above. Changes in proposals are not being reversed. Only the retention tests change. The absolute effect of restoring all such resources is at most
```math
 V=\sum_{z\ \mathrm{rejected}}a_z,
 \quad A=\max a_z\le U^{15}\mu,\qquad S_0=\sum_z q_z a_z\le U^{15}\theta .
```
Each affected resource can be charged to a rejected proposal on it. If both resources of the same cell are restored, changing their product is also covered by (1).

Write $z\approx y$ when the cells are distinct and share a resource or conflict. For every positive-probability flag,
```math
 \sum_{y\approx z}q_y\le\lambda:=2\theta+5\theta R.
```
Split the indices by independent fair coins into red and blue, independently of the flags. Let $`V_*`$ count only the red proposals in $V$ having some proposed blue neighbor under $\approx$. Given the flags, each rejected proposal has a particular rejecting witness. The chance of a red proposal and blue witness is $1/4$. Hence $`\mathbb E[V_*\mid X]\ge V/4`$ and $`0\le V_*\le V`$. For $V>0$ this gives conditional probability at least $1/7$ of $`V_*\ge V/8`$.

For a fixed split, expose the blue flags. The conditional mean of $`V_*`$ is bounded by
```math
 \sum_{y\ \mathrm{blue}}X_y
 \sum_{z\ \mathrm{red},\ z\approx y}a_z q_z.
```
This sum of independent terms has mean at most $\lambda S_0$ and each nonzero term is at most $A\lambda$. Bernstein's inequality bounds it by $\lambda S_0+E/1000$ except with probability smaller than every inverse power of $d$. Given such an exposure, $`V_*`$ is a sum of independent red flags with coefficients at most $A$, and a second Bernstein bound gives $`V_*\le\lambda S_0+2E/1000`$ with the same confidence. In each case the variance is at most the maximum coefficient times the corresponding mean, giving an exponent at least $1/(\mu U^{O(1)})$. The bounds are uniform over the split and $\lambda S_0=o(E)$. The conditional probability estimate thus gives $V\le E/20$ with superpolynomial confidence.

## 3. Rectangles

For an old board omit all opposing group tests and resource deletions, and consider the upper weights
```math
 \widetilde w_i=w_i Z(i) C_i.
```
They dominate the next weights on surviving sets. Within the board these variables are independent. No group has two members there, and no external proposal flag tests two cells there. The omitted group tests need not be independent. Each upper weight has mean $w_i$ and is at most $2U\mu$. On a rectangle $X$ with longer side $h$ their total mean is at most $2h$ since $w_i\le u_{si}$ for either resource $s$. Thus their total variance is at most $4U\mu h$. Bernstein bounds the probability of exceeding $w(X)+Eh$ by
```math
 \exp\left(-\frac{E^2 h}{8U\mu+4U\mu E/3}\right).
```
There are at most $(h+1)^2 k^{2h}$ rectangles of that size. Since $\log k=O(r)$, summing gives a failure probability smaller than every inverse power of $d$ per board, proving the required uniformity in (4) of the main proof.

## 4. Local lemma and pruning

Use one bad event per board for any failure just bounded. There are at most $2k$ tested resources at a board. Every proposal or rejection needed for a test is within board distance two, since rejection is determined from proposals. For group tests, each neighbor of a first endpoint may need the multiplier at one of its own conflict neighbors. A group may be assigned to its chosen center, one more step away. Hence all independent coordinates used are based within distance three of the board. The groups are fixed before the round, so the manner of choosing a maximal family creates no extra probabilistic dependence. Events at distance greater than six use disjoint coordinates. Since a board has at most $d^3$ adjacent boards, the dependency degree is $O(d^{18})$. The symmetric Lovász local lemma gives an outcome avoiding all bad events.

On a surviving resource the restored statistics equal those with the pre-pruning weights $`x_i^*`$ and new counters. The expectation errors, deviations and restorations together use less than $E$ for large $d$. Counter pruning and load pruning remove exactly $k_s+\ell_s$ from the mass and cannot increase any of the other four nonnegative statistics. In particular a cell removed for its counter contributes $(K+1)$ times its mass to the counter sum. A cell removed for its load contributes at least $(R-R_0)^2=(\eta R_0)^2$ times its mass to the squared excess sum. All surviving loads can only decrease under the deletions. This gives (3) of the main proof and finishes the round lemma.
