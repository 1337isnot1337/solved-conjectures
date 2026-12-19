# Simultaneous control on rows, columns and rectangles

This finishes the [step lemma](PROOF.md). We use the [provisional tests](drift.md) and the [support bounds](adjustment.md). All choices of matrices and of adjustments are fixed given the old state. The random inputs are independent Bernoulli flags.

## 1. Influence of a flag

Test $W_s^\circ$ and $F_s^\circ+b(W_s-W_s^\circ)$ at an old resource $s$. A cell in the sum at $s$ is called a first endpoint. A conflict neighbor of such a cell is a second endpoint. A flag affects a cell if it enters the multiplier, the no-proposal conflict test or a resource indicator used for that endpoint. The resource $s$ itself is never tested for a first endpoint.

For each flag $z$ of probability $p_z$ take as an oscillation bound
```math
 c_z=L\left(\sum_{i\in s\ \mathrm{affected}}p x_i+
 \sum_{i\in s}p x_i\sum_{j\sim i\ \mathrm{affected}}x_j\right)
\tag{1}
```
with a common $L=d^{o(1)}$. Indeed $P_i\ge1-\tau\Lambda$, each updated normalized weight is bounded by $8U x_i$ and a load by $8U\Lambda$. The derivative of $g$ is bounded by $O(\log d)$ in this range, even at arbitrarily small entries. Taking the change at each endpoint of a product separately gives (1), for example with $L=(100U(1+\Lambda))^5$. This bound also applies when changing provisional resource indicators to actual ones in any order. In that application affected cells are those whose tested indicators can change.

We claim
```math
 \max_z c_z\le\mu d^{o(1)},\qquad
 \sum_z p_z c_z\le\theta d^{o(1)}.
\tag{2}
```

* A proposal flag can enter at most one conflict test on the board of $s$ and at most one test of the other resource for $i\in s$. Among second endpoints it can affect conflict tests on total $x$-weight at most $\Lambda$. It can affect resource indicators on weight at most $4/p$ since $W_s\le2$ at each resource. Each second endpoint has at most one partner on the fixed board and that partner has weight at most $\mu$. This proves the maximum bound for proposals.
* An adjustment flag enters at most $P$ first endpoints and touches total $x$-weight at most $P$ among all second endpoints by (1) of the adjustment lemma. Again each second endpoint has at most one partner on the fixed board. This proves the maximum bound for adjustments. A bound on just the number touched in each individual board would not give this argument for the second endpoints.
* For the sum bound, count by affected cell. The probabilities of flags entering any one cell sum to at most $2\theta+\tau S_i+\tau\Lambda^4$ for that cell $i$. Use $W_s\le2$ and $Y_s\le2\Lambda$ in (1).

For the provisional order statistic, give proposal flags on the board bound $1/(kp')$, where $p'=p(1-\theta)$, and all other flags bound zero. The probability sum over the board is at most $k\theta$ and $1/k\le\mu$, so (2) holds here too.

Expose the independent flags successively. Each difference in the Doob martingale is the centered flag times a predictable coefficient bounded by $c_z$ in absolute value. The sum of the conditional variances is bounded by
```math
 \sum_z p_z c_z^2\le\theta\mu d^{o(1)}.
```
By Freedman's inequality, the probability of deviation more than $E/10$ in either direction is at most $2\exp(-d^{1/2})$ for large $d$. Indeed $E^2/(\theta\mu)=d^{7/10}$ and $E/\mu=d^{57/80}$.

## 2. Restorations

A resource provisionally deleted but actually retained has a rejected proposal. For each proposal flag $z$ let $a_z$ be (1) using only the resource indicators on the two resources at $z$, or use the order-statistic bound above. The change to a statistic from restoring all these resources is at most
```math
 V=\sum_{z\ \mathrm{rejected}}a_z,\qquad
 A=\max_z a_z\le\mu d^{o(1)},\qquad
 S=\sum_z q_z a_z\le\theta d^{o(1)}.
```
Indeed assign each restored resource to a rejected proposal on it and change all indicators assigned to one proposal at once. Conflict indicators stay as they were.

We detail the two-color estimate for this sum. Write $y\approx z$ for distinct cells competing in a resource or conflict. Then $\sum_{y\approx z}q_y\le\lambda=2\theta+\tau\Lambda$. Independently color the indices red or blue with equal probabilities. Let $V'$ count just proposed red cells with a proposed blue competitor, with their charges. Conditional on all proposals, each rejected cell has a particular witness, so $\mathbb E[V'\mid\text{proposals}]\ge V/4$ and $0\le V'\le V$. If $V>0$ this gives conditional probability at least $1/7$ of $V'\ge V/8$.

For any fixed split first expose the blue proposals. The conditional mean of $V'$ is at most
```math
 \sum_{y\ \mathrm{blue}}\mathbf1_{\{y\ \mathrm{proposed}\}}
       \sum_{z\ \mathrm{red},\ z\approx y}q_z a_z.
```
This independent sum has mean at most $\lambda S=o(E)$ and summands at most $A\lambda$. Bernstein's inequality bounds it by $E/1000$ except with probability at most $\exp(-d^{1/2})$. Given this bound, $V'$ is an independent red sum with mean at most $E/1000$ and terms at most $A$. A second Bernstein bound gives $V'\le E/500$ except with the same failure probability. In both applications the variance is bounded by the maximum summand times the mean and $E/A\ge d^{57/80-o(1)}$ when $A>0$. The zero case is trivial. The estimates are uniform in the split. The preceding conditional lower bound therefore gives $V\le E/10$ except with probability at most $14\exp(-d^{1/2})$.

## 3. All rectangles

On an old board take any rectangle $X$ with longer side $h\ge1$. Before any resource deletions the sum of $w_iM_i C_i$ there has mean at most $w(X)$ by independence of the two kinds of flags and (3) of the adjustment lemma. Also $w(X)\le2h$ by the resource bounds.

Each flag can enter at most $P$ terms, by the adjustment support condition for that board and the matching condition for proposal flags. A bound for its oscillation is $8U$ times the sum of the affected $w_i$. Thus the maximum bound is at most $\mu d^{o(1)}$. The probability-weighted sum of the bounds is at most $h\theta d^{o(1)}$ by counting again at each affected cell. The same martingale argument, now with threshold $Eh$, gives failure probability at most $\exp(-h d^{1/2})$. There are at most $(h+1)^2 k^{2h}$ such rectangles for each $h$. Summing shows a probability at most $\exp(-d^{1/3})$ of any failure on that board, for large $d$. Resource deletion and pruning can only reduce these upper sums.

## 4. Simultaneity and pruning

Use one failure event per board, taking the union of all the deviations and restorations bounded above. Its probability is at most $\exp(-d^{1/4})$ for large $d$, since a board has at most $2k$ resources. The auxiliary red-blue coloring is used only to prove a tail bound. The failure events themselves use just the step flags.

Locate each proposal at its board and each adjustment flag at the board of a center witnessing its support radius $R$ in the conflict graph. A board tests its own cells and their neighbors. Rejections for resource indicators depend only on flags at the same board as the proposal and adjacent boards. Thus all required inputs are within board distance $R+2$ of the tested board. Dependence degree is at most $(1+d^3)^{2(R+2)+1}$, with $R=O(\log\log d)$. The symmetric Lovász local lemma therefore gives a simultaneous outcome.

At any surviving resource, restoring the provisional indicators gives the actual statistics before pruning. The [expectation estimates](drift.md), deviations and restorations together use less than $E$ of error. Every positive cell pruned for load contributes more than $\Lambda$ times its new mass to the conflict term of its own resource. A cell pruned for normalized weight $x>\mu$ contributes at least
```math
 \frac{g(x)}{x}\ge \log(k\mu)-1\ge\Lambda/8=b
```
times its new mass to the entropy term. Both tests use the state before pruning. Thus the drop in $F_s$ pays at least $b$ times the loss in $W_s$, counting each removed cell once. All remaining loads can only decrease. This finishes (2)–(4) of the [step lemma](PROOF.md).
