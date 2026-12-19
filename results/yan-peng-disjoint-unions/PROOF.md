# Disjoint unions of Lagrangian-perfect hypergraphs

[Overview](README.md) · [Source and audit](AUDIT.md) · [Finite checks](check.py)

## 1. The result and a stronger splitting statement

For real $`s\ge r-1`$ write

```math
d_s=\prod_{j=0}^{r-1}(1-j/s),\qquad C=\binom r2 .
```

For a finite simple $`r`$-uniform hypergraph $`J`$ put

```math
P(J)=\max_x r!\sum_{e\in J}\prod_{i\in e}x_i,
```

with the maximum over probability vectors on its vertices. This is the largest probability that an ordered sample of $`r`$ independent draws forms an edge. The Lagrangian density $`\pi_\lambda(F)`$ is the supremum of $`P(J)`$ over $`F`$-free hosts. Copies are injective on the entire vertex set, including isolated vertices. A pattern on $`t`$ vertices is **Lagrangian-perfect** if this density equals $`d_{t-1}`$. The complete host on $`t-1`$ vertices already gives that lower bound by uniform weights.

**Theorem 1 (Yan and Peng's disjoint-union conjecture).** For each fixed $`r\ge3`$, the disjoint union of two Lagrangian-perfect $`r`$-graphs of orders $`a,b\ge r`$ is Lagrangian-perfect whenever $`a+b`$ is sufficiently large in terms of $`r`$.

This proves [Conjecture 1.5(2) of arXiv:1810.13077v1](https://arxiv.org/pdf/1810.13077v1#page=4), restated as [Conjecture 1.6 of arXiv:2209.13250v1](https://arxiv.org/pdf/2209.13250v1#page=4). Those statements assume that both orders are sufficiently large. We allow one to stay bounded. [Section 7](#7-a-small-component-of-arbitrary-structure) also treats a small constituent of arbitrary structure.

**Theorem 2 (splitting).** Fix $`r\ge3`$. Let $`a,b\ge r`$ be integers with $`N=a+b-1`$ sufficiently large in terms of $`r`$. Let $`J`$ be any finite $`r`$-graph with $`P(J)\ge d_N`$. Take any maximizing probability vector. Unless it is uniform on an $`N`$-vertex clique, its support contains disjoint sets $`A,B`$ with

```math
P(J[A])>d_{a-1},\qquad P(J[B])>d_{b-1}.
\qquad (1)
```

**Deduction.** If the patterns have orders $`a,b`$ and $`P(J)>d_N`$, the exception is impossible. Perfection forces the respective copies inside $`A,B`$. Thus the upper bound for the disjoint union equals the clique lower bound. Moreover a host avoiding the union and attaining equality has every maximizing vector uniform on an $`N`$-clique. $`\square`$

Suppose Theorem 2 fails along a sequence with $`a\le b`$ and $`N\to\infty`$. Take the given maximizing vector $`x`$, dropping its zero coordinates. Put

```math
p=a/N,\qquad q=1-p=(b-1)/N .
```

In particular $`q\ge1/3`$ eventually. The thresholds correspond to sizes $`pN-1`$ and $`qN`$. This difference of one will pay for rounding a last shared vertex. The estimates below are uniform in the support size.

## 2. The contribution of missing edges

Use weights $`w_i=N x_i`$. The probability of an edge given that the first draw is $`i`$ equals $`P=P(J)`$ for every support point $`i`$. Indeed the partial derivative of the objective there is $`r`$ times the conditional probability. All these derivatives are equal by variations within the support, and averaging the conditional probabilities gives $`P`$. Since the second draw cannot be $`i`$ on success,

```math
w_i\le N(1-P)\le C+O_r(1/N).
```

For a set $`X`$ of support points write

```math
s_X=\sum_{i\in X}w_i,\quad m_i=w_i(1-w_i),\quad
M_X=\sum_{i\in X}m_i,\quad U_X=\sum_{i\in X}|m_i|.
```

Drop the subscript for the whole support, so $`M=N-\sum_i w_i^2`$. Give each missing $`r`$-set $`e`$ weight

```math
\ell_e=\frac{r!}{C N^{r-2}}\prod_{i\in e}w_i .
```

Let $`Q_X`$ be their total weight inside $`X`$, $`Q`$ the whole sum, and $`D_i=\sum_{e\ni i}\ell_e`$. Define the scaled excess

```math
G=\frac{N^2}{C}(P-d_N)\ge0.
```

We will show

```math
\begin{aligned}
&0\lt M\le N,\qquad U=O_r(M),\qquad
(w_i-1)_+=O_r(M/N),
\\ &G=M-Q+O_r(M/N),\qquad D_i=O_r(w_i),
\\ &D_i=2m_i+\frac{w_i}{N}\big((r-2)M-rG\big)
+O_r\!\left(\frac{|m_i|}{N}+\frac{w_i M}{N^2}\right).
\end{aligned}
\qquad (2)
```

Here $`z_+=\max(z,0)`$. Keeping the errors proportional to $`M`$ matters even when $`M`$ tends to zero.

For $`s=s_X`$ large, the probability that independent draws from the weights normalized on $`X`$ are all distinct is

```math
d_s+C M_X/s^2+O_r(U_X/s^3).
\qquad (3)
```

To see this, expand by inclusion-exclusion over the equalities between pairs of draws. Each term identifies the draws in the components of a graph on $`r`$ indices. A component of size $`j`$ contributes

```math
s^{1-j}\left(\sum_{i\in X} w_i^j/s\right).
```

The factor in parentheses is one for a singleton and $`1+O_r(U_X/s)`$ in general, since the weights are bounded. Replacing each parenthesis by one gives $`d_s`$ by the uniform calculation for integer $`s`$ and then the polynomial identity in $`1/s`$. The single-pair terms give the indicated correction exactly. Every other nonconstant term has at least two powers of $`1/s`$.

For draws from the full distribution with the first fixed at $`i`$, write $`L_i`$ for the probability of distinctness. The component containing that draw has factor $`w_i^{j-1}/N^{j-1}`$ instead. Separating pairs incident to the first index gives

```math
L_i=d_N+\frac{(r-1)(1-w_i)}{N}
+\binom{r-1}2\frac{M}{N^2}
+O_r\!\left(\frac{|1-w_i|}{N^2}+\frac{U}{N^3}\right).
\qquad (4)
```

Since $`L_i\ge P\ge d_N`$, for $`w_i>1`$ we can absorb the term involving $`|1-w_i|/N^2`$ to get

```math
(w_i-1)_+=O_r(M_+/N+U/N^2).
```

Consequently $`U=M+2\sum_i w_i(w_i-1)_+\le M+O_r(M_++U/N)`$. If $`M\le0`$, this forces $`U=0`$. All the positive weights would then be one, and $`P\ge d_N`$ forces the entire $`N`$-clique, the excluded case. Hence $`M>0`$ and $`U=O_r(M)`$. Formula (3) on the whole support now gives the estimate on $`G`$ by subtracting the missing-set probability $`C Q/N^2`$. Finally

```math
D_i=\frac{r N w_i}{C}(L_i-P).
```

Using (4) and $`0\le G\le M+O_r(M/N)`$ proves all of (2).

For later use let $`P_X`$ be the edge probability using the weights normalized on $`X`$. If $`s=s_X`$ and a comparison parameter $`u`$ are large with ratio bounded above and below away from zero, put $`\Delta_X(u)=s^2(P_X-d_u)/C`$. Then

```math
\Delta_X(u)=\frac{s}{u}(s-u)+M_X
-\left(\frac Ns\right)^{r-2}Q_X
+O\!\left(\frac{|s-u|}{u}+\frac{U_X}{s}\right).
\qquad (5)
```

Indeed the missing-set term is exact. Use (3) and note that $`d_s-1+C/s`$ has derivative $`O_r(1/s^3)`$. The implied constant in (5) may also depend on the ratio bounds. We will keep track of the remainder from (3) more precisely when deleting a small set.

## 3. Two rounding arguments

We use the following elementary facts about rounding a vector of fractions $`z_i\in[0,1]`$.

**Random rounding.** For given positive costs $`c_i`$, round to indicators of a set $`A`$ with the original marginals, keeping the sum $`\sum c_i z_i`$ within $`\max_i c_i`$ of its initial value. In the case of unit costs and an integral initial sum, keep it exactly. The probability that a specified set lies in $`A`$ is at most the product of its initial fractions. The analogous bound holds in the complement $`B`$.

Indeed, move two fractional coordinates in opposite directions, preserving their weighted sum. Choose one of the two endpoints of the feasible segment with probabilities giving the old point as the mean. Repeat until at most one fraction remains and round that one with its own probabilities. Each coordinate is a martingale. Each square-free monomial in the coordinates, or in their complements, has nonpositive second derivative on every such segment, so its expectation cannot increase.

For a linear statistic with coefficients $`b_i`$, the variance of the resulting sum is at most

```math
2\sum_i b_i^2 z_i(1-z_i)
\qquad (6)
```

with the initial fractions on the right. Indeed along each step the squared increment is at most twice the sum of the two squared coordinate increments times their respective squared coefficients. The expectations of squared martingale increments sum to the variance, and each final indicator has variance $`z_i(1-z_i)`$.

For the polynomial $`Q(z)=\sum_e\ell_e\prod_{i\in e}z_i`$ the probability of an increase of at least $`h>0`$ from initial to final value is at most

```math
\frac{2}{h^2}\sum_i D_i^2 z_i(1-z_i).
\qquad (7)
```

The same holds for $`Q(1-z)`$. In fact the conditional mean increments are nonpositive. Subtract them at each step to obtain martingale differences, whose sum dominates the actual increase. Each conditional variance is bounded by the conditional second moment of the original increment. The absolute change from a single coordinate is at most $`D_i`$ times the absolute size of that coordinate change. As in (6), sum the resulting second moment bounds and apply Chebyshev's inequality. All these procedures terminate within the number of coordinates.

**Deterministic rounding.** Put

```math
g_i=w_i+m_i=2w_i-w_i^2\le1,\qquad
S_\alpha(z)=\sum_i g_i z_i-\alpha^{2-r}Q(z)
\quad(\alpha>0).
```

Starting with fractions $`z`$ and $`1-z`$, there are disjoint sets $`A,B`$ with

```math
S_p(\mathbf1_A)\ge S_p(z)-1,\qquad
S_q(\mathbf1_B)\ge S_q(1-z).
\qquad (8)
```

To see this, allow two vectors $`x',y'`$ with nonnegative entries and $`x'_i+y'_i\le1`$. Keep both scores at least at their starting values. Among feasible choices minimize the number of coordinates positive on both sides. At a shared coordinate both own-score derivatives must be positive, since otherwise dropping that entry completely on the corresponding side preserves feasibility by affinity in that coordinate. We can thus arrange equality in the sum constraint at every shared coordinate by allocating slack to one side at a time. The number shared remains minimal throughout.

If two coordinates are shared, move their first-side fractions in opposite directions and their second-side fractions by the opposite increments. Choose the ratio of the two changes to make the first score's directional derivative zero. This is possible since both its derivatives are positive. Choose the sign to make the second score's directional derivative nonnegative. Both scores are convex along this line, since the mixed coefficient from each subtracted monomial is nonpositive. Moving to an endpoint preserves the bounds and reduces the number shared, a contradiction. Round any coordinates belonging to just one side to an endpoint maximizing their side's score, one at a time. If a shared coordinate remains, remove it from the first side, losing at most one since the slope is at most $`g_i\le1`$. Round its second-side value to a maximizing endpoint. This proves (8), with unused vertices permitted.

## 4. When the expected gain grows

Pass to subsequences so that $`p`$ converges and $`pM`$ is either bounded or tends to infinity. First suppose $`pM\to\infty`$. In particular $`a=pN\to\infty`$ since $`M\le N`$. Use random rounding from the constant fractions $`p`$ with costs $`w_i`$. For either side $`X=A,B`$ put $`\alpha=p,q`$ respectively. Then

```math
s_X=\alpha N+O_r(1),\qquad M_X=\alpha M+o(pM)
```

with probability tending to one by (6), since $`\sum m_i^2=O_r(U)=O_r(M)`$. Here and below a high probability estimate with a little-oh error may use a deterministic error bound of that order.

For a side whose $`\alpha`$ has a positive limit, (7) implies

```math
Q_X\le\alpha^r Q+o(pM)
```

with probability tending to one. Indeed $`\sum D_i^2=O_r(M)`$ by (2) and $`\sum_i D_i=rQ`$. For example take $`h=(pM)^{3/4}`$ in (6) and (7) as the deviation threshold. Thus

```math
(N/s_X)^{r-2}Q_X\le \alpha^2 M+o(pM)
\qquad (9)
```

using (2) and $`M/N=o(pM)`$. If $`p\to0`$, on side $`A`$ we instead use $`\mathbb E Q_A\le p^r Q`$. Since $`s_A=pN+O_r(1)`$ and $`pN=a\to\infty`$, the expected left side of (9) is $`O_r(p^2 M)=o(pM)`$. Markov's inequality again gives (9) with probability tending to one.

Use (5) at $`u=a-1`$ on side $`A`$, $`u=b-1`$ on side $`B`$. In each case $`s_X-u=O_r(1)`$, and $`U_X=O_r(s_X)`$. Thus simultaneously

```math
\Delta_X(u)\ge \alpha(1-\alpha)M-o(pM)
=pqM-o(pM)>0
```

for a suitable outcome. This gives (1).

## 5. Bounded gain and comparable orders

Next let $`pM`$ be bounded and $`p`$ have positive limit. Then $`M=O(1)`$ but it might be arbitrarily small. At the two constant vectors of fractions $`\alpha=p,q`$ the initial scores are

```math
\alpha(N+M)-\alpha^2 Q
\ge \alpha N+pqM-O_r(M/N).
```

By (8), with the same $`u`$ as in Section 4, there are disjoint sets on which

```math
s_X+M_X-\alpha^{2-r}Q_X
\ge u+pqM-O_r(M/N).
\qquad (10)
```

In particular $`s_X\ge u-O_r(M)`$, since $`|M_X|\le U=O_r(M)`$. Both masses are comparable to $`N`$.

If $`s_X-u`$ is greater than a sufficiently large constant times $`M`$, (5) gives $`\Delta_X(u)>0`$ directly. Indeed the two middle terms have absolute values $`O(M)`$ and the coefficient of $`s_X-u`$ is bounded below by a positive constant. Otherwise $`|s_X-u|=O(M)`$, so $`|s_X-\alpha N|=O(1)`$. Substituting (10) into (5), using $`(s_X/u)(s_X-u)\ge s_X-u`$ and $`Q_X=O_r(M)`$, gives

```math
\Delta_X(u)\ge pqM-O(M/N)>0.
```

The error is relative also when $`M\to0`$. This proves (1) in the second case.

## 6. Bounded gain and very unequal orders

It remains to handle $`p\to0`$ and $`pM=O(1)`$. This includes bounded $`a`$. To ensure positive gain in the complement we sample using

```math
v_i=\max(0,w_i(2-w_i)),\quad
Z=\sum_i v_i,\quad z_i=\frac{a v_i}{Z}.
```

Here $`N+M\le Z\le2N`$, since the sum before taking positive parts is $`N+M`$ and $`v_i\le2w_i`$. The fractions $`z_i`$ sum to $`a`$ and satisfy $`z_i\le p`$ and $`z_i\le2p w_i`$. Use random rounding with **unit costs** to get a set $`A`$ of exactly $`a`$ vertices. Let $`B`$ be its complement.

### The small set

Use **uniform weights** on $`A`$. Call $`A`$ good if its edge probability with these weights exceeds $`d_{a-1}`$. We claim that uniformly for every $`i`$ with $`z_i>0`$,

```math
\Pr(A\text{ is bad}\mid i\in A)=o(1).
\qquad (11)
```

Indeed under this conditioning the probability of including any given set of other vertices is at most the product of their fractions, by the inclusion bound of Section 3 divided by $`z_i`$. The expected number of missing sets in $`A`$ is therefore bounded under the conditioning by

```math
(2p)^r\sum_e\prod_{j\in e} w_j
+(2p)^{r-1}\sum_{e\ni i}\prod_{j\in e\setminus\{i\}}w_j
=O_r\big(a^{r-2}(p^2 M+p)\big).
```

The two estimates use $`Q=O_r(M)`$ and $`D_i=O_r(w_i)`$, respectively. For badness at least $`a^r(d_a-d_{a-1})/r!`$ missing sets are necessary. This is at least a positive constant times $`a^{r-2}`$ for all $`a\ge r`$, by strict increase and the asymptotic $`d_a-d_{a-1}\sim C/a^2`$. Since $`p^2 M+p\to0`$, Markov's inequality proves (11).

### The large set

The following calculation holds for **any** $`A`$ of cardinality $`a`$ when $`p\to0`$, without a bound on $`pM`$. Put

```math
T=\sum_{i\in A}(1-w_i),\qquad
R=\sum_e\ell_e\binom{|e\cap A|}2 .
```

Thus $`s_A=a-T=O_r(a)`$ and $`s_B=b-1+T`$. We claim

```math
\Delta_B(b-1)
\ge \sum_{i\in A}(1-w_i^2)-R
-O_r\!\left(p^2 M+\frac{U_A+|T|}{N}\right).
\qquad (12)
```

First, to make the estimate uniform even at bounded $`a`$, let $`E_X`$ denote the exact remainder in (3) multiplied by $`s_X^2/C`$, and $`E`$ its value for the whole support. Then

```math
G=M-Q+E,\qquad E=O_r(M/N),\qquad
E_B-E=O_r\big(U_A/N+pM/N\big).
\qquad (13)
```

Indeed for excess $`h\ge2`$ in the inclusion-exclusion expansion, meaning $`r`$ minus the number of components, the scaled remainder term is a constant times

```math
s_X^{2-h}\left(\prod_j (1+u_j(X)/s_X)-1\right),
\quad u_j(X)=\sum_{i\in X}(w_i^j-w_i),
```

where the product runs over the component sizes with repetitions. Each $`u_j`$ is $`O_r(M)`$ on both sets by (2) and changes by $`O_r(U_A)`$. The two masses are comparable to $`N`$ and differ by $`O_r(pN)`$. Hence each normalized entry changes by $`O_r(U_A/N+pM/N)`$. The product minus one is $`O_r(M/N)`$ and the prefactor changes by $`O_r(p)`$. This gives (13).

Inclusion-exclusion gives $`Q_B\le Q-\sum_{i\in A}D_i+R`$. The factor $`(N/s_B)^{r-2}`$ equals $`1+(r-2)s_A/N+O_r(p^2)`$. Use the inclusion-exclusion bound in the constant term and just $`Q_B\le Q`$ in the rest. Use (5) with its $`U_B/s_B`$ error replaced by the actual $`E_B`$. Dropping the nonnegative square $`T^2/(b-1)`$ gives

```math
\begin{aligned}
\Delta_B(b-1)\ge {}&
T+M-M_A-Q+E_B+\sum_{i\in A}D_i-R
-(r-2)\frac{s_A}{N}Q
\\ &-O_r\!\left(p^2 M+\frac{|T|}{N}\right).
\end{aligned}
```

Sum the last identity of (2) over $`A`$. Its errors sum to $`O_r(U_A/N+pM/N)`$. Substituting this and (13), the main terms become

```math
T+M_A-R+(1-2s_A/N)G .
```

Here the term $`-(r-2)(s_A/N)E`$ costs $`O_r(pM/N)`$, absorbed by $`O_r(p^2 M)`$. In particular the first-order correction from the smaller normalizing mass in $`B`$ is paid for by the missing sets through $`A`$. The term with $`G`$ is nonnegative since $`p\to0`$. Also $`T+M_A=\sum_{i\in A}(1-w_i^2)`$, which proves (12).

### Retaining a positive gain on good outcomes

The sampling weights were chosen for the identity

```math
w_i(2-w_i)(1-w_i^2)=2m_i+m_i^2 .
```

It follows that $`v_i(1-w_i^2)\ge2m_i`$, also when $`w_i>2`$ since then $`m_i<0`$. Thus the expectation of the first term on the right of (12) is at least $`2aM/Z\ge pM`$. Also

```math
\sum_i z_i\big(|1-w_i^2|+|1-w_i|+|m_i|\big)
=O_r(pU)=O_r(pM).
```

By (11) the loss in the first expectation when restricting it to good outcomes is at most $`o(pM)`$, even if bad outcomes are correlated with large summands. The last display also bounds $`\mathbb E(|T|+U_A)`$. The two-point inclusion bound gives $`\mathbb E R\le C p^2 Q=O_r(p^2 M)`$.

Integrating (12) on the good event therefore gives

```math
\mathbb E\big[\mathbf1_{\{A\text{ good}\}}\Delta_B(b-1)\big]
\ge pM-o(pM)>0 .
```

Some outcome gives both inequalities of (1). The three cases exhaust the possibilities after passage to subsequences, proving Theorem 2 and hence Theorem 1. $`\square`$

## 7. A small component of arbitrary structure

**Corollary.** For each fixed $`r\ge3`$ there are $`\epsilon>0`$ and $`b_0`$ with the following property. Let $`H`$ be any Lagrangian-perfect $`r`$-graph on $`b\ge b_0`$ vertices and $`F`$ any $`r`$-graph on $`a\ge1`$ vertices with

```math
a\le\epsilon b,\qquad \max_{v\in F}\deg_F(v)\le\epsilon b .
```

Then $`F\sqcup H`$ is Lagrangian-perfect. In particular the smaller constituent can be any fixed pattern, including an imperfect one.

**Proof.** If false we could take a sequence of counterexamples with $`b\to\infty`$, $`a=o(b)`$ and maximum degree $`o(b)`$. Use a host avoiding the union with $`P>d_N`$, $`N=a+b-1`$, and a maximizing vector. We have $`p=a/N\to0`$ and (2), (12) hold. Use $`v_i,Z`$ from Section 6. At each position of $`F`$ draw a support point independently with probabilities $`y_i=v_i/Z\le 2w_i/N`$. Forbid equality at any two positions and a distinct missing set on any edge.

Each forbidden event has probability $`O_r(1/N)`$, even with a specified value fixed at any one of its positions. For equality use the maximum atom bound. For an edge use $`Q=O_r(N)`$ and $`D_i=O_r(w_i)`$ as in the proof of (11). At any position the number of incident events is at most $`a+\max\deg_F=o(N)`$.

We include the elementary local lemma argument to keep track of the distribution. Conditioning on avoidance of any subfamily of other events increases the probability of one forbidden event by a factor at most two. Indeed, induct on the size of the subfamily, obtaining positivity of avoidance at each new size from the bound at smaller sizes. Avoid first the events on disjoint positions. They do not affect the event being estimated. If any neighbors remain, under that first conditioning the union bound and induction give probability $`o(1)`$ for their union. Dividing by $`1-o(1)`$ proves the assertion. It follows by the same argument that conditioning on avoiding all events multiplies any prescribed joint probability on at most $`r`$ positions by at most $`1+o(1)`$.

For a prescription of a single value at a position the conditional probability is also at least $`(1-o(1))`$ times the original one. After avoiding the events disjoint from this position subtract the probabilities of the prescription together with each incident violation. The preceding upper bound for prescriptions, also valid under any partial avoidance, bounds each intersection by at most twice its unconditional probability by summing over its possible values. The conditional one-position estimate for the original violations gives total loss $`o(1)`$ times the original prescription probability. Dividing by the probability of avoiding the remaining events can only improve this lower bound.

Thus the image $`A`$ of the resulting copy of $`F`$ has inclusion probabilities $`(1+o(1))a y_i`$, uniformly, since the placements are injective. For two distinct points $`i,j`$ their joint inclusion probability is at most $`(1+o(1))a^2 y_i y_j`$. Since $`a y_i=z_i`$, the absolute first moment bound and the estimate on $`R`$ at the end of Section 6 give

```math
\mathbb E\Delta_B(b-1)\ge pM-o(pM)>0.
```

Some such copy therefore leaves a complement containing $`H`$ by perfection, a contradiction. $`\square`$
