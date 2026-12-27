# How many vertices of a monochromatic edge can be blocked?

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/1607>

Let $`\mathcal A,\mathcal B`$ be families of $`n`$-sets on a common finite vertex set, with cardinalities $`a,b`$. Give each vertex a positive sign independently with probability $`p\in[1/3,2/3]`$, and put $`q=1-p`$. We seek to avoid all-positive members of $`\mathcal A`$ and all-negative members of $`\mathcal B`$. Write

```math
 U=ap^n,\qquad V=bq^n .
```

In an all-positive $`E\in\mathcal A`$, say that $`x\in E`$ is **blocked** if changing its sign creates an all-negative $`F\in\mathcal B`$. Necessarily $`E\cap F=\{x\}`$.

**Theorem.** Fix $`C>0`$ and $`\epsilon>0`$. There is $`\delta>0`$ such that, for all sufficiently large $`n`$, if $`UV\le Cn`$ and $`U\le n^2`$, the following event has probability less than $`\epsilon`$.

* There are at most $`\delta n`$ all-negative members of $`\mathcal B`$, and some all-positive $`E\in\mathcal A`$ has at least $`(1-\delta)n`$ blocked points.

For example, take both families equal to the same $`m\le C_0\sqrt n\,2^n`$ edges and $`p=1/2`$. The number of all-negative edges is $`o(n)`$ with high probability. In particular the probability of even one all-positive edge with **every** point blocked tends to zero. The same holds with the signs reversed. Just counting pairs of edges that give blocks gives an upper bound of order $`m^2/(n4^n)`$ for the latter probability, which can be constant.

The conclusion holds for the initial random signing. Changing one vertex may create blocks elsewhere. A simultaneous repair, or control of the changing law over a sequence of repairs, is still needed for the order problem at <https://www.erdosproblems.com/901>.

## 1. Choosing a contact

Suppose the event has probability at least $`\epsilon`$, with $`0\lt\delta\le1/4`$ to be fixed. We may assume $`0\lt\epsilon\le1`$ and both families nonempty. On the event choose one such $`E`$, then a uniformly random point of $`E`$. If it is blocked, choose one witnessing $`F`$. Otherwise make no choice. Denote the probability of a pair by $`P\ge\epsilon/2`$, and its conditional law by $`\pi`$.

The candidate event for $`E,F`$ meeting in $`\{x\}`$ requires $`E`$ positive, $`F\setminus\{x\}`$ negative and the extra random choice for $`E`$ equal to $`x`$. We may sample these extra choices for all rows in advance, ignoring them when selecting $`E`$. The probabilities of the candidates sum to at most

```math
 ab\,p^n q^{n-1}/n\le 3C .
```

All unadorned label averages below are uniform on the indicated original families. The density $`w(E,F)=ab\,\pi(E,F)`$ is at most $`6C/\epsilon`$.

We use the cube estimate (4) from the companion `NOISE-TRANSFER.md`. To make its input fair, at each positive vertex keep its sign with probability $`q`$, and at each negative vertex keep its sign with probability $`p`$. Replace an unkept sign by a fresh fair bit. The resulting bits are independent and fair. Split each candidate event according to which of its prescribed signs are kept. These are the only prescribed coordinates for the cube estimate. Make the actual selection without reference to any of these extra bits.

For two independent selected pairs $`(E,F),(E',F')`$, write $`\mathcal C`$ for the event $`|E\cap F'|=|E'\cap F|=1`$. In the product of the cube estimate, each shared positive point contributes an expected factor $`1+q^2/4`$. A shared negative point contributes $`1+p^2/4`$. Only the two opposite intersections can give factors below one on $`\mathcal C`$, each at least $`3/4`$. At most two points of $`F\cap F'`$ are lost to pivots. Independence of the extra bits given the original pairs thus gives, with $`\beta=1+1/36`$,

```math
 \mathbb E_{\pi\otimes\pi}\mathbf1_{\mathcal C}
 \left(\beta^{|E\cap E'|}+\beta^{|F\cap F'|}\right)
 \le C_1 .                                                            \tag{1}
```

Here and through (2) constants depend only on $`C,\epsilon`$.

Let $`s(E,E')=\mathbb E_F w(E,F)w(E',F)`$. In the expansion of $`s^2`$, the two additional weights $`w(E,F')w(E',F)`$ vanish off $`\mathcal C`$ and are bounded. Hence

```math
 \mathbb E_{E,E'}s(E,E')^2\beta^{|E\cap E'|}\le C_2 .
```

By Cauchy–Schwarz, $`\mathbb E_{E,E'}s(E,E')\beta^{|E\cap E'|/2}\le\sqrt{C_2}`$. There is a corresponding estimate in the other direction. Define

```math
 v_i=\mathbb E_{E,F}w(E,F)\mathbf1_{\{i\in E\}},\qquad
 z_i=\mathbb E_{E,F}w(E,F)\mathbf1_{\{i\in F\}} .
```

Then

```math
 \sum_i v_i^2\le\mathbb E_{E,E'}s(E,E')|E\cap E'|\le C_3,
 \qquad
 \sum_i z_i^2\le C_3.                                                 \tag{2}
```

For the first inequality use Jensen in $`F`$ on $`\mathbb E_E w(E,F)\mathbf1_{\{i\in E\}}`$, then sum. This avoids any lower bound on individual marginal probabilities.

## 2. Candidates depending only on the outside signs

Put $`D=\max(1,100C/\epsilon)`$, $`\eta=e^{-100D}/1000`$, and take $`\delta=\eta`$. Keep families

```math
 \mathcal A'=\{E:a\pi_{\mathcal A}(E)\ge\theta\},\qquad
 \mathcal B'=\{F:b\pi_{\mathcal B}(F)\ge\theta\},
 \qquad\theta=\epsilon\eta/100 ,
```

using the two marginal laws. Each loses at most $`\theta`$ of its marginal probability. With probability at least $`3\epsilon/4`$ the original choice of a positive row is in $`\mathcal A'`$ and at least $`(1-2\eta)n`$ of its points have a witness in $`\mathcal B'`$. Indeed losing more than $`\eta n`$ of the originally blocked points costs at most $`\theta/\eta`$, by sampling the extra uniform point. By (2), for uniform labels in the original families,

```math
 \mathbb E_{E,F}\mathbf1_{\{E\in\mathcal A',F\in\mathcal B'\}}|E\cap F|
 \le \theta^{-2}\sum_i v_i z_i\le \theta^{-2} C_3 .                    \tag{3}
```

The same bound holds for $`E,E'`$ in $`\mathcal A'`$.

For $`E\in\mathcal A'`$ expose only its outside signs. Write $`r_F=|F\cap E|`$ and call $`F\in\mathcal B'`$ available if all its points outside $`E`$ are negative. Put

```math
 W_E=\sum_{F\text{ available}} q^{r_F},\qquad
 L_E=\sum_{F\text{ available}}r_F q^{r_F} .
```

For fixed $`E`$ the expectation of $`W_E`$ is at most $`V`$, and that of $`L_E`$ is $`q^n\sum_{F\in\mathcal B'}|F\cap E|`$. Therefore

```math
 p^n\sum_{E\in\mathcal A'}\mathbb E W_E\le Cn,\qquad
 p^n\sum_{E\in\mathcal A'}\mathbb E L_E\le Cn\theta^{-2} C_3 .
```

Define $`X_E`$ by the following requirements on the outside signs.

1. At most $`\eta n`$ available rows are disjoint from $`E`$.
2. For at least $`(1-2\eta)n`$ points $`x\in E`$ some available row meets $`E`$ in $`\{x\}`$.
3. $`W_E\le Dn`$ and $`L_E\le D'n`$, where $`D'=D(1+\theta^{-2}C_3)`$.

The first two conditions hold for the original positive choice on the event of probability at least $`3\epsilon/4`$ above. Since the original choice requires every point of $`E`$ to be positive, the cost of discarding violations of requirement 3 is at most $`2C/D`$ by independence from the outside. By the union bound,

```math
 p^n\sum_{E\in\mathcal A'}\Pr(X_E)\ge\epsilon/2 .                     \tag{4}
```

The upper bound $`\Pr(X_E)\le 6V/n`$ follows because requirement 2 implies $`W_E\ge n/6`$. Below we use the original product measure on **all** signs. In particular under $`X_E`$ the signs of $`E`$ remain fresh.

## 3. The redraw

Fix $`E`$ and its outside signs with $`X_E`$. A row of $`\mathcal B'`$ is called active if it is all negative after drawing the signs on $`E`$. Take an integer $`R\ge 100D'/\eta`$. Among available rows call those with $`1\le r_F\le R`$ short and those with $`r_F>R`$ long. The expected number of active long rows is at most $`D'n/R`$, and the same is true if any fixed subset of $`E`$ is forced positive.

For a point $`i\in E`$ write $`d_i`$ for the number of short rows through it. Then

```math
 \sum_i d_i\le 3^R D'n=:Bn .
```

Fix a large constant $`T`$, depending only on $`C,\epsilon`$, whose final choice is made in Section 4. Choose $`\alpha>0`$ so small that $`2\eta^2/(\alpha B)\ge T`$. In decreasing order of $`d_i`$ we can find an integer $`1\le l\le L`$ with

```math
 d_{l+1}\le\alpha n/l ,
```

for a fixed $`L`$ independent of $`n`$. Choose $`\alpha\sum_{j=1}^L 1/j>B`$ and use the sum bound. Take the first qualifying $`l`$, resolving ties in the ordering by a fixed rule.

Require the first $`l`$ points to be positive. Conditional on this event of probability $`p^l`$, let $`G_E`$ denote success of both of the following tests.

* At most $`\eta n`$ long rows are active.
* At least $`n/5`$ rows of $`\mathcal B'`$ are active.

Their joint probability is at least $`1/2`$ for large $`n`$. Use Markov's inequality for the first test. For the second, choose one available singleton witness at each point in requirement 2 other than the first $`l`$ points. These rows are distinct and activate independently with probability $`q\ge1/3`$.

Now take $`E'\in\mathcal A'`$ with at least $`n/6`$ negative points outside $`E`$. For each such point $`z`$ consider the list of available short rows with $`F\cap E'=\{z\}`$. The lists are disjoint as families of rows. At least $`n/12`$ of them have total weight $`\sum q^{r_F}\le12D`$ by the bound on $`W_E`$. For each of these lists the chance of no active row is at least

```math
 \prod_F(1-q^{r_F})\ge e^{-36D}.
```

Indeed forcing positive signs can only help. The events that individual rows fail to activate are increasing in the positive signs, so the product bound follows by positive association. For this elementary inequality, condition on the last bit, apply induction to two increasing functions, and use nonnegative covariance of their conditional means on that bit. Iterate for products of indicators. Finally $`-\log(1-s)\le3s`$ for $`0\le s\le2/3`$.

Let $`Z`$ count lists with no active row, over all the indicated negative points of $`E'`$ outside $`E`$. Its mean is at least $`ne^{-36D}/12\ge10\eta n`$. Changing one free sign at $`i`$ changes $`Z`$ by at most $`d_i`$. On the free points $`\sum d_i^2\le\alpha B n^2/l`$. The bounded differences inequality therefore gives

```math
 \Pr(Z\le 4\eta n\mid\text{first }l\text{ points positive, outside signs})
 \le e^{-Tl}.                                                        \tag{5}
```

For completeness, the martingale exposing these bits has conditional difference ranges of lengths at most $`d_i`$. A centered variable supported on an interval of length $`d_i`$ has log moment generating function at most $`t^2d_i^2/8`$, by integrating the tilted variance bound $`d_i^2/4`$ twice. Multiply the conditional estimates and optimize the exponential bound at deviation $`\eta n`$. The case of zero total squared range is immediate.

If $`G_E`$ and $`X_{E'}`$ both hold, then $`Z\le4\eta n`$. Indeed all but at most $`2\eta n`$ of the indicated negative points have a singleton witness in $`\mathcal B'`$ relative to $`E'`$. This witness is actually active, since the point itself is negative. At most $`\eta n`$ points can use rows disjoint from $`E`$, and at most $`\eta n`$ can use long rows. The other points each have an active row in their list.

## 4. Counting the second label

By (4), for some $`1\le l\le L`$,

```math
 p^n\sum_{E\in\mathcal A'}\Pr(X_E,\ l\text{ chosen})\ge\epsilon/(4l^2),
```

since $`\sum_{l\ge1}1/l^2\lt2`$. On a single product sample let $`S`$ be $`p^n`$ times the number of $`E\in\mathcal A'`$ with $`X_E`$, this value of $`l`$, the prescribed first $`l`$ points positive and both tests $`G_E`$ successful. Then $`\mathbb E S\ge p^l\epsilon/(8l^2)`$. If $`S>0`$ there are at least $`n/5`$ active rows, at probability cost at most $`5V/n\le5C/U`$. Hence

```math
 \mathbb E S^2\ge \frac{p^{2l}\epsilon^2 U}{320 C l^4}.                \tag{6}
```

For an upper bound expand $`S^2`$ over ordered labels $`E,E'`$. If $`|E\cap E'|>n/4`$, use just $`\Pr(X_E)\le 6V/n`$. By the same-side version of (3) these pairs contribute $`O(U^2 V/n^2)=o(U)`$. For the other pairs the chance that fewer than $`n/6`$ points of $`E'\setminus E`$ are negative is $`e^{-\Omega(n)}`$ by the binomial tail estimate. These exceptions contribute $`o(U)`$ since $`U\le n^2`$.

For the remaining terms fix the outside signs for $`E`$. Use (5) and the implication after it to bound the joint event given those signs by $`\mathbf1_{X_E}p^l e^{-Tl}`$, dropping the choice of $`l`$ in this upper bound after applying (5) where it was chosen. Summing over label pairs and using the upper bound on $`\Pr(X_E)`$ again gives

```math
 \mathbb E S^2\le 6C U p^l e^{-Tl}+o(U).                             \tag{7}
```

Choose $`T`$ so large that $`6C e^{-Tl}\lt 3^{-l}\epsilon^2/(640Cl^4)`$ for every integer $`l\ge1`$. This choice is independent of $`L`$. Since $`p\ge1/3`$ and $`L`$ is now a fixed constant, (6) and (7) contradict each other for all sufficiently large $`n`$.

The proof uses only the one-sample choice estimate on a fair cube from the companion note. In particular it does not apply an overlap bound for independent labels to two witnesses activated in a single outcome. The passage to one sample in Section 4 uses the outside events and (5).

## 5. Any fixed number of successive repairs

There is a dynamic consequence. Fix $`r`$ and $`C_0`$. Let $`H`$ be any family of at most $`C_0\sqrt n\,2^n`$ edges of size $`n`$. Start with fair independent signs. In a round an adversary picks **any** current monochromatic edge, of either sign, and the repairing player changes one of its points. The change must create no monochromatic edge. The game ends successfully as soon as there are no such edges or $`r`$ legal changes have been made.

**Corollary.** With probability tending to one the repairing player has a winning strategy.

We prove a little more. Given $`\epsilon>0`$ one can require a choice of at least $`\delta_j n`$ legal responses continuing a win after $`j`$ changes, with constants $`\delta_j>0`$ depending on $`r,C_0,\epsilon`$. The chance of lacking such a strategy is at most $`\epsilon`$ for sufficiently large $`n`$.

To see this, impose the number-of-choices requirement recursively, with no requirement after $`r`$ moves or at a proper signing. If the requirement fails, the adversary can choose a row leaving fewer than $`\delta_j n`$ legal successors meeting the remaining requirements. If the row has fewer than $`2\delta_j n`$ legal points, stop with this row. Otherwise there are at least $`\delta_j n`$ legal points leading to further failures. Fix all adversary choices by a deterministic rule, and at each nonterminal node choose uniformly among those failure continuations. A failure reaches a stopped row at some $`0\le j\lt r`$. Any given path of length $`j`$ has conditional probability at most

```math
 n^{-j}\prod_{i=0}^{j-1}\delta_i^{-1}.                               \tag{8}
```

Consider a stopped positive row $`E`$. Every legal move removes at least the chosen row and adds no new monochromatic rows. Hence $`E`$ was positive throughout, and none of the earlier changes were in $`E`$.

Independently of the initial signing, take $`j`$ independent random masks on the vertex set, each including each point independently with probability $`1/n`$. For a fixed path and its stopped row, require mask $`i`$ to contain the point changed in move $`i`$, avoid all the other points in the row queried in that move, and avoid $`E`$. Conditional on the initial signing the probability is at least $`(c_*/n)^j`$, say $`c_*=1/32`$ for $`n\ge2`$, by the bound $`(1-1/n)^{2n}\ge1/16`$. These mask events for different paths of the same length are disjoint. At the first divergence the queried row is identical and its unique masked point is different.

Change **all** masked points to negative in the initial signing. Unconditionally these are independent signs with positive probability $`p=(1-1/n)^j/2`$. On each of the specified mask events the stopped row remains positive. Every negative point present at stopping is now negative, so all of the stopped row's blocks persist. Thus the probability of an all-positive row with fewer than $`2\delta_j n`$ unblocked points in this product measure is at least

```math
 c_*^j\left(\prod_{i\lt j}\delta_i\right)
 \Pr(\text{initial failure and path stops at step }j\text{ on a positive row})
```

by summing (8). The reverse choice of signs handles negative stops.

Take the $`\delta_j`$ in increasing order of $`j`$. At step $`j`$, apply the theorem with both families equal to $`H`$, with $`C=C_0^2`$ since $`4pq\le1`$, and with error below $`\epsilon c_*^j\prod_{i\lt j}\delta_i/(4r)`$. Indeed both expected counts are $`O_{r,C_0}(\sqrt n)`$, so Markov's inequality removes the restriction on the number of all-negative edges at cost $`o(1)`$. Choose $`2\delta_j`$ at most the blocking tolerance given by that application. The two signs and $`r`$ possible stopping steps give the assertion. This argument does not condition the independent product measure on a successful choice of masks.

The number of initial monochromatic edges may grow with $`n`$. The corollary has no uniform estimate up to that number of moves.

## Review and checks

Session 03 independently checked Sections 1–4 assuming the fair-cube estimate, then checked the additional argument in Section 5. The first review used SHA-256 `11fe88015db1c5f3b9aed8a3daa3f338e72ac461b9afbccfbc246d0e4969eec2`. The extension used `9e252af497fa31ae29862784c7423196c18f2c22e618f118a1827eec8c9ff1c9`, before this paragraph. These are internal mathematical checks.

The companion proof is at <https://github.com/1337isnot1337/solved-conjectures/blob/c4a999787438cc8985ab1ccdea1f58b99fdecd6b/research/erdos-901-property-b/NOISE-TRANSFER.md> .

The companion checker enumerates short witness lists and mask events on the complete triple system on five points and on the Fano plane. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/check_redraw.py> . These examples do not verify the asymptotic estimates.
