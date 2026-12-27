# How much can the neighbors of one edge overlap?

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/1607>

For a family of $`n`$-sets without Property B, put one copy of the family on each side of a bipartite graph. Join sets meeting at exactly one point. We find a subgraph in which every nonempty neighborhood is large, yet two independent choices from that neighborhood have a small exponential moment of their intersection size. The estimates apply at both ends of every retained edge.

This is a partial result on <https://www.erdosproblems.com/901> . The order of the minimum size remains open. Erdős and Lovász suggested $`n2^n`$ on page 610 of <https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2> .

## Theorem

Let $`H`$ be a finite family of $`m=M2^n`$ distinct $`n`$-sets on $`V`$ without a proper two-coloring. Suppose $`M\le n^2`$ and $`n`$ is sufficiently large. Write

```math
 L=\log n,\qquad K=\max\{1,16LM^2/n\},\qquad \beta=11/10.
```

There is a nonempty bipartite graph on two copies of $`H`$, using only pairs meeting in exactly one point, with the following properties. Each nonempty neighborhood $`\mathcal N`$ has

```math
 |\mathcal N|\ge m/(16K),\qquad
 \frac{1}{|\mathcal N|}\sum_{E'\in\mathcal N}\beta^{|E\cap E'|}
 \le C K^3\qquad(E\in\mathcal N).                                      \tag{1}
```

Here $`C`$ is absolute. The graph contains at least $`m^2/(8K)`$ edges. In fact it retains a positive fraction of the probability of a prescribed rule for choosing an ordered contact, as specified below.

For example, if $`M\le\sqrt n(\log n)^d`$ for a fixed $`d\ge0`$, the average intersection with **each** member of such a neighborhood is $`O_d(\log\log n)`$. This follows by Jensen's inequality. If $`p_v`$ denotes the fraction of its members containing $`v`$, then

```math
 \sum_v p_v^2\le\log_\beta(C K^3),\qquad
 \left|\bigcup_{E\in\mathcal N} E\right|\ge n^2/\log_\beta(C K^3).       \tag{2}
```

Indeed the sum of squares is the expected intersection of two independent choices, and $`\sum_v p_v=n`$. The estimates allow closely related members. For instance (1) bounds the fraction meeting a particular member in at least $`r`$ points by $`CK^3\beta^{-r}`$.

## 1. Selecting an ordered contact

Give each vertex an independent uniform rank on $`[0,1]`$. Set

```math
 l=1/2-2L/n,\qquad h=1/2+2L/n .
```

An ordered contact is a pair $`(E,F)`$ with $`E\cap F=\{x\}`$ such that $`x`$ is last in $`E`$ and first in $`F`$. We use only contacts with $`U_x\in[l,h]`$, where $`U_x`$ is the rank at $`x`$. Ignore ties.

The usual greedy argument supplies such a pair except with probability $`o(1)`$. Give each vertex the positive sign in rank order unless that would complete an all-positive edge. There must be an all-negative $`F`$. At its first vertex $`x`$, an edge $`E`$ would have been completed. All other points of $`E`$ are earlier and positive. If the contact is outside the stated range, some edge lies entirely below $`l`$ or above $`h`$, at cost at most $`2ml^n\le2Mn^{-4}`$. For the greedy method see <https://arxiv.org/pdf/1310.1368#page=2> . Counts of singleton intersections in the original graph are studied in <https://arxiv.org/pdf/1903.04968#page=1> .

Use **any** rule that chooses a single such central contact on an event of probability $`P\ge1/2`$ and makes no choice otherwise. For a given singleton pair its candidate event has probability

```math
 \int_l^h [t(1-t)]^{n-1}\,dt\le\frac{16L}{n4^n}\le\frac{K}{m^2}.       \tag{3}
```

Write $`\pi`$ for the law of the chosen pair conditional on a choice. We will retain at least $`1/4`$ of this law. In particular $`\pi(E,F)\le 2K/m^2`$. The main issue is that the rule can depend on all the ranks.

## 2. A cube estimate for a choice among events

Suppose $`X`$ is uniform on $`\{-1,1\}^V`$ and there is a finite list of candidate events, with probabilities summing to at most $`K`$. With each event associate a vector $`D\in\{-1,0,1\}^V`$. Conditional on that event alone, $`X`$ has the specified signs on the nonzero coordinates of $`D`$ and is independently uniform elsewhere. The events may overlap and depend on additional randomness.

Choose one occurring event on a set of probability $`P>0`$ and none otherwise. Take $`D,D'`$ from two independent draws of the chosen-event law conditional on a choice. Then

```math
 \mathbb E\prod_{v\in V}(1+D_vD'_v/4)\le K/P^2.                         \tag{4}
```

We give a proof. Let $`T`$ average over independently retaining each bit with probability $`1/2`$ and replacing it by a fresh fair bit otherwise. We use the $`p=q=1/2`$ case of the two-function reverse Bonami–Beckner inequality, Corollary 3.3 of Mossel, O'Donnell, Regev, Steif and Sudakov, <https://arxiv.org/pdf/math/0410560#page=6> . For nonnegative functions on a fair cube it says

```math
 \mathbb E[g\,T f]\ge(\mathbb E\sqrt g)^2(\mathbb E\sqrt f)^2 .
```

For one bit normalize the two square roots to mean one, omitting the trivial zero case. Write them as $`1+a x`$ and $`1+b x`$. The left side becomes $`1+(a+b)^2+a^2b^2`$. For more bits first fix the other input and output bits and apply the one-bit result. Apply induction to the squares of the averages of the two square roots over that bit.

Fix a candidate event $`j`$ with positive conditional probability $`a_j`$ of being chosen given that it occurs. Use $`\nu_j`$ for the law of $`X`$ given just its occurrence. On the free bits the actual law given selection of $`j`$ has a density $`g`$ bounded by $`1/a_j`$ relative to the fair cube. Hence $`(\mathbb E\sqrt g)^2\ge a_j`$, since $`\sqrt g\ge\sqrt{a_j}g`$.

Take any nonnegative test $`u`$. For each assignment of the free bits, average $`u^2`$ over the noised prescribed bits to get a function $`f`$ of the free bits. The reverse inequality on the free cube gives

```math
 \mathbb E[T(u^2)(X)\mid j\text{ chosen}]
 =\mathbb E[g\,T f]\ge a_j(\mathbb E\sqrt f)^2
 \ge a_j(\mathbb E_{\nu_j}T u)^2 .                                    \tag{5}
```

For the last inequality, the square root of the average square dominates the average on the prescribed bits. The free bits under $`\nu_j`$ stay uniform after noise.

Let $`r_j`$ be the conditional probability of choosing $`j`$ among all choices. Then $`\sum_{j:r_j>0}r_j/a_j\le K/P`$. By Cauchy–Schwarz and (5),

```math
 \left(\sum_j r_j\mathbb E_{\nu_j}T u\right)^2
 \le\frac K P\sum_j r_j\mathbb E[T(u^2)(X)\mid j\text{ chosen}]
 \le \frac K {P^2}\mathbb E u^2 .
```

The last step discards the choice event and uses stationarity. Relative to the fair cube the density of the mixture on the left after noise is

```math
 u_0(z)=\mathbb E_D\prod_v(1+D_v z_v/2).
```

Taking $`u=u_0`$ gives $`\mathbb E u_0^2\le K/P^2`$. Expanding this square with independent $`D,D'`$ proves (4).

## 3. Comparing two choices

Construct the fair cube $`X`$ from the ranks without using the greedy signs. Use $`+1`$ below $`l`$, $`-1`$ above $`h`$ and independent fresh fair bits in the middle. The two outer intervals have equal lengths, so the bits of $`X`$ are independent and fair.

For each pair in (3), split its candidate event according to exactly which points of $`E\cup F`$ are in the middle. The sum of the probabilities is still at most $`K`$. On each resulting event prescribe $`D_v=1`$ for the points of $`E`$ below $`l`$, $`D_v=-1`$ for the points of $`F`$ above $`h`$ and zero elsewhere. All free bits are either fresh middle bits or bits outside both edges. Thus (4) applies to the chosen pair with its actual middle set.

Take independent choices $`(E,F),(E',F')`$ with law $`\pi`$. Let $`\mathcal C`$ be the event

```math
 |E\cap F'|=|E'\cap F|=1 .
```

We will prove

```math
 \mathbb E_{\pi\otimes\pi}\!\left[
 \mathbf1_{\mathcal C}\,\beta^{2|E\cap E'|}\right]\le C_1 K^2 .           \tag{6}
```

The same bound holds with $`F,F'`$ in place of $`E,E'`$.

Remove the pivot of each choice from $`E\cap E'`$, leaving a set $`R`$ of size $`r\ge |E\cap E'|-2`$. If at least $`9r/10`$ of its points are below $`l`$ in both samples, then on $`\mathcal C`$

```math
 \prod_v(1+D_vD'_v/4)\ge(3/4)^2(5/4)^{9r/10}.
```

Only the two opposite intersections can give factors less than one. Since $`(5/4)^{9/10}>\beta^2`$, (4) bounds this part of (6) by $`O(K)`$.

For the other part, first fix the two pairs of labels. Use independent ordinary samples conditional only on the respective candidate events in (3) and the two pivot ranks. For each point of $`R`$ the chance to be in the middle in at least one sample is at most $`16L/n`$ for large $`n`$. Indeed, for pivot rank $`t`$ the chance in the first sample is $`(t-l)/t\le(h-l)/h\le8L/n`$, and likewise for the second. The trials across points of $`R`$ are independent. The chance of more than $`r/10`$ such points is at most

```math
 2^r(16L/n)^{r/10}.
```

After multiplying by $`\beta^{2(r+2)}`$ this is bounded by an absolute constant for all $`r`$ when $`n`$ is large. Now drop both selection requirements to upper bound their joint contribution for these labels. By (3) the two candidate events cost at most $`K^2/m^4`$. Sum over at most $`m^4`$ label tuples and divide by $`P^2`$. This proves (6). The upper-end calculation for $`F,F'`$ uses $`(h-t)/(1-t)`$ instead.

## 4. The subgraph

Use weights $`w(E,F)=m^2\pi(E,F)`$ on the bipartite graph. They lie between zero and $`2K`$ and average one over all pairs. In this section label averages are **uniform** on $`H`$, with repeated labels allowed. Put

```math
 p(E,E')=\mathbb E_F w(E,F) w(E',F).
```

The two additional weights in the expansion of $`p^2`$ are each at most $`2K`$ and both vanish off the corresponding singleton contacts. More explicitly,

```math
 \begin{aligned}
 \mathbb E_{E,E'}\beta^{2|E\cap E'|} p(E,E')^2
 &=\mathbb E_{\pi\otimes\pi}
   \beta^{2|E\cap E'|} w(E,F')w(E',F)
 \\ &\le 4C_1 K^4 .
 \end{aligned}
```

Taking a square root by Cauchy–Schwarz gives, for $`C_2=2\sqrt{C_1}`$,

```math
 \mathbb E_{E,F} w(E,F)
 \left(\mathbb E_{E'} w(E',F)\beta^{|E\cap E'|}\right)\le C_2 K^2.        \tag{7}
```

The transposed inequality holds as well.

Keep only positive weights at least $`1/8`$. Also discard a pair if the inner average in (7) or its transposed version exceeds $`8C_2K^2`$, always using the original weights for these tests. The fraction of the total weight lost is at most $`3/8`$. Now repeatedly delete all remaining incidences of a vertex whose remaining weight is positive and less than $`m/8`$. There are at most $`2m`$ such operations, costing at most another quarter of the total weight. Thus at least $`1/4`$ of the law $`\pi`$ survives. The upper bound $`2K`$ on a weight gives the asserted edge and degree bounds.

For any retained pair $`(E,F)`$, each remaining neighbor of $`F`$ contributes with weight at least $`1/8`$ in the original inner sum of (7). Therefore

```math
 \sum_{E'\in\mathcal N(F)}\beta^{|E\cap E'|}\le 64 C_2 K^2 m .
```

Dividing by the degree bound proves (1) with $`C=1024 C_2`$. The same reasoning works at the other end of each pair.

## Scope

The estimate concerns two independent members of a fixed retained neighborhood. Two witnesses seen together in **one** rank order can have a different law, since overlapping edges can satisfy the same rank restrictions together. Applying (1) directly to such a pair would leave a gap. A bound for that dependence or another way to exploit (1) is needed to improve the unrestricted estimate.

## Review and finite checks

On 27 December 2026 an independent OpenAI Codex session checked the proof at draft SHA-256 `4c586e328e93bb839c4679fb5c74785a04e766bd1fb6190a8de38706d2a5ba31`, including (5), the erasure estimate under the candidate events, the expansion at (7) and the pruning. At the reviewer's suggestion Section 3 now specifies that the fair cube is constructed without using the greedy signs. These signs also depend on the ranks, and no independence from them is assumed.

The companion `check_noise_transfer.py` tests (4) for two-bit decision rules among subcubes, including rules which sometimes abstain. It checks the ordered pairs produced by the greedy rule on the Fano plane and the four-label expansion in both directions. These finite identities do not establish the asymptotic theorem. The proof has no formal verification.
