# Many equal sums with disjoint representations

For a vector $`p`$ of $`b`$ positive integer primary weights, let $`H(p)`$ be the number of distinct positive integers $`t`$ such that two nonempty disjoint subsets both have primary weight $`t`$. Write $`H_b=\max_p H(p)`$. In the [repeated-block construction](BLOCK-REPETITION.md), $`D-1\le H(p)`$, since $`D`$ also counts the empty group. The distinction is that $`D`$ requires one secondary order to place disjoint pairs at the endpoints of all the groups it counts.

**Theorem.** There is a constant $`c>0`$ such that for all $`k\ge3`$, some vector of $`k+\lceil\log_2(k+1)\rceil`$ positive integer weights satisfies $`H(p)\ge c\,3^{k/2}`$. In particular,
```math
\liminf_{b\to\infty} H_b^{1/b}\ge\sqrt3>\varphi.
```

Thus the number of groups containing a disjoint pair can beat the threshold from the repetition formula. An obstruction to that formula must also account for the simultaneous choice of the endpoints.

## Modular pairs

Choose a prime $`P`$ between $`\lceil3^{k/2}\rceil`$ and twice that number, by Bertrand's postulate. Take independent uniform labels $`x_1,\ldots,x_k`$ in $`\mathbb F_P`$. For $`t\in\mathbb F_P`$, let $`Z_t`$ count the ordered pairs $`(A,B)`$ of nonempty disjoint subsets such that
```math
\sum_{i\in A}x_i=\sum_{i\in B}x_i=t.
```
The two subset indicator vectors are independent. Each pair therefore contributes with probability $`P^{-2}`$, and
```math
\mathbb E Z_t=\frac{3^k-2\cdot2^k+1}{P^2}\gg1
```
uniformly in $`t`$.

For the second moment, take two such ordered pairs with indicator vectors $`a,b,c,d`$. If their four rows have rank $`r`$, the corresponding system in the random labels has probability at most $`P^{-r}`$. Rank four contributes at most $`9^k/P^4`$.

At rank two, the span of $`a,b`$ contains exactly four binary indicator vectors, namely $`0,a,b,a+b`$. Indeed, a vector in their span has a constant value on each of the two nonempty disjoint supports and vanishes elsewhere. The only nonempty disjoint choices of $`c,d`$ in this span are $`(a,b)`$ and $`(b,a)`$. Hence rank two contributes at most $`2\cdot3^k/P^2`$.

At rank three, a nonzero dependence has coefficient pairs $`(\alpha,\beta)`$ and $`(\gamma,\delta)`$, neither of which is identically zero. An index belongs to at most one of $`A,B`$ and to at most one of the two new sets. Its membership pattern is one of nine choices. The relation permits a pattern precisely when its chosen entries in the lists $`(0,\alpha,\beta)`$ and $`(0,\gamma,\delta)`$ add to zero. Each list has multiplicities either $`(1,1,1)`$ or $`(2,1)`$, since a triple repetition would make a coefficient pair identically zero. At most $`2\cdot2+1\cdot1=5`$ index patterns are allowed. There are at most $`2^9`$ allowed-pattern sets, regardless of the field. The number of rank-three pair-of-pair choices is thus at most $`2^9 5^k`$ and their contribution is at most $`2^9 5^k/P^3`$.

All three contributions are bounded by constants, since $`P\ge3^{k/2}`$ and $`5<3^{3/2}`$. By Cauchy–Schwarz,
```math
\mathbb P(Z_t>0)\ge\frac{(\mathbb E Z_t)^2}{\mathbb E Z_t^2}\gg1.
```
Sum this probability over the $`P`$ residues. Some choice of the labels therefore has disjoint ordered pairs for $`\gg P`$ distinct target residues.

## Lifting modular equality to integer equality

Represent each $`x_i`$ by a positive integer in $`\{1,\ldots,P\}`$. In each modular pair, the two integer subset sums differ by a nonnegative multiple of $`P`$ of size at most $`kP`$ after ordering them. Append the weights
```math
P,2P,\ldots,2^{r-1}P,\qquad r=\lceil\log_2(k+1)\rceil.
```
The difference divided by $`P`$ has a binary representation using these $`r`$ positions. Add the associated weights to the smaller subset only. The two subsets are still disjoint and now have identical integer sums. These sums remain distinct for pairs selected from distinct target residues. This proves the quantitative claim. To handle every sufficiently large $`b`$, take $`k=b-O(\log b)`$ so that $`k+r\le b`$, and pad with arbitrary additional positive weights. The existing disjoint pairs remain valid.

## What one secondary order still needs to do

Every individual group counted by $`H(p)`$ can contribute to $`D-1`$ under a choice of secondary weights tailored to that group. Given a disjoint pair $`A,B`$ in the group, assign secondary weight $`-1`$ on $`A`$, $`+1`$ on $`B`$, and zero elsewhere. The unique minimum in the group is $`A`$. Any other subset with the same secondary weight as $`A`$ would have to contain all of $`A`$ and then contain nothing else, by positivity of the primary weights. The same argument makes $`B`$ the unique maximum. Add a multiple of the primary weights to make all secondary weights positive, then perturb slightly to separate any other ties.

The theorem produces enough groups individually. It does not establish that many can be realized under the same secondary order. This compatibility condition is now the missing part of the repeated-block approach to the exponential lower bound.

The companion script checks the relation-pattern count over five prime fields and checks the integer lifting and exact difference recurrence on 288 seeded small blocks.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 disjoint_targets.py
```
