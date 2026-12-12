# The sharp large-sample bound for two-point transversals

**Partial answer toward [Erdős 644](https://www.erdosproblems.com/644).** The sample size in this theorem tends to infinity. The two original questions concern fixed sample sizes, including seven. Neither follows by taking a limit in the theorem below.

## Statement

Write $`\tau(\mathcal H)`$ for the minimum number of vertices meeting every edge. Let $`f(k,p,2)`$ be the supremum of this number over families of $`k`$-element sets in which every subfamily of **at most** $`p`$ edges can be met by at most two vertices. There is no restriction on the ground set.

**Theorem 1.** As $`p\to\infty`$ and $`k/\sqrt p\to\infty`$, independently of their relative rates,

```math
 f(k,p,2)=(1+o(1))\frac{k}{\sqrt p}.
```

In particular the complete families are asymptotically extremal in this whole regime. The same conclusion holds for the convention of testing exactly $`p`$ distinct edges **and requiring at least $`p`$ edges**. If smaller families are also admitted under the exactly-$`p`$ test, the answer is instead $`\max\{p-1,f(k,p,2)\}`$. Such families pass vacuously, and $`p-1`$ disjoint edges attain their maximum. This distinction matters when the sample size grows.

[Kostochka, Theorem 1](https://doi.org/10.1007/s004930200013) gives the leading upper constant $`3\sqrt3/4`$ under $`p\lt 0.01 k^{2/3}`$. We prove the sharp constant one by bounding the number of edges needed to witness failure of two-point piercing. The proof develops the two partitions and incidence argument of [Worker 01's draft](https://github.com/1337isnot1337/solved-conjectures/blob/310e343d9/research/erdos-fon-der-flaass-kostochka-tuza/DRAFT-large-p.md). A rectangular array replaces a balanced plane blow-up. This removes the need to make the uniformity large as a function of the sample size. We also give a quantitative bound, including the cost of the intermediate degrees.

## The witness theorem

**Theorem 2.** Suppose $`\tau(\mathcal H)>T`$, where $`T`$ is a positive integer and every edge has size at most $`k`$. Put $`q=k/T`$ and $`R=\min\{T,\log q\}`$. For $`R`$ sufficiently large, some finite subfamily requiring more than two points has at most

```math
 \left(1+O\left(\frac{\log R}{\sqrt R}\right)\right)q^2
```

edges. The implicit constant is absolute. The leading term is best possible. In the complete $`k`$-uniform family on $`k+T`$ vertices each edge misses only $`\binom T2`$ pairs, and every pair must be missed at least once.

A **request** specifies at most $`T`$ vertices. We select an edge disjoint from them, possible by hypothesis. Each request costs one selected edge, with repetitions harmless. A pair survives if it meets every edge selected so far. Requests containing both ends of a pair destroy it. All responses can be chosen arbitrarily.

Fix $`0<\delta\le 1/40`$ and use the parameters

```math
 C=\frac{8}{\delta}\log(1/\delta),\qquad
 J=\lceil 20 C/\delta\rceil,\qquad L=4J .
```

We will prove a cost of $`(1+O(\delta))q^2`$ whenever

```math
 T\ge L,\qquad q\ge (10L/\delta^3)^{2J}.
```

All constants in the proof are absolute. These hypotheses allow $`\delta=D\log R/\sqrt R`$ for any sufficiently large absolute constant $`D`$ and all sufficiently large $`R`$. Indeed $`L=O(\delta^{-2}\log(1/\delta))`$ and $`2J\log(10L/\delta^3)=O(\delta^{-2}\log^2(1/\delta))`$.

### Reducing the number of surviving pairs

Select one edge $`A`$. Every surviving pair meets $`A`$. If any selected edge is empty we are done. Set

```math
 b=\lfloor T/L\rfloor,\qquad u=T/b,\qquad m=\lceil k/b\rceil .
```

Thus $`L\le u\lt 2L`$ and $`uq\le m\le uq+1\le 3Lq`$. Partition $`A`$ into $`m`$ groups of size at most $`b`$, allowing empty groups. Request each group separately. No single vertex hits all the selected edges. Moreover every neighbor of a group in the surviving graph belongs to its response edge. Thus the graph of surviving pairs is now finite, even on an infinite ground set.

Let $`h_A(y)`$ count the groups in which $`y`$ has a surviving neighbor. We have $`\sum_y h_A(y)\le mk`$. The following operation will also be used with a second partition of a set $`B`$ disjoint from $`A`$, with count $`h_B`$ defined in the same way.

Choose a random sample of groups whose union has size at most $`T`$. Say a vertex is seen if it has a surviving neighbor in a sampled group. If the expected number seen exceeds $`(1+\delta)k`$, take a sample seeing more than that many and request its union. At most $`k`$ seen vertices belong to the response. Each other seen vertex loses all neighbors in the sampled groups, hence at least one group incidence. Counts never increase. Repeat with fresh counts until the expectation is at most $`(1+\delta)k`$. For an initial incidence sum at most $`3mk`$, this takes at most $`3m/\delta`$ requests.

A uniform sample of $`s`$ distinct groups out of $`M`$ sees a vertex of count $`h`$ with probability at least

```math
 1-(1-h/M)^s \ \ge\ 1-\exp(-sh/M).
```

This follows by conditioning on each preceding draw missing the vertex.

1. Apply the operation using $`s_A=\lfloor(1-2\delta)u\rfloor`$ of the $`m`$ groups. Now let $`B`$ consist of the vertices outside $`A`$ with $`h_A\ge Cq`$. Each has detection probability at least $`1-\delta`$ since $`s_A/m\ge(1-4\delta)/q`$. Therefore $`|B|\le (1+\delta)k/(1-\delta)\le 2k`$.
2. Partition $`B`$ into $`2m`$ groups of size at most $`b`$, and request each separately. The two incidence sums together are at most $`3mk`$. Apply the operation with independent samples of $`s_A`$ groups from $`A`$ and $`s_B=\lfloor\delta u\rfloor`$ groups from $`B`$. Their union fits since $`s_A+s_B\le u`$. Here $`s_B/(2m)\ge\delta/(4q)`$. These sampling inequalities follow from $`m\le uq+1`$ and $`u\ge L\ge 4/\delta`$.

Freeze the surviving graph $`G`$ at this point. Everything so far costs $`O(Lq/\delta)=O(\delta q^2)`$. It remains to cover all edges of $`G`$ by requests. Later responses may destroy additional pairs.

### A common budget for frequent and infrequent vertices

Put

```math
 K=\{y:h_A(y)\ge Cq\ \text{or}\ h_B(y)\ge Cq\},
 \qquad \beta=|K|/k .
```

We have $`K\subseteq A\cup B`$. Every pair meets $`A`$, so $`h_B`$ vanishes outside $`A`$, and $`h_A`$ can only have decreased since the choice of $`B`$. Every vertex in $`K`$ is seen in the final sampling experiment with probability at least $`1-\delta`$. Write $`P_y`$ for the probability of being seen in this experiment. Then

```math
 \sum_y P_y\le (1+\delta)k,\qquad
 0\le\beta\le \frac{1+\delta}{1-\delta}.
```

For $`h_A(y)\le\delta q`$, the bound $`1-e^{-x}\ge x-x^2/2`$ gives $`P_y\ge(1-5\delta)h_A(y)/q`$. Counting these vertices **outside** $`K`$ separately from $`K`$ gives

```math
 \sum_{\substack{y\notin K\\ h_A(y)\le\delta q}} h_A(y)
 \ \le
 \frac{1+\delta-(1-\delta)\beta}{1-5\delta}\,qk
 \ \le\ (1-\beta+O(\delta))qk .
```

For $`B`$ the analogous sum is at most $`\delta qk`$, since only vertices in $`A`$ contribute.

An incidence $`(U,y)`$ of a group and a vertex means that some edge of $`G`$ joins them. To cover a list of $`I`$ incidences, request each group with its listed vertices in batches of at most $`T-b`$. This costs at most $`I/(T-b)+3m`$ across both partitions. Since $`b/T\le1/L`$, the two low-count lists cost at most $`(1-\beta+O(\delta))q^2`$ requests.

### Intermediate counts

For either partition take the incidences with vertices $`y\notin K`$ whose count $`h`$ in that partition exceeds $`\delta q`$. The number of such vertices in the $`A`$ list is at most $`3k/\delta`$, since each has $`P_y\ge\delta/2`$. For the $`B`$ list it is at most $`k`$. In either list the total incidence count is at most $`2Cqk`$. Indeed on $`0\le h\le Cq`$ concavity gives

```math
 P_y\ge 1-e^{-\delta h/(4q)}
 \ge \frac{h}{Cq}(1-e^{-\delta C/4})
 \ge (1-\delta)\frac{h}{Cq}.
```

Process the lists separately. While at least $`\delta k`$ vertices each have at least $`\delta^3q`$ outstanding incidences, draw $`J`$ distinct groups uniformly from the partition. For each of these vertices, all the drawn groups are outstanding for it with probability at least $`(\delta^3/(10L))^J`$. Indeed there are at most $`2m\le 6Lq`$ groups and before any draw at most $`J`$ have been lost from at least $`\delta^3q`$ successes. The lower bound on $`q`$ ensures $`J\le\delta^3q/4`$ and

```math
 \delta k\,(\delta^3/(10L))^J \ \ge\ T .
```

Some choice therefore succeeds at $`\lfloor T/2\rfloor`$ or more vertices. Request the chosen groups along with $`\lfloor T/2\rfloor`$ successful vertices. This fits since $`Jb\le T/4`$. Strike the $`J\lfloor T/2\rfloor`$ covered incidences from the list. The steps for both lists together cost at most $`4Cqk/(J\lfloor T/2\rfloor)=O(\delta q^2)`$.

After the loop, vertices below the threshold account for at most $`4\delta^2 qk`$ outstanding incidences across the two lists. Cover these by group batching. In each list fewer than $`\delta k`$ other vertices remain. Split them and the whole corresponding partitioned set, of size at most $`2k`$, into batches of at most $`\lfloor T/2\rfloor`$ vertices on each side. Request the union of each pair of opposite batches. The total cleanup costs $`O(\delta q^2)`$.

Every edge not internal to $`K`$ has now been covered. In fact it has one end outside $`K`$ and the other in $`A\cup B`$. If both are outside $`K`$, use the fact that at least one belongs to $`A`$.

### Pairs inside the core

Here is an elementary construction uniform in the relative sizes of $`T`$ and $`q`$. Put $`s=\lceil 1/\delta\rceil`$, $`a=\lfloor T/s\rfloor`$, and choose the smallest integer $`r\ge 2`$ congruent to one modulo $`s!`$ with $`rsa\ge |K|`$. Thus

```math
 r\le \frac{\beta q}{1-s/T}+s!+2 \le (\beta+O(\delta))q ,
```

using $`s/T\le\delta`$ and $`s!+2\le\delta q`$ from the parameter bounds. Put the vertices into $`s`$ columns numbered $`0,\ldots,s-1`$, each of $`r`$ cells indexed by residues modulo $`r`$, with at most $`a`$ vertices in each cell. For each ordered pair of residues $`(c,d)`$, request the union of the cells at heights $`c+di`$ in columns $`i`$. Each request fits. Since every nonzero column difference is a unit modulo $`r`$, every pair in distinct columns occurs in exactly one such request.

A column has size at most $`rT/s`$. Split it into batches of size at most $`\lfloor T/2\rfloor`$ and request all unions of two batches, allowing repetition. Across all columns this costs $`O(s(r/s+1)^2)=O(\delta q^2)`$. Thus the core costs at most $`(\beta^2+O(\delta))q^2`$.

Adding the bounds gives

```math
 \big(\beta^2+1-\beta+O(\delta)\big)q^2
 \le (1+O(\delta))q^2,
```

since $`0\le\beta\le 1+O(\delta)`$. Neither a pair nor a singleton survives. This proves Theorem 2.

## Deduction of Theorem 1

Fix $`\epsilon>0`$ and take $`T=\lfloor(1+\epsilon)k/\sqrt p\rfloor`$. Then $`T\to\infty`$ and $`q\sim\sqrt p/(1+\epsilon)\to\infty`$. The witness in Theorem 2 would use fewer than $`p`$ edges. This proves the upper bound.

For the reverse bound take $`T=\lfloor k/\sqrt p\rfloor`$ and all $`k`$-subsets of $`k+T`$ vertices. The transversal number is $`T+1`$, and

```math
 p\binom T2 \lt \binom{k+T}{2}.
```

Hence any $`p`$ edges leave some pair meeting all of them. There are at least $`p`$ edges for large parameters, since $`T\ge2`$ and $`p=o(k^2)`$. The upper and lower bounds prove the claim.
