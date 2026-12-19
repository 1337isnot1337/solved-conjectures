# Sharp asymptotics for local three-point transversals

This is a partial answer to the general local-transversal problem of Erdős, Hajnal and Tuza, stated on [page 277 of Fon-Der-Flaass, Kostochka and Woodall](https://kostochk.web.illinois.edu/docs/2000/dm1999FlaWoo.pdf). The [two-point theorem](LARGE-SAMPLE.md) uses a different argument. The fixed-sample questions of [Erdős 644](https://www.erdosproblems.com/644) remain open here.

Let $`f(k,p,3)`$ be the supremum of the transversal number of a family of $`k`$-element sets in which every subfamily of **at most** $`p`$ members can be met by at most three vertices. The ground set is arbitrary.

**Theorem.** If $`p\to\infty`$ and $`k/p^{1/3}\to\infty`$, independently of the relative rates, then

```math
 f(k,p,3)=(1+o(1))\,k/p^{1/3}.
```

We prove a witness bound. Suppose $`T\to\infty`$ and $`q=k/T\to\infty`$, with $`k,T`$ positive integers. If a hypergraph $`\mathcal H`$ of rank at most $`k`$ has transversal number greater than $`T`$, some subfamily of at most $`(1+o(1))q^3`$ edges has no transversal of size at most three.

## 1. Choosing a set forced into the responses

A **request** for a set of at most $`T`$ vertices selects a response, an edge of $`\mathcal H`$ disjoint from that set. We may choose which such edge to select. Each response costs one. A triple survives when it meets every response selected so far. Requesting a set containing the triple kills it. All choices can depend on the entire hypergraph.

It suffices to extract a subsequence with the asserted bound from every sequence of instances. Otherwise take a sequence violating it by a fixed positive fraction. We call a cost negligible at scale $`q^j`$ if, for each fixed positive tolerance, it can be made smaller than that tolerance times $`q^j`$ for all sufficiently large indices. Constants in lower-order terms may depend on the tolerance. All estimates below for lists of a given size are uniform over those lists and over earlier requests.

After subselection there exist sets $`X,W`$ with $`|X|=o(T)`$, $`|W|=(\beta+o(1))k`$ and $`0\le\beta\le1`$ with two properties.

1. Every edge avoiding $`X`$ misses only $`o(k)`$ points of $`W`$, uniformly.
2. For every fixed $`\rho>0`$ there exists $`\sigma>0`$ such that eventually, for every $`|P|\le\sigma T`$ and finite set $`Z`$ of at least $`\rho k`$ points outside $`W`$, some edge avoiding $`X\cup P`$ misses at least $`\sigma k`$ points of $`Z`$.

Indeed, take the supremum of the limiting ratios $`|W|/k`$ in property 1 over subsequences and choices with $`|X|=o(T)`$. This supremum is attained by diagonal selection. For each positive integer $`j`$ choose a later index within $`1/j`$ of the supremum in the size ratio, with both relative errors at most $`1/j`$. We can start with empty sets and the supremum is at most one. Failure of property 2 would allow a further subsequence with $`|P|=o(T)`$ on which every response avoiding $`X\cup P`$ misses only $`o(k)`$ points of a common set of $`\lceil\rho k\rceil`$ points outside $`W`$. Adding those points to $`W`$ and adjoining $`P`$ to $`X`$ contradicts maximality.

Include $`X`$ in all requests from now on. Put $`c=1-\beta`$. All responses contain at most $`(c+o(1))k`$ points outside $`W`$.

First make all surviving triples lie in a finite set and eliminate smaller transversals in $`O(q^2)`$ requests. Take a first response and split it into groups of size at most $`\lfloor T/4\rfloor`$. Request each group. For each such group split its response likewise, then request the initial group together with each of the new groups in turn. A surviving transversal needs three distinct points in successive responses along some branch. If a response is empty we are done.

## 2. Two counting devices

### Overlap with earlier responses

Fix an additional request $`Y`$ with $`|Y|\le T/3`$ and an initial set $`V_0`$ outside $`W`$ of size $`O(k)`$. Choose $`m`$ responses avoiding $`X\cup Y`$. At step $`i`$ minimize overlap with $`V_{i-1}`$ and enlarge $`V_{i-1}`$ to $`V_i`$ by adding every point of the response outside $`W`$. Let $`h k`$ be the minimum overlap with $`V_m`$ among all edges avoiding $`X\cup Y`$. Each chosen overlap is at most $`h k`$, every further such response spends at least $`h k`$ on $`V_m`$, and $`h\le c+o(1)`$.

A surviving triple disjoint from $`W`$ and not contained in $`V_m`$ has a trace of size one or two on $`V_m`$ meeting all $`m`$ responses. There is a set $`A\subseteq V_m`$ meeting every such trace with

```math
 |A|\le (h+O(m^{-1/2}))k .
```

Indeed let $`p_v`$ be the fraction of these responses containing $`v\in V_m`$, and put $`\lambda=m^{-1/2}`$ for large $`m`$. All appearances except possibly the first count towards the overlaps. Therefore

```math
 \sum_{v\in V_m\,:\,p_v\ge\lambda}p_v
 \le \frac{h k}{1-1/(m\lambda)}.
```

Choose a uniform response, keep its points of $`V_m`$ with frequency at least $`\lambda`$, then add all points of $`V_m`$ of frequency at least $`1-\lambda`$. The expected number added beyond the kept points is at most $`\lambda k/(1-\lambda)`$. If a trace uses a point of frequency below $`\lambda`$, its other point has frequency above $`1-\lambda`$. Otherwise the response already hits it at a kept point. The expectation proves the claim.

For pairs outside $`W`$ meeting all these responses, each pair leaving $`V_m`$ has a point in the intersection of their outside parts. This intersection has size at most $`h k`$ for $`m\ge2`$ by the second overlap.

### Records and batching

Split sets of size $`O(k)`$ into groups of size at most $`b=\lfloor T/L\rfloor`$ with $`L`$ a large fixed integer. Use full groups except possibly the last. There are $`O_L(q)`$ groups per set.

A record consists of a terminal point $`y`$ and a prefix of one or two group indices. It represents actual pairs or triples with this terminal and points in those groups. A specified set of possible third points, when needed, is included in the request. Requesting the groups and $`y`$ together kills all represented objects. Repeated groups are permitted.

A terminal is **seen** if the selected groups contain a whole prefix for it. A response avoiding these groups and the specified third points destroys a whole record for each seen terminal it misses. Records only disappear. With $`O_L(q^j k)`$ records for $`j=1,2`$, selecting responses deleting at least $`\gamma k`$ records per step costs $`O_{L,\gamma}(q^j)`$, negligible at scale $`q^{j+1}`$. If a random selection sees more than a given number of terminals in expectation, some selection does so.

**Batching rule.** Suppose there are $`O_L(q^j)`$ possible prefixes and at most $`M k`$ terminals, each with at most $`D q^j`$ records. Suppose at least $`T/2`$ places are free per request. The cost is negligible at scale $`q^{j+1}`$ provided $`L`$ is sufficiently large **after** $`M,D`$ and the desired error are fixed.

Choose a large fixed $`J`$ and take $`L\ge8J`$. While at least $`\delta k`$ terminals each have at least $`\delta q^j`$ outstanding records, draw $`J`$ distinct prefixes uniformly. For each of these terminals the probability of drawing only its outstanding prefixes has a positive lower bound depending on $`\delta,L,J`$ and the prefix bound. Since $`k/T\to\infty`$, some choice succeeds at $`\lfloor T/4\rfloor`$ or more terminals. A request covers $`J\lfloor T/4\rfloor`$ records. This costs $`O(MDq^{j+1}/J)`$. For terminals below threshold request each prefix together with its terminals in batches of $`\lfloor T/4\rfloor`$ at cost $`O(M\delta q^{j+1})+O_L(q^j)`$. The fewer than $`\delta k`$ other terminals can be combined with the whole underlying point sets by splitting each of the $`j+1`$ sets into batches of $`\lfloor T/8\rfloor`$ and taking all products. The underlying sets have size at most a fixed multiple of $`k`$ independent of $`L`$. This last cost is $`O(\delta q^{j+1})+O(q^j)`$. This proves the rule.

A one-group record can also require combining $`y`$ and the group with **every** point of an extra set of size $`O(k)`$. Repeat the preceding requests with successive batches of $`\lfloor T/4\rfloor`$ of the extra set, when at least $`3T/4`$ places were available. The factor is $`O(q)`$.

## 3. Triples contained in sets of size at most $`M k`$

For fixed $`M`$ and any $`U`$ with $`|U|\le M k`$, all triples contained in $`U`$ with at least one point outside $`W`$ can be killed at negligible cost at scale $`q^3`$.

Choose one terminal $`y\notin W`$ per such triple. Partition $`U`$ and record for $`y`$ the unordered pairs of groups of the other two points. Prefixes using a single group twice cost $`O_L(q^2)`$ by direct batching. Each terminal now has a simple graph of records. Fix small $`\rho>0`$ and take $`\sigma`$ from property 2. While some choice of groups of total size at most $`\sigma T`$ sees at least $`\rho k`$ terminals, use property 2 to destroy at least $`\sigma k`$ records in one request. This costs $`O_{L,\sigma,M}(q^2)`$.

Sample groups independently with probability $`a/q`$ in two independent rounds. For small fixed $`a>0`$ depending only on $`\sigma,M`$, the probability of exceeding $`\sigma T`$ in their union is at most $`1/8`$ by Markov's inequality. Take $`C`$ large compared with $`1/a`$. For a terminal with at least $`Cq`$ group vertices of graph degree at least $`Cq`$, the first round finds such a vertex and the second finds a neighbor with probability at least $`(1-e^{-aC})^2`$. Fewer than $`2\rho k`$ terminals have this property, since each would be seen within budget with probability greater than $`1/2`$.

For the other terminals remove records incident to group vertices of degree at least $`Cq`$. Each terminal has at most $`Cq`$ of these centers. Use the one-group rule with extra set $`U`$ to cover the removed records. In the remaining graph of a terminal let $`e`$ be the edge count and $`Z`$ the number seen by one round. With $`u=a/q`$,

```math
 \mathbb E Z=e u^2,\qquad
 \mathop{\mathrm{Var}} Z\le e u^2+2e C q u^3 .
```

Only incident pairs can contribute covariance. For $`e\ge D q^2`$ and large fixed $`D`$, Chebyshev's inequality gives a probability greater than $`1/2`$ of seeing an edge within budget. Again fewer than $`2\rho k`$ terminals qualify. Use the two-group rule on the remaining lists. For the two exceptional sets take all products of batches of their union and two batches from $`U`$ at cost $`O_M(\rho q^3)+O_M(q^2)`$. The choices of $`C,D`$ precede $`L`$. This proves the assertion.

## 4. Pairs with a specified set of possible roots

Let $`|Y|\le T/3`$. Consider a list of triples with a specified root in $`Y`$ and both other points outside $`W`$. The root can vary from triple to triple. Suppose $`V_0`$ outside $`W`$ has size $`O(k)`$ and every response avoiding $`X\cup Y`$ contains at least $`tk`$ points of $`V_0`$. We can kill the list at cost at most

```math
 \left(\frac94 F(t,c)+o(1)\right)q^2,\qquad
 F(t,c)=\max_{t\le h\le c}h(c-h).
```

Here and in estimates with a minimum overlap, one can replace $`c`$ by the actual upper bound $`1-|W|/k+\sup_{B\cap X=\varnothing}|W\setminus B|/k`$ over edges $`B`$, which converges to $`c`$. Errors are uniform for bounded $`|V_0|/k`$.

Apply Section 2 with this $`Y`$ and two responses. Keep surviving triples and project each onto its nonroot pair. Write $`V=V_2`$ and use its overlap $`h\ge t`$. Each pair leaving $`V`$ has one point in a set $`D\subseteq V`$ of size at most $`hk`$. Every further response avoiding $`X\cup Y`$ contains at most $`(c-h+o(1))k`$ points outside $`W\cup V`$.

### Pairs inside any bounded multiple of $`k`$ vertices

These cost negligibly at scale $`q^2`$. The point of the next argument is that $`Y`$ itself may be too large to use property 2 directly. We prove the assertion for pairs in any $`S`$ disjoint from $`W`$ with $`|S|\le M k`$.

Fix small $`\rho>0`$, obtain $`\sigma`$ from property 2 and decrease it below $`1/4`$. Choose an integer $`D_0`$ with $`1-\exp(-\sigma D_0/8)>1/2`$. Now choose $`\rho'>0`$ small compared with $`1/D_0`$, and obtain $`\sigma'\le\sigma`$ from property 2 for $`\rho'`$. Split $`Y`$ into a large fixed number $`s`$ of balanced parts, allowing empty parts, with $`s\ge16/\sigma`$ and each part of size at most $`\sigma'T/4`$. Each union of at most $`\lfloor\sigma s/4\rfloor`$ parts has size at most $`\sigma T/2`$ for large $`T`$.

Partition $`S`$ into groups. For each part $`j`$ record $`(y,i)`$ when a triple rooted in that part projects to an edge between $`y\in S`$ and group $`i`$. Record both orientations. A terminal is seen if it has a record between a chosen part and a chosen group. Use the union of chosen parts and groups for $`P`$ in property 2. Descend on the total number of records until both conditions hold.

- One part and groups of total size at most $`\sigma'T/2`$ see fewer than $`\rho' k`$ terminals.
- At most $`\lfloor\sigma s/4\rfloor`$ parts and groups of total size at most $`\sigma'T/2`$ see fewer than $`\rho k`$ terminals.

Each missed terminal loses at least one record including its part index. The cost is $`O_{s,L,M,\sigma'}(q)`$.

Let $`U_j`$ consist of points with at least $`Cq`$ group neighbors in part $`j`$. For large fixed $`C`$, sampling groups with probability $`a/q`$ for sufficiently small fixed $`a>0`$ sees each such terminal within the group budget with probability greater than $`1/2`$ when that part is chosen. This uses the Markov estimate of Section 3 with $`C`$ independent of $`L`$. Hence

```math
 |U_j|\le2\rho' k,\qquad
 \left|\bigcup_{j\in J}U_j\right|\le2\rho k
 \quad (|J|\le\lfloor\sigma s/4\rfloor).
```

Choose $`J`$ uniformly with the latter size. A vertex in at least $`D_0`$ sets belongs to the union with probability at least $`1-\exp(-\sigma D_0/8)>1/2`$. There are at most $`4\rho k`$ such vertices. Cover all pairs incident to them in $`S`$ by direct batches with $`Y`$ included at cost $`O_M(\rho q^2)+O_M(q)`$.

In each part cover all projected pairs having an endpoint outside $`U_j`$ by the one-group rule, taking that endpoint as terminal with $`Y`$ included in each request. The cost is negligible since $`s`$ is fixed. Write $`U'_j`$ for the sets obtained by removing vertices in at least $`D_0`$ sets. Then $`\sum_j |U'_j|\le D_0 M k`$. Cover each $`U'_j`$ internally by all pairs of batches of size $`\lfloor T/4\rfloor`$, with $`Y`$ included. The cost is

```math
 O\left(\sum_j |U'_j|^2/T^2\right)+O_s(q+1)
 \le O(\rho'D_0 M q^2)+O_s(q+1).
```

Taking $`\rho`$ small and then $`\rho'`$ small proves the assertion. Using two scales avoids multiplying the first error by $`s`$.

### Pairs leaving $`V`$

Let $`T'=T-|X|-|Y|\ge(2/3-o(1))T`$. Partition $`D`$ into groups and record for each terminal outside $`W\cup V`$ its neighboring groups. Request each group with $`Y`$ once. Every remaining neighbor of that group belongs to its response, so there are $`O_L(qk)`$ records.

For small fixed $`\epsilon>0`$ sample $`\lfloor T'/b\rfloor`$ groups uniformly without replacement, using all groups if fewer exist. If the expected number of seen terminals exceeds $`(c-h+\epsilon)k`$, take a realization exceeding that bound and request it with $`Y`$. At least $`\epsilon k/2`$ records disappear for large indices. Repeat to bring the expectation down to the bound at cost $`O_{L,\epsilon}(q)`$.

If $`D`$ is nonempty and $`L`$ is sufficiently large depending on $`\epsilon`$, the sampling fraction is at least

```math
 \frac{1}{q}\frac{2/3-\epsilon}{h+\epsilon}.
```

A terminal with $`r`$ records is seen with probability at least one minus the exponential of minus this fraction times $`r`$, by sampling without replacement. Thus terminals with $`r\le\epsilon^2 q`$ have altogether at most

```math
 (1+O(\epsilon))\frac{(c-h+\epsilon)(h+\epsilon)}{2/3-\epsilon}\,q k
```

records. Request each group with $`Y`$ and its listed terminals in batches of $`T'-b`$. This costs at most $`(\frac94 h(c-h)+O(\epsilon))q^2+O_L(q)`$. By the same detection bound only $`O_\epsilon(k)`$ other terminals remain. Adjoin these to $`V`$ and apply the preceding argument for pairs inside this enlarged set. That argument only needs the size bound and the nonroot points outside $`W`$. This proves Section 4.

## 5. Choosing the roots

Use the overlap construction of Section 2 with $`Y=V_0=\varnothing`$ and large fixed $`m`$. Write $`V=V_m`$, $`t k`$ for the minimum final overlap, and $`A`$ for the set found there. Pass to a subsequence on which the normalized overlap converges and use $`t`$ also for its limit. Put $`d=c-t`$. Every response to a request including $`X`$ uses at most $`(d+o(1))k`$ points outside $`W\cup V`$.

Use Section 3 on $`W\cup V`$. Each remaining triple with exactly one point in $`W`$ can be rooted there. Each triple outside $`W`$ that remains can be rooted in $`A`$. Split $`W`$ and $`A`$ separately into batches of size at most $`\lfloor T/3\rfloor`$. Apply Section 4 to each batch as $`Y`$, now with initial set $`V`$. The number of batches is at most $`(3(\beta+t)+O(m^{-1/2})+o(1))q`$. Thus we have killed these triples at cost at most

```math
 \left(\frac{27}{4}(\beta+t) F(t,c)+O(m^{-1/2})+o(1)\right)q^3 .
```

Only triples within $`W`$ and triples with two points of $`W`$ and terminal $`y`$ outside $`W\cup V`$ still require attention. If $`\beta=0`$ these cost negligibly. Partition $`W`$ into $`o(q)+1`$ batches of size at most $`\lfloor T/4\rfloor`$. Request every union of two batches, allowing repetition. For each such union all remaining terminals for that pair of batches are in its response, of size at most $`k`$. Request that union with successive batches of these terminals. All products of three batches cover the internal triples. We assume $`\beta>0`$ below.

## 6. Two points in $`W`$ and one external point

We now prove that the remaining cost, including triples internal to $`W`$, is at most

```math
 \left(\beta^3+3\beta^2d+\frac{\beta d^2}{4}+o(1)\right)q^3 .
```

The step that controls the coefficient of $`\beta^2d`$ is to cover many external records in the very requests covering the internal triples.

### Seeing external points

Partition $`W`$ into $`n=\lceil |W|/b\rceil`$ groups. For each terminal $`y`$ outside $`W\cup V`$ record the unordered pairs of groups containing the two points of $`W`$ of a surviving triple with terminal $`y`$. First request every group pair including repetitions. Each prefix now has at most $`k`$ terminals because they must belong to its response. Cover the repeated-group records by batches at cost $`O_L(q^2)`$. The others give a simple graph $`G_y`$ on the groups, with $`O_L(q^2 k)`$ records in total.

Fix small positive $`\epsilon,\rho`$. We will choose $`\rho`$ small enough for the construction in Section 7. Obtain $`\sigma`$ from property 2. Sample $`s=\lfloor(T-|X|)/b\rfloor`$ groups uniformly without replacement. Write $`P_y`$ for the probability the sample spans an edge of $`G_y`$. By descending on records as before, impose simultaneously

```math
 \sum_y P_y\le(d+\epsilon)k,\qquad
 \text{any groups of total size at most }\sigma T
 \text{ see fewer than }\rho k\text{ terminals}.
```

If the first bound fails, choose a sample exceeding the bound and request it. The response has at most $`(d+o(1))k`$ points outside $`W\cup V`$. If the second fails, use property 2. In either case a fixed positive multiple of $`k`$ records disappears, costing only $`O_{L,\sigma,\epsilon}(q^2)`$ requests.

For large fixed $`L`$ and then sufficiently large indices,

```math
 \frac{s}{n}=\frac{1+O(1/L)+o(1)}{\beta q}.
```

Choose a large fixed $`C`$ depending on $`\beta,\sigma,\epsilon`$. Call a group a center for $`y`$ if its degree in $`G_y`$ is at least $`Cq`$. Conditional on including a specified center, the sample finds one of its neighbors with probability at least $`1-\epsilon`$. Indeed the probability of missing all its neighbors is at most $`\exp(-(s-1)Cq/(n-1))`$. Further, for each group $`i`$,

```math
 \#\{y:i\text{ is a center for }y\}\le2\rho k.
```

To see this, include $`i`$ and choose $`\lfloor\sigma T/(2b)\rfloor`$ other groups uniformly without replacement. For $`L`$ large this fits in $`\sigma T`$. The same exponential bound gives probability greater than $`1/2`$ for each of the displayed terminals, and the second descent bound applies.

Take $`0<\delta<1`$ small and later take $`0<\xi<1`$ sufficiently small. The terminals with $`P_y\ge\xi`$ number only $`O_\xi(k)`$. Use Section 3 on their union with $`W`$. Work henceforth with the other terminals. All ensuing counts refer to the graphs at the end of the descent, so killing extra triples cannot increase the cost.

Let $`r_y`$ count groups of degree at least $`\delta q`$. For a constant $`K`$ depending on $`\delta,\beta`$, independently of large $`L`$, we have

```math
 P_y\ \ge\ K^{-1}\min\{r_y/q,1\},\qquad
 r_y\le K\xi q,\qquad \sum_y r_y\le 2K q k .
```

For the first inequality take two independent uniform samples of $`\lfloor s/2\rfloor`$ groups each, and pad their union uniformly to size $`s`$. The resulting sample is uniform by symmetry. The first sample finds one of these $`r_y`$ groups with probability at least $`1-\exp(-\lfloor s/2\rfloor r_y/n)`$. Given such a choice, the second finds a neighbor with probability at least $`1-\exp(-\lfloor s/2\rfloor\delta q/n)`$. The two remaining inequalities follow for $`K\xi<1`$.

### Charging centers and sparse records to one budget

Let $`h_y`$ be the number of centers and $`e_y`$ the number of edges with **both** endpoint degrees below $`\delta q`$. Put

```math
 H=\sum_y h_y,\qquad E=\sum_y e_y .
```

For suitable choices of the constants,

```math
 \frac{H}{\beta q}+\frac{E}{\beta^2 q^2}
 \le (d+O(\epsilon))k. \tag{1}
```

Here are the sampling details. Let $`p_j=(s)_j/(n)_j`$ be the probability of including $`j`$ specified groups, with falling factorials. Write $`Z`$ for the number of the $`e_y`$ edges spanned and $`\mu=e_y p_2`$. Then

```math
 \mathbb E Z^2\le \mu+2e_y\delta q\,p_3+e_y^2p_4
 \le (1+O_\beta(\delta))\mu+\mu^2 .
```

The first inequality counts ordered incident pairs and disjoint pairs separately, and $`p_4\le p_2^2`$. By Cauchy–Schwarz, $`P_y\ge \mu^2/\mathbb E Z^2`$ for $`\mu>0`$, so $`\mu=O_\beta(\xi)`$. Also $`h_y p_1=O_\beta(K\xi)`$.

Use the union bound with the first pairwise correction on the events of including a center with a neighbor and the events of including both ends of one of the $`e_y`$ edges. Center events have probability at least $`(1-\epsilon)p_1`$. The center and the two endpoints of a sparse edge are distinct. Therefore

```math
 P_y\ge(1-\epsilon)h_y p_1+\mu
   -\binom{h_y}{2}p_2-h_y e_y p_3
   -e_y\delta q\,p_3-\tfrac12 e_y^2p_4 .
```

Take $`\delta`$ small enough in terms of $`\epsilon,\beta`$, then $`\xi`$ sufficiently small in terms of these and $`K`$. Since $`p_2\le p_1^2`$ and $`p_3\le p_1p_2`$, the subtracted terms are at most $`O(\epsilon)(h_y p_1+\mu)`$. Finally $`p_j=(1+O(\epsilon))/(\beta q)^j`$ for $`j=1,2`$ by taking $`L`$ large. Summation proves (1).

Cover the $`E`$ records by prefix requests with terminal batches of $`T-|X|-2b`$, at cost

```math
 (1+O(1/L)+o(1))E/T+O_L(q^2).
```

### Intermediate degrees

An edge not charged above has an endpoint of degree in $`[\delta q,Cq)`$. For each such endpoint $`i`$ of $`G_y`$ use its list of neighbors $`j`$. We need to cover records $`(i,j,y)`$. Across all $`i`$ there are at most $`2Kqk`$ lists and $`2KCq^2k`$ records.

For each fixed $`i`$, while at least $`\zeta k`$ terminals each have at least $`\zeta q`$ remaining neighbors, draw $`J`$ distinct group indices $`j`$. As in the batching rule, a choice exists common to at least $`\lfloor T/4\rfloor`$ of those lists. Request group $`i`$, the $`J`$ groups and these terminals together. Take $`J`$ large depending on $`K,C`$ and the desired error, then $`L\ge8(J+1)`$. This costs $`O(KC q^3/J)`$. Lists with fewer than $`\zeta q`$ neighbors can be covered directly by prefix and terminal batching for $`O(K\zeta q^3)+O_L(q^2)`$ requests. For each $`i`$ fewer than $`\zeta k`$ other terminals remain. Take products of their batches and batches of all $`W`$, with group $`i`$ included. This costs $`O(L\zeta q^3)+O_L(q^2)`$ in total. We may take $`\zeta`$ small after $`L`$. Thus the intermediate cost is negligible.

## 7. One array for the centers and the internal triples

For each center occurrence $`(i,y)`$ we will cover all triples consisting of $`y`$, a point of group $`i`$ and any other point of $`W`$. Put

```math
 a=\frac{H}{\beta q k},\qquad
 w=\beta+u,\qquad u\ge0,\qquad u(\beta+u)=\beta a .
```

By (1), $`a\le d+O(\epsilon)`$. Our goal for these occurrences **and** the internal triples is a cost of $`(w^3+o(1))q^3`$.

Fix a large integer $`l\ge3`$ and small positive slack $`\eta`$. Take the least integer $`R\ge2`$ congruent to one modulo $`l!`$ with $`R\ge(1+\eta)w q`$. Thus $`R=(1+\eta)wq+O_l(1)`$. Form $`l`$ columns numbered from zero to $`l-1`$, each with $`R`$ cells indexed by residues modulo $`R`$.

Distribute the $`n`$ groups into the $`lR`$ cells so that each cell has at most $`\lceil n/(lR)\rceil`$ groups and at most $`H/(lR)+2\rho k`$ center occurrences. For this, sort groups in decreasing order of their numbers of occurrences and deal cyclically through the cells. The difference between the first and last cell loads is at most the first group load, by comparing the last entry of each round to the first of the next and padding with zeros. That first load is at most $`2\rho k`$ by Section 6. In each cell divide the occurrences as evenly as possible among $`R`$ labels $`g`$.

For each triple of residues $`(g,j,i)`$ request the cells at heights

```math
 g x^2+j x+i \pmod R
```

in columns $`x`$. Include all points in those cells and all terminals of occurrences assigned label $`g`$ in them. The number of places used apart from $`X`$ is at most

```math
 \frac{|W|}{R}+2l b+\frac{H}{R^2}+\frac{2\rho l k}{R}+l .
```

Dividing the first and third terms by $`T`$ gives at most

```math
 \frac{\beta}{(1+\eta)w}+\frac{\beta a}{(1+\eta)^2w^2}+o(1)
 \le\frac{1}{1+\eta}+o(1),
```

since $`w^2=\beta w+\beta a`$. For fixed $`l,\eta`$ choose $`\rho`$ small in Section 6, then $`L`$ sufficiently large. This leaves space for $`X`$ as well.

Every nonzero difference of column numbers is a unit modulo $`R`$. Thus three specified cells in distinct columns lie in a request, by the Vandermonde determinant. For a specified center occurrence and a cell in any other column, the label fixes $`g`$. The two equations in $`j,i`$ are solvable since the column difference is a unit. This covers the occurrence with every point of every other column.

Each column has at most $`|W|/l+2Rb`$ points, hence $`O(k/l)`$ by taking $`L`$ large compared with $`l`$. For internal triples with two points in one column take all products of two batches of that column and one batch of $`W`$, with batch size $`\lfloor T/4\rfloor`$. This costs $`O(q^3/l)+O_l(q^2)`$. For each group $`i`$ combine it with batches of its terminals and batches of its own column. The cost over all groups is

```math
 O\big((H/T+n)(q/l+1)\big)=O(q^3/l)+O_{L,l}(q^2).
```

Together with the $`R^3`$ array requests this proves the goal by choosing $`l`$ large and $`\eta`$ small. These choices precede $`\rho,C,\delta,\xi,J,L`$ in Section 6.

Since $`u^3=\beta u(a-u)\le\beta a^2/4`$, the cost of the array, cleanup and sparse records divided by $`q^3`$ is, up to arbitrarily small errors, at most

```math
 \begin{aligned}
  w^3+\beta^2(d-a)
  &=\beta^3+3\beta^2a+u^3+\beta^2(d-a)
  \\ &\le \beta^3+3\beta^2d+\beta d^2/4+O(\epsilon).
 \end{aligned}
```

This proves the bound announced in Section 6.

## 8. Adding the costs

It remains to check

```math
 \beta^3+3\beta^2d+\beta d^2/4
 +\frac{27}{4}(\beta+t)F(t,c)\le1,\qquad
 c=1-\beta,\quad d=c-t,\quad 0\le t\le c .
```

For $`t\ge c/2`$ we have $`F=t(c-t)`$. Put $`z=\beta+t`$. Since $`t\le c z`$, the last term is at most $`(27/4)c z^2(1-z)\le c`$. The first three terms sum to at most $`\beta`$, since $`d\le c/2`$ and $`\beta^2+3\beta c/2+c^2/16\le1`$.

For $`t\le c/2`$ we have $`F=c^2/4`$. The expression is convex in $`d`$ on $`[c/2,c]`$. The first endpoint was just checked. At the other endpoint it is

```math
 \beta^3+3\beta^2 c+\frac{31}{16}\beta c^2
 \le(\beta+c)^3=1 .
```

For any fixed excess choose $`m`$ large enough in Section 5 and all the indicated errors sufficiently small. Every group count parameter and every sampling constant is fixed before letting $`T,q`$ grow. The argument contradicts a fixed positive excess along a sequence and proves the witness bound.

## Deduction of the theorem

For fixed $`\epsilon>0`$ take $`T=\lfloor(1+\epsilon)k/p^{1/3}\rfloor`$. A transversal number above $`T`$ would give a witness of fewer than $`p`$ edges. Conversely, with $`T=\lfloor k/p^{1/3}\rfloor`$ take all $`k`$-subsets of a set of size $`k+T`$. Their transversal number is $`T+1`$ and

```math
 p\binom{T}{3}\lt\binom{k+T}{3}.
```

Hence any $`p`$ edges leave some triple meeting them all. There are at least $`p`$ edges for large parameters, since $`T\to\infty`$ and $`p=o(k^3)`$. This proves both bounds.

The same conclusion holds under the exactly-$`p`$ test for families of size at least $`p`$. If smaller families are admitted, the extremum for that convention is $`\max\{p-1,f(k,p,3)\}`$ because $`p-1`$ disjoint edges pass vacuously.
