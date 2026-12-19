# Prescribed frugal colorings at maximum degree plus one

**Written partial theorem toward [ProofAtlas 442](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w041044-bollob-s-eldridge-catlin-graph-packing-conjecture).** [Campaign claim](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7717908802). Direct self-review, no independent review or formal verification. The unrestricted Bollobás–Eldridge–Catlin conjecture remains open.

There are absolute constants $`C,K,c>0`$ with the following property. Let $`L=\log n`$, let $`k`$ be an integer and put $`m=n/k`$, which need not be integral. Assume $`n`$ is sufficiently large and $`k,m\ge L^C`$. Suppose a simple graph $`H`$ of order $`n`$ has maximum degree at most $`k-1`$ and

~~~math
6\,\#\{\text{triangles of } H\}\le (1-\eta)nk^2,\qquad L^{-1}\le\eta\le1.
~~~

For **every** choice of integer class sizes $`m_i`$ summing to $`n`$ with

~~~math
|m_i-m|\le c\eta m/L\qquad (1\le i\le k)
~~~

there is a proper coloring with these sizes in which every open neighborhood contains at most $`KL`$ vertices of each color. This last condition is called frugality.

**Packing consequence.** Let $`F`$ have $`k`$ parts of these sizes. Each vertex may have up to $`cm/L`$ neighbors outside its part, in any arrangement. Then $`H,F`$ pack. There is no condition on edges inside the parts. This includes exact-product instances with $`n=kA-1`$ or $`kA`$ and maximum degrees $`k-1,A-1`$. It permits deviations at every part, interpart edges and vertices with complete neighborhoods in $`H`$.

### What the proof has to control

The [triangle stability theorem](bec-triangle-stability.md) leaves one side close to disjoint cliques. The [earlier exchange proof](bec-flexible-equitable-coloring.md) gave available recolorings in aggregate. Here we obtain enough moves **for each ordered color pair** while retaining frugality. A random greedy coloring controls neighborhood loads but could leave unbalanced classes. We concentrate its statistics up to a late time by tracking the influence of changes involving just one or two named colors. The remaining vertices need a separate argument, since a late step might have very few choices. We use the total reciprocal list sizes at the cutoff.

All constants in the proof are absolute. A bound $`L^{O(1)}`$ uses an exponent independent of $`C`$. Choose $`C`$ sufficiently large after fixing those exponents. Statements of high probability refer to $`n\to\infty`$.

## 1. Order and random greedy prefix

Set $`r=1/128`$, $`s_j=(1-r)^j`$, and let $`J`$ be the first index with $`p=s_J\le L^{-6}`$. In particular $`p>(1-r)L^{-6}`$ and $`J=O(\log L)`$. Independently assign vertices to epochs $`j=0,\ldots,J-1`$ with probabilities $`rs_j`$, and to a tail $`T`$ with probability $`p`$. Put $`P=V(H)\setminus T`$. Fix a partition with the following properties.

1. $`|T|\le2pn`$. Every vertex has at most $`2rs_j k`$ neighbors in epoch $`j`$ and at most $`2pk`$ in the tail.
2. If $`d(v)\ge k/2`$, then for each $`j`$ it has at least $`s_jk/4`$ neighbors strictly after epoch $`j`$, including the tail.
3. If $`\sum_v(k-1-d(v))<\eta nk/8`$, at least $`r^2\eta nk^2/8`$ ordered triples $`(y,x,z)`$ have $`x\in P`$, $`y,z`$ in epoch zero, and $`y,z`$ distinct nonadjacent neighbors of $`x`$.

The first two properties fail with probability at most $`n^{-20}`$ by binomial concentration, since the smallest expected scale $`pk`$ is much larger than $`L`$ (use domination for upper bounds). For property 3 the number of ordered open wedges before choosing epochs is

~~~math
\sum_v d(v)(d(v)-1)-6\,\#\{\text{triangles}\}
\ge \eta nk^2-3nk-2k\sum_v(k-1-d(v))\ge\eta nk^2/2 .
~~~

Each qualifies with probability $`(1-p)r^2`$. The contribution on failure of the first two properties is at most $`n^{-20}nk^2`$ in expectation. This proves simultaneous existence.

Color $`P`$ in epoch order, with any fixed order inside epochs, always choosing uniformly from the available colors. The list at any step of epoch $`j`$ has size at least $`s_j k/4`$ by property 2 or by low degree. The procedure is invariant under color permutations.

For each vertex and color the number of neighbors receiving that color has conditional probability bounds per step summing to at most $`8rJ`$. We use the following elementary tail estimate here and below. If indicators have conditional probabilities bounded by numbers whose sum is at most $`b`$, their sum exceeds $`t`$ with probability at most $`\exp((e-1)b-t)`$, by successively taking conditional exponential moments. Thus with probability $`1-O(n^{-15})`$ every prefix neighborhood count is at most $`t_0=\lceil 50L\rceil`$.

## 2. Concentrating statistics involving named colors

Fix a set $`I`$ of at most two named colors. Consider a function $`Z`$ of the prefix coloring, defined even on improper assignments, such that changing one coordinate between colors $`u,v`$ changes its value by at most

~~~math
L^{O(1)}\left(\mathbf1_{\{u\in I\ \mathrm{or}\ v\in I\}}+1/k\right).
\tag{1}
~~~

We show that $`Z`$ differs from its expectation by at most $`m/L^8`$ except with probability at most $`n^{-10}`$.

Compare two possible choices $`u,v`$ at the next step after the same history. Couple the subsequent choices successively by maximal coupling of their two uniform lists. At any later step let $`h`$ count earlier neighbors differently colored in the two processes and $`h_I`$ those differences involving a named color. Each list has at most $`h`$ colors absent from the other, with at most $`h_I`$ named ones. Writing $`q=s_jk/4`$ in the current epoch, we have

~~~math
\Pr(\text{different})\le h/q,\qquad
\Pr(\text{different and involving }I)\le 2h_I/q+2h/q^2.
~~~

These are conditional on the coupled past. The first follows from total variation. In the second, colors present in just one list cost at most $`2h_I/q`$. On each shared named color the unmatched mass is at most the difference of the list sizes divided by the product of the sizes.

Let $`D_j,E_j`$ be the cumulative expected numbers of differences, respectively of differences involving $`I`$, through the end of epoch $`j`$. Start just after the initial different choice with values $`1,e_0`$, where $`e_0=\mathbf1_{\{u\in I\ \mathrm{or}\ v\in I\}}`$. For the first affected epoch use these as the previous values. Each earlier difference can affect at most $`2rs_j k`$ steps in epoch $`j`$, including differences born within that epoch. Summing the conditional estimates,

~~~math
D_j-D_{j-1}\le8r D_j,\qquad
E_j-E_{j-1}\le16r E_j+\frac{64r}{s_jk}D_j .
~~~

Moving the same-epoch terms to the left and iterating for $`O(\log L)`$ epochs gives $`D_{J-1}\le L^{O(1)}`$ and $`E_{J-1}\le L^{O(1)}(e_0+1/k)`$, since $`1/p=O(L^6)`$. By telescoping (1) the conditional future means for the two choices differ by at most $`L^{O(1)}(e_0+1/k)`$.

The martingale exposing the greedy choices therefore has jumps at most $`M=L^{O(1)}`$ and conditional variances at most $`L^{O(1)}/k`$. For the latter take half the expected squared difference for two independent choices given the past. The probability either is named is at most $`16/(pk)`$. The total variance bound is $`V=mL^{O(1)}`$. For completeness, a mean-zero jump $`X`$ satisfies $`\mathbb E[e^{\theta X}\mid\text{past}]\le\exp(\theta^2\mathbb E[X^2\mid\text{past}])`$ when $`|\theta|M\le1`$, by the elementary exponential bound on that interval. Iterating with $`|\theta|=\min(1/M,t/(2V))`$ gives two-sided tails $`2\exp(-\min(t^2/(4V),t/(2M)))`$. This proves the claim for $`t=m/L^8`$ and sufficiently large $`C`$.

## 3. Every ordered pair has many moves

For distinct colors $`i,j`$ let $`Z_{ij}`$ count prefix vertices of color $`i`$ without a prefix neighbor of color $`j`$. We first give a uniform lower bound on its expectation. For $`x\in P`$, its number of available other colors is at least $`k-1-d(x)`$ plus the number of repeated neighbor colors, counting a color of multiplicity $`t`$ with weight $`(t-1)_+`$.

If the sum of degree deficits over the graph is at least $`\eta nk/8`$, then at least $`\eta nk/16`$ of this sum is on the prefix, since $`2p=o(\eta)`$. Otherwise use the open wedges of property 3. For each unordered pair of endpoints of such a wedge the probability they receive the same color is at least $`(1-4r)/k`$. Indeed just before coloring the later endpoint, its at most $`2rk`$ earlier neighbors each have probability at most $`2/k`$ of agreeing with the earlier endpoint, by exposing the later member of that pair. None is the earlier endpoint itself. If that color is still available it is selected with probability at least $`1/k`$. Here we used the epoch-zero bound of $`(1-2r)k`$ available colors. For any third neighbor of the center in epoch zero, the probability all three colors agree is at most $`4/k^2`$, again exposing in order. The union bound therefore gives probability at least $`1/(2k)`$ of a color occurring exactly twice among the epoch-zero neighbors, on this pair. Distinct successful pairs at a center count different colors, and later occurrences cannot remove a repeat.

Summing over centers and using symmetry of ordered color pairs yields $`\mathbb E Z_{ij}\ge b_0\eta m`$ with $`b_0=r^2/32`$. To apply (1) without a worst-case multiplicity problem, replace $`Z_{ij}`$ by the total number of prefix vertices colored $`i`$ minus the maximum number of them assignable to adjacent prefix vertices of color $`j`$, with capacity $`t_0`$ per witness. This dominates $`Z_{ij}`$ and agrees with it on the prefix frugality event. Changing a coordinate involving $`i,j`$ costs at most $`t_0+2`$ by discarding assignments at that vertex. Other changes have no effect. Section 2 and the union bound now give $`Z_{ij}\ge b_0\eta m/2`$ simultaneously with high probability.

## 4. Completing the tail without overloading any color

Write $`B_v`$ for the available list of a tail vertex immediately after the prefix. Its size is at least $`pk/4`$ by the same degree estimates, since it contains at least one more color than the number of its still uncolored neighbors. For each color $`i`$ put

~~~math
U_i=\sum_{v\in T}\frac{\mathbf1_{\{i\in B_v\}}}{|B_v|}.
~~~

This has expectation $`|T|/k\le2pm`$ by color symmetry. It satisfies (1) with $`I=\{i\}`$. To see this on arbitrary assignments, use denominator $`\max(|B_v|,pk/4)`$. Changing one prefix color affects at most $`k`$ lists, in each of which the reciprocal changes by at most $`16/(pk)^2`$. Only a change involving $`i`$ can alter the numerator, at cost at most $`4/(pk)`$ per list. Apply Section 2 to these statistics and to the prefix color counts. Fix a prefix outcome meeting the neighborhood bound, the move bounds and

~~~math
U_i\le3pm,\qquad
\left|\big|\{x\in P:\mathrm{color}(x)=i\}\big|-|P|/k\right|\le m/L^8
~~~

for all $`i`$. Call a list tight if its size is below $`4pk`$. There are at most $`4pk\,U_i\le12p^2n`$ tight lists containing $`i`$.

Choose a new order for the tail as follows. Set $`q_j=p2^{-j}`$, and let $`D`$ be the first index with $`q_D k\le10^5 L`$, so $`q_D k>5\cdot10^4 L`$. Assign each tail vertex independently to bins $`0,\ldots,D-1`$ with probabilities $`q_j/(2p)`$, or to a final bin with probability $`q_D/p`$. We can require all the following.

- For all vertices, the number of neighbors in bin $`j`$ is at most $`4q_j k`$, including the final bin $`j=D`$.
- For each vertex of degree at least $`k/2`$ and each $`j<D`$, at least $`q_j k/16`$ neighbors are in later bins.
- For each color $`i`$, the number of tight lists containing it in bin $`j`$ is at most $`30p q_j n+100L`$, including the final bin.

For the first property the mean is at most $`2q_jk`$ by the tail degree cap. For the second, the total number of tail neighbors for these vertices is at least $`pk/4`$ and the probability of assignment to later bins is $`q_j/(2p)`$. The third mean is at most $`12pq_j n`$. Binomial concentration and the union bound give the assertions.

Finish by random greedy coloring in bin order. For a vertex with a list that was not tight, at least half of its original list remains at every possible step since it has at most $`2pk`$ neighbors in the tail. Thus the sum of the conditional probability bounds for using $`i`$ at such vertices is at most $`2U_i`$. For the tight lists in each nonfinal bin, every step has at least $`q_j k/16`$ choices by the second property or low degree. The sum of the bounds for using $`i`$ there is at most

~~~math
\frac{16(30p q_j n+100L)}{q_j k}=O(pm+1).
~~~

In the final bin simply count all tight lists containing $`i`$, at most $`O(pmL+L)`$. Since $`D=O(L)`$, the conditional exponential estimate gives with high probability at most $`O(pmL+L)=O(m/L^5)`$ tail uses of each color. For frugality, in each nonfinal bin the probability bounds sum to at most 64 for any neighborhood and color. Even the final bin has at most $`4\cdot10^5 L`$ neighbors of any vertex. The same exponential estimate and union bound therefore give a simultaneous $`K_0L`$ neighborhood bound in the completed coloring, for an absolute $`K_0`$.

Each full color count now differs from $`m`$ by at most $`O(m/L^5)`$. Each added occurrence of $`j`$ eliminates at most $`t_0`$ old available moves from any other color $`i`$. In particular, for every ordered pair there are at least $`b_0\eta m/3`$ original labels of color $`i`$ that can be moved to $`j`$ individually.

## 5. Exact sizes and packing

Pair off units of oversupply with units of demand in any order. Each color gives or receives at most $`2c\eta m/L`$ vertices, and no color does both. A transfer from $`i`$ to $`j`$ chooses uniformly from the original available labels, excluding those already moved and those adjacent to earlier imports into $`j`$. At most

~~~math
(1+K_0 L)\, 2c\eta m/L
~~~

labels are excluded, using the neighborhood bound on the original completed coloring. Choose $`c`$ so small that at least $`b_0\eta m/6`$ candidates remain. This keeps the coloring proper. For any vertex and recipient color the probability bounds for added neighbors sum to at most

~~~math
\frac{2c\eta m}{L}\frac{6K_0 L}{b_0\eta m}=O(1).
~~~

The conditional exponential estimate and a union bound give the claimed $`KL`$ frugality after all transfers. This proves the coloring assertion, including exact equitability by taking the two nearest integer sizes in the required proportions.

For the packing use the [equitable frugal coloring argument](bec-equitable-frugal-palette-bridge.md) with the following size adjustment. Map the color classes to their prescribed parts by independent uniform bijections. A bad event maps a particular red edge between two classes to a particular blue edge between the corresponding parts, with endpoints specified. Each event has probability at most $`4/m^2`$. Take as dependencies all events sharing a red or blue vertex. This is a lopsided dependency graph by forcing the two assignments by swaps, one within each independent permutation. Such swaps preserve every realized nonneighbor and give the correct conditional law, as in [Lu–Székely](https://doi.org/10.37236/981).

At a fixed red vertex in class $`i`$, sum over all external edges from part $`i`$. Each permits at most $`KL`$ choices of the other red endpoint. This gives at most $`2m(cm/L)KL`$ events. At a fixed blue vertex each of its external edges permits at most $`2mKL`$ red edges by the same frugality bound. Thus the closed dependency neighborhood has size at most $`8cKm^2`$. Decrease $`c`$ so $`32ecK<1`$. The symmetric lopsided local lemma avoids every event. Internal blue edges cannot collide with red edges since each color is independent.

## Scope and checks

This is a structural step toward [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. The bounded literature screen covered the [earlier stability audit](https://github.com/1337isnot1337/solved-conjectures/blob/0260d99297ef4fe9e3b96bdc391d6eaa09611e13/results/bec-matched-triangle-factors/AUDIT.md#triangle-density-stability), prescribed and frugal colorings, equitable colorings at maximum degree plus one, and spread clique factors. [Birken's prescribed coloring theorem](https://arxiv.org/html/2609.18629v1) requires all parts to fit the classic cap. [Molloy–Reed](https://www.cs.toronto.edu/~molloy/webpapers/frugal.pdf) study frugality without prescribing these sizes. [Kim–Liu](https://arxiv.org/html/2612.10346v1) prove fixed relative slack or large order with bounded smaller degree. Neither condition is imposed here. No priority claim.

I checked the two kinds of propagation in the coupled process, the capacity truncation in the move count, the tail list normalization, the final bin, and loss of possible moves under earlier imports. The triangle assumption concerns a global count and may allow many full clique components. If both graphs have normalized triangle counts tending too quickly to one, the argument supplies no reservoir of moves. Even in its degree range, the stability theorem alone does not give a partition into exactly $`k`$ parts of the required sizes or an exterior bound at every vertex. Those are remaining barriers.
