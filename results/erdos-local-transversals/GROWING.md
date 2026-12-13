# Sharp asymptotics for local transversals of every fixed size

**12 December 2026.** [Sources, attribution and checks](GROWING-CHECKS.md) · [Research question](https://kostochk.web.illinois.edu/docs/2000/dm1999FlaWoo.pdf)

For integers $`p\ge r\ge1`$, let $`f(k,p,r)`$ be the supremum of the transversal numbers of families of $`k`$-element sets in which every subfamily of **at most** $`p`$ members can be met by at most $`r`$ vertices. The ground set is arbitrary.

**Theorem 1.** For every fixed positive integer $`r`$,

```math
 f(k,p,r)=(1+o(1))\frac{k}{p^{1/r}}
 \qquad\text{as}\quad p\to\infty,\qquad k/p^{1/r}\to\infty.
```

There is no further restriction on the relative growth rates. Complete uniform families attain the leading term. This answers the Erdős–Hajnal–Tuza extremal question asymptotically in this regime. The fixed-sample questions of [Erdős 644](https://www.erdosproblems.com/644) remain open here.

We prove a sharp witness bound. Rank at most $`k`$ means that each edge has at most $`k`$ vertices. We write $`\tau`$ for the minimum number of vertices meeting every edge, with value infinity if no finite transversal exists.

**Theorem 2.** Fix $`r\ge1`$. Let $`T\to\infty`$ and $`q=k/T\to\infty`$ with $`k,T`$ positive integers. If $`\mathcal H`$ has rank at most $`k`$ and $`\tau(\mathcal H)>T`$, a subfamily of at most $`(1+o(1))q^r`$ edges already has transversal number greater than $`r`$.

The leading term in Theorem 2 cannot be reduced. In the complete family of $`k`$-subsets of a set of size $`k+T`$, each edge misses just $`\binom Tr`$ of the $`\binom{k+T}r`$ candidate transversals of size $`r`$.

## Proof outline

A request names vertices and selects an edge missing all of them. The main difficulty is that the possible transversals can involve far more than $`k`$ vertices. We identify a set of at most $`k`$ vertices nearly all of which must appear in every response after a small preliminary exclusion. We call such a set a core. At negligible cost we can ensure that every surviving transversal meets the core and avoids any **one prescribed** small multiple of $`k`$ vertices outside it.

We partition the core into groups. Each time a group is chosen we can exclude it, find another core and continue. Groups from several different cores can be used together. A new group records as prerequisites all groups whose exclusion produced its core. A transversal will be contained in the union of at most $`r`$ groups together with their prerequisites, counting $`r`$ groups in total.

Finally we apply polynomial interpolation to the groups. For each polynomial we take the matching groups whose prerequisites also match. One response can serve many different choices of prerequisites. We bound the resulting request sizes by controlling repeated occurrences of a vertex in different cores. This is where the freedom to exclude a prescribed set outside each core is needed.

## 1. Requests and costs

For a hypergraph $`\mathcal A`$ and vertex set $`P`$ write $`\mathcal A(P)`$ for its edges disjoint from $`P`$. To **kill** a set of vertices means to select an edge missing that set. The cost of a collection of vertex sets is the minimum number of edges needed to kill them all. Costs can be added, and selecting the same edge twice is harmless. A surviving set meets every selected edge.

Throughout the proof all auxiliary ranks are fixed. We often work with $`\tau(\mathcal A)>\theta T`$ for fixed $`0\lt\theta\le1`$. A request for $`P`$ with $`|P|\le\theta T`$ selects a response in $`\mathcal A(P)`$. Also $`\tau(\mathcal A(P))>\theta T-|P|`$, since a transversal there together with $`P`$ meets every edge of $`\mathcal A`$.

**Elementary bound.** For any fixed $`s\ge0`$, all sets of at most $`s`$ vertices cost $`O_{\theta,s}(q^s)`$. In particular, if $`|P|\le\theta T/2`$, at that same order of cost we can kill $`P`$ together with each possible set of at most $`s`$ additional vertices.

For $`s=0`$, take one edge. For larger $`s`$, choose an edge, split it into $`O_\theta(q)`$ groups of size at most $`\lfloor\theta T/2\rfloor`$ and apply the bound for $`s-1`$ in the family avoiding each group. Every survivor must use a vertex of some group. The assertion with $`P`$ follows by working in $`\mathcal A(P)`$. This argument also covers infinite ground sets.

## 2. Cores and a negligible cost lemma

**Lemma.** Fix $`m\ge1`$, $`M\ge1`$, $`0\lt\theta\le1`$ and $`\epsilon>0`$. For sufficiently large $`T,q`$, every rank-at-most-$`k`$ family $`\mathcal A`$ with $`\tau(\mathcal A)>\theta T`$ has sets $`X,W`$ with the following properties.

1. $`|X|\le\epsilon T`$, $`|W|\le k`$ and every edge of $`\mathcal A(X)`$ misses at most $`\epsilon k`$ vertices of $`W`$.
2. For **each** set $`Z`$ disjoint from $`W`$ with $`|Z|\le Mk`$, all $`m`$-sets meeting $`Z`$ or disjoint from $`W`$ can be killed at cost at most $`\epsilon q^m`$ in $`\mathcal A`$. The selected edges may depend on $`Z`$.

### 2.1. Maximality

Use induction on $`m`$, with all the other parameters arbitrary. If the lemma fails, consider a sequence of counterexamples with $`T,q\to\infty`$. Pass to a subsequence and choose sets $`X,W`$ with $`|X|=o(T)`$, $`|W|\le k`$ such that every edge avoiding $`X`$ misses only $`o(k)`$ points of $`W`$, uniformly. Maximize the limiting value of $`|W|/k`$ over such choices and subsequences. The supremum is attained by diagonal selection. For each $`j`$ choose a later instance within $`1/j`$ of the supremum in the ratio and within $`1/j`$ in both relative errors. Empty sets are available.

For each fixed $`\rho>0`$ there is a fixed $`\sigma>0`$, which we can decrease below $`\theta/8`$, with the following property eventually. For every $`|P|\le\sigma T`$ and every finite $`B`$ of at least $`\rho k`$ vertices outside $`W`$, some edge avoiding $`X\cup P`$ misses at least $`\sigma k`$ vertices of $`B`$.

Otherwise take a further subsequence with $`|P|=o(T)`$ and $`\lceil\rho k\rceil`$ new points of which every such edge misses only $`o(k)`$. Adjoin $`P`$ to $`X`$ and the new points to $`W`$. The enlarged set has size at most $`k+o(k)`$ by considering one response, so we can trim it to size at most $`k`$ at a loss of only $`o(k)`$. This contradicts maximality.

It will suffice to show that the cost of the $`m`$-sets meeting a prescribed $`Z`$ outside $`W`$ of size at most $`Mk`$ is $`o(q^m)`$, uniformly for every fixed $`M`$. For the sets avoiding $`W`$, take one edge $`E`$. Any survivor avoiding $`W`$ meets $`E\setminus W`$, which we may add to $`Z`$ using $`M+1`$.

### 2.2. Finding a second point

Take small fixed $`\rho>0`$. Use the maximality property with $`P=\varnothing`$ repeatedly on the intersection of $`Z`$ with the edges so far, starting with $`Z`$. After a bounded number of edges the intersection has size less than $`\rho k`$. All $`m`$-sets meeting this intersection can be killed by batching its vertices in sets of size at most $`\lfloor\theta T/4\rfloor`$ and using the elementary bound for $`m-1`$. This costs

```math
 O_{\theta,m}(\rho q^m+q^{m-1}).
```

For $`m=1`$ this proves the assertion since $`\rho`$ is arbitrary. For $`m\ge2`$, let $`S`$ be the union of the bounded list of edges, so $`|S|\le M_1 k`$ for some fixed $`M_1\ge1`$. For every remaining set meeting $`Z`$, choose $`y`$ in its intersection with $`Z`$. Some edge of the list misses $`y`$. Thus the set contains another point $`x\in S`$.

Let $`L`$ be a large fixed integer and split $`S`$ into groups of size $`b=\lfloor T/L\rfloor`$, apart from the last. For each group $`G`$, apply the induction hypothesis to $`\mathcal A(G)`$ with $`\theta/2`$, obtaining $`X_G,W_G`$. We can take all the relative errors there to tend uniformly to zero as $`T,q`$ grow, by the uniform statement for every fixed tolerance and then a diagonal choice. Thus $`|X_G|=o(T)`$ and each edge avoiding $`G\cup X_G`$ misses only $`o(k)`$ points of $`W_G`$.

Use the induction hypothesis with $`Z\setminus W_G`$ to kill all remaining sets with $`x\in G`$ and $`y\notin W_G`$. Indeed, removing $`x`$ leaves an $`(m-1)`$-set meeting $`Z\setminus W_G`$ and the selected edges avoid $`G`$. The sum of these costs over $`O_{L,M_1}(q)`$ groups is $`o(q^m)`$.

### 2.3. Combining the remaining incidences

It remains to cover the incidences $`(G,y)`$ with $`y\in Z\cap W_G`$. To cover one it suffices to put all of $`G`$ and $`y`$ into a batch of size at most $`\theta T/2`$. The elementary bound then allows all the other $`m-2`$ vertices at cost $`O_{\theta,m}(q^{m-2})`$ per batch. We will make the number of batches arbitrarily small relative to $`q^2`$.

Choose a small fixed $`\rho'>0`$ and let $`\sigma`$ correspond to $`\rho'`$ in Section 2.1. Any collection of at most $`\lfloor\sigma L/2\rfloor`$ groups has fewer than $`\rho'k`$ distinct incident vertices in $`Z`$. Otherwise use the union of the groups and their $`X_G`$ as $`P`$. Its size is at most $`\sigma T`$ eventually. Some response would miss at least $`\sigma k`$ of the incident vertices, although it misses only $`o(k)`$ in each of a bounded number of $`W_G`$.

For all large $`L`$ there is a constant $`D`$ **independent of** $`L`$ such that fewer than $`2\rho'k`$ vertices are incident with at least $`Dq`$ groups. To see this, sample $`\lfloor\sigma L/2\rfloor`$ groups uniformly without replacement, taking all if necessary. There are at most $`3M_1Lq`$ groups, so for sufficiently large $`D`$ each such vertex is seen with probability at least $`1-\exp(-\sigma D/(9M_1))>1/2`$. Use the preceding bound on the union. Cover these vertices against all of $`S`$ by products of batches of size at most $`\lfloor\theta T/4\rfloor`$, using $`O_{\theta,M_1}(\rho' q^2+q)`$ batches in total.

Of the other incidences there are at most $`MDqk`$. Choose a large fixed integer $`J`$, take $`L\ge4J/\theta`$ sufficiently large and then fix small $`\zeta>0`$. While at least $`\zeta k`$ vertices each have at least $`\zeta q`$ remaining incidences, draw $`J`$ distinct groups uniformly. For each such vertex the probability that all $`J`$ are incident with it is bounded below by a positive constant depending only on $`J,L,M_1,\zeta`$. The expected number of common vertices exceeds $`\lfloor\theta T/4\rfloor`$ for large $`q`$. Put that many common vertices and those $`J`$ groups into one batch and delete the covered incidences. This takes $`O_\theta(MDq^2/J)`$ batches.

At termination the vertices of degree below $`\zeta q`$ account for at most $`M\zeta qk`$ incidences. Take each group with successive batches of its listed vertices, at cost $`O_\theta(M\zeta q^2)+O_{L,M_1}(q)`$ batches. The fewer than $`\zeta k`$ remaining vertices can again be combined with all of $`S`$, using $`O_{\theta,M_1}(\zeta q^2+q)`$ batches.

First make $`\rho`$ small, fixing $`M_1`$. Then make $`\rho'`$ small, fixing $`D`$, then $`J`$ large, then $`L`$ sufficiently large, then $`\zeta`$ small. Every error can be made arbitrarily small in units of $`q^m`$ for large indices, uniformly in $`Z`$. This contradicts the counterexamples and proves the lemma.

## 3. Groups and prerequisites

Return to $`\mathcal H`$ in Theorem 2. First kill all sets of fewer than $`r`$ vertices at cost $`O_r(q^{r-1})`$. Fix $`0\lt\eta\le1/20`$, take a large fixed integer $`L\ge 2r`$ and put $`b=\lfloor T/L\rfloor`$. Other constants specified below are also fixed before $`T,q`$ grow.

We construct a finite partially ordered set of nodes. A node $`v`$ carries a group $`G_v`$ of at most $`b`$ vertices. An **ideal** is a set of nodes containing all strict predecessors of every node in it. A node's strict predecessor set, also called its prerequisite set, is an ideal. Node identities are distinct even when the associated groups happen to agree.

Process all ideals $`P`$ of size $`j`$ for $`j=0,\ldots,r-1`$ in that order, starting with the empty ideal. Write

```math
 Y_P=\bigcup_{v\in P}G_v,\qquad \mathcal H_P=\mathcal H(Y_P).
```

Since $`|Y_P|\le rb\le T/2`$, the lemma applies to $`\mathcal H_P`$ with $`\theta=1/2`$, $`m=r-j`$ and fixed parameters $`M,\epsilon`$ to be specified. Write $`X_P,W_P`$ for its outputs. Define

```math
 U_P=W_P\setminus\bigcup_{Q\subsetneq P} W_Q ,
```

where here and below only ideals index the sets. **Process the whole level before creating any of its nodes.** Once $`W_P,U_P`$ are known for every ideal of size $`j`$, thin each $`U_P`$ to a set $`U'_P`$ by Section 3.1. Partition $`U'_P`$ into groups of size $`b`$, apart from a possible last smaller group. For each such group create a node whose strict predecessors are exactly $`P`$. Its group is permanent. No deleted occurrence is ever assigned to a node. No new ideal of size at most $`j`$ can result, so this inductive definition is well posed. The sets $`U_P`$ and $`U_Q`$ are disjoint for comparable distinct ideals.

Here are useful size bounds. There are at most $`3Lq`$ new nodes per ideal for large $`T,q`$. For fixed $`a`$ the number of ideals of size $`a`$ is at most

```math
 (3\cdot 2^a L q)^a.
```

Indeed add their nodes in an order respecting the prerequisites. Each next node has a prerequisite set among at most $`2^a`$ subsets of the preceding nodes. The same argument shows that for a specified ideal $`Q`$, at most $`(3\cdot 2^r Lq)^d`$ ideals of size at most $`r`$ extend it by exactly $`d`$ nodes. We can order the members of $`Q`$ first.

### 3.1. Repetitions

Take a small constant $`\delta>0`$. At level $`j`$, for each ideal $`Q`$ of size less than $`j`$ set $`d=j-|Q|`$. Let $`Z_{Q,j}`$ consist of vertices outside $`W_Q`$ belonging to $`U_P`$ for at least $`\delta q^d`$ different ideals $`P\supset Q`$ of size $`j`$. This uses only information already available at level $`j`$. For the eventual application of the lemma set $`Z_Q=\bigcup_{|Q|\lt j\lt r} Z_{Q,j}`$, including the empty union when appropriate. The extension count and $`|U_P|\le k`$ give

```math
 |Z_Q|\le k\delta^{-1}\sum_{d=1}^{r-1}(3\cdot 2^r L)^d.
```

Thus we can and do take $`M`$ in the lemma larger than the displayed coefficient and at least one, without needing to know the cores in advance.

For $`|P|=j`$ use

```math
 U'_P=U_P\setminus\bigcup_{Q\subsetneq P} Z_{Q,j}.
```

In particular $`U'_\varnothing=W_\varnothing`$. The groups defining $`Y_P`$ throughout are the actual groups created after thinning at their respective levels. For fixed $`Q,y,d`$, the number of extensions $`P`$ of $`Q`$ by $`d\ge1`$ nodes with $`y\in U'_P`$ is less than $`\delta q^d`$. If $`y\in W_Q`$ it is zero, and otherwise this follows from the deletion rule.

### 3.2. What the groups cover

For every ideal $`P`$ of size $`j\lt r`$ select the following edges of $`\mathcal H_P`$.

* Kill all sets of size less than $`r-j`$ using the elementary bound.
* Kill all $`(r-j)`$-sets avoiding $`W_P`$ or meeting $`Z_P`$ by the lemma.

By the ideal counts the total cost is at most

```math
 O_{r,L}(q^{r-1})+O_{r,L}(\epsilon q^r).
```

In particular the coefficient of $`\epsilon`$ here is independent of $`M`$ and $`\epsilon`$.

Every surviving $`r`$-set $`e`$ lies in the union of the retained groups of an ideal of size $`r`$. To prove this, grow an ideal $`P`$ starting at the empty set, at each step adding a node whose retained group contains a new vertex of $`e`$ outside $`Y_P`$. At size $`j\lt r`$, at least $`j`$ distinct vertices of $`e`$ lie in $`Y_P`$. The residual set $`e\setminus Y_P`$ has size **exactly** $`r-j`$ since all the selected edges for $`P`$ avoid $`Y_P`$. For the same reason the residual set meets $`W_P`$ and avoids $`Z_P`$.

Pick $`y`$ of the residual set in $`W_P`$. Take an inclusion-minimal subideal $`A\subseteq P`$ with $`y\in W_A`$, so $`y\in U_A`$. For every subideal $`Q\subseteq P`$ each of its nodes contains its own distinct previously chosen vertex of $`e`$. Thus the same argument applies at $`Q`$ and $`e\setminus Y_Q`$ avoids $`Z_Q`$. In particular $`y`$ survived every deletion from $`U_A`$. Its node with prerequisites $`A`$ is outside $`P`$ and can be added. After $`r`$ steps the chosen vertices account for all of $`e`$.

## 4. Polynomial requests

Choose a fixed integer $`l\ge r`$. Let $`R`$ be the least integer at least $`(1+6\eta)q`$ congruent to one modulo $`l!`$. Thus $`R=(1+6\eta)q+O_l(1)`$. Give each node an independent uniform column from $`0,\ldots,l-1`$ and an independent uniform height modulo $`R`$.

For every ideal of size $`r`$ with a repeated column, request the union of its retained groups. Each such request fits since $`rb\le T/2`$. Their expected number is $`O_{r,L}(q^r/l)`$ by the union bound on column coincidences.

Use one row for each coefficient vector of a polynomial of degree at most $`r-1`$ modulo $`R`$, hence $`R^r`$ rows. A node **matches** when the polynomial evaluated at its column equals its height. Select a node if it and all its strict predecessors match. The selected nodes form an ideal. Every ideal of size $`r`$ with distinct columns is selected in some row, since the Vandermonde determinant is a unit modulo $`R`$.

The load of a row is the sum of the sizes of its selected retained groups, with repetitions counted. When it is at most $`(1-\eta)T`$, request their union. Otherwise take every subset of $`r`$ selected nodes and request the union of their retained groups. This costs at most $`N^r`$ requests if $`N`$ nodes are selected. We show the expected extra cost per row can be made arbitrarily small.

## 5. Bounding the load

Fix one polynomial. The match indicators of the nodes are independent Bernoulli variables of parameter $`p_0=1/R`$. Call an ideal active if all its nodes are selected. Its probability of being active is $`p_0^{|P|}`$, as matching on the ideal suffices.

**Moment bound.** There is a constant depending only on $`r`$ such that

```math
 \mathbb E N^{2r}\le C_r L^{2r^2}.
```

Indeed expand the power into ordered tuples of $`2r`$ nodes, allowing repetition. The union of the nodes with all their predecessors is an ideal of size $`a\le2r^2`$. There are at most $`a^{2r}`$ tuples for each such ideal, and the probability is $`p_0^a\le q^{-a}`$. Sum the ideal counts of Section 3.

**Duplicate bound.** Let $`B`$ be the sum of $`|U'_P\cap U'_Q|`$ over unordered pairs of distinct active ideals of size less than $`r`$. Then

```math
 \mathbb E B\le C_{r,L}\delta k.
```

Only incomparable pairs contribute. Fix $`P`$ and $`y\in U'_P`$. Given $`I=P\cap Q`$, itself an ideal, and $`d=|Q\setminus I|\ge1`$, the number of possible $`Q`$ with $`y\in U'_Q`$ is less than $`\delta q^d`$ by Section 3.1. The probability of simultaneous activation for each is $`p_0^{|P|+d}`$. There are at most $`2^r`$ choices of $`I`$ and at most $`r`$ choices of $`d`$. Sum over $`P`$ and at most $`k`$ choices of $`y`$ for each, using the ideal counts again.

### 5.1. Exposure up to the first crossing

Fix a large integer $`D`$ and put $`H_D=\sum_{i=0}^{r-1}\binom Di`$. Require $`H_D\epsilon\le\eta`$. Reveal the match indicators in a fixed order respecting all prerequisites. Just before revealing a node, its **eligible weight** is its retained size if its prerequisites have all been selected, and zero otherwise. Its contribution to load is the eligible weight times its match indicator.

Consider the event that the load first crosses $`(1-\eta)T`$, with $`N\le D`$ and $`B\le\eta k`$ for the full row. Through and including the crossing node, the **sum of eligible weights**, whether matched or not, is at most $`(1+2\eta)k`$. To see this, let $`S`$ be the set of nodes selected strictly before the crossing. Every eligible node through the crossing has prerequisite set $`P\subseteq S`$. There are at most $`H_D`$ such prerequisite sets. We may choose one edge of $`\mathcal H`$ avoiding the union of

* the groups of the nodes in $`S`$, and
* all the sets $`X_P`$ for those prerequisite sets,

provided that union has size at most $`T`$.

This condition holds. Before the crossing the load is at most $`(1-\eta)T`$, and all the extra sets together cost at most $`H_D\epsilon T`$. Each eligible pool $`U'_P`$ through the crossing lies in $`W_P`$ and the chosen edge belongs to $`\mathcal H_P(X_P)`$ because $`P\subseteq S`$. Thus it misses at most $`\epsilon k`$ of each such pool. The size of their union is at most $`(1+H_D\epsilon)k`$. Summing the sizes instead of taking the union adds at most $`B`$, since a vertex of multiplicity $`u\ge1`$ contributes $`u-1\le\binom u2`$ to the excess. The groups in each pool are disjoint. This proves the eligible weight bound.

### 5.2. A tail estimate

In reveal order let $`a_i`$ denote the eligible weight divided by $`T/L`$ and $`I_i`$ the independent match indicator. Then $`0\le a_i\le1`$ and $`a_i`$ is known just before $`I_i`$ is revealed. By convexity of the exponential,

```math
 \mathbb E\left[\exp(\eta a_i I_i)\mid\text{past}\right]
 \le\exp\left(p_0(e^\eta-1)a_i\right).
```

Put $`a_i=0`$ after the first crossing. Multiplying the factors and conditioning successively gives

```math
 \mathbb E\exp\left(\eta\sum_i a_i I_i-p_0(e^\eta-1)\sum_i a_i\right)\le1 .
```

On the crossing event with $`N\le D`$ and $`B\le\eta k`$, the exponent is at least

```math
 L\left(\eta(1-\eta)-\frac{1+2\eta}{1+6\eta}(e^\eta-1)\right)
 \ge\eta^2 L.
```

Here $`e^\eta-1\le\eta+\eta^2`$ for $`0\le\eta\le1/20`$, by the exponential series. Markov's inequality gives probability at most $`\exp(-\eta^2 L)`$ for that event. Also $`\Pr(B>\eta k)\le C_{r,L}\delta/\eta`$. By the moment bound and Cauchy–Schwarz, the expected extra cost per row is at most

```math
 \frac{C_r L^{2r^2}}{D^r}
 +\sqrt{C_r}L^{r^2}
  \left(\exp(-\eta^2 L/2)+\sqrt{C_{r,L}\delta/\eta}\right).
```

The first term bounds $`\mathbb E[N^r\,\mathbf 1_{\{N>D\}}]`$. The estimate does not require different rows to be independent.

## 6. Finishing the witness theorem

Fix any positive target error. First take $`\eta`$ small, so $`(1+6\eta)^r`$ is as close to one as desired. With $`\eta`$ fixed take $`L`$ sufficiently large that the exponential term in Section 5.2, even with its polynomial factor, is small. Take $`D,l`$ large to control the moment tail and the repeated columns. Next take $`\delta`$ small and $`M`$ large as in Section 3.1. Finally take $`\epsilon`$ small to satisfy $`H_D\epsilon\le\eta`$ and control the cost in Section 3.2.

All constants are now fixed. By taking $`T,q`$ sufficiently large, the core lemma applies uniformly at every node. We have $`R^r=((1+6\eta)^r+o(1))q^r`$ rows. The expected total cost, including the preliminary selections, repeated columns and all oversized rows, is at most $`q^r`$ times one plus the target error. Some choice of the labels realizes at most this cost. Every surviving candidate of size $`r`$ from Section 3.2 is killed in Section 4, and smaller sets were killed at the outset. This proves Theorem 2.

## 7. The extremal function and the sampling convention

For fixed $`\alpha>0`$, take $`T=\lfloor(1+\alpha)k/p^{1/r}\rfloor`$. If the transversal number were greater than $`T`$, Theorem 2 would give fewer than $`p`$ edges with no transversal of size at most $`r`$. This proves the upper bound in Theorem 1. For the lower bound take $`T=\lfloor k/p^{1/r}\rfloor`$ and use the complete family on $`k+T`$ vertices. Its transversal number is $`T+1`$ and

```math
 p\binom Tr\lt\binom{k+T}r.
```

Thus any subfamily of at most $`p`$ members leaves an $`r`$-set meeting them all. This proves Theorem 1.

If one tests **exactly** $`p`$ members and requires families to have at least $`p`$ members, the same proof applies. Smaller tests can be extended to $`p`$ members, and the complete example has enough members, since $`T\to\infty`$ and $`p=o(k^r)`$. If families with fewer than $`p`$ members are also admitted under the exactly-$`p`$ test, the extremum is $`\max\{p-1,f(k,p,r)\}`$ in this regime, since $`p-1`$ disjoint edges pass that test vacuously.
