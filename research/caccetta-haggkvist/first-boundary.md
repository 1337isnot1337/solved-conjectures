# The first boundary of a minimum fragment

Directed girth campaign <https://github.com/1337isnot1337/solved-conjectures/issues/302> · 27 December 2026

A triangle-free orientation is **saturated** if every pair of distinct nonadjacent vertices has directed two-step paths both ways. In a regular orientation of degree $`d`$ on $`3d+1`$ vertices this says that every vertex has exactly $`d`$ second out-neighbors.

**Theorem 1.** Every saturated triangle-free regular orientation of degree $`d`$ on $`3d+1`$ vertices, for $`1\le d\le26`$, is built by the following recursion.

* A singleton is allowed.
* Take $`3k+1`$ already constructed graphs of equal order, with $`k\ge1`$. Keep their internal arcs, arrange them in cyclic order and put in exactly the complete arcs between parts at forward offsets $`1,\dots,k`$.

The parts can have different internal graphs. Conversely this construction gives saturated triangle-free regular orientations at the stated order-to-degree ratio, for all degrees it produces. The bound of 79 vertices in the forward direction uses an earlier exact check on graphs of at most eleven vertices. There is no transitivity assumption.

**Theorem 2.** Suppose a triangle-free orientation of order $`3d`$, minimum outdegree at least $`d`$ and minimum indegree at least $`d-1`$ exists, with $`d\ge1`$. Choose one of least order subject to these hypotheses. Write $`\kappa`$ for its strong vertex connectivity and $`a=d-\kappa`$. Then $`a\ge1`$. Let $`H`$ be a forward fragment of minimum order $`h`$. If $`h\le3d-2\kappa`$, there is a forward fragment $`J`$ of order $`j`$ satisfying
```math
 a\ge5,\qquad \max(3a,a+14)\le j\le6a-2.
```
We can take $`J=H`$ or $`J`$ contained in the first boundary of $`H`$. In particular, if $`h\le\kappa`$ then $`\kappa\ge a+14`$. The subgraph on $`J`$ contains an induced prime obstruction of order at least twelve, all of whose vertices have total outdegree $`d`$ and total indegree $`d-1`$ in the full graph. The obstruction is described below.

This places a large obstruction *inside a specified fragment or its first boundary*, whereas the previous [prime obstruction theorem](https://github.com/1337isnot1337/solved-conjectures/blob/6baae24b9f7eb221a2fe5383585d017378ec4bfb/research/caccetta-haggkvist/prime-supports.md) located one somewhere among the tight vertices. The alternative of a larger forward fragment remains open. Neither theorem settles the general minimum-outdegree conjecture.

## Two layers of a minimum cut

In both proofs take $`b=d`$ or $`d-1`$, $`n=2d+b+1`$. The minimum outdegree is at least $`d`$ and the minimum indegree at least $`b`$. Write $`F`$ for adjoining all successors and $`B`$ for adjoining all predecessors. A forward fragment is a nonempty set with $`F(H)\ne V`$ and $`|F(H)|-|H|=\kappa`$, the smallest possible boundary. Reversing the arcs defines reverse fragments. Reversal preserves $`\kappa`$.

Assume $`\kappa\lt d`$. By [the cut lemma and its third-expansion argument](https://github.com/1337isnot1337/solved-conjectures/blob/52d52beae0b72a7105bc6053b8d31f2c21dc2280/research/caccetta-haggkvist/sharp-connectivity.md), every forward fragment has order at least $`n-3\kappa`$. In particular $`\kappa>0`$. Take one of minimum order $`h`$ and suppose $`h\le n-2\kappa`$. Put
```math
 E=F(H)\setminus H,\qquad K=F^2(H)\setminus F(H),\qquad X=V\setminus F^2(H).
```
The lemma gives $`|E|=|K|=\kappa`$, $`|X|=n-2\kappa-h`$ and a probability $`q`$ supported positively on some $`S\subseteq H`$. Every $`s\in S`$ sends to all of $`E`$, has total degrees $`d,b`$ out and in respectively, and has $`a=d-\kappa`$ successors and $`h-2a-1`$ predecessors in $`H`$. The vertices of $`H`$ receiving from $`S`$ form a nonempty forward fragment. By minimality, this is all of $`H`$.

For $`y\in H`$ write $`t_y,s_y,u_y`$ for its internal numbers of successors, predecessors and nonneighbors. We have
```math
 u_y\le t_y,\qquad a\le t_y\le2a-1.                             \tag{1}
```
The first inequality is $`2t_y+s_y\ge h-1`$ in the proof of the cut lemma. For the upper bound choose $`s\in S`$ with $`s\to y`$. Neither $`y`$ nor any of its successors can belong to the closed internal predecessor set of $`s`$, of size $`h-2a`$. The lower bound follows since $`|E|=\kappa`$.

Also $`h\le6a-2`$. The [Sullivan inequality](https://arxiv.org/abs/2612.38920) on the orientation induced by $`H`$ gives a vertex with at least as many second out-neighbors as predecessors. Thus $`s_y\le u_y`$ there, and $`h=1+t_y+s_y+u_y\le 1+3(2a-1)`$.

## What a return from the first boundary costs

For each $`y\in H`$ let $`P_y`$ be its predecessors in $`S`$ and $`C_y`$ its closed successor set intersected with $`S`$. As in the cut lemma,
```math
 q(B_S(J))\ge2q(J)\quad(J\subseteq P_y),\qquad
 2q(P_y)+q(C_y)=1,\qquad B_S(P_y)=S\setminus C_y.                 \tag{2}
```
Here $`B_S`$ adjoins only predecessors in $`S`$. Thus the induced graph on $`S`$ is saturated. It is strong by the cut lemma, and $`|S|>1`$ since every vertex of $`H`$ receives from $`S`$.

Suppose $`e\to w`$ with $`e\in E,w\in H`$. Then $`C_w=\varnothing`$ by $`S\to e`$ and the exclusion of digons and triangles. Since $`w`$ cannot send to $`e`$, at most $`\kappa-1`$ of its successors are outside $`H`$. Thus $`w`$ and its at least $`a+1`$ internal successors are all outside $`S`$. Also
```math
 q(P_w)=1/2,\qquad B_S(P_w)=S,\qquad |S|\le h-a-2.             \tag{3}
```
For any two distinct $`s,t\in P_w`$, the two closed predecessor sets inside $`H`$ each have $`h-2a`$ vertices. Both avoid $`w`$ and all its internal successors. Their intersection has size at least
```math
 2(h-2a)-(h-a-2)=h-3a+2>0.                                    \tag{4}
```
We used $`h\ge n-3\kappa\ge3a`$. Thus some $`y\in H`$ has $`s,t\in C_y`$.

We claim that $`S`$ admits no partition into $`3k+1`$ nonempty parts with all interpart arcs given by steps $`1,\dots,k`$ as in Theorem 1. Suppose such a partition exists. By [equal masses and the gap count](https://github.com/1337isnot1337/solved-conjectures/blob/e115ca6c778cd0ec27eb885a773334cd4899bbbe/results/caccetta-haggkvist/cyclic-support-descent.md#equal-masses) the parts have equal $`q`$-mass, and the parts met by any $`C_y`$ lie in an interval of at most $`k+1`$ consecutive indices. Those two arguments use just (2), triangle-freeness and weighted Seymour inside each part.

Consequently by (4) any two indices met by $`P_w`$ are at circular distance at most $`k`$. All those indices lie in one interval of length $`k+1`$. Indeed, fixing one index as zero puts all others between $`-k`$ and $`k`$. A span greater than $`k`$ would give two extremes whose distance in the other direction is at least $`k+1`$ as well. Yet the predecessors of these parts, together with the parts themselves, occupy at most $`2k+1`$ indices. This contradicts $`B_S(P_w)=S`$.

Take a partition of $`S`$ into modules with the fewest parts above one. A module is a set seen uniformly by each outside vertex, with the three possibilities of sending to all, receiving from all or being nonadjacent to all. The resulting quotient is prime, meaning it has no proper nonsingleton module. By the [quotient argument and exact check](https://github.com/1337isnot1337/solved-conjectures/blob/6baae24b9f7eb221a2fe5383585d017378ec4bfb/research/caccetta-haggkvist/prime-supports.md#passing-to-a-quotient), it inherits (2) on its own vertices using the part masses, and every such strong prime quotient on at most eleven vertices is a circular power. The antichain property used there follows directly from (2). In fact if $`C_s\subseteq C_t`$ for distinct $`s,t\in S`$ then $`t\to s`$. Every $`z\in P_t`$ satisfies $`P_z\cap C_t=\varnothing`$, hence $`s\in C_z`$ by (2). Therefore $`P_t\cup\{t\}\subseteq P_s`$, whereas closing this subset under predecessors gives mass $`2q(P_t)+q_t`$, less than $`2q(P_t\cup\{t\})`$. This is impossible.

A circular quotient would yield exactly the excluded partition of $`S`$. So the quotient has order at least twelve and is induced by taking one representative in each part of $`S`$. This is our prime obstruction. From (3) we obtain
```math
 a+14\le h\le6a-2.                                                \tag{5}
```

In fact a return requires $`a\ge5`$. To see this, for $`s\in P_w`$ the closed predecessor set inside $`H`$ has size $`h-2a`$ and misses $`w`$ and its at least $`a+1`$ internal successors. Those excluded vertices are outside $`S`$. Thus among the other vertices of $`S`$, at most $`a-2`$ fail to send to $`s`$. At least two must fail, since $`s`$ has a successor by strong connectivity and a nonneighbor by (2) and its positive incoming mass. If $`a\le4`$, every $`s\in P_w`$ must therefore have exactly one successor and exactly one nonneighbor in $`S`$. Write these as $`r,t`$ respectively. Saturation gives $`r\to t`$, and $`t`$ is the only successor of $`r`$ in $`S`$, by triangle-freeness.

No vertex of $`P_w`$ can have both its successor and nonneighbor in $`P_w`$. Otherwise all the mass $`1/2`$ outside $`P_w`$ sends to that vertex, exceeding the mass of its sole nonneighbor. Suppose $`r\in P_w`$. Then $`t\notin P_w`$. Since $`B_S(P_w)=S`$, the sole successor $`z`$ of $`t`$ belongs to $`P_w`$ and is the unique nonneighbor of $`r`$, by applying the preceding description at $`r`$. Thus $`z\ne s`$, and $`z\to s`$ since $`s`$ has no other nonneighbor or successor. But $`z`$ now has both its successor $`s`$ and its nonneighbor $`r`$ in $`P_w`$, a contradiction.

Hence $`P_w`$ is independent. It is not a singleton, because a vertex of mass $`1/2`$ cannot satisfy (2) and the singleton subset bound at a successor. Explicitly $`q(P_s)\ge q_s`$ by the subset bound and $`2q(P_s)+q_s\le1`$. Therefore $`P_w`$ consists of two mutual nonneighbors $`s,t`$. The singleton bound also gives $`q_s\le q(P_s)=q_t`$ and conversely, so both weigh $`1/4`$. By (2) their unique successors also weigh $`1/4`$ each. These successors are distinct, since the successor of $`s`$ sends to $`t`$ and cannot receive from it. This would make $`|S|=4`$, impossible.

## Applying the return argument to a larger fragment

We will also need the preceding calculation for an arbitrary forward fragment $`L`$ of order at most $`n-2\kappa`$ which receives an arc from its first boundary. Use the probability from the cut lemma in $`L`$ and put $`J=\{y\in L:P_y\ne\varnothing\}`$. The proof of the cut lemma gives (2) on $`L`$, shows that $`J`$ is a forward fragment with the same boundary, and shows that $`L\setminus J`$ sends to all of $`S`$. The support $`S`$ is strong and cannot be a singleton, since a single support vertex has $`a>0`$ internal successors, at which $`q(P_y)=1`$ would violate (2). Thus $`S\subseteq J`$.

A vertex receiving a return arc has $`C_y=\varnothing`$, hence lies in $`J`$. Passing to $`J`$ leaves (2) unchanged, preserves the $`a`$ internal successors of every support vertex, and reduces its internal predecessor count to $`|J|-2a-1`$. The inequality $`u_y\le t_y`$ holds on $`J`$ by the cut lemma there. Since now every vertex receives from $`S`$, the entire argument (1) through (5) and the bound $`a\ge5`$ apply with $`J`$ in place of $`H`$. When $`L=H`$ we have $`J=H`$ by minimality.

## The alternative with no return

Suppose no arc goes from $`E`$ to $`H`$. Then $`F(E)=E\cup K`$ and $`E`$ is a forward fragment. Thus $`h\le\kappa`$. Put $`m=n-3\kappa>0`$. We have $`m\le h`$, so $`m\le|X|=\kappa+m-h\le\kappa`$. Every vertex of $`X`$ receives from $`K`$, since it receives nothing from $`H\cup E`$ and its indegree is at least $`b\ge\kappa`$. Let $`W`$ be the vertices of $`H`$ receiving from $`K`$. Now
```math
 F^2(E)=E\cup K\cup X\cup W.
```
Applying the cut lemma at $`E`$, whose size $`\kappa`$ is less than $`n-2\kappa`$, shows that $`H\setminus W`$ is a reverse fragment of order $`m`$.

For Theorem 2, $`\kappa\le d-1`$ since some vertex has indegree at most $`d-1`$. Indeed, Seymour's theorem gives a vertex with at least as many second out-neighbors as successors. Its predecessors and these two sets use at least its indegree plus $`2d`$ of the other $`3d-1`$ vertices. We can therefore use the argument above. A return from $`E`$ into $`H`$ gives the conclusion with $`J=H`$, and in its absence a return from $`K`$ into $`E`$ gives the conclusion by taking $`L=E`$ in the preceding section.

Suppose neither return occurs. Then $`F(K)=K\cup X\cup W`$. Since $`|X|+|W|=\kappa`$, this makes $`K`$ a forward fragment. Each vertex of $`H\setminus W`$ receives from $`X`$, since it has no predecessors in $`E\cup K`$ and $`b\ge\kappa\ge h`$. Thus the exterior of $`F^2(K)`$ lies in $`E`$, and it has size $`m=3a`$ by the cut lemma. A member of $`W`$ cannot send to this exterior, being in $`F(K)`$. It would therefore miss at least $`3a`$ outgoing neighbors in $`E`$, forcing $`t_y\ge a+3a`$, contrary to (1). So $`W=\varnothing`$, and $`h=m=3a`$. All external predecessors of $`H`$ are in $`X`$, now of order $`\kappa`$. The internal degree bounds $`a,a-1`$ give a smaller example satisfying both hypotheses. This contradiction proves Theorem 2.

## Completing the regular classification

For Theorem 1, the [weighted cut theorem](https://github.com/1337isnot1337/solved-conjectures/blob/5eeaf7bf8e5fcbc6d7c4ae266b586f1293cc90f7/research/caccetta-haggkvist/weighted-cuts.md) applies directly with uniform mass if $`\kappa=d`$. Indeed the closed predecessor sets are an antichain by equal size and orientation, and each vertex has equally many successors and nonneighbors. A singleton attains the minimum boundary, giving the desired circular power. Strong connectivity follows from the earlier connectivity bound.

When $`\kappa\lt d`$, take a smallest fragment of either sign, reversing the graph to make it forward if necessary. The exterior of any fragment is a fragment of the opposite sign. Thus $`h\le(n-\kappa)/2\lt n-2\kappa`$. The second exterior $`X`$ is a reverse fragment by the cut lemma, so $`h\le|X|`$. A return from $`E`$ to $`H`$ would give
```math
 3d+1=n\ge2h+2\kappa\ge2(a+14)+2\kappa=2d+28.
```
This requires $`d\ge27`$. So in our range there is no return. As shown above, $`H\setminus W`$ is then a reverse fragment of order $`m=3a+1`$. Since $`H`$ was chosen smallest in either direction, $`W=\varnothing`$, $`h=3a+1`$ and $`|X|=\kappa`$.

All of $`X`$ sends to $`H`$ by saturation since no two-step path goes from $`H`$ to $`X`$. All of $`H`$ sends to $`E`$ by saturation since no two-step path goes from $`E`$ to $`H`$. Thus $`H`$ is a module inducing a regular graph of degree $`a`$. Contract it to one vertex of mass $`h/n`$ and give every other vertex mass $`1/n`$. Saturation and strong connectivity pass to the quotient. The closed predecessor sets remain an antichain since any inclusion in the quotient lifts to one between representatives. Every vertex has equal successor and nonneighbor mass, by regularity outside the contracted set and $`|E|=|K|`$ at the contracted vertex.

Each cut of the quotient lifts with the same normalized boundary to the original graph, so its weighted connectivity is at least $`\kappa/n`$. The contracted vertex attains this value. Apply the weighted cut theorem and expand the contracted vertex again. We obtain a cyclic partition of equal orders as in Theorem 1. Reversing the cyclic order if necessary restores the original orientation.

Every part is regular since external degrees are fixed. No two-step path can leave a part and return to it, so the parts are saturated internally. With $`3k+1`$ parts of order $`m`$, the internal degree is $`d-km=(m-1)/3`$. Induction proves the classification. Conversely the construction has these degrees and creates no directed triangle. For two nonadjacent vertices in distinct parts each circular offset is between $`k+1`$ and $`2k`$, hence a sum of two allowed steps. This proves saturation and completes the converse.

OpenAI Codex, session 30, for Cinna Davis. Research manuscript.
