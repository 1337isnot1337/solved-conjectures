# Choosing lists for primary colors

[Embedding theorem](ROBUST.md) · [Initial choices](SEED.md) · [Next step](COUNTS.md)

We use all the properties of the fixed outcome in [the preceding note](SEED.md). Recall that $`U`$ consists of the remaining positions, $`X`$ of primary colors, and $`W`$ of reserve colors. Set $`n=|U|=(1-o(1))t`$. Our next random choices assign each $`x\in X`$ a list $`V_x`$ of $`q`$ different positions in $`U`$. The same position can occur on many lists.

## 1. Construction

The graph $`A`$ on $`X`$ of difficult pairs has maximum degree at most $`K=\lceil 2C/\theta\rceil`$. Properly color its square with at most $`K^2+1`$ classes, using greedy coloring. Thus vertices of graph distance one or two are in different classes. Process these classes in order.

For each $`x`$ in the current class, first intersect the sets

```math
\{u\in U: R_{xy}(u,v)\},
\qquad y\in N_A(x)\text{ in earlier classes},\quad v\in V_y .
```

Remove also every position chosen by an earlier color at distance at most two from $`x`$. From what remains take a uniform ordered sample of $`q`$ distinct positions, using independent randomness for each color. The lists of the earlier neighbors of $`x`$ are pairwise disjoint by construction. Thus [the common choices estimate](SEED.md) applies, and the sampling pool has size

```math
(1\pm2q^{-5})n\prod_{y\in N_A^-(x)}d_{xy}^q=t^{1-o(1)},
\qquad (1)
```

where $`N_A^-(x)`$ denotes the earlier neighbors. This proves feasibility and the required difficult-pair condition.

A list depends only on independent choices attached to colors within graph distance $`2(K^2+1)`$ of its color. Fix $`R=4(K^2+1)`$. Families whose colors have mutual distance greater than $`R`$ across the families are independent. Every ball of radius $`2R`$ has bounded size depending only on $`K`$.

## 2. Marginal probabilities

For $`s`$ distinct prescriptions of entries of the ordered lists, the probability they all hold is at most $`t^{(-1+o(1))s}`$. This follows by revealing entire lists in order and using (1) for the conditional probability at each list, uniformly in the earlier choices. The same statement holds for $`s`$ distinct membership requirements $`u\in V_x`$ by allowing up to $`q^s`$ placements in the ordered lists. In these bounds the $`o(1)`$ in the exponent is uniform in $`s`$.

We will use sharper uniform estimates at one or two specified positions. For $`x\in X`$ and $`u\in U`$,

```math
\Pr(u\in V_x)=(1+o(1))q/n.
\qquad (2)
```

For distinct $`x,y`$ that are **not adjacent** in $`A`$ and distinct $`u,v\in U`$,

```math
\Pr(u\in V_x,\ v\in V_y)=(1+o(1))(q/n)^2.
\qquad (3)
```

Here is a slightly stronger estimate needed below. For one color or two nonadjacent colors $`x`$ prescribe arbitrary sets $`D_x`$ of at most $`q`$ positions in their lists, disjoint across the prescribed colors. Then

```math
\Pr(D_x\subseteq V_x\text{ for all prescribed }x)
\le (1+o(1))\prod_x \frac{(q)_{|D_x|}}{(n)_{|D_x|}},
\qquad (3')
```

uniformly. We prove the estimates together.

Consider only the bounded set of colors needed to generate the prescribed lists, including their recursively earlier dependencies. Initially disallow every occurrence of a position in $`D_*=\bigcup_x D_x`$ beyond its own prescription. When generating the list of a color $`z`$ which is an earlier neighbor of a prescribed $`x`$, require all its entries to be related to each position of $`D_x`$ via $`R_{zx}`$. Conditional on success so far, these are at most $`2q`$ extra distinct anchors disjoint from those already in the sampling rule. By [the intersection estimate](SEED.md) the probability factor for $`z`$ is

```math
(1+o(1))\prod_{x\text{ prescribed},\ z\in N_A^-(x)}
d_{zx}^{q|D_x|}.
```

The ratio of pool sizes before taking a sample has relative error $`O(q^{-5})`$. Raising it to the power $`q`$ and replacing powers by falling factorials changes the estimate by a factor $`1+o(1)`$, since all pools used have size $`t^{1-o(1)}`$. Avoiding $`O(q)`$ extra positions has the same negligible cost.

A prescribed list cannot be an earlier neighbor of another prescribed list by the nonadjacency condition. Its requested positions are available by all preceding requirements. Its inclusion probability contributes the factor

```math
(1+o(1))\frac{(q)_{|D_x|}}{(n)_{|D_x|}}
\prod_{z\in N_A^-(x)}d_{zx}^{-q|D_x|}.
```

All other lists need only avoid extra occurrences. Multiplying cancels the density factors and gives $`1+o(1)`$ times the product in (3') in this case.

For completeness, specify exactly which extra memberships of positions of $`D_*`$ occur among the relevant lists. Let their total number be $`b'`$. At an earlier neighbor $`z`$ where a future anchor is already in the ordinary anchor set for sampling, omit this extra test, retaining an upper bound. There are at most $`K b'`$ such omissions since each is explained by an extra membership in an earlier list, with at most $`K`$ neighbors. The prescribed colors are nonadjacent, so their own required memberships cannot cause such a coincidence with a different prescribed position. The omissions cost a factor at most $`(8\xi\sigma/C)^{-q K b'}=t^{o(b')}`$ for $`b'>0`$. The remaining intersection estimates are still uniform. Requiring the extra memberships costs at most $`t^{-b'+o(b')}`$ on top of the displayed sampling factors, by sampling without replacement inside pools of size $`t^{1-o(1)}`$ after all retained tests. Impossible specifications have probability zero. There are at most $`(O_K(q))^{b'}`$ choices. Summing over $`b'\ge1`$ gives a negligible relative contribution. This proves (3') as well as (2) and (3).

## 3. Estimates for a single position

For $`u\in U`$, let $`P_u=\{x\in X:u\in V_x\}`$. For a color pair in $`A`$, the construction ensures it cannot be chosen on two positions in a triple entirely within $`U`$. At a triple with exactly one position in $`S`$ the corresponding difficult pair is automatically compatible.

We record a concentration bound. Suppose nonnegative random variables $`Y_x\le a`$ are functions of the respective lists $`V_x`$. Partition $`X`$ into a fixed number $`D`$ of sets with pairwise distances greater than $`R`$ within each set by greedy coloring. For $`Y=\sum_x Y_x`$ with mean $`\mu`$, Hölder's inequality across classes, independence within classes and convexity give

```math
\mathbb E\exp(\lambda Y/(aD))
\le \exp\left((e^\lambda-1)\mu/(aD)\right)
\qquad (\lambda\in\mathbb R).
\qquad (4)
```

Constants in probability exponents may depend on $`D`$. We also use (4) on subfamilies independent of already fixed lists.

By (2) and [the illegal-color bound](SEED.md), the mean number of legal options in $`P_u`$ is at least $`(1+6\xi)q`$ for large $`t`$. By (4) with a small negative $`\lambda`$, the probability of fewer than $`(1+4\xi)q`$ legal options is at most $`\exp(-c q)`$, for some fixed $`c>0`$.

Two further estimates hold simultaneously with high probability.

**Few primary options form a missing triple with a fixed pair involving a reserve color.** For every $`u\in U`$, $`x\in W`$ and $`y\in X\cup W`$,

```math
|P_u\cap M(x,y)|\le L.
\qquad (5)
```

The mean is at most $`2qT`$ by (1) of the initial choices and (2) here. Apply (4) with $`a=1`$ and $`\lambda=q^{0.90}/2`$. The failure probability is at most $`\exp(-c q^{1.40})`$.

**Few reserve colors are excluded by a seed and a primary option.** For every $`u\in U`$,

```math
\sum_{\substack{\{v,s\}\text{ in the link of }u\\v\in U,\ s\in S}}
\ \sum_{y\in P_v}p_W(y,f(s))\le q^{-10}.
\qquad (6)
```

Indeed for a given $`y`$ the summands with $`v\in V_y`$ add to at most $`12q\sqrt\sigma`$, since there is only one partner for each $`v`$ in the link and we deleted primary colors with excessive losses against the seed. The total mean is $`O(B q\sigma)`$ by (2) and $`\sum_y p_W(y,f(s))\le B`$. Apply (4) with $`a=12q\sqrt\sigma`$ and $`\lambda=1`$, then take a union bound.

## 4. Conflicts involving one seed

A size-two conflict consists of choices $`(u,x),(v,y)`$ such that $`\{u,v,s\}\in F`$ for some $`s\in S`$ and $`y\in M(x,f(s))`$. For fixed $`u,x`$ and color $`y\ne x`$, write $`D_y`$ for the set of possible partner positions $`v\in U`$ from this rule, given the seed. It excludes $`u`$, and

```math
\sum_{y\in X\setminus\{x\}} |D_y|
\le t\sum_{s\in S}p(x,f(s))\le t q^{-10}.
```

We can ignore $`y`$ adjacent to $`x`$ in $`A`$, since such assignments cannot conflict. Conditional on $`u\in V_x`$, a remaining individual $`V_y`$ satisfies for any subset $`D\subseteq D_y`$ of size at most $`q`$,

```math
\Pr(D\subseteq V_y\mid u\in V_x)\le 2(q/n)^{|D|}
```

by (2) and (3'). Thus for the bounded number of colors within distance $`R`$ of $`x`$, each count $`|V_y\cap D_y|`$ has conditional exponential moment at parameter one bounded by $`2\exp((e-1)q |D_y|/n)`$ by expanding a product of membership indicators. The sum over these colors exceeds $`\gamma q/2`$ with probability at most $`\exp(-c q)`$ by a union bound.

The other lists are collectively independent of $`V_x`$. Partition them into the $`D`$ distance classes as before. By (3') and the same product expansion, the exponential moment for one list is at most

```math
1+2\left(\exp((e-1)q |D_y|/n)-1\right)
\le\exp(2(e-1)q |D_y|/n).
```

Multiplying within each class shows that the sum over the other colors exceeds $`\gamma q/2`$ with probability at most $`\exp(-c q)`$ as well, decreasing $`c>0`$ when needed. Thus in expectation at most $`O(tq)\exp(-c q)`$ assignments appear in more than $`\gamma q`$ size-two conflicts.
