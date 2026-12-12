# Counting conflicts in the primary lists

[Embedding theorem](ROBUST.md) · [Lists and marginal estimates](LISTS.md) · [Next step](REPAIR.md)

Use $`A,R,n,P_u,V_x`$ from [the list construction](LISTS.md). All probabilities in this note are over those lists. We give the details of the large-deviation estimates. Two different error scales matter. A probability $`\exp(-c q)`$ suffices for deleting a small fraction of choices. To get a bound simultaneously at every position and reserve color we use the stronger separation of the reserve.

## 1. Counting choices along a matching

Let $`D`$ be any matching on $`U`$. For distinct nonadjacent colors $`y,z`$ of $`A`$ put

```math
X_{yz}=|\{(v,w):v\in V_y,\ w\in V_z,\ \{v,w\}\in D\}|.
```

Thus $`X_{yz}=X_{zy}`$, and it is at most $`q`$. Let $`H`$ be any graph on primary colors disjoint from $`A`$, with at most $`Ct`$ edges. We claim

```math
\Pr\left(\sum_{yz\in E(H)}X_{yz}>500B q^2\right)
\le \exp(-c q),
\qquad (1)
```

for some $`c>0`$ depending only on fixed constants. If the maximum degree of $`H`$ is at most $`Tt`$, this probability is superpolynomially small.

### Nearby colors

First restrict to edges with endpoints of distance at most $`2R`$ in $`A`$. The graph of these edges has bounded degree. By (3) in [the list estimates](LISTS.md), $`\mathbb E X_{yz}\le 2q^2/t`$ for large $`t`$. The event $`X_{yz}\ge2`$ needs two different oriented edges of $`D`$, with four distinct list memberships even if the two orientations are reversals. Summing the crude membership bound over at most $`t^2`$ choices gives probability $`t^{-2+o(1)}`$. Consequently

```math
\mathbb E\exp(X_{yz})
\le 1+ 4 q^2/t+e^q t^{-2+o(1)}\le\exp(5q^2/t).
```

Greedily partition these edges into a fixed number $`d`$ of classes so that edges within one class have all endpoints at mutual distance greater than $`R`$ **across different edges**. This is possible by bounded ball sizes and the bounded degree of this restricted graph. Variables within each class are independent. By Hölder, the moment of the sum at parameter $`1/d`$ is at most $`\exp(5 C q^2/d)`$. The chance of exceeding $`10 C q^2`$ is superpolynomially small.

### Reducing the other edges to independent lists

Let $`S_0`$ be the sum over the edges of $`H`$ with endpoints at distance greater than $`2R`$. Take a random subset of the primary colors in which all selected colors are at pairwise distances greater than $`R`$. We can give each color the same fixed selection probability $`p_0>0`$ and make selections independent for pairs at distance greater than $`2R`$. Indeed keep the strict local minima of independent uniform continuous labels in closed balls of radius $`R`$, then thin independently to the smallest guaranteed probability from the uniform ball-size bound. Split the selected colors by independent fair coins into left and right sides. This auxiliary choice is independent of the lists.

Each edge counted in $`S_0`$ is selected across the split with probability $`p_*=p_0^2/2`$. For its selected crossing subgraph $`H'`$ consider the excess

```math
Y=\sum_{yz\in E(H')}\left(X_{yz}-8q^2/t\right).
```

If $`S_0>400 B q^2`$, the conditional expectation over the auxiliary choice is at least $`p_* S_0/2`$, since $`|E(H)|\le Ct`$. As $`Y\le S_0`$, there is conditional probability at least $`p_*/4`$ of $`Y\ge p_* S_0/4`$. It suffices therefore to bound, for any fixed such split, the probability that $`Y\ge100p_* B q^2`$. All lists on the split are now mutually independent. No sum over the possible splits is necessary.

### Bounding the excess for a fixed split

In the general case call vertices of degree greater than $`t/q`$ in $`H'`$ large. There are at most $`2Cq`$ of them. With probability at least $`1-O(q^4/t)`$, there is no positive contribution from edges joining two large vertices, by the expectation bound on $`X_{yz}`$. This error is at most $`\exp(-c q)`$. Put all remaining edges into two bipartite graphs, swapping the sides in the second graph if needed, so the right-side degrees in each are at most $`t/q`$. For the stronger case $`\Delta(H)\le Tt`$, simply use the entire split in one graph with no exceptional event.

In either graph write $`d_z`$ for the degree of a right vertex $`z`$, and put $`Z_z=\sum_{y\sim z}X_{yz}`$. Conditional on the left lists, these variables are independent with means at most $`2d_z q^2/t`$, by (2) of the list estimates. We also need unconditional tail bounds. Condition instead on $`V_z`$. The possible partners in $`D`$ of the entries of $`V_z`$ form a set of size at most $`q`$. For any $`\lambda>0`$, by expanding the product in membership indicators on that set, estimate (3') of the list note gives

```math
\mathbb E[\exp(\lambda X_{yz})\mid V_z]
\le 1+2\left(\exp((e^\lambda-1)q^2/n)-1\right)
\le \exp(2(e^\lambda-1)q^2/n).
```

Multiply over the $`d_z`$ left neighbors. With $`\lambda=1`$ and $`d_z\le t/q`$ this implies

```math
\Pr(Z_z>30q)\le
\frac{\exp(6d_z q^2/t)-1}{\exp(30q)-1}
\le O(d_z q^2/t)\exp(-20q).
```

We used the moment of $`\exp(Z_z)-1`$ to retain the degree factor. Summing gives $`\exp(-c q)`$. In the stronger case use $`\lambda=q^{0.90}/2`$ and $`d_z\le Tt`$. The probability $`Z_z>L=q^{1/2}`$ is at most $`\exp(-c q^{1.40})`$ per vertex, so the sum is superpolynomially small.

Truncate each $`Z_z`$ at $`a=30q`$ or $`a=L`$ respectively. Given the left lists, the truncated variables remain independent and have total mean at most $`2 |E| q^2/t`$ in this bipartite graph with edge set $`E`$. Their exponential moment at parameter $`1/a`$ is at most $`\exp(2(e-1)|E| q^2/(ta))`$. Thus the probability their sum exceeds

```math
8|E| q^2/t+40p_* B q^2
```

is at most $`\exp(-40p_*B q^2/a)`$. Together with the truncation and large-vertex bounds, this proves the required estimate on $`Y`$. Averaging the split argument and adding the nearby colors proves (1) in both versions.

## 2. Degrees of assignments

For each $`u\in U`$, take $`D`$ to be its link restricted to pairs in $`U`$. For a color $`x\in X\cup W`$ take $`H`$ to consist of those primary pairs $`yz`$ outside $`A`$ with $`z\in M(x,y)`$. The sum in (1) bounds the number of conflicts with two primary choices through $`(u,x)`$. Difficult pairs cannot occur at the two other positions since their completing position $`u`$ is outside $`S`$.

For $`x\in W`$, all degrees of $`H`$ are at most $`Tt`$. With high probability every $`u,x`$ of this kind gives a sum at most $`500Bq^2`$. In particular, averaging over $`x\in W`$ yields, for every $`u`$,

```math
\sum_{\{v,w\}\in D}\,
\sum_{y\in P_v,\ z\in P_w} p_W(y,z)\le500 B q^2 .
\qquad (2)
```

The inner sum fixes an ordering of $`v,w`$, allowing both orders of colors. Repetitions have zero weight.

For a primary color $`x`$ we need the bound conditional on $`u\in V_x`$. First apply (1) to the part with both colors at distance greater than $`R`$ from $`x`$, whose lists are collectively independent of $`V_x`$. For the bounded set of remaining colors $`y`$ within distance $`R`$ of $`x`$, consider edges incident to $`y`$. Neighbors $`z`$ within distance $`R`$ of either $`y`$ or $`x`$ contribute only $`O_K(q)`$ altogether, since each $`X_{yz}\le q`$. For each $`y`$ condition on $`V_x,V_y`$. The other neighbors' lists are collectively independent of these two. Their total contribution at $`y`$ has mean at most $`2d_H(y) q^2/t`$ and is a sum of terms bounded by $`q`$, one per neighbor. By (4) of the list note, for any fixed $`a_0>0`$, it exceeds

```math
6d_H(y) q^2/t+a_0 q^2
```

with probability at most $`\exp(-c q)`$, where $`c`$ may depend on $`a_0`$. Choose $`a_0`$ smaller than the reciprocal of the ball-size bound and sum, using $`\sum_y d_H(y)\le2Ct`$. Thus the probability of more than $`1000 B q^2`$ conflicts through a primary assignment given its occurrence is at most $`\exp(-c q)`$.

## 3. Pairs of assignments

Fix different primary colors $`y,z`$ outside $`A`$ as a pair and condition on their lists. For each choice $`v\in V_y,w\in V_z`$ with a completion $`u\in U`$, the number of conflicting choices there is $`|P_u\cap M(y,z)|`$. Omit the bounded number of colors within distance $`R`$ of either fixed color and bound the other count $`Y`$. Those lists are independent of the conditioning. Its mean $`\mu`$ satisfies $`\mu\le2q p(y,z)\le2q\theta`$. Using (4) of the list note with bound one, parameter one and a fixed number $`d`$ of classes gives

```math
\Pr(Y>\gamma q/2)
\le\frac{\exp((e-1)\mu/d)-1}{\exp(\gamma q/(2d))-1}
\le O(q p(y,z))\exp(-c q)
```

by the choice of $`\theta`$. The omitted colors contribute less than $`\gamma q/2`$ for large $`t`$. Delete both assignments from every pair with more than $`\gamma q`$ conflicts. The expected number of deletions is $`O(t q^3)\exp(-c q)`$, since there are at most $`q^2`$ position choices for each color pair and $`\sum_{y,z}p(y,z)\le 2C^2t`$.

## 4. Trimming

Use the high-probability estimates above and in [the list note](LISTS.md). Delete illegal choices. The expected number of rows with fewer than $`(1+4\xi)q`$ legal options is at most $`t\exp(-c q)`$. Delete options with too many size-two or size-three conflicts and those in the excessive pairs just described, using the bounds before deletions. The expected number of these additional deletions is $`O(t q^3)\exp(-c q)`$, summing the conditional bounds over the expected $`q|X|`$ options. By Markov, decreasing $`c`$ if necessary, we can fix lists satisfying the simultaneous estimates and with at most $`t\exp(-c q)`$ positions now having fewer than $`(1+\xi)q`$ options. Use these as $`Z`$. Empty the lists there and trim every other position to $`\lceil(1+\xi)q\rceil`$ options.

In the remaining proof $`P_u`$ denotes only retained options. In particular (2) and the upper bounds (5) and (6) from the list note still hold, since trimming can only decrease these sums.
