# Splitting by marginal size and paying for sparse intervals once

This is the open-class estimate used in [the four-clique argument](scale-budget.md). Equation references to the main argument below mean that file. Write $\sigma=\log q$, $Y=\log \sigma$, $\kappa=Y^{3/2}\lambda^{12}$, $k=\lfloor q\sigma\kappa\rfloor$, $K=DY$, $P=K\lambda$ and $m=\lceil q K\lambda^4\rceil$. We use only the two open classes in projective dimension three.

Our input in each class is a list, in time order, of usable blocks of length $m$, with common representatives and nonincreasing labels $b_i$ as in Section 3 of the main argument. Each representative has $u_i=b_i+O(K)$ and $z_i=1+\delta_i^{(1)}+\delta_i^{(2)}$ between one and $K/C_1$. We have

```math
 \mathbb E\sum_i z_i\le C kD/m,\qquad
 u_j\le u_i+C(z_i+z_j)\quad(i\lt j).
 \tag{1}
```

In each pass there are supports $S_i,T_i$ with logarithmic sizes $4\sigma-u_i+O(z_i)$ and $u_i+O(z_i)$. Every point of $S_i$ has incidence fraction $O(1/(q\lambda))$ into $T_j$ at $j>i$, and conversely. The same pointwise bounds hold for retained target endpoints in their own pass whenever they are strictly before or after the respective opposing donor. A donor may still be used even if its own block's targets are dropped.

We construct new flag domains of size at most $q^3 e^{O(P)}$, with the two marginal bounds (12) of the main argument at the block label. The expected message length for this construction is $O(kD/\lambda^3)$ per step. The losses are $O(k/Y)$ in expectation per step except for $O(k/\lambda^2)$ total deterministic deletions over the entire iteration.

## 1. Marking the sparse intervals

Divide $[\sigma,3\sigma]$ into dyadic intervals by repeated bisection, with a consistent endpoint convention. Use separate lists for the two open classes. At the present step consider intervals $J$ of length $l\ge C_6\lambda^2 K$ whose concentric triple $3J$ lies inside a single interval between consecutive integer multiples of $\sigma$, at distance at least $l$ from its endpoints. Take $C_6$ larger than ten times the movement constant in Section 5 of the main argument. In the corresponding class mark $J$ if the number of usable **blocks** with label in $3J$ is less than

```math
 R(l)=\frac{k l}{\sigma\sqrt Y\,\lambda^2 m}.
 \tag{2}
```

A block whose label lies in at least $\lceil\sqrt Y\rceil$ marked intervals loses all its targets. Call the other usable blocks live, regardless of which individual target slots are still available. Marking uses the whole usable list before these deletions.

For each fixed dyadic interval, start at the first step when it is marked, if ever. At every later step any slot deleted in a marked block whose label lies in $J$ had to be in a usable block of the same class in $3J$ at that first step. Indeed each such slot survived the earlier step and all the intervening ones. Its earlier labels have moved a total distance less than $l/2$ from the earlier step by the movement estimate there. The same count applies at the first step itself. For the deletion count include only slots that would otherwise still be available, so the comparison with prospective labels in Section 5 applies at the deletion step as well.

Thus less than $m R(l)$ distinct deleted slots can be charged to $J$ in the entire iteration. At a fixed dyadic length the sum of the interval lengths is $2\sigma$, and there are $O(Y)$ relevant dyadic lengths since $K\ge Y$. Charging a deleted slot to all its marked intervals gives the bound

```math
 \frac{1}{\sqrt Y}\, O(Y)\frac{2k}{\sqrt Y\,\lambda^2}
 =O(k/\lambda^2)
 \tag{3}
```

over all steps. This uses survival of the same stream slots. No probabilistic independence between steps is needed.

## 2. What one pair of representatives buys

A node uses an interval $[a,a+G]\subseteq[\sigma,3\sigma]$, initially the full interval of length $2\sigma$. Its blocks are a consecutive subsequence of the usable list, with labels in the interval. The incoming domains in each pass have sizes at most

```math
 |U|\le C e^{4\sigma-a+C' K},\qquad
 |V|\le C e^{a+G+C' K}
 \tag{4}
```

for fixed large constants. They are the entire point systems at the root. For two representatives $i<j$ in the node use the hidden sets $S_i\cap U$ and $T_j\cap V$, aborting the step's open-class processing if either loses over $.1$ of its original size. We use pairs with $|u_i-u_j|\le C K$ and put

```math
 h_{ij}=1+z_i+z_j+|u_i-u_j|.
```

Their product deficit in the sense of [sparse pairs](sparse-pairs.md) is $O(h_{ij})$. Their incidence fraction remains $O(1/(q\lambda))$. The two logarithmic domain gaps sum to at most $G+O(K)$ by (4). In both passes send a pair of caps. The standard cost, including both passes, is $O(qP(G+K))$ by that lemma. When the distances in [the variance estimate](local-pairs.md) permit, we instead have cost

```math
 O(q\lambda h_{ij}(G+K+\lambda h_{ij})).
 \tag{5}
```

In either case write $U',V'$ for the two output domains, subsets of $U,V$. Their logarithmic sizes are at most $4\sigma-u_j+O(z_j+1)$ and $u_i+O(z_i+1)$ respectively, by the separate bounds from the pair lemma, even when using the standard cost. Thus $U'$ can replace $U$ to the **earlier** side of the pair and $V'$ can replace $V$ on the **later** side. This resets the corresponding bound in (4) at an endpoint within $O(K)$ of the pair's labels. No error constant accumulates along a path, since the cap size is bounded in terms of the original opposing support up to the factor from losing at most $.1$.

Blocks strictly between the two representatives may take both caps. Their labels lie within $O(K)$ of both labels by monotonicity of $b$ and $|b-u|\le CK$. Thus these caps satisfy (12) of the main argument, which by mixing gives the required incident-pair count. The two representative blocks themselves can simply lose their targets. We will make only $O(\sigma/K)$ such cuts.

## 3. Construction of the tree

Use a separate tree per open class. Before recursing, divide the axis into fixed bins of width $K$ (possibly shorter at an end). Bins with just one usable representative can lose all targets, at total cost $O(m\sigma/K)$. These representatives may be left in the list. Hence each block still carrying targets has a companion in the same bin. In the recursion we keep the list of donors, including those with no targets, between the time boundaries of the node. In particular all usable representatives with labels **strictly inside** its numeric interval are available. Initially this is clear. The cuts below either use label boundaries of the cuts themselves, or discard intervals with no further targets, as specified below.

Stop if there are no targets. At length $G\le 100K$ use the first and last representatives of the node to cover all intermediate blocks. Drop the two extremal blocks, or the whole node if it has at most two blocks. The standard cost is $O(qPK)$, with a fixed constant absorbing 100.

At larger lengths use relative coordinates in $[0,1]$ from left to right in the numeric interval. Thus greater coordinates occur earlier in time. If **there is** a block carrying a target in $[.4,.6]$, select two representatives in $[.25,.75]$ with $|u_i-u_j|\le CK$ as described below. For an ordinary standard-cost cut one can take that block and a companion in its bin. Use their two caps, drop the pivot blocks, cover the intervening blocks, and recurse before and after the cut. The earlier child has interval $[b_i,a+G]$ with domains $U',V$, and the later one $[a,b_j]$ with domains $U,V'$. The children have disjoint interiors and length at most $.75G$.

If **no** block carrying a target is in $[.4,.6]$, we use the following boundary cuts. On the earlier side use the bin of the last block still carrying a target there. Use the last two available representatives of that bin, cover earlier blocks by passing the new $U'$ and leaving $V$ unchanged, and drop targets in the two pivot blocks. There are no later targets on this side outside that bin. If the bin is clipped at a node boundary and only one representative in it is available, drop that block and move to the preceding bin carrying a target if there is one. At most one such extra block need be dropped on this side, since the bins are fixed and the inner end of this side lies well inside the node. The remaining child ends at the first pivot's label on its low side. Use the reversed cut on the later side, passing $U,V'$. Each of these two pairs is tested in the **incoming** domains of the node. There is no test across the central gap. Both children have length at most $.61 G$, since the pivot bins have width $K<G/100$. In these boundary cuts the children retain all donors strictly inside their new numeric intervals. If a side has no more targets it needs no child.

Each internal node has a centrally placed interval of length at least $.18G$ between the two possible child boundaries in the gap case. Such central intervals, over all gap cases, have disjoint interiors. Hence the sum of $G$ in those cases is $O(\sigma)$.

All paths have length $O(Y)$. The number of nodes with length in $[W,2W)$ for any $W>0$ is $O(1+\sigma/W)$, since interiors are disjoint except on ancestor chains and a chain contains only a bounded number at comparable lengths. Summing the geometric series down to $100K$, then counting also terminal children, gives $O(\sigma/K)$ nodes. The total loss charged to endpoints and bins is therefore $O(m\sigma/K)=O(k/Y)$.
## 4. Selecting the pair and summing the costs

Pay the standard cost on terminal and gap nodes, on nodes with $G\le C_7\lambda^2 K$, and on nodes at distance at most $C_8 G$ from one of

```math
 \sigma,\quad 3\sigma/2,\quad 2\sigma,\quad 5\sigma/2,\quad 3\sigma .
```

Here $C_7$ can be chosen much larger than $C_6$, and $C_8$ much larger than the fixed constants in the geometric lemmas. The sum of $G+K$ in these cases is $O(\sigma(1+\log\lambda))$. For small intervals use the number of comparable lengths between $100K$ and $C_7\lambda^2 K$ and the terminal count. Near any of the five thresholds there are only $O_{C_8}(1)$ nodes at each comparable length, whose costs sum geometrically. The gap cases were bounded in Section 3.

Every remaining node has a block carrying a target in the central fifth and is inside one open band. Write $\mathcal B$ for all usable representatives with labels in its middle half, including any whose targets have already been deleted. Set $M=|\mathcal B|$.

### Many available representatives

When $M\ge R(G)/1000$, the estimate (2) and the parameters give

```math
 M\ge c G\lambda^6/D.
 \tag{6}
```

In particular $M$ tends to infinity. Let $\bar z$ be the average of $z_i$ over $\mathcal B$. At least half have $z_i\le2\bar z$. Their $u_i$ lie in an interval of length $O(G)$ since $G\gg K$. Pick two of these with smallest separation of $u$ and put them in chronological order. Then

```math
 h_{ij}\le C(\bar z+G/M)\le C'(\bar z+D).
 \tag{7}
```

In particular $h_{ij}=O(K)$ and their labels differ by $O(K)$ as required in Section 3. The logarithm of the smaller hidden support after intersections is within $O(K)$ of $\min(b_i,4\sigma-b_i)$. Its distances from $3\sigma/2$ and $2\sigma$ are at least $C_8 G-O(K)$, with the smaller support on the low side of $2\sigma$ in log size. This verifies (1) of [the variance estimate](local-pairs.md) with $h=h_{ij}$, since the gaps are at most $G+O(K)$ in sum and $\lambda h_{ij}=O(\lambda K)$. The cost (5) is at most $Cq\lambda G(\bar z+D)$.

At each tree depth the middle halves of the intervals are disjoint. By (6), $G/M\le C\sigma\sqrt Y\lambda^2 m/k$. Thus, summing over $O(Y)$ depths and using (1), the expected cost of these nodes is at most

```math
 C q\lambda Y
 \left(\sigma D+\frac{\sigma\sqrt Y\lambda^2 m}{k}\frac{kD}{m}\right)
 \le C q\sigma D Y^{3/2}\lambda^3 .
 \tag{8}
```

This does not require any concentration of the individual representative deficits.

### Few available representatives

When $M<R(G)/1000$, use the standard-cost pair in Section 3. Charge the node to the dyadic cell $J$ containing a central-fifth label of a block still carrying a target, with length $G/64\le l<G/32$. Its triple lies in the middle half. By increasing $C_7,C_8$ this cell is among those considered at this step. Since all usable representatives with labels strictly inside the node are still available, the total count in $3J$ is at most $M<R(l)$, so $J$ is marked.

Each charged cell contains a live label. In any nested chain of charged cells the live label in the smallest cell lies in every one of them. Thus the chain has fewer than $\lceil\sqrt Y\rceil$ distinct cells by Section 1. Distinct cells have total length $O(\sigma\sqrt Y)$ by integration over the axis. The same cell is charged only $O(1)$ times, because charging nodes contain it in their interiors and have comparable lengths on a single path. This gives cost $O(qP\sigma\sqrt Y)$ for these nodes. It is important that this count uses the smaller central fifth to choose a live label and the larger middle half to count all available representatives.

Together with (8) and the standard cases, all pair descriptions have total expected length $O(kD/\lambda^3)$, using $\kappa=Y^{3/2}\lambda^{12}$. Rounding, integer data and the identities of the pivots cost only $\sigma^{O(1)}$ additional bits.

## 5. Coverage through the tree

Fix the two histories, all representatives' laws and supports, and the actual target flags. The labels and the indicated cuts require no outcomes from any of the geometric tests. Use fresh tables for each call. Each earlier subtree inherits only the first-domain test from a later representative. Each later subtree inherits only the second-domain test from an earlier representative. With boundary cuts, the two sides are tested separately. Consequently every point of a descendant support is pointwise sparse in the required direction into each original opposing support on its path. This also holds for every retained endpoint at each test used to cover it in its assigned pass.

Until an abort, the tested support intersections contain at least $.9$ of their originals. Thus pointwise incidence fractions remain $O(1/(q\lambda))$. The conditional probability that a particular imposed test is produced and rejects a specified point is at most $\sigma^{-100}$. There is no conditioning on downstream success. Sum over $O(Y)$ ancestors and average over the original support to bound expected lost fraction. Markov's inequality and a union bound over all $O(\sigma/K)$ nodes and both passes bound the chance of an abort by $O(\sigma^{-90})$, including table failures. The same path bound on individual targets, including their covering node, gives expected additional loss $O(k/Y)$ even if all open targets are dropped on abort.

Every delivered target has both domains at its covering pair, whose labels differ from the target block label by $O(K)$, or at a terminal pair of width at most $100K$. Its marginal log sizes are therefore at most $4\sigma-b_i+O(K)$ and $b_i+O(K)$. This gives the promised domains. The cumulative sparse loss (3), the per-step losses and the cost estimates complete the tree argument.
