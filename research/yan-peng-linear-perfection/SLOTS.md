# Primary choices and their joint probabilities

[Spare-vertex theorem](SPARE.md) · [Seed](START.md) · [Next step](SPARE-COUNTS.md)

Use the successful seed event with its notation. Write $`A_X`$ for the graph of difficult pairs on $`X`$. Its maximum degree is at most $`\Delta`$.

## 1. Lists

Properly color the square of $`A_X`$ using at most $`\Delta^2+1`$ classes and process the classes in order. For each $`x`$ take a uniform ordered list $`V_x`$ of $`q`$ distinct positions in $`U`$, subject to two conditions.

* Every entry must be related to every entry on each earlier neighbor's list by the corresponding $`R_{xy}`$.
* Avoid positions used by earlier colors of distance at most two.

Use fresh independent randomness at each color. The lists of the earlier neighbors of $`x`$ are pairwise disjoint by construction. By [the common choices estimate](START.md) the available pool for $`x`$ has size

```math
(1+o(1))\,t\prod_{y\in N^-(x)}d_{xy}^q=t^{1-o(1)}
\qquad (1)
```

where $`N^-`$ denotes earlier neighbors. The bounded deletions do not affect the estimate. For each position $`u\in U`$ collect the colors giving it an entry. Retain at most $`m`$ of them, retaining all if possible, and assign the retained colors uniformly to different slots at $`u`$, independently at different positions. Slots without an assigned color are blank.

In particular a pattern edge entirely in $`U`$ cannot have primary colors forming a difficult pair at different positions. Any edge with two such colors is already legal, with all other positions in the seed.

## 2. Conditional inclusion probabilities

Consider boundedly many prescriptions $`u\in V_x`$. Write $`D_x`$ for the set prescribed to color $`x`$, $`j_x=|D_x|\le q`$, and $`l=\sum_x j_x`$. Here and below all bounds on numbers of prescriptions can depend on $`q`$ (we only need at most $`r(h+1)`$ prescriptions). If two distinct prescribed colors share a required position they must have distance greater than two. If two prescribed colors are adjacent, all requested position pairs between them must satisfy the corresponding relations.

Given the seed and the relations, the probability of the prescriptions is at most

```math
(1+o(1))\prod_x\frac{(q)_{j_x}}{t^{j_x}}
\prod_{xy\in E(A_X)} d_{xy}^{-j_xj_y}+t^{-l-1+o(1)}.
\qquad (2)
```

The first term may be multiplied by the indicator of the necessary conditions just stated. For a single prescribed entry $`u\in V_x`$ the probability is $`(1+o(1))q/t`$ in both directions.

To prove this, use just the bounded set of colors needed to generate the prescribed lists, including their earlier dependencies recursively. Its size is bounded since the number of classes and the maximum degree are fixed. By (1), any $`z`$ distinct memberships in this set have probability at most $`t^{-z+o(1)}`$ for fixed $`z`$, by revealing whole lists in order. The event of any unrequested entry in this set using a prescribed position therefore costs at most $`t^{-l-1+o(1)}`$ jointly with the prescriptions. Exclude these extra occurrences.

At the draw for $`x`$, require its own prescribed entries and also require each of its $`q-j_x`$ unprescribed entries to satisfy all relations to the prescribed entries of its **later** neighbors. The extra anchors are distinct, and disjoint from the original anchors in (1): overlapping prescribed positions of different neighbors are impossible, and extra occurrences were excluded. There are at most $`2\Delta q`$ anchors in total. The probability factor at this draw is bounded above by

```math
(1+o(1))\frac{(q)_{j_x}}{t^{j_x}}
\prod_{y\in N^-(x)}d_{xy}^{-q j_x}
\prod_{y\in N^+(x)}d_{xy}^{(q-j_x)j_y}
```

from (1) and the enlarged intersection estimate. The same formula holds for an unprescribed list with $`j_x=0`$. For the single-entry estimate all necessary positions are available by the earlier requirements, so the factors also give lower bounds with relative error tending to zero. All bounded exclusions and falling-factorial corrections have vanishing relative cost. Multiplication proves (2).

The number of colors collected at each position has mean at least $`(1+15\xi)q`$ for large $`t`$. Lists at colors of mutual distance greater than $`4(\Delta^2+1)`$ are jointly independent conditional on the seed and relations, since their underlying random choices are disjoint. Partition into a bounded number of classes of such colors by greedy coloring. For the sum $`Y`$ of their membership indicators at a position, Hölder's inequality over the $`D_*`$ classes gives

```math
\mathbb E e^{zY/D_*}\le
\exp((e^z-1)\mathbb E Y/D_*).
```

Using a fixed small negative $`z`$ gives probability at most $`\exp(-c q)`$ of fewer than $`m`$ entries, with $`c>0`$ independent of $`q`$. The expected number of blank slots is thus at most $`mt\exp(-c q)`$.

## 3. Removing the cost of the relations

For $`l`$ prescribed primary **slots** use (2) and the independent slot labelings. At a position with $`i`$ prescribed slots the additional probability is at most $`1/(m)_i\le(\exp(1)/m)^i`$, since the geometric mean of the largest $`i`$ integers from $`1`$ to $`m`$ is at least $`m/\exp(1)`$. Requiring the same color at two slots of one position is impossible. Thus the crude upper bound is always $`t^{-l+o(1)}`$. When the prescribed colors contain no difficult pair, or none on different positions, we have the sharper bound $`(4/t)^l`$ for large $`t`$, even with the seed and relations fixed. This includes all possible prescriptions on one block entirely in $`U`$.

For a more general prescription take all requests from difficult pairs between prescribed slots. Suppose that covered requests use disjoint sets of additional witnesses, and uncovered requests use different artificial variables. Then **averaging over the seed and relations** gives the bound $`(4/t)^l`$ as well, including the successful seed event and membership of the requested positions in $`U`$. Indeed, each covered request must already succeed on the initial marks before deletion. The probability of all these necessary events together, ignoring any further requirements on the marks, is the product of the $`d_{xy}`$ factors with multiplicities. This cancels the inverse factors in (2). We may take the requested pairs in the fixed difficult graph on $`X_0`$, since every prescribed color must survive in $`X`$.

## 4. Distinct blocks through a position

We detail how the last estimate will be used. Consider a fixed pattern position $`v`$, and an ordered selection of $`h`$ different blocks through it. In each we prescribe at most one primary slot per position, using the same slot at $`v`$ whenever it is primary. No two prescribed colors within a block can be difficult if the entire block is in $`U`$. Thus all requests are across different blocks off the root. Each position pair occurs at most once.

There are two possible exceptions to the disjoint-witness estimate.

* Apart from $`O_{r,h}(t^{h-1})`$ ordered block selections, any two different covered requests using positions from at least **three** of these blocks between them have disjoint witness sets. In fact, with three blocks, fix the common block and one other. The first requested edge and its witnesses are now determined up to bounded choices. The endpoint in the common block of the second request, together with a shared witness, determines its edge and hence the last endpoint up to bounded choices. This determines the last block through $`v`$. A shared witness is different from that endpoint in the common block. With four blocks fix the first three in the same way. Unspecified blocks cost at most $`t`$ choices each.
* For requests between just two blocks, a shared endpoint forces disjoint witnesses: their two requested edges are distinct because the other two endpoints already share their original block. The remaining exception uses two different endpoints in each of two blocks. Their prescribed colors therefore have two difficult adjacencies across these blocks, using distinct position coordinates on both sides. Conditional on all colors in the first block, each of the two coordinates in the second is restricted to at most $`\Delta`$ colors. This saves a power of $`t`$ compared with the usual single missing-tuple estimate there, as quantified in [the counting argument](SPARE-COUNTS.md).

Thus we do not assume independence of arbitrary neighboring lists, nor any general-position property of the linear system.
