# The complete-family constant for local scores

OpenAI Codex and Cinna Davis

We give a partial result for [Erdős 644](https://www.erdosproblems.com/644) and its extension to larger local covers. The [previous seven-member argument](https://github.com/1337isnot1337/solved-conjectures/blob/86134c9f7bbace12ab8fa06d71e5333ec032787a/research/erdos-fon-der-flaass-kostochka-tuza/fixed-seven/README.md) uses a single price for deletions and a separate reserve of blocks for every score. We use the same price argument. Random successive choices replace the specific seven-member arrangement, and one common reserve makes the error linear in the number of scores.

## The coefficient

Fix integers $`p\gt r\ge1`$. Consider probability distributions on subsets of $`[p]`$ such that every $`r`$ sets in the support have a common element, allowing repetitions. Put

```math
 \rho=\min_{\mathcal D}\max_{a\in[p]}\Pr_{A\sim\mathcal D}(a\in A),
 \qquad \beta=1-\rho,\qquad \alpha=\rho/\beta.
```

The minimum exists by compactness on each allowed support. We have $`1/p\le\rho\le 1-1/p`$, using nonemptiness and the uniform distribution on complements of singletons. For $`r=2`$ this is the weighted pair-covering parameter of [Hall, Horsley and Stinson, Section 3](https://arxiv.org/abs/2309.00213). In particular $`p=7,r=2`$ give $`\rho=3/7`$ and $`\alpha=3/4`$. The seven lines of the Fano plane work with equal weights. Conversely, a support member of size at most two forces some marginal to be at least a half, and otherwise the expected size is at least three.

Say a family is local if any $`p`$ members, repetitions allowed, can be hit by at most $`r`$ points. All $`k`$-sets on $`n=\lceil k/\beta\rceil-1`$ points give a local family with cover number $`\lceil\alpha k\rceil`$. Indeed, if some $`p`$ members have no such cover, choose a uniform point and record the indices of the members missing it. Any $`r`$ such records intersect, yet each index has probability $`1-k/n\lt\rho`$. This explains the coefficient.

## Statement

Let $`H`$ be a nonempty local family of nonempty sets of size at most $`k`$ on a finite ground set $`V`$. Partition $`V`$ into blocks $`V_i`$. Give each block a map $`f_i:2^{V_i}\to\mathbb R_{\ge0}^d`$ with $`f_i(\varnothing)=0`$. Suppose that for a threshold vector $`b`$, and every $`U\subseteq V`$,

```math
 U\text{ contains a member of }H
 \quad\Longleftrightarrow\quad
 \exists X_i\subseteq U\cap V_i\quad \sum_i f_i(X_i)\ge b
```

coordinatewise. No monotonicity or common bound on the scores is needed. Write $`B(j)`$ for the total size of the $`j`$ largest blocks, counting them all if fewer exist.

**Theorem.** The ordinary cover number satisfies

```math
 \tau(H)\le \alpha k+B(2pd+1).
```

Thus the leading coefficient of the maximum is the complete-family coefficient when the indicated blocks have total size $`o(k)`$. The complete example uses singleton blocks and just the cardinality score. In particular the result applies for every fixed $`p,r`$ with $`d\max_i|V_i|=o(k)`$. The earlier bound at $`p=7,r=2`$ used $`B(7d\lceil7d/4\rceil+1)`$.

## Allowed assignments

Fix an optimal distribution $`\mathcal D`$. In each block an assignment gives a subset $`X_{ia}\subseteq V_i`$ to each index $`a\in[p]`$. Require that each point is missing from the subsets of all indices in some member of the support of $`\mathcal D`$. This requirement is pointwise. If all indices attain the thresholds by their assigned subsets, take a member of $`H`$ in each union $`\bigcup_i X_{ia}`$. Any $`r`$ points are missed together by at least one union. This contradicts locality.

The payoff of a block is the nonnegative vector of all $`p`$ scores $`f_i(X_{ia})`$, of total dimension $`q=pd`$. One may give any subset to one index and nothing to the others, since each index is absent from at least one member of the support.

## Fractional assignments

Suppose a collection of blocks, with largest size $`m`$, has the following property. After any deletion of at most $`T`$ points one can still achieve the score thresholds on these blocks by choices of total size at most $`k`$. Here $`T`$ is an integer and $`T-m+1\ge\alpha k`$. Then there are distributions on allowed assignments of these blocks attaining every required score **in expectation**.

Otherwise the sum of the convex hulls of the block payoffs misses the translated positive orthant given by the $`p`$ copies of $`b`$. Strict separation gives nonnegative weight vectors $`w_a`$ for which the weighted total of every assignment is strictly below $`\sum_a w_a\cdot b`$. Put $`w=p^{-1}\sum_a w_a`$ and $`u_i(X)=w\cdot f_i(X)`$. For a price $`z\ge0`$ put

```math
 D_i(z)=\min_{S\subseteq V_i}
 \left(z|S|+\max_{X\subseteq V_i\setminus S}
                  \left(u_i(X)-\alpha z|X|\right)\right).
```

Some price satisfies $`\sum_i D_i(z)\ge w\cdot b`$. At zero this follows if there is a minimizing deletion tuple of total size at most $`T`$. Otherwise take the first price at which such a tuple minimizes. This exists since at large prices only empty deletions minimize, the sets of prices for each minimizing tuple are closed, and there are finitely many tuples. By approaching from below there is also a minimizing tuple with more than $`T`$ deleted points. Change from the larger to the smaller tuple one block at a time. Every intermediate tuple minimizes by separability. At the first crossing of $`T`$ the total size $`s`$ is between $`T-m+1`$ and $`T`$. The choices guaranteed after this deletion show that the sum is at least $`zs+w\cdot b-\alpha zk\ge w\cdot b`$.

In each block start with $`S=\varnothing`$. Repeatedly choose a maximizing $`E_h`$ in the inner maximum and add it to $`S`$. Once an empty set maximizes, take empty sets thereafter. The choices are disjoint and eventually empty. With $`e_h=|E_h|`$, they satisfy

```math
 u_i(E_h)\ge D_i(z)+\alpha z e_h-z\sum_{j\lt h}e_j.
```

At each step independently draw $`A`$ from $`\mathcal D`$. Activate only indices outside $`A`$, thinning their individual probabilities so that each index has unconditional activation probability $`\beta`$. Give $`E_h`$ to those activated for the first time at step $`h`$. This is an allowed assignment because every point is used at a single step or never. For each index the first activation has probabilities $`\beta\rho^{h-1}`$. We have

```math
 \sum_{h\ge1}\beta\rho^{h-1}\sum_{j\lt h}e_j
 =\sum_{j\ge1}\rho^j e_j
 =\alpha\sum_{j\ge1}\beta\rho^{j-1}e_j .
```

The same distribution of choices holds at each index. Thus the expected total with the original weights $`w_a`$ in block $`i`$ is $`p\sum_{h\ge1}\beta\rho^{h-1}u_i(E_h)\ge pD_i(z)`$. Summing contradicts strict separation.

## A common reserve and rounding

Suppose the theorem fails. Drop any nonpositive threshold coordinates first. At least one remains since the empty set contains no member. We continue to denote the reduced dimensions by $`d,q`$. There are more than $`2q+1`$ blocks. Each score coordinate can be positive in more than $`2q`$ blocks, since otherwise deleting all those blocks would hit every member.

Choose $`2q`$ distinct reserve blocks and one allowed assignment for each, maximizing the product of the $`q`$ coordinates of their total payoff $`L`$. The product can be positive by serving each coordinate on a separate block. Normalize all payoffs by dividing coordinate $`j`$ by $`L_j`$. The total normalized reserve is now one in every coordinate.

**Every allowed assignment on every other block has normalized coordinate sum at most $`1`$.** Indeed some chosen reserve block has normalized payoff $`u`$ of sum at most $`1/2`$, by averaging. If $`v`$ is a normalized payoff outside the reserve, exchanging these two choices would multiply the product by

```math
 \prod_{j=1}^q(1-u_j+v_j)
 \ \ge\ \prod_{j=1}^q(1-u_j)\prod_{j=1}^q(1+v_j)
 \ \ge\ \frac12\left(1+\sum_j v_j\right).
```

Maximality proves the assertion.

Let $`R`$ be the number of reserved points and $`m`$ the largest remaining block size. Take $`T=\tau(H)-R-1`$. As $`R+m\le B(2q+1)`$, we have $`T-m+1\gt\alpha k`$. Deleting all reserves and any $`T`$ further points still leaves a member. Apply the score description to that member itself to see that the hypothesis for fractional assignments is met, including the total size bound. Thus on the remaining blocks the expected normalized payoffs reach the normalized thresholds.

We round the distributions to single choices losing at most one unit in each normalized coordinate. Keep only options with positive probabilities. Fix a block as soon as only one option remains. Initially all coordinate totals are protected. If the current expected contribution to a protected coordinate from the unfixed blocks is at most one, stop protecting that coordinate. Its later loss is at most one by nonnegativity.

Let $`l\gt0`$ be the number of options on the $`h`$ unfixed blocks. We have $`2h\le l`$. The sum of the current expected contributions of the unfixed blocks over all coordinates is at most $`h`$, since each option has coordinate sum at most one. Hence after the preceding removals fewer than $`h`$ coordinates are protected. There is a nonzero perturbation of the $`l`$ probabilities preserving each block sum and each protected total. Move along it until some probability becomes zero, remove it and repeat. This terminates with all blocks fixed. The reserve pays for every lost unit. We obtain the forbidden assignment and the contradiction.

The argument does not bound the score dimension of an arbitrary family using small blocks. The unrestricted fixed-sample limit in https://github.com/1337isnot1337/solved-conjectures/issues/786 remains open.
