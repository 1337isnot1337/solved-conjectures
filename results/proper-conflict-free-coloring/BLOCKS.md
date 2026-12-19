# Comparing nearly complete blocks with random injections

Use the notation and process in [Random partial coloring from lists](PROCESS.md). Fix a test $`T`$ with $`s=|T|\le Q`$ and suppose at least $`99s/100`$ members are rigid. At the division point $`p=10^{-4}`$, after the rounds with times above $`p`$, we claim that

```math
 \Pr(T\text{ has fewer than }s/20\text{ singletons})\le e^{-\Omega(s)}. \tag{3}
```

The test may meet many blocks. We first describe deterministic blocks covering all rigid vertices. The injections will be used only in the analysis of one test.

## Disjoint blocks

For a rigid vertex $`x`$, let $`B_x`$ consist of the neighbors $`y`$ satisfying

```math
 |N(y)\cap N(x)|\ge (1-2a)Q,\qquad |A_y\setminus A_x|\le a Q .
```

Then $`|B_x|\ge(1-4a)Q`$. Indeed, a neighbor failing the first inequality misses more than $`aQ`$ other members of $`N(x)`$ for large $`Q`$, since $`d(x)>(1-a^2)Q`$. The sum of these missing degrees is below $`2a^2Q^2`$. Fewer than $`aQ/4`$ neighbors fail the second inequality by the bound on $`D_x`$.

Take a maximal disjoint family of these sets as cores. For each rigid $`z`$ not already in a core, choose a core $`B_x`$ meeting $`B_z`$ and append $`z`$ to it. A common member $`y`$ has at least $`(1-2a)Q`$ neighbors in each of $`N(x)`$ and $`N(z)`$, so these two neighborhoods intersect in at least $`(1-4a)Q`$ vertices. Also $`|A_z\setminus A_x|\le2aQ`$ by comparison through $`A_y`$, since lists have equal size. Thus $`z`$ has at least $`(1-8a)Q`$ neighbors in the core.

Every core member has at least $`(1-6a)Q`$ neighbors in the core, by definition and its size. So at most $`6aQ^2`$ edges leave the core, allowing at most $`7aQ`$ appended vertices. Each resulting block $`B`$, with reference list $`A_x`$, satisfies

```math
 |B|\le(1+7a)Q,\quad |A_z\setminus A_x|\le2aQ,\quad
 |N(z)\cap B|\ge(1-8a)Q \quad(z\in B).
```

In particular every member has at most $`8aQ`$ outside neighbors, and at most $`15aQ`$ members of its block are not its neighbors, counting itself. A block may include flexible vertices.

## Ideal colors

In each block enlarge the reference list to size $`\max\{Q,|B|\}`$ with new formal symbols if necessary. Give its vertices a uniform random injection into this palette, independently for different blocks. Put $`U=T\cap\bigcup B`$, so $`|U|\ge 99s/100`$. Ignore the rest of $`T`$ for the moment. Write $`m_B=|T\cap B|`$.

If some $`m_B\ge Q/2`$, each member of this intersection has conditional probability at least $`1-(s-m_B)/Q\ge 1/2`$ of being a singleton in $`U`$ given its ideal color, by a union bound over the other blocks. The expected count is at least $`s/4`$.

Otherwise, given a member's ideal color, another block $`B'`$ misses it on the test with probability at least $`1-m_{B'}/Q`$. These events are independent across the other blocks. Using $`1-u\ge e^{-2u}`$ for $`0\le u\le1/2`$, the probability of a singleton is at least $`e^{-2}`$. Thus in either case the expected number of singletons in $`U`$ exceeds $`0.13s`$.

Expose only the ideal colors at members of $`U`$, one at a time. Completions for any two possible next choices are paired by a transposition in the corresponding block, affecting at most two test vertices. Changing one vertex changes the singleton count by at most two. The exposure martingale therefore has increments bounded by four. Azuma's inequality gives at least $`s/10`$ ideal singletons except with probability $`e^{-\Omega(s)}`$.

## The coupling

Fix the first trial and all scheduled times. We use the estimates in [the process](PROCESS.md) for $`T`$, the blocks meeting it, and the neighborhoods of all members of those blocks. In particular (2) holds throughout on those blocks. We also require at most $`4\alpha Q`$ first-trial proposers per such block, by a binomial tail. The probability of exceptions to these initial or schedule conditions is $`e^{-\Omega(s)}`$, as only $`O(Q^2)`$ sets use the stronger $`e^{-\Omega(Q)}`$ bounds.

We can generate the ideal colors together with the actual proposals. Give ideal colors first to the vertices already colored in the first trial. For later vertices use round order, in arbitrary fixed order within each round, exposing proposals even for vertices that will be discarded. Give any remaining ideal colors at the end. For the first and last of these steps use uniform draws without replacement in each block.

At each later proposal through the division point $`p`$, the actual proposal is uniform on the available list $`A`$ given the past, including previously exposed proposals in the same round. No colors are kept within a round until the end of the round. Couple this uniform draw maximally with a uniform draw from the remaining ideal palette $`I`$ of its block. One can do so by matching the common probability masses and drawing from the residual distributions on failure. The mismatch probability is

```math
 1-\frac{|A\cap I|}{\max\{|A|,|I|\}} .
```

This procedure uses the correct conditional distributions for both processes. In particular, given the first trial and schedule, the ideal assignments have the independent injection law across blocks, since each ideal choice is conditionally uniform among the unused symbols of its own block even given the joint past. The actual proposal law is unchanged. No ideal color is used to decide which proposals are kept.

### Controlling mismatches

At a member of a block $`B`$ let $`H`$ count previous mismatches in that block during the later rounds. Suppose at most $`\varepsilon Q`$ proposals in that block have been discarded in completed later rounds. The symmetric difference of $`A`$ and $`I`$ is at most $`50aQ+2H`$.

To see this, the two starting lists differ in at most $`11aQ`$ places in symmetric difference, including formal symbols. Kept colors of outside neighbors cost at most $`8aQ`$. Within the block, compare earlier ideal symbols removed from the palette with colors of earlier neighbors removed from the list. Each matched, kept proposal of an adjacent vertex in an earlier round removes the same symbol on both sides. The remaining differences cost at most

* $`15aQ`$ for earlier nonneighbors,
* $`8\alpha Q`$ for first-trial assignments, counting two per assignment,
* $`\varepsilon Q`$ for discarded proposals,
* $`3\varepsilon^4 Q`$ for earlier ideal choices in the current round,
* $`2H`$ for mismatches.

These are upper bounds even if colors coincide. This proves the estimate for small enough $`a`$. By (2), $`|A|\ge pQ/2`$. With $`K=100/p`$ the conditional mismatch probability is at most

```math
 K(a+H/Q). \tag{4}
```

For each block separately, in every prefix of its proposals through $`p`$, the mismatch count exceeds the sum of the successive conditional probabilities by at most $`aQ`$ except with probability $`e^{-\Omega(Q)}`$. This follows by Azuma's inequality and a union bound over at most $`2Q`$ prefixes. The conditioning is on the entire joint history just before each proposal. Equivalently, use martingale differences zero off the specified block, with the sum of squared bounds at most $`2Q`$.

With the discard bound of [the process](PROCESS.md#discarded-proposals) also holding, write $`H_i`$ for the cumulative mismatches after $`i`$ proposals in a block. Then

```math
 H_i+aQ\le 2aQ+\frac KQ\sum_{j=0}^{i-1}(H_j+aQ)
 \le 2aQ(1+K/Q)^i
 \le 2aQ e^{2K}
```

by induction. Choose $`a`$ so small that $`K(a+2ae^{2K})\le 1/1000`$. Except with probability $`e^{-\Omega(Q)}`$ over all blocks meeting $`T`$, each conditional mismatch probability on those blocks through $`p`$ is therefore at most $`1/1000`$.

Apply the same martingale difference estimate to the at most $`s`$ proposals of members of $`U`$ through $`p`$, now across all blocks. Except with probability $`e^{-\Omega(s)}`$, the count exceeds the sum of the conditional probabilities by at most $`s/200`$. Combining the estimates gives at most $`s/100`$ mismatches there. These estimates intersect high-probability events. They never condition a proposal distribution on a future discard or mismatch bound.

## Return to the actual coloring

In $`U`$ the ideal injection labels and the kept partial coloring can differ at first-trial assignments, mismatches, discards and vertices scheduled at times at most $`p`$. By the estimates above and the schedule bound on the whole test, their total is at most

```math
 (2\alpha+1/100+\varepsilon+2p)s.
```

A difference, including a hole, costs at most two singletons. Members of $`T\setminus U`$ can cost at most another $`s/100`$. Starting with $`s/10`$ ideal singletons proves (3). Its assertion concerns the actual coloring alone. [Return to survival and completion](LIST.md#survival).
