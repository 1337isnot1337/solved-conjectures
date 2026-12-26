# Repeating blocks of equal subset sums

The aim is to improve the exponential lower bound in Erdős #1100. The [binary block estimate](BINARY-BLOCKS.md) rules out improvements by one class of constructions. A different route is to use repeated weight blocks with many equal-sum groups. The calculation here gives the exact adjacency count for one such repetition scheme and an explicit criterion for an improved exponential base.

## Construction and exact score

Take a block of $`b`$ coordinates with positive integer primary weights $`p_i`$ and positive integer secondary weights $`s_i`$. Assume that the secondary weights distinguish subsets with the same primary weight. Partition the subsets into fibers of equal primary weight, ordered by primary weight. Within each fiber order subsets by secondary weight. Let

- $`A`$ be the number of disjoint adjacencies inside those fibers.
- $`B`$ be the number of consecutive fibers for which the last subset of the first is disjoint from the first subset of the next.
- $`D`$ be the number of fibers for which the first and last subsets are disjoint, including the singleton empty fiber.

Repeat this block $`r`$ times. With $`P=1+\sum_i p_i`$ and $`Q=1+\sum_i s_i`$, give coordinate $`i`$ of block $`j`$ the weight
```math
Q^r P^{r-j}p_i+Q^{r-j}s_i,\qquad 1\le j\le r.
```
Every comparison first uses the lexicographic tuple of primary sums and then the lexicographic tuple of secondary sums. Indeed, the secondary part lies in $`[0,Q^r)`$, and each primary and secondary digit lies within its respective radix. Tie-freeness within each fiber then gives distinct total subset sums.

**Claim.** The repeated weights have exactly
```math
(A+B)\sum_{j=0}^{r-1}D^j
```
disjoint adjacent pairs.

To count adjacencies within one primary tuple, find the first block $`j`$ where the two secondary tuples differ. The coordinates before it are the same on both sides. To be disjoint they must all be the empty subset, which forces the corresponding primary digits to zero. Block $`j`$ can contribute any of the $`A`$ internal pairs. Each block after $`j`$ rolls from the last subset in its fiber to the first, permitting $`D`$ fiber choices. This gives $`AD^{r-j}`$ pairs with first difference at $`j`$.

For an adjacency between successive primary tuples, let $`j`$ be the block whose primary digit advances to the next fiber. The digits before $`j`$ are unchanged, but the last subset of the earlier tuple and first subset of the later tuple use opposite endpoints in every unchanged fiber. These blocks supply $`D^{j-1}`$ choices. Block $`j`$ gives the $`B`$ choices of a disjoint boundary. Later primary digits roll from their maximum (the unique full subset) to their minimum (the unique empty subset), so they are disjoint automatically. This gives $`BD^{j-1}`$ pairs. The two sums prove the claim.

In particular, since $`A+B>0`$ for every nonempty positive block, the exponential base of this construction on multiples of $`b`$ is $`D^{1/b}`$ when $`D>1`$. The prime-log transfer in the [research note](../README.md) applies to each repeated vector. A single block with $`D>\varphi^b`$ would therefore improve the golden-ratio lower base. Independent blocks with differently chosen weights admit the same argument with a product of their respective $`D`$ values before or after the first difference.

## A way to test the key quantity

Write $`L(t)`$ for the secondary-minimum subset in primary fiber $`t`$, and $`S=\sum_i p_i`$. Taking complements exchanges primary fibers $`t`$ and $`S-t`$ and reverses secondary order. The maximum subset in fiber $`t`$ is therefore the complement of $`L(S-t)`$. Hence that fiber contributes to $`D`$ precisely when $`L(t)\subseteq L(S-t)`$. In particular, $`t\le S/2`$ for every counted fiber. This expression gives a direct search criterion in terms of canonical subset-sum representatives.

The score formula was verified by direct sorting on 360 configurations. A seeded search with 1,500 primary vectors at each size three through eleven and six secondary orders per vector found no block beating $`\varphi^b`$. The highest base found was $`24^{1/8}\approx1.48774`$. This result is a search outcome. The exact formula isolates the question of whether a better block exists.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 block_repetition.py --samples 1500 --through 11
```
