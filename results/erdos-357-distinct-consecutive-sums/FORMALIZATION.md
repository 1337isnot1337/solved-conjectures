# Lean formalization of the greedy-sequence theorem

The Lean module `Erdos357Greedy` proves every result in [the greedy note](greedy.md). It assumes no unproved hypotheses. The other notes in this package are not formalized.

[Lean source](../../lean/Conjectures/Erdos357Greedy.lean)

## Definitions

- `DistinctSums f t` says that the sums of `f` over the intervals `(i,j]` with $`0\le i\lt j\le t`$ are pairwise different.
- `Admissible f n` is the set of integers above `f n` that keep all these sums different when placed in position `n + 1`.
- `greedy` is defined by recursion. Each step appends the infimum of the admissible set for the prefix already built. The convention is $`a_0=0`$, and $`a_1=1`$ is a theorem.
- $`d_n=a_n-a_{n-1}`$ is the jump at $`n\ge1`$. The source has no separate name for it and writes `a n - a (n - 1)`.
- `B n` is the partial sum $`B_n=a_1+\cdots+a_n`$.
- `crossing N` is $`s(N)=\max\{t\le N:B_{t-1}\le2N^3\}`$.

The source writes `a n` as local notation for `greedy n`.

## Theorems

| Lean theorem | Statement |
| --- | --- |
| `greedy_isLeast` | Every term after $`a_0`$ is the least element of its admissible set, so that set is nonempty. |
| `greedy_distinctSums`, `greedy_strictMono`, `greedy_one` | All prefixes have distinct interval sums, the sequence is strictly increasing, and $`a_1=1`$. |
| `greedy_unique` | The greedy rule with $`a_0=0`$ determines the sequence. |
| `greedy_le_cubic` | $`a_N\le N+N^3`$ for every $`N`$. |
| `crossing_isGreatest` | For $`N\ge1`$, `crossing N` is the maximum defining $`s(N)`$. |
| `large_jump_forces_small_prefix` | If $`d_n\gt n^2`$ then $`B_{n-1}\le2n^3`$. |
| `greedy_after_crossing` | $`a_N-a_{s(N)}\le14\cdot2^{20}N^{20/7}`$ for every $`N`$. |
| `greedy_isBigO_of_superquadratic` | If $`a_n/n^2\to\infty`$ then $`a_n=O(n^{20/7})`$ at all indices. |
| `greedy_subsequence_bound` | Some strictly increasing sequence of indices has $`a_n=O(n^{20/7})`$ along it. |
| `greedy_isLittleO_cubic_iff` | $`a_n=o(n^3)`$ if and only if $`d_n=o(n^3)`$. |
| `greedy_log_sum_bound`, `greedy_log_sum_isBigO` | The sum of $`a_n/n^4`$ over $`n\le X`$ is $`O(\log\log X)`$, with one constant for all integers $`X\ge3`$ and as real $`X\to\infty`$. |
| `greedy_large_indices_log_density_zero` | For each $`\eta\gt0`$ the indices with $`a_n\ge\eta n^3`$ have logarithmic density zero. |

The main estimate is stated for real powers:

**Lean excerpt**

```lean
theorem greedy_after_crossing (N : ℕ) :
    (a N : ℝ) - a (crossing N) ≤ 14 * 2 ^ 20 * (N : ℝ) ^ (20 / 7 : ℝ)
```

## Differences from the written proof

The proof follows the note's rejection witnesses, neighboring witnesses and common-location count. It makes three simplifications:

- The integer $`H=\lceil N^{1/7}\rceil`$ sets every parameter. The size threshold is $`N^2H^3`$ instead of $`N^{5/2}`$.
- The jump bound uses a window of $`N^2`$ consecutive rejected integers, where each pair $`(i,j)`$ can occur only once.
- The dyadic sum uses strong induction on the exponent instead of selecting successive groups.

The module checks with only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Not covered

- The [bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-357-distinct-consecutive-sums/power-bound.md) $`f(N)\ge cN^{2/3}`$ and its [extension after a prescribed beginning](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-357-distinct-consecutive-sums/power-prefix.md).
- The finite bound $`f(N)\ge c\sqrt{N\log N}`$ in [lower.md](lower.md), which uses the Delcourt–Postle matching theorem. The function $`f(N)`$ is not defined in the module.
- The constructions and estimates in [all-scales.md](all-scales.md), [quadratic.md](quadratic.md), [infinite.md](infinite.md), [windows.md](windows.md), [prime-windows.md](prime-windows.md) and [short-lengths.md](short-lengths.md).
- Whether $`a_n=o(n^3)`$ holds at all indices, and whether $`f(N)=o(N)`$. Both remain open.
