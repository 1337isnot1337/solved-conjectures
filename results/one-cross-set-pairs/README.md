# The growth rate of 1-cross intersecting set pair systems is below e

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3346)

Take pairs of finite sets $`(A_1,B_1),\dots,(A_m,B_m)`$. They form a *1-cross intersecting set pair system* if $`A_i`$ and $`B_i`$ are disjoint for every $`i`$, and $`A_i`$ and $`B_j`$ share exactly one point whenever $`i\ne j`$. Let $`m(a,b,1)`$ be the largest possible number of pairs with $`|A_i|\le a`$ and $`|B_i|\le b`$.

Füredi, Gyárfás and Király introduced these systems. King, Van Magnan and Palmer proved in September 2026 that $`m(a,b,1)\le e^{\sqrt{ab}}`$. So $`m(n,n,1)^{1/n}`$, which has a limit, stays at most $`e`$. They asked whether the limit is strictly smaller than $`e`$ ([Problem 6](https://arxiv.org/pdf/2609.23891v1#page=5)).

**The limit is smaller than $`e`$.** There is an absolute constant $`\varepsilon\gt0`$ such that $`m(a,b,1)\le e^{(1-\varepsilon)\sqrt{ab}}`$ for all $`a,b\ge1`$.

The proof does not compute $`\varepsilon`$, and the value it would give is very small. The best lower bound for the limit is still $`\sqrt5`$, from a product construction of Füredi, Gyárfás and Király. The exact value of the limit stays open.

## Idea of the proof

King, Van Magnan and Palmer start with the $`m\times m`$ matrix of ones and subtract one matrix of rank 1 for each point, in decreasing order of size. After $`r-1`$ steps a matrix $`C_r`$ with entries 0 and 1 and ones on the diagonal is left. Its rank is at most $`r`$, so it has at least $`m^2/r`$ ones. These lower bounds for all $`r`$ give the factor $`e`$.

Equality at one $`r`$ would force $`C_r`$ to be block diagonal with $`r`$ equal blocks. The matrices only shrink from step to step. When $`r`$ grows to $`4r/3`$, each block would have to split into blocks of three quarters of its size, which is impossible. A stability version of this argument shows that $`C_r`$ and $`C_{4r/3}`$ cannot both be close to the lower bound. So a fixed proportion is gained on every scale of $`r`$, and this lowers the exponent by a constant factor.

## Verification

The [proof](PROOF.md) is written and has passed [independent internal reviews](REVIEW.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3675) with Claude Opus 5.6.

**Lean status:** full. The bound, the limit and the version without a constant are [proved in Lean](FORMALIZATION.md).

 A [finite check](check_matrices.py) tests the matrices and the gain on two scales for known product systems with up to 625 pairs. It does not test the theorem for all systems. From the repository root, with Python 3.10 or later, run

```sh
python3 -I -B results/one-cross-set-pairs/check_matrices.py
```
