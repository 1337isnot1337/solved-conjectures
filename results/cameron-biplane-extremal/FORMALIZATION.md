# Lean formalization: the least number of blocks is asymptotic to the number of points

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3842) contributed the Lean formalization with Claude Opus 5.6. The written proof is by Claude and Cinna Davis.

The theorem of the [written proof](PROOF.md) is proved in Lean for every fixed $`\lambda\ge2`$, with no unproved hypothesis. The [main module](../../lean/Conjectures/CameronBiplaneExtremal.lean) holds the final statements. The folder `lean/Conjectures/CameronBiplaneExtremal/` holds the parts of the proof. All names below are in the namespace `CameronBiplaneExtremal`.

## Definitions

- `IsSystem lam 𝓑` says that the finite set `𝓑` of subsets of the point set satisfies the two conditions: two different blocks meet in at most `lam` points, and two different points lie together in at least `lam` blocks.
- `minBlocks lam n` is the least number of blocks of such a set on `Fin n`. This is $`m_\lambda(n)`$.
- `IsFamily lam B` and `minBlocksMulti lam n` are the same for indexed families of blocks.
- `IsSymmetricDesign lam B` says that there are as many blocks as points, that all blocks have the same size, and that every two different points lie in exactly `lam` blocks. For `lam = 2` this is a biplane. Degenerate designs are not excluded: with repeated blocks, `lam` copies of the whole set on `lam` points count as one.

**Repeated blocks.** The blocks of the written theorem are distinct subsets, and `minBlocks` counts sets of distinct subsets. The text adds that the theorem also holds if repeated blocks are allowed. This is the statement about `minBlocksMulti`, where equal blocks with different indices count separately, both in the number of blocks and in the two conditions. Two equal blocks therefore have at most `lam` points.

**Small `n`.** A minimum over the empty set is 0 in Lean, for instance for two points and `lam = 2` with distinct blocks (`minBlocks_two_two`). The four triples on four points show that $`m_2(4)=4`$ (`minBlocks_two_four`). The theorem `eventually_attained` says that for all large $`n`$ a system exists, so the minimum is a true one. The lower bound needs $`n\ge2`$, because on one point the empty set of blocks satisfies both conditions.

## Main results

**Lean excerpt**

```lean
theorem tendsto_minBlocks_div {lam : ℕ} (hlam : 2 ≤ lam) :
    Tendsto (fun n : ℕ => (minBlocks lam n : ℝ) / n) atTop (𝓝 1)
```

- `tendsto_minBlocks_div` is the theorem $`m_\lambda(n)=(1+o(1))n`$ for distinct blocks and general $`n`$. `tendsto_minBlocks_two_div` is the case $`\lambda=2`$ of the question of Gutin and Cameron. `tendsto_minBlocksMulti_div` is the version with repeated blocks.
- `le_minBlocks` and `le_minBlocksMulti` are Cameron's lower bound $`m\ge n`$, for every $`n\ge2`$ for which a system exists.
- `minBlocks_eq_iff` is Cameron's theorem on equality, cited in the text: for $`n\ge2`$ we have $`m_\lambda(n)=n`$ if and only if there is a symmetric design with parameter $`\lambda`$ and $`n`$ distinct blocks on $`n`$ points. `minBlocksMulti_eq_iff` is the version with repeated blocks.
- `exists_system` gives, for every $`\varepsilon\gt0`$ and all large $`n`$, a system of at most $`(1+\varepsilon)n`$ distinct blocks.
- `minBlocks_le_of_prime` is the last sentence of the proof. For all large primes $`r\equiv1\pmod\lambda`$ and $`N=(r^4-1)/\lambda`$, with a constant $`C`$ that depends only on $`\lambda`$:

```math
N\le m_\lambda(N)\le N+C\,N^{39/40}.
```

## The numbered lemmas

| Written proof | Lean |
|---|---|
| Lemma 1 | `lemma1_count`, `lemma1_class`, `lemma1_inter`, `card_blockB` |
| Lemma 2 | `lemma2_count`, `lemma2_ray`, `lemma2_inter` |
| Lemma 3 | `lemma3` |
| Lemma 4 | `Twist.lemma4_partition`, `Twist.lemma4_line`, `Twist.lemma4_classes`, `Twist.lemma4_common`, `Twist.lemma4_common_classes` |
| Lemma 5 | `lemma5` |
| Lemma 6 and the number of blocks of type 2 | `typeTwo`, `bound_two` |
| Traces, random grouping and Lemma 7 | `exists_traces`, `grouping`, `bound_three` |
| Deleting points and Lemma 8 | `exists_deletion`, `lemma8`, `assemble` |
| Primes with ratio tending to 1 | `exists_prime_in_short_interval` |

The text takes the last item from the prime number theorem for arithmetic progressions. The file `Primes.lean` proves what is needed: for a unit $`a`$ modulo $`q`$ and $`\varepsilon\gt0`$, every interval $`(x,(1+\varepsilon)x]`$ with $`x`$ large contains a prime $`p\equiv a\pmod q`$. The proof is a Wiener–Ikehara argument that starts from Mathlib's results on Dirichlet's theorem.

## Where the Lean proof differs from the text

- Expected values are replaced by counting over all labelings.
- The parts for the blocks of type 2 come from random labels. The subspaces of one plane with the same label are cut into pieces of size at most $`k`$. The text uses uniformly random partitions. The bound $`O(r^{3.75})`$ for the number of these blocks is the same.
- Lemmas 3 and 5 describe the affine lines that miss 0 by linear functionals with value 1. Lemma 3 is stated with any bound in place of $`\lambda`$. `Twist.lemma4_common` counts the common slopes of Lemma 4 (iii) in the coordinates $`c(u+\delta)`$, and `Twist.lemma4_common_classes` has the wording of the text. Lemma 5 is stated in the plane $`\mathbb F_q`$ over $`\mathbb F_r`$, which is mapped to each plane $`W_c`$.
- The prime $`\ell`$ for the traces satisfies $`\sqrt r\lt\ell\le4\sqrt r`$ instead of the bounds in the text.
- `exists_prime_near` takes any prime $`r`$ with $`n\le N\le(1+\eta)n`$, not the least one with $`N\ge n`$.
- `lemma8` is an abstract statement. Its hypotheses are the two conditions, a bound on the number of repeated blocks, and that every repeated block is a pair of points in exactly $`\lambda`$ blocks. The added point $`z`$ may lie in the $`r`$-class of the pair.

## Not covered

The Lean files do not check the systems for small $`r`$ that `build.py` constructs. Remark 1 of the text notes that it is open whether there are infinitely many biplanes, and nothing is claimed about this. Remark 2 is commentary. Cameron's earlier upper bound $`(2+o(1))n`$ is not proved separately, since the main theorem is stronger.
