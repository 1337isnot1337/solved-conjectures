# Lean verification of the plactic coefficient modes

Lean proves the whole result of the [written proof](PROOF.md). Every mode $`k_n`$ of the coefficients $`a_{n,k}`$, and every mode of the numbers $`b_{n,k}`$ of packed centralizer words, satisfies $`k_n/n\to 1/(2\log 2)`$. Hence Sagan and Wilson’s Conjecture 7.3(d) fails for all sufficiently large $`n`$. A separate finite computation shows that it already fails at length ten. [Primary source, p. 742](https://users.math.msu.edu/users/bsagan/Papers/Old/cpm-pub.pdf#page=19).

## The limit theorem

The [limit module](../../lean/Conjectures/SaganWilsonPlacticModeLimit.lean) works in the namespace `SaganWilsonPlacticModeLimit`.

- `Knuth` contains the two elementary Knuth relations applied inside a word on the natural numbers. `CentralizesOne w` says that $`w1`$ and $`1w`$ are related by the equivalence relation that these relations generate. This is commutation with $`1`$ in the plactic monoid.
- `packedCount n k` is $`b_{n,k}`$, the number of words of length $`n`$ over $`\{1,\ldots,k\}`$ that use every letter and commute with $`1`$.
- `row n` is the integer row with `row n 0 = 0` and `row n (k+1) = packedCount n (k+1) - row n k`.
- `centralizerCount n m` is $`c_{n,m}(1)`$, the number of all words of length $`n`$ over $`\{1,\ldots,m\}`$ that commute with $`1`$.
- `IsCoefficientRow n a` is the source’s definition of the coefficients. It says that the following equation holds for every $`m\ge1`$.

```math
c_{n,m}(1)=\sum_{k=0}^{n-1}a_k\binom mk
```

The main theorem concerns arbitrary choices of a mode for each $`n\ge2`$: `u n` for the row $`a_{n,0},\ldots,a_{n,n-1}`$ and `v n` for the row $`b_{n,0},\ldots,b_{n,n}`$.

**Lean excerpt**

```lean
theorem every_mode_limit :
    ∀ u v : ℕ → ℕ,
      (∀ n : ℕ, 2 ≤ n → u n < n ∧ ∀ k < n, row n k ≤ row n (u n)) →
      (∀ n : ℕ, 2 ≤ n → v n ≤ n ∧ ∀ k ≤ n, packedCount n k ≤ packedCount n (v n)) →
      Filter.Tendsto (fun n : ℕ => (u n : ℝ)/n) Filter.atTop (nhds (1/(2*Real.log 2))) ∧
      Filter.Tendsto (fun n : ℕ => (v n : ℝ)/n) Filter.atTop (nhds (1/(2*Real.log 2)))
```

For $`n\ge2`$ the row defined by the recurrence is the only solution of the source’s equation. The coefficients may be real.

**Lean excerpt**

```lean
theorem isCoefficientRow_iff {n : ℕ} (hn : 2 ≤ n) (a : ℕ → ℝ) :
    IsCoefficientRow n a ↔ ∀ k < n, a k = (row n k : ℝ)
```

The theorem `coefficient_mode_limit` states the limit directly for rows that satisfy `IsCoefficientRow`. The next theorem is the failure of Conjecture 7.3(d) for all large $`n`$. Here `(n + 1) / 2` is natural division, so it equals $`\lceil n/2\rceil`$. The theorem gives no explicit threshold.

**Lean excerpt**

```lean
theorem eventually_not_mode_at_half :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ a : ℕ → ℝ, IsCoefficientRow n a →
      ¬ ∀ j : ℕ, 1 ≤ j → j < n → a j ≤ a ((n + 1) / 2)
```

### How the Lean proof differs from the written proof

No fact about the plactic monoid is assumed. The facts that the written proof cites from Sagan and Zhao are proved in the form needed here.

1. `centralizesOne_iff` proves that a word commutes with $`1`$ exactly when no weakly increasing subsequence is longer than the number of ones. It uses the Knuth invariants and the column insertion of the [stability module](../../lean/Conjectures/SaganWilsonPlacticStability.lean).
2. `row_eq_repCount` proves for $`n\ge2`$ that $`a_{n,k}`$ counts the words of $`b_{n,k}`$ whose first letter occurs again. This gives $`0\le a_{n,k}\le b_{n,k}`$. Strict positivity is not needed and is not proved.
3. `packedCount_le` proves the following bound for every real $`z\gt0`$ by induction on $`k`$. The written proof uses a generating function in two variables.

```math
b_{n,k}\le n!\,z^{-n}(e^z-1)^k
```

4. `eventually_le_total` proves $`\sum_k b_{n,k}\ge n!\,z^{-n}`$ for every fixed $`z\gt\log2`$ and all large $`n`$. A recurrence for packed words with bounded multiplicities replaces the singularity analysis. The number of appended ones has order $`\sqrt n`$ instead of $`n^{2/3}`$.
5. `eventually_tail` compares the two bounds near $`z=\log2`$.

The module does not address Conjecture 7.3(c) on log-concavity.

### Earlier Lean work on the cited facts

Google DeepMind’s public collections of formalized papers contain earlier Lean proofs of facts used here. The [2024 collection](https://github.com/google-deepmind/formal-papers-2024) covers the paper of Sagan and Wilson (arXiv:2410.20460) and includes the subsequence criterion. The [2025 collection](https://github.com/google-deepmind/formal-papers-2025) covers the paper of Sagan and Zhao (arXiv:2512.21401) and includes the binomial expansion, the packed-word formula and positivity. Our search found no theorem on the position of the modes and no disproof of Conjecture 7.3(d) in them. No code was copied from them.

## The finite counterexample at length ten

At word length ten the coefficient of $`\binom{m}{5}`$ is 75,095 and the coefficient of $`\binom{m}{6}`$ is 88,704. The proposed index $`\lceil 10/2\rceil=5`$ therefore fails to maximize the row.

### What is counted

The [row-insertion module](../../lean/Conjectures/SaganWilsonPlacticMode.lean) computes the Robinson–Schensted–Knuth insertion tableau $`P(w)`$. The centralizer test compares $`P(1w)`$ with $`P(w1)`$, the definition of plactic equivalence used by the authors. The [real-coefficient theorem](../../lean/Conjectures/SaganWilsonPlacticModeReal.lean) takes the cardinality of the finite set of exactly those length-ten words over $`[m]`$ that pass this test. For every positive alphabet size it identifies that cardinality with the expansion in Mathlib’s binomial coefficients and the following real row, starting at index zero.

```math
(0,1,250,4917,29648,75095,88704,43414,4861,1).
```

The [dynamic program](../../lean/Conjectures/SaganWilsonPlacticModeDP.lean) counts the words for alphabet sizes one through ten. The [finite-difference argument](../../lean/Conjectures/SaganWilsonPlacticModeDifferences.lean) and [polynomial identity](../../lean/Conjectures/SaganWilsonPlacticModeCounterexample.lean) extend the exact row to every positive alphabet. The published real-scalar formulation then contradicts the universal mode assertion. The length-ten computation makes no claim about Conjecture 7.3(c) on log-concavity.

This part defines plactic equivalence by insertion tableaux, and the limit module defines it by the Knuth relations. The two parts do not depend on each other, and Lean does not contain a proof that the two definitions agree.

### Reproduction and provenance

The [original candidate](https://github.com/1337isnot1337/solved-conjectures/pull/588) contains the split-table construction and its proof history. The [certificate generator](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/sagan-wilson-plactic-mode/verification/generate_layers.py) and [subtree generator](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/sagan-wilson-plactic-mode/verification/split_layers.py) reproduce all 57 generated module files byte for byte. From an empty working directory with a subdirectory named `Conjectures`, run the first script at alphabet sizes 8, 9 and 10, followed at each size by the second script with arguments `m 5 1`, where `m` is the alphabet size. Compare the generated files with `lean/Conjectures/`.

The [hook-formula calculation](check.py) checks an independent enumeration. The [tableau check](check_tableaux.py) compares full insertion tableaux on 6,688 words, reconstructs all ten centralizer counts, and recovers the same binomial row. Run both scripts with Python 3 and assertions enabled.

Two runs on the research and publication branches each strictly compiled the 71 proof modules of the finite counterexample and audited all 637 owned declarations, including 348 theorems and 123 private declarations. Both replayed the imports with the pinned stock kernel and checked all 76 registered endpoints. The only axioms found were propositional extensionality, classical choice and quotient soundness. [Verification receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/sagan-wilson-plactic-mode/verification/receipt.json). These runs do not cover the limit module.
