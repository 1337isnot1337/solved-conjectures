# Lean formalization: sublinear rank with distinct integer labels

[Theo Coates](https://github.com/Theo7c) contributed [this Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3732) with Claude Opus 5.6 on 28 December 2026 and used Claude Opus 5.5 for the documentation update. It proves the theorem and the corollary of the [distinct-label proof](PROOF.md) by OpenAI Codex and Cinna Davis, and the lower bound of the page on [few values](FEW-VALUES.md) by Claude and Cinna Davis. No published result is assumed as a hypothesis. Everything is in the namespace `TournamentRank`.

## Definitions

Matrices are Mathlib's `Matrix ι ι ℝ` and the rank is `Matrix.rank` over the real numbers.

**Lean excerpt**

```lean
structure Admissible {ι : Type*} (a : ι → ℝ) (M : Matrix ι ι ℝ) : Prop where
  symm : M.IsSymm
  diag : ∀ i, M i i = 0
  entry : ∀ i j, i ≠ j → M i j = a i ∨ M i j = a j

def rankSet (n A : ℕ) : Set ℕ :=
  {k | ∃ (a : Fin n → ℕ) (M : Matrix (Fin n) (Fin n) ℝ), Function.Injective a ∧
    (∀ i, 0 < a i ∧ a i ≤ A) ∧ Admissible (fun i => (a i : ℝ)) M ∧ M.rank = k}

noncomputable def minRank (n A : ℕ) : ℕ := sInf (rankSet n A)

noncomputable def minRankInt (n : ℕ) : ℕ := sInf (⋃ A, rankSet n A)
```

So `minRank n A` is the minimum rank over lists of $`n`$ distinct positive integers at most $`A`$, and `minRankInt n` is the minimum over all lists of $`n`$ distinct positive integers. Lean's `sInf` of the empty set of natural numbers is zero. The theorems `minRank_mem` (for $`n\le A`$) and `minRankInt_mem` show that this case does not occur and that both minima are attained. For $`A<n`$ there is no admissible label list, and `minRank n A` is zero by this convention; the height corollary assumes $`A(n)\ge n`$, so it never uses that value.

## The written statements and the Lean statements

**Theorem.** The minimum real rank of such a matrix, taken over all lists of $`n`$ distinct positive integers, is $`o(n)`$.

**Lean excerpt**

```lean
theorem exists_rank_le {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ (a : Fin n → ℕ) (M : Matrix (Fin n) (Fin n) ℝ), Function.Injective a ∧ (∀ i, 0 < a i) ∧
      M.IsSymm ∧ (∀ i, M i i = 0) ∧ (∀ i j, i ≠ j → M i j = a i ∨ M i j = a j) ∧
      (M.rank : ℝ) ≤ ε * n

theorem minRankInt_isLittleO : (fun n => (minRankInt n : ℝ)) =o[atTop] fun n => (n : ℝ)
```

**The question.** Open Problem 16 asks for an absolute $`c>0`$ with rank at least $`cn`$ for all lists of $`n`$ distinct positive reals.

**Lean excerpt**

```lean
theorem no_linear_rank_bound : ¬ ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (a : Fin n → ℝ),
    Function.Injective a → (∀ i, 0 < a i) → ∀ M : Matrix (Fin n) (Fin n) ℝ, M.IsSymm →
      (∀ i, M i i = 0) → (∀ i j, i ≠ j → M i j = a i ∨ M i j = a j) → c * n ≤ M.rank
```

**Corollary.** Let $`A(n)\ge n`$ be integer-valued. Among all admissible matrices on $`n`$ distinct positive integers at most $`A(n)`$, the minimum rank is $`o(n)`$ if and only if $`A(n)/n\to\infty`$.

**Lean excerpt**

```lean
theorem minRank_isLittleO_iff {A : ℕ → ℕ} (hA : ∀ n, n ≤ A n) :
    ((fun n => (minRank n (A n) : ℝ)) =o[atTop] fun n => (n : ℝ)) ↔
      Tendsto (fun n => (A n : ℝ) / n) atTop atTop
```

**Few values, part 2.** If $`a`$ takes at most $`G`$ distinct values and $`n\gt G`$, then every admissible matrix has rank at least $`n/G`$. Repeated labels are allowed here. The Lean statement needs only nonzero labels.

**Lean excerpt**

```lean
theorem card_le_mul_rank {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) {G : ℕ}
    (hG : (Set.range a).ncard ≤ G) (hn : G < Fintype.card ι) {M : Matrix ι ι ℝ}
    (hM : Admissible a M) : Fintype.card ι ≤ G * M.rank
```

Two quantitative statements lie behind the corollary. `exists_rank_le_of_height` finds, for every $`\varepsilon\gt0`$, a constant $`C`$ such that rank at most $`\varepsilon n`$ is possible with labels at most $`Cn`$ for all large $`n`$. In the other direction `card_le_of_labels_le` proves $`n\le t(\mathop{\mathrm{rank}}M+1)+\lfloor A/2^t\rfloor`$ for every $`t`$ when the labels are distinct positive integers at most $`A`$.

## Differences from the written proof

The matrix is the same: the list $`b_i`$, the blocks $`H_{ij}`$, the corrections $`b_jR_tD-b_iDR_t`$ and the cancellation $`b_j=m_{ij}(b_j-b_i)`$. These details differ.

- Only upper bounds on ranks are needed, so the rank of $`(I_4+P)^{\otimes h}`$ is not computed. An explicit factorization of $`I_4+P`$ through $`\mathbb R^3`$ gives a factorization of $`R_t`$ through a space of dimension $`3^hd^{m-1}`$.
- The disjoint copies are part of the index set from the start, and the remaining arcs of the tournament follow a fixed linear order.
- The construction uses the consecutive integers $`s_x`$ of the corollary throughout, not powers. One construction then proves the theorem and one direction of the corollary. The Lean proof uses an upper bound $`m`$ for all $`b_i`$ where the written proof uses $`b_g`$ and the largest $`m_{ij}`$.
- The rank bound is slightly weaker, with $`4gm(3/4)^h`$ in place of $`2(g-1)m(3/4)^h`$.
- In the converse the principal submatrix is cut to even order. Modulo two, $`J-I`$ is then its own inverse, so the integer determinant is odd.

## Not covered

- Part 1 of the theorem on [few values](FEW-VALUES.md), which shows that the constant $`1/G`$ is asymptotically sharp, and the lower bounds in its last section.
- The extension to [rational linear functions](LINEAR.md).

These are written proofs only. The two Python scripts are not part of the Lean proof.

## Search for existing Lean

The search on 28 December 2026 covered the pinned Mathlib, `lean/`, `integrations/` and public Lean files through GitHub code search, with the words `rank kroneckerMap rank_kronecker`, `Balachandran Mathew Mishra` and `symmetric matrix distinct labels rank tournament sublinear`. It found no proof of the statement. Several libraries have the rank of a Kronecker product, for example `TauCeti/LinearAlgebra/Matrix/Rank/Kronecker.lean` in TauCeti. The factorization above needs less, so no external code was copied.

## Checks

On 28 December 2026, with Lean 4.35.0 and the pinned Mathlib, this command passed from the repository root in 66 seconds, using one thread per compile.

```sh
python3 scripts/verify_lean_target.py --root Conjectures.TournamentRank \
  --require TournamentRank.exists_rank_le \
  --require TournamentRank.no_linear_rank_bound \
  --require TournamentRank.minRankInt_isLittleO \
  --require TournamentRank.minRankInt_mem \
  --require TournamentRank.minRank_mem \
  --require TournamentRank.minRank_isLittleO_iff \
  --require TournamentRank.exists_rank_le_of_height \
  --require TournamentRank.card_le_of_labels_le \
  --require TournamentRank.card_le_mul_rank \
  --out /tmp/tournament-rank-gate
```

It compiles the five modules with warnings as errors, audits all 89 declarations and replays them in the kernel. Only `propext`, `Classical.choice` and `Quot.sound` occur. There is no `sorry`, `native_decide` or custom axiom. In separate runs the slowest module, the construction, compiled in 30 seconds under `-M4500`. The full package gate `scripts/verify_lean.sh` was not run. No human has reviewed the formalization. An independent source review by another model family (OpenAI GPT-6.2 Sol, 28 December 2026) found the statements faithful to the written proof and the published problem; it did not rebuild the Lean.

[Lean source](../../lean/Conjectures/TournamentRank.lean) · [Construction](../../lean/Conjectures/TournamentRank/Construction.lean) · [Integer list](../../lean/Conjectures/TournamentRank/Integers.lean) · [Lower bounds](../../lean/Conjectures/TournamentRank/Lower.lean) · [Definition and rank tools](../../lean/Conjectures/TournamentRank/Basic.lean)
