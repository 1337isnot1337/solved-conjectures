# Lean formalization of the answer to Frederickson–Yepremyan Question 8.2

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3900) with Claude Opus 5.6. Gemini 4 Neon and Cinna Davis wrote the proof.

For every prime power $`q\ge3`$, the answer to [Question 8.2](https://arxiv.org/pdf/2610.02177v1#page=31) is yes exactly when $`q`$ is odd. Lean verifies the Main Theorem and each numbered statement of the [written proof](PROOF.md) using only `propext`, `Classical.choice` and `Quot.sound`.

[Main Lean source](../../lean/Conjectures/FredericksonYepremyanOddAffine.lean). The submodules are [Basic](../../lean/Conjectures/FredericksonYepremyanOddAffine/Basic.lean), [Even](../../lean/Conjectures/FredericksonYepremyanOddAffine/Even.lean), [Robust](../../lean/Conjectures/FredericksonYepremyanOddAffine/Robust.lean), [Multipartite](../../lean/Conjectures/FredericksonYepremyanOddAffine/Multipartite.lean), [Kernel](../../lean/Conjectures/FredericksonYepremyanOddAffine/Kernel.lean), [LongCase](../../lean/Conjectures/FredericksonYepremyanOddAffine/LongCase.lean) and [ShortCase](../../lean/Conjectures/FredericksonYepremyanOddAffine/ShortCase.lean).

All names below are in the namespace `FredericksonYepremyanOddAffine`.

## Definitions

- `IsGenericSolution lam x`: the vectors $`x_i`$ solve $`\sum_i \lambda_i x_i = 0`$, and no coefficient vector outside the scalar multiples of $`\lambda`$ gives a second equation that they satisfy (Definition 1.13 of the source, for one equation).
- `Avoids k A`: the finite set $`A \subseteq F^n`$ contains no generic solution of any equation in $`2k+1`$ variables whose coefficients are all nonzero and sum to zero. Entries of a solution may repeat a priori; genericity rules that out from three variables on.
- `ValidSaving F k d`: there is a constant $`C`$ such that for all large $`n`$ every $`A \subseteq F^n`$ with `Avoids k A` has at most $`C N^{1-d}`$ elements, where $`N = q^n`$. The constant may depend on $`F`$, $`k`$ and $`d`$.
- `Question82 F`: there is a function $`\delta`$ with $`\delta(k) \to 1`$ such that $`\delta(k)`$ is a valid saving for every $`k \ge 1`$.
- `IsCircuit F C`: the finite set $`C`$ is linearly dependent and all its proper subsets are linearly independent.

## Main theorems

**Lean excerpt**

```lean
theorem question_8_2 [Fintype F] (hq : 3 ≤ Fintype.card F) :
    Question82 F ↔ Odd (Fintype.card F)

theorem main_theorem_even [Fintype F] {a : ℕ} (ha : 2 ≤ a) (hq : Fintype.card F = 2 ^ a) {k : ℕ}
    {d : ℝ} (hd : ValidSaving F k d) :
    d ≤ 1 - 1 / (a : ℝ) ∧ d ≤ 1 - 1 / Real.logb 2 (Fintype.card F)

theorem main_theorem_odd {q k : ℕ} (hodd : Odd q) (hk : 3 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type*) [Field F] [Fintype F], Fintype.card F = q →
      ∀ (n : ℕ) (A : Finset (Fin n → F)), Avoids k A →
        (A.card : ℝ) < C * ((q : ℝ) ^ n) ^ (1 / ((max 2 (k / 2) : ℕ) : ℝ))
```

- `question_8_2`: for a finite field with $`q \ge 3`$ elements the answer to the question is yes exactly when $`q`$ is odd. `question_8_2_primePower` states it for the field with $`p^a \ge 3`$ elements, for every prime $`p`$ and every $`a \ge 1`$.
- `question_8_2_literal`: if the question is read over all finite fields with at least three elements at once, the answer is no, because the field with four elements fails.
- `main_theorem_even`: in characteristic two no valid saving, at any $`k`$, exceeds $`1 - 1/\log_2 q`$. The sets that show this are in `theorem_2_1`, which gives their exact size for every $`n \ge 1`$ and excludes generic solutions of every equation with an odd number $`2k+1`$ of variables and nonzero coefficients, for every $`k \ge 0`$ and without the zero-sum condition.
- `main_theorem_odd`: the upper bound for odd $`q`$, $`k \ge 3`$ and every $`n`$. The constant depends only on $`q`$ and $`k`$. `exists_generic_of_large` is the contrapositive form; the equation it finds may depend on the set.
- `validSaving_deltaQ`, `deltaQ_tendsto`: the function `deltaQ` of the Main Theorem is a valid saving at every $`k`$ for odd $`q`$, and tends to 1.
- `saving_le_greedy`: for every finite field and $`k \ge 1`$, a valid saving $`d`$ has $`1 - d \ge 1/(2k)`$.
- `deltaQ_bounds`, `deltaQ_ratio_tendsto`: the exponent $`1 - \delta(k)`$ lies between $`2/k`$ and $`4/k`$ for $`k \ge 4`$, and its ratio to the greedy exponent $`1/(2k)`$ tends to 4.

## Numbered statements of the written proof

| Written statement | Lean name |
| --- | --- |
| Proposition 1.1 | `proposition_1_1` |
| Lemma 1.2 | `lemma_1_2` |
| Proposition 1.3 | `proposition_1_3` |
| Theorem 2.1 | `theorem_2_1`, with its last consequence in `main_theorem_even` |
| Lemma 3.1 | `lemma_3_1` |
| Corollary 3.2 | `corollary_3_2` |
| Lemma 4.1 | `lemma_4_1_count`, `lemma_4_1_independent` |
| Lemma 4.2 | `lemma_4_2_a`, `lemma_4_2_b`, `lemma_4_2_b_finrank`, `lemma_4_2_c` |
| Remark 4.3 | `remark_4_3` |
| Proposition 5.1 | `proposition_5_1` |
| Lemma 6.1 | `lemma_6_1` |
| Lemma 6.2 | `lemma_6_2` |
| Lemma 6.3 | `lemma_6_3` |

Except for Propositions 1.1 and 1.3 and Theorem 2.1, which are stated in $`F^n`$, these results are stated for an arbitrary finite vector space over $`F`$, with $`N`$ its number of elements. Lemma 4.1 and Lemma 4.2 (a), (b) do not need the space to be finite.

## Differences from the written proof

- Theorem 2.1 is proved by squaring the relation: the coordinates of the vectors are 0 or 1, so the squared coefficients satisfy the same relation, and genericity makes all coefficients equal. The written proof compares ranks over the two fields.
- In Proposition 1.3 the span is counted by lists of $`2k`$ pairs of a vector and a coefficient, instead of by a sum of binomial coefficients. The bound is the same.
- Lemma 6.2 extends the circuit one or two edges at a time, with one exchange step (`CircRel.exchange`), instead of using the whole path at once. It is stated for a circuit of any size $`M`$ with $`M + 2P = 2k+1`$ that meets $`X`$; the written lemma has $`M \in \{3, 7\}`$. Lemma 6.3 uses the same exchange step twice.
- Lemmas 6.2 and 6.3 take their standing hypotheses from the structure `Setup`, which asks only for $`\delta \le q^{-(2 + 2k^2 + 1)}`$. The value of $`\delta`$ in the written proof satisfies this.
- In Proposition 5.1 the hypergraph is given by explicit vertex labels (`lab`) inside a complete multipartite copy. In the special case with four edges and in the case with at least five edges the extra overlap is placed as in the written proof.
- The final constant `mainConst` adds the thresholds of the written proof instead of taking their maximum. Only its existence and its dependence on $`q`$ and $`k`$ matter.

## Scope

The remark that positive savings for $`k \in \{1, 2\}`$ are known from work of Sauermann is not formalized. The Main Theorem does not use it: there the saving is 0 for these two values. As in the written result, no claim is made for a prescribed coefficient vector.
