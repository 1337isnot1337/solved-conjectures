# Lean formalization of the five-fourths bound for Rosen's pair count

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3797) contributed the Lean formalization with Claude Opus 5.6. The written proof is by OpenAI Codex and Cinna Davis.

The Lean proof covers every bound stated on the result page and in the written proof. It has no unproved hypotheses. The fourth-root estimate of Erdős problem 954 and the limit of $`R(n)/n`$ are open, and nothing is claimed about them.

Main module: [Erdos954RosenSequence.lean](../../lean/Conjectures/Erdos954RosenSequence.lean). All names below are in the namespace `Erdos954RosenSequence`.

## Definitions

`rosen` is built by the greedy rule. It starts with $`0,1`$ and appends the least $`n`$ for which fewer than $`n`$ pairs of the terms so far have sum at most $`n`$. `pairCount a m n` counts the pairs $`0\le i\le j\le m`$, $`1\le j`$, with $`a_i+a_j\le n`$. The definitions follow the [Formal Conjectures statement of problem 954](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/954.lean). `R n` is the number of all pairs with sum at most $`n`$ in the infinite sequence, defined as the cardinality of a set of index pairs. `R_eq_pairCount` shows that it equals the finite count `pairCount rosen n n`.

`IsGreedy a` states the rule for an arbitrary sequence. `rosen_isGreedy` proves it for `rosen`, and `IsGreedy.eq_rosen` proves that no other sequence obeys it. `rosen_initial` proves that the sequence begins 0, 1, 3, 5, 9, 13, 17, 24, 31, 38, 45, 53, and `R_six` that $`R(6)=7`$. `rosen_succ` states the greedy rule in the wording of the question.

## Main theorems

**Lean excerpt**

```lean
theorem rosen_five_fourths (n : ℕ) : n ≤ R n ∧ (R n : ℝ) ≤ 5 / 4 * n

theorem IsGreedy.five_fourths {a : ℕ → ℕ} (h : IsGreedy a) (n : ℕ) :
    n ≤ pairCount a n n ∧ 4 * pairCount a n n ≤ 5 * n

theorem R_le (n : ℕ) : (R n : ℝ) ≤ 1.247 * n + 3 * √n

theorem limsup_R_div_le :
    Filter.limsup (fun n : ℕ => (R n : ℝ) / n) Filter.atTop ≤ 1.247
```

The first is the theorem of the written proof. The third holds at every natural number, while the written proof states it above its finite cutoff.

## Numbered steps of the written proof

Here `A n` is the number of positive terms up to $`n`$ and `J s` is the weighted sum of $`\sqrt s-\sqrt{a_i}`$ over the positive terms up to $`s`$.

| Written step | Lean theorems |
| --- | --- |
| (1), the bound | `rosen_five_fourths` |
| (2), contacts | `rosen_strictMono`, `le_R`, `R_rosen` |
| Triangular bounds and superadditivity | `two_mul_rosen_le`, `increment`, `rosen_superadd` |
| (3), elementary bounds for the count | `A_le_two_sqrt`, `sqrt_le_A` |
| (4), weighted lower bound, all real $`s\ge0`$ | `weighted_lower` |
| Second form of $`J`$ and the explicit estimate before (4), $`s\ge4`$ | `J_eq_integral`, `J_lower_explicit` |
| (5), windows $`(x,x+h]`$ with $`x\ge h`$ | `window_bound` |
| (6), improved count, all real $`t\ge0`$ | `A_bound` |
| New sums after a contact | `R_sub_le`, `R_le` |
| Upper bound of 1.247 on the limit superior | `eventually_R_div_le`, `limsup_R_div_le` |

## The finite check

The written proof checks two inequalities by computer up to 16,000,000. The Lean proof needs them only up to 1,000,000. The reason is a change in the argument for (4). If (4) holds up to $`S`$, then (5) holds for widths up to $`S`$ and (6) holds up to $`2S`$. Using the factor 1.93 from (6) in place of 2 in the integral estimate gives (4) up to $`2S`$ whenever $`S\ge10^6`$. So (4) spreads by doubling from the finite range to all real numbers. This is `Weight.double`.

[Table.lean](../../lean/Conjectures/Erdos954RosenSequence/Table.lean) lists 1593 numbers and evaluates two checks with `decide +kernel`. One stores twice the pair counts of the list at all integers up to 1,000,000 as the digits of a large number and compares them with multiples of their arguments. The other verifies (4) at each listed number and at the cutoff with integer square roots. [TableFacts.lean](../../lean/Conjectures/Erdos954RosenSequence/TableFacts.lean) proves what the checks mean. `T_eq_table` in [Prefix.lean](../../lean/Conjectures/Erdos954RosenSequence/Prefix.lean) then proves that the listed numbers are exactly the terms up to 1,000,000. The list is not assumed to be correct.

The Lean development does not replay the Python run up to 16,000,000 or prove its printed statistics, such as the largest observed ratio.

## Verification

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. It has no `sorry` and no native computation. Build it from the `lean` directory with `lake build Conjectures.Erdos954RosenSequence`.
