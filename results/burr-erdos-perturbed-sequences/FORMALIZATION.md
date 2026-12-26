# Lean formalization of the Burr–Erdős perturbation results

The Lean source is [BurrErdosPerturbedSequences.lean](../../lean/Conjectures/BurrErdosPerturbedSequences.lean),
in the namespace `BurrErdosPerturbedSequences`. It covers both theorems of the
[written proof](PROOF.md). It uses no `sorry`, no `native_decide` and no added axioms; the main
theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Model

A sequence is a function `ℕ → ℕ` indexed from zero, so the Lean term `s n` is the written
$`s_{n+1}`$. `IsIndexedSum s m` says that $`m`$ is the sum of `s i` over a finite set of
distinct indices, including the empty set.

- `IsCompleteSequence`: every sufficiently large integer is an indexed sum.
- `IsSubcompleteSequence`: the indexed sums contain $`a+k d`$ for all $`k`$, with $`d \gt 0`$.
- `IsUpwardPerturbation s t X`: `s n ≤ t n ≤ s n + X n` for all `n`.
- `GoldenRatioGrowth s`: the successive ratios tend to Mathlib's `Real.goldenRatio`.
- `HasSubcompletenessObstruction X`: some positive sequence with that ratio limit has no
  subcomplete `X`-perturbation.

## Theorem 1

**Lean excerpt**

```lean
theorem subcompleteness_threshold :
    (∀ B : ℕ, HasSubcompletenessObstruction (fun _ => B)) ∧
    (∀ β : ℝ, 0 < β → β < φ →
      (HasSubcompletenessObstruction (fun n => ⌊β ^ (n + 1)⌋₊) ↔ β ≤ 1))
```

`obstruction_iff` gives the equivalence for every $`\beta \gt 0`$, including
$`\beta \ge \varphi`$.

`no_subcomplete_bounded` is assertion 1 in its stronger form. For each $`B`$ the sequence
`boundedS B` is positive, has ratio limit $`\varphi`$, and every $`B`$-perturbation misses
arbitrarily large integers in every residue class of every modulus. `boundedS_asymptotic` shows
that `boundedS B n` divided by $`\varphi^n`$ tends to a positive constant.

`exists_progression_of_power` is assertion 2.

**Lean excerpt**

```lean
theorem exists_progression_of_power (s X : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (hr : GoldenRatioGrowth s) (p : ℝ) (hp : 1 < p)
    (hX : ∀ᶠ n : ℕ in atTop, ⌊((n : ℝ) + 1) ^ p⌋₊ ≤ X n) :
    ∃ t : ℕ → ℕ, IsUpwardPerturbation s t X ∧
      ∃ r d : ℕ, r < d ∧ ∀ k : ℕ, IsIndexedSum t (r + k * d)
```

## Theorem 2

- `example_three`: for $`s_n=3(F_{n+2}-1)`$ the indexed sums are exactly the multiples of 3,
  the ratios tend to $`\varphi`$, $`s_n=o(2^n)`$, and no 1-perturbation is complete.
- `example_eight`: for $`s_n=8 b_n`$ the indexed sums are exactly the multiples of 8, with the
  same two limits, and no perturbation with bounds $`\lfloor\varphi^n\rfloor`$ is complete.
- `no_complete_unit_perturbation`: the existence statement drawn from the first example.

## Intermediate statements

- `gap_lemma` is Section 2: the $`J`$ integers below each alternating sum are missing.
- `exists_linear_holes`: under increases of at most $`\lfloor n^p\rfloor`$ some perturbation
  has $`O(n)`$ missing integers between zero and the total of its first $`n`$ terms.

## Differences from the written proof

- In Section 4 the block with modulus $`D`$ consists of the written odd indices $`2k+1`$ with
  $`D=\lfloor\sqrt{k}\rfloor`$. It has $`2D+1`$ terms, where the written schedule uses blocks of
  length $`D`$.
- Ratio limits come from one lemma on recurrences with a small surplus. `bigB_asymptotic` gives
  $`b_n\sim n\varphi^{n-3}/\sqrt5`$ for the second example.
- In Section 5.3 the proof counts the holes which have two children, without following
  individual descendants. In Section 5.4 the bound on central holes has the constant 14 in
  place of 8, and the sums $`M_j`$ are shown to be bounded.

## Not covered

The historical and priority remarks in [README.md](README.md) and [REVIEW.md](REVIEW.md) are not
formal statements. The cases the written review leaves open, such as linear perturbation bounds,
are not addressed.
