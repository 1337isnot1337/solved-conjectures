# Lean formalization of the finite dice construction

The target is the finite theorem in the [written proof](proof.md): for any number $n$ of dice, any horizon $m$ and any antisymmetric prescription of a winner or a tie for each pair and each roll count from 1 to $m$, one set of fair dice with positive integer labels and a common number of faces realizes it. The module proves this theorem and the stronger exact-margin statement. It does not formalize the recurrence obstruction in [ties.md](ties.md).

[Lean source](../../lean/Conjectures/JeffriesDiceTournaments.lean)

## Main theorems

`JeffriesDiceTournaments.exists_dice_sign_pattern` is the sign form. For every $n$, $m$ and every antisymmetric `σ : Fin n → Fin n → ℕ → SignType`, there are $F > 0$ and dice `D i : Fin F → ℕ` with positive labels such that, for each `1 ≤ t ≤ m`, the sign of the margin is `σ i j t`. When `σ i j t = 1` die $i$ wins with probability greater than $1/2$.

**Lean excerpt**

```lean
theorem exists_dice_sign_pattern (n m : ℕ) (σ : Fin n → Fin n → ℕ → SignType)
    (hσ : ∀ i j t, σ j i t = - σ i j t) :
    ∃ F : ℕ, 0 < F ∧ ∃ D : Fin n → Fin F → ℕ, (∀ i f, 0 < D i f) ∧
      ∀ i j t, 1 ≤ t → t ≤ m →
        SignType.sign (margin (D i) (D j) t) = σ i j t ∧
          (σ i j t = 1 → 1 / 2 < winProb (D i) (D j) t)
```

`JeffriesDiceTournaments.exists_dice_exact_margins` is the exact form. There is $\varepsilon > 0$ such that every antisymmetric rational array `w i j t` with `|w i j t| ≤ ε` for `1 ≤ t ≤ m` is the exact array of margins of some fair dice for all `1 ≤ t ≤ m`. In addition every draw probability, including that of a die against an independent copy of itself, is at most any prescribed $\delta > 0$.

**Lean excerpt**

```lean
theorem exists_dice_exact_margins (n m : ℕ) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ w : Fin n → Fin n → ℕ → ℚ, (∀ i j t, w j i t = - w i j t) →
      (∀ i j t, 1 ≤ t → t ≤ m → |w i j t| ≤ ε) → ∀ δ : ℚ, 0 < δ →
        ∃ F : ℕ, 0 < F ∧ ∃ D : Fin n → Fin F → ℕ, (∀ i f, 0 < D i f) ∧
          ∀ i j t, 1 ≤ t → t ≤ m →
            margin (D i) (D j) t = w i j t ∧ drawProb (D i) (D j) t ≤ δ
```

## What the definitions model

A die with $F$ faces is a function `Fin F → ℕ`, the list of its labels. An outcome of $t$ rolls is `ω : Fin t → Fin F` and `rollSum D ω` is the sum of the labels shown. `winProb D E t`, `lossProb D E t` and `drawProb D E t` count the pairs of outcomes in `(Fin t → Fin F) × (Fin t → Fin F)` where the sum for `D` is larger, smaller or equal, divided by $F^{2t}$. This is the uniform probability for independent fair rolls; no measure theory is used. `margin D E t` is `winProb D E t - lossProb D E t`. The lemma `probs_sum` shows that the three probabilities add to 1.

## How the proof is organized

The proof works with rational laws in the group ring $\mathbb{Q}[\mathbb{Z}]$. For laws $a$ and $b$, `W a b t` is the margin and `T a b t` the tie probability of the $t$-fold sums. The bridge lemmas `margin_eq_W` and `drawProb_eq_T` identify them with the counting definitions, and `dice_of_laws` turns rational laws with positive support into dice with a common number of faces.

The construction is a component-wise lexicographic variant of the paper's single construction. Each pair $i < j$ and roll count $r$ gets its own component, built in the free group ring on $\mathbb{Z}^5$ and projected to $\mathbb{Z}$ by a base expansion. Two involutions show that the component's margin vanishes for $t < r$ (`margF_lt`) and against a constant die (`margF_one`). A top-degree computation shows that its margin at $t = r$ is $2r x (1/8)^{2r}$ for the parameter $x$ (`margF_lead`). The components are combined as base-$`Q`$ digits (`comp_step`, `comp_formula`), which makes the system for the parameters triangular. `solve_triangular` solves it by induction with explicit Lipschitz and lower bounds, giving `exists_laws_exact`. A uniform refinement (`refine_step`) keeps every margin and scales each tie probability by at most $1/L$, and a common shift (`shift_step`) makes all labels positive.

## Coverage

The finite theorem of the written proof is fully formalized, in the stronger exact-margin form and with strict majority for prescribed wins. The construction differs from the paper's in its details but proves the same statement. The module does not give bounds on the number of faces. The recurrence theorem in [ties.md](ties.md), which shows that infinitely many ties between two bounded dice force a tie at every roll count, is not formalized; its complex-analytic proof is outside this module.

## Checks

The module compiles under the pinned toolchain with warnings treated as errors (`lake env lean -DwarningAsError=true Conjectures/JeffriesDiceTournaments.lean`) and with `lake build Conjectures.JeffriesDiceTournaments`. It contains no `sorry`, no custom axioms and no `native_decide`. `#print axioms` for both main theorems reports only `propext`, `Classical.choice` and `Quot.sound`. The module is imported by `lean/Conjectures.lean` and both main theorems are in the axiom audit of `scripts/verify_lean.sh`.
