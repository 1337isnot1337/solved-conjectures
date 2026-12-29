# Lean formalization of the trumping and multiplier criteria

[Overview](README.md) · [Proof](PROOF.md) · [Counterexamples](counterexample.md) · [Dini estimate](dini.md) · [Catalyst entropy](catalysts.md)

Lean proves the catalyst criterion for inputs with finite entropy or a finite boundary slope, the multiplier criterion in both directions, the counterexamples to Conjecture 1 for the closed half-plane derivative convention, and the affirmative case under a Dini condition. The counterexamples include the probability-vector form for every concave modulus that fails the Dini condition. The note on the entropy of catalysts is not formalized. The results below have no unproved hypotheses, and they depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. All names are in the namespace `PereiraPloskerTrumping`.

## Main theorems

**`countable_catalyst_iff`.** Let $`x`$ and $`y`$ be probability vectors on countable index types, with finite Shannon entropies and different multisets of positive entries. A probability vector $`c`$ on the natural numbers with $`x\otimes c\prec y\otimes c`$ exists if and only if

```math
H(x)\gt H(y),\qquad \sum_i x_i^s\lt\sum_i y_i^s\quad\text{for every real }s\gt 1 .
```

Entries may be zero, so finite vectors are included, both as inputs and as catalysts. Nothing is assumed about the entropy of $`c`$. The separate theorem `exists_catalyst` gives a catalyst with every entry positive, and `catalyst_necessity` allows $`c`$ on any countable index type.

**Lean excerpt**

```lean
theorem countable_catalyst_iff [Countable ι] [Countable κ] {x : ι → ℝ} {y : κ → ℝ}
    (hx : IsProb x) (hy : IsProb y) (hHx : FiniteEntropy x) (hHy : FiniteEntropy y)
    (hne : ¬ SamePositive x y) :
    (∃ c : ℕ → ℝ, IsProb c ∧ Majorized (tensor x c) (tensor y c)) ↔
      entropy y < entropy x ∧ ∀ s : ℝ, 1 < s → powerSum x s < powerSum y s
```

**`countable_catalyst_iff_of_slope`.** Entropies may be infinite here. Let $`x`$ and $`y`$ be probability vectors on countable index types with different multisets of positive entries, and suppose

```math
d=\lim_{u\downarrow 0}\frac{\sum_i y_i^{1+u}-\sum_i x_i^{1+u}}{u}
```

exists and is finite. A probability vector $`c`$ on the natural numbers with $`x\otimes c\prec y\otimes c`$ exists if and only if $`\sum_i x_i^s\lt\sum_i y_i^s`$ for every real $`s\gt 1`$, $`d\gt 0`$, and

```math
\int_0^\infty\left\lvert \sum_{y_i\ge e^{-t}}y_i-\sum_{x_i\ge e^{-t}}x_i\right\rvert \,dt\lt\infty .
```

**Lean excerpt**

```lean
theorem countable_catalyst_iff_of_slope [Countable ι] [Countable κ] {x : ι → ℝ} {y : κ → ℝ}
    (hx : IsProb x) (hy : IsProb y) (hne : ¬ SamePositive x y) {d : ℝ}
    (hd : Tendsto (fun u : ℝ => (powerSum y (1 + u) - powerSum x (1 + u)) / u) (𝓝[>] 0) (𝓝 d)) :
    (∃ c : ℕ → ℝ, IsProb c ∧ Majorized (tensor x c) (tensor y c)) ↔
      (∀ s : ℝ, 1 < s → powerSum x s < powerSum y s) ∧ 0 < d ∧
        IntegrableOn (fun t => headSum y t - headSum x t) (Ioi 0)
```

**`GenDirichlet.hasPositiveMultiplier_iff`.** Let $`Z`$ be a nonzero real generalized Dirichlet series with $`Z(1)=0`$ and a finite right derivative $`d`$ at 1. A nonzero series $`B`$ with nonnegative coefficients and positive exponents, such that $`Z(s)B(s)/(s(s-1))`$ is completely monotone on $`(1,\infty)`$, exists if and only if

```math
Z(s)\gt 0\ (s\gt 1),\qquad d\gt 0,\qquad
\int_0^\infty\left\lvert \sum_{\lambda_n\le t}a_n e^{-\lambda_n}\right\rvert \,dt\lt\infty .
```

`GenDirichlet.sufficiency` adds that $`B(s)=\sum_i c_i^s`$ for $`s\ge 1`$, with $`c`$ a probability vector with positive entries, and that $`Z(s)B(s)/(s-1)`$ is also completely monotone.

**`conjecture_false_halfPlane`.** Conjecture 1 is false when a simple zero means a zero with a nonzero derivative from the closed half-plane. The witness theorem `exists_counterexample` is stronger. Its series has positive exponents, its differentiated series converges uniformly on $`\Re s\ge 1`$, and its derivative from the closed half-plane is continuous there.

**`exists_vector_counterexample`.** There are probability vectors $`x,y`$ on the natural numbers, with every entry positive, and a series $`Z`$ as in the previous theorem with

```math
Z(s)=\sum_i y_i^s-\sum_i x_i^s\qquad(\Re s\ge 1).
```

No positive multiplier exists for $`Z`$, and no probability vector $`c`$ on the natural numbers satisfies $`x\otimes c\prec y\otimes c`$. The full list of properties is the structure `VectorCounterexample`.

**`exists_vector_counterexample_of_modulus`.** Let $`\omega`$ be continuous, nondecreasing and concave on $`[0,1]`$ with $`\omega(0)=0`$ and $`\omega(1)=1`$, and suppose that $`\omega(t)/t`$ is not integrable on $`(0,1]`$. Then there is a counterexample of the same kind and a constant $`C`$ with

```math
|Z'(s)-Z'(t)|\le C\,\omega(|s-t|)\qquad(\Re s,\Re t\ge 1,\ |s-t|\le 1).
```

With `conjecture_dini`, this shows that the Dini threshold is sharp among concave moduli.

**Lean excerpt**

```lean
theorem exists_vector_counterexample_of_modulus {ω : ℝ → ℝ} (hc : ContinuousOn ω (Icc 0 1))
    (hmono : MonotoneOn ω (Icc 0 1)) (hconc : ConcaveOn ℝ (Icc 0 1) ω) (h0 : ω 0 = 0)
    (h1 : ω 1 = 1) (hdini : ¬ IntegrableOn (fun t => ω t / t) (Ioc 0 1)) :
    ∃ (x y : ℕ → ℝ) (Z : GenDirichlet) (Z' : ℂ → ℂ), VectorCounterexample x y Z Z' ∧
      ∃ C : ℝ, ∀ s ∈ closedHalfPlane, ∀ t ∈ closedHalfPlane, ‖s - t‖ ≤ 1 →
        ‖Z' s - Z' t‖ ≤ C * ω ‖s - t‖
```

**`conjecture_dini`.** Conjecture 1 is true when the derivative from the closed half-plane exists near 1, is nonzero at 1, and satisfies

```math
|Z'(1+i\xi)-Z'(1)|\le\omega(|\xi|)\quad(|\xi|\lt a),\qquad
\int_0^a\omega(t)\,\frac{dt}{t}\lt\infty
```

for a nondecreasing $`\omega`$. Continuity of the derivative is not required. The integrability of the cumulative sum is `GenDirichlet.integrable_cumulative_of_dini`.

**`conjecture_holomorphic`.** Conjecture 1 is true when the simple zero is that of a function holomorphic near 1 that agrees with $`Z`$ on the closed half-plane near 1.

## The conjecture as a proposition

The source does not say what a simple zero means at the boundary, so the Lean statement takes that convention as a parameter. The three conventions are `GenDirichlet.SimpleZeroFromHalfPlane`, `GenDirichlet.SimpleZeroDini` and `GenDirichlet.SimpleZeroOfExtension`.

**Lean excerpt**

```lean
def PereiraPloskerConjecture (SimpleZero : GenDirichlet → Prop) : Prop :=
  ∀ Z : GenDirichlet, (∀ n, 0 < Z.expo n) → SimpleZero Z →
    ((∀ s : ℝ, 1 < s → 0 < Z.eval s) ↔ Z.HasPositiveMultiplier)

theorem conjecture_false_halfPlane :
    ¬ PereiraPloskerConjecture GenDirichlet.SimpleZeroFromHalfPlane

theorem conjecture_dini : PereiraPloskerConjecture GenDirichlet.SimpleZeroDini

theorem conjecture_holomorphic :
    PereiraPloskerConjecture GenDirichlet.SimpleZeroOfExtension
```

## What the definitions model

- `Majorized` compares, for every $`k`$, the supremum of sums over at most $`k`$ entries, and requires equal totals. `topSum_eq_sum_range` proves that this supremum is the ordinary partial sum for a decreasing sequence. `topSum_comp_equiv` and `majorized_comp_equiv` prove that relabelling the entries changes nothing, and `topSum_eq_sum_range_of_equiv` gives the ordinary partial sums for a countably infinite index type, such as pairs of natural numbers, when a bijection with the natural numbers lists the entries in decreasing order.
- `SamePositive` says that every positive value occurs equally often in both vectors. `FiniteEntropy` is summability of the terms $`-x_i\log x_i`$.
- `GenDirichlet` is a series $`\sum a_n e^{-\lambda_n s}`$ with real coefficients, nonnegative strictly increasing exponents tending to infinity, and $`\sum |a_n|e^{-\lambda_n}\lt\infty`$. Finite lists are padded with zero coefficients. Positivity of the exponents is a separate hypothesis in the conjecture and a separate requirement on the multiplier.
- `CompletelyMonotone` means smooth on $`(1,\infty)`$ with $`(-1)^n f^{(n)}\ge 0`$ there for every $`n`$.

## Proof route

The power-series lemma of Section 3 of the proof is `positive_multiplier`. Integer multiplicities are constructed in `integer_multiplicities`. Bernstein's theorem is not used: `nonneg_of_completelyMonotone` proves directly, by the gamma-law argument, that a bounded continuous function with a completely monotone transform is nonnegative. The Dini estimate uses Plancherel's theorem from Mathlib on dyadic frequency pieces.

The counterexamples follow the written signed blocks with dyadic weights $`\delta_k`$, and `Weights` lists what is required of them. Three choices differ from the note. The weights carry an extra factor $`1/128`$, and the values of the entries are powers of $`1/16`$ instead of $`1/2`$. The block lengths are $`4^{k+1}`$ from $`k=0`$, so the first block has length 4 instead of 16. This makes every multiplicity an integer from the first block on. The two vectors also share a geometric sequence of entries. It brings both totals to one and cancels in the difference, so no normalization by $`M`$ is needed.

## Not covered

- The results in [catalysts.md](catalysts.md): when a catalyst can have finite entropy or a finite power sum of order below one, and the examples there. An [external Lean proof](README.md#external-lean-proof-of-the-mission-goal) of the finite-entropy criterion, outside these modules, is recorded separately. Its statement does not include the power-sum criterion or the examples.
- The remark in [counterexample.md](counterexample.md) that both constructed vectors have infinite entropy.
- Multipliers given by an arbitrary finite positive measure, which the written notes also exclude for the counterexamples. The Lean multipliers are discrete series.

[Lean source](../../lean/Conjectures/PereiraPloskerTrumping.lean), with the proofs in [its module directory](../../lean/Conjectures/PereiraPloskerTrumping).
