# Lean formalization of the upper gap theorem up to the square root of the alphabet size

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) used Claude Sonnet 5.6 to [prove Feng’s theorem in Lean](https://github.com/1337isnot1337/solved-conjectures/pull/3417), completing the deduction from his [earlier square-Pisot formalization](https://github.com/1337isnot1337/solved-conjectures/pull/2972).

Sources: [KomornikSquarePisot.lean](../../lean/Conjectures/KomornikSquarePisot.lean) and [KomornikFeng.lean](../../lean/Conjectures/KomornikFeng.lean). They formalize the [written proof for square roots of Pisot numbers](square-pisot.md) and the published results it cites to obtain the equivalence on $`1\lt q\le\sqrt{m+1}`$.

**Coverage.** For every integer $`m\ge1`$ and real $`1\lt q\le\sqrt{m+1}`$, the gaps of $`X_m(q)`$ tend to zero if and only if $`q`$ is not a Pisot number. This has no unproved hypotheses: Feng's Theorem 1.4, which the first module assumes as `FengInput`, is proved in the second. The theorem on $`X_m(\beta)+\lambda X_m(\beta)`$ is also formalized completely. Komornik's conjecture stays open: for binary digits it is not decided in general between $`\sqrt2`$ and the golden ratio, and the formalized equivalence stops at $`\sqrt{m+1}`$. The other files in this folder ([sparse remainders](sparse-remainders.md), [universal expansions](universal-expansions.md), [expanding bases](expanding-bases.md), [three-digit blocks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/komornik-upper-gaps/three-digit-blocks.md), [conjugate bounds](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/komornik-upper-gaps/three-digit-conjugates.md) and [density of good depths](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/komornik-upper-gaps/residual-limits.md)) are not covered.

## Definitions

- `IsPisot β`: $`\beta`$ is a real algebraic integer, $`\beta\gt1`$, and every other complex root of its minimal polynomial over $`\mathbb Q`$ has modulus less than one. Rational integers greater than one qualify.
- `digitSums m q`: the set $`X_m(q)`$ of finite sums of powers of $`q`$ with natural digits at most $`m`$.
- `sumSpectrum m β lam`: the set $`X_m(\beta)+\lambda X_m(\beta)`$.
- `GapsTendToZero S`: for every positive $`\varepsilon`$, every large enough real number is within $`\varepsilon`$ of a point of $`S`$.
- `UniformlySeparated S`: distinct points of $`S`$ are at distance at least a fixed positive constant.
- `KomornikFeng.diffSums m q`: the set $`Y_m(q)`$ of differences of two digit words of the same length.
- `KomornikFeng.Separated m q`: zero is an isolated point of $`Y_m(q)`$.

## The equivalence

The theorems in this section are in the namespace `KomornikFeng`; `FengInput`, `IsPisot`, `digitSums` and `GapsTendToZero` are in `KomornikSquarePisot`.

**Lean excerpt**

```lean
theorem fengInput (m : ℕ) : FengInput m

theorem gaps_tendsto_zero_iff {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 1 < q)
    (hqm : q ≤ Real.sqrt (m + 1)) : GapsTendToZero (digitSums m q) ↔ ¬ IsPisot q

theorem consecutive_gaps_tendsto_zero_iff {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 1 < q)
    (hqm : q ≤ Real.sqrt (m + 1)) {x : ℕ → ℝ} (hx : StrictMono x)
    (hrange : range x = digitSums m q) :
    Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 0) ↔ ¬ IsPisot q

theorem exists_enumeration_of_not_pisot {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 1 < q)
    (hqm : q ≤ Real.sqrt (m + 1)) (hnot : ¬ IsPisot q) :
    ∃ x : ℕ → ℝ, StrictMono x ∧ range x = digitSums m q ∧
      Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 0)
```

`FengInput m` says: if $`1\lt q\lt\sqrt{m+1}`$ and $`q^2`$ is not Pisot, then the gaps of $`X_m(q)`$ tend to zero. `exists_enumeration_digitSums` gives the increasing enumeration for every $`q\gt1`$ and $`m\ge1`$. The last two theorems state the result for the increasing enumeration of the distinct points, that is, for $`L_m(q)=\limsup(x_{n+1}-x_n)`$.

## The published results proved along the way

**Lean excerpt**

```lean
theorem finite_of_separated (hq : 1 < q) (hqm : q ≤ m + 1) (hsep : Separated m q) :
    {z ∈ diffSums m q | |z| ≤ m / (q - 1)}.Finite

theorem isPisot_of_finite {m : ℕ} {q : ℝ} (hq : 1 < q) (hqm : q ≤ m + 1)
    (hfin : {z ∈ diffSums m q | |z| ≤ m / (q - 1)}.Finite) : IsPisot q

theorem gaps_tendsto_zero_of_accumulation {m : ℕ} {q : ℝ} (hq : 1 < q) (hqm : q ^ 2 ≤ m + 1)
    (hsep : ¬ Separated m (q ^ 2)) : GapsTendToZero (digitSums m q)
```

- `finite_of_separated` is the implication of [Feng](https://arxiv.org/pdf/1109.1407), Theorems 1.6 and 1.11, restricted to the window $`\lvert z\rvert\le m/(q-1)`$.
- `isPisot_of_finite` is the hard direction of [Akiyama and Komornik](https://arxiv.org/pdf/1103.4508), Theorem 1.1, after Erdős and Komornik, with the hypothesis on the same window.
- `gaps_tendsto_zero_of_accumulation` is Lemma 2.5 of Akiyama and Komornik in the case of squares.

Differences from the papers:

- Feng's argument is written with integer digit words instead of an iterated function system.
- On the unit circle, a conjugate of $`q`$ is not a root of unity, so only one of the two cases of the direction lemma of Akiyama and Komornik occurs. The argument that the partial sums cannot lie on finitely many circles uses convergence of the real parts and one subsequence of the imaginary parts, without tangent directions.

## The sumset theorem

These names are in the namespace `KomornikSquarePisot`.

**Lean excerpt**

```lean
theorem gaps_tendsto_zero {m : ℕ} {β lam : ℝ} (hβ : IsPisot β) (hm : β ≤ m + 1)
    (hlam : 0 < lam) (hK : lam ∉ IntermediateField.adjoin ℚ {β}) :
    GapsTendToZero (sumSpectrum m β lam)

theorem consecutive_gaps_tendsto_zero {m : ℕ} {β lam : ℝ} (hβ : IsPisot β) (hm : β ≤ m + 1)
    (hlam : 0 < lam) (hK : lam ∉ IntermediateField.adjoin ℚ {β}) :
    ∃ e : ℕ → ℝ, StrictMono e ∧ range e = sumSpectrum m β lam ∧
      Tendsto (fun n => e (n + 1) - e n) atTop (𝓝 0)

theorem uniformlySeparated_of_mem {m : ℕ} {β lam : ℝ} (hβ : IsPisot β)
    (hK : lam ∈ IntermediateField.adjoin ℚ {β}) :
    UniformlySeparated (sumSpectrum m β lam)
```

The separation statement needs neither $`\beta\le m+1`$ nor $`\lambda\gt0`$. `dichotomy` collects the two cases. `gaps_tendsto_zero_of_sq_pisot` and `not_gaps_tendsto_zero_of_pisot` give the corollaries for $`X_m(q)`$ used above.

Differences from the written proof:

- The proof of the theorem on the sumset uses no number-field embeddings; only the square-root step of the corollary uses the embeddings of $`\mathbb{Q}(q)`$ into $`\mathbb{C}`$. An element of $`\mathbb Z[\beta]`$ is its integer coefficient vector on the powers of $`\beta`$, and the other conjugates are the other complex roots of the minimal polynomial. The distinguished basis vector of the written proof is the coefficient vector of the Lagrange basis polynomial at $`\beta`$.
- The character form of Kronecker's theorem is proved by comparing Fourier coefficients of Haar measures on the closures of the lines.
- The limit states use the product topology and ultrafilters in place of locally uniform convergence along sequences.
- The finite-fibre statement is proved only for the zero phase, which is all the argument needs.
- In the last step the large points far from the sumset are handled by closures of tails, and one approximating pair is enough.

## Checks

Both modules compile under the pinned toolchain with warnings as errors, apart from the notices about the `module` keyword in `lake build`. The theorems named above depend only on `propext`, `Classical.choice` and `Quot.sound`. There is no independent human review of the written proof or of the Lean statements. Formalizing the results did not turn up an error in the written argument.
