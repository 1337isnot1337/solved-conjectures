# Lean formalization of the square-Pisot theorem

Source: [KomornikSquarePisot.lean](../../lean/Conjectures/KomornikSquarePisot.lean). It formalizes the [written proof for square roots of Pisot numbers](square-pisot.md).

**Coverage.** The theorem on $`X_m(\beta)+\lambda X_m(\beta)`$ is formalized completely. The corollary on $`L_m(q)`$ is **conditional**: it takes a published theorem of Feng as an explicit hypothesis. This is partial work toward Komornik's conjecture, which stays open. The other files in this folder ([sparse remainders](sparse-remainders.md), [universal expansions](universal-expansions.md), [expanding bases](expanding-bases.md), [three-digit blocks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/komornik-upper-gaps/three-digit-blocks.md), [conjugate bounds](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/komornik-upper-gaps/three-digit-conjugates.md) and [density of good depths](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/komornik-upper-gaps/residual-limits.md)) are not covered.

## Definitions

- `IsPisot β`: $`\beta`$ is a real algebraic integer, $`\beta\gt1`$, and every other complex root of its minimal polynomial over $`\mathbb Q`$ has modulus less than one. Rational integers greater than one qualify.
- `digitSums m q`: the set $`X_m(q)`$ of finite sums of powers of $`q`$ with natural digits at most $`m`$.
- `sumSpectrum m β lam`: the set $`X_m(\beta)+\lambda X_m(\beta)`$.
- `GapsTendToZero S`: for every positive $`\varepsilon`$, every large enough real number is within $`\varepsilon`$ of a point of $`S`$.
- `UniformlySeparated S`: distinct points of $`S`$ are at distance at least a fixed positive constant.

For $`X_m(q)`$ the Lean statements use `GapsTendToZero`; its equivalence with $`L_m(q)=0`$ (the set being locally finite and unbounded for $`m\ge1`$) is not stated in Lean.

## The theorem

All names are in the namespace `KomornikSquarePisot`.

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

`consecutive_gaps_tendsto_zero` states the first case for the increasing enumeration of the distinct points. The separation statement needs neither $`\beta\le m+1`$ nor $`\lambda\gt0`$. `dichotomy` collects the two cases.

## Consequences for $`X_m(q)`$

Without any published input:

**Lean excerpt**

```lean
theorem gaps_tendsto_zero_of_sq_pisot {m : ℕ} {q : ℝ} (hq : 1 < q) (hqm : q ^ 2 ≤ m + 1)
    (h2 : IsPisot (q ^ 2)) (hnot : ¬ IsPisot q) : GapsTendToZero (digitSums m q)

theorem not_gaps_tendsto_zero_of_pisot {m : ℕ} {q : ℝ} (h : IsPisot q) :
    ¬ GapsTendToZero (digitSums m q)
```

The full equivalence on $`1\lt q\le\sqrt{m+1}`$ uses [Feng, J. Eur. Math. Soc. 18 (2016), Theorem 1.4](https://arxiv.org/pdf/1109.1407): if $`1\lt q\lt\sqrt{m+1}`$ and $`q^2`$ is not Pisot, then the gaps of $`X_m(q)`$ tend to zero. That theorem is **not** proved in Lean.

**Lean excerpt**

```lean
def FengInput (m : ℕ) : Prop :=
  ∀ q : ℝ, 1 < q → q < Real.sqrt (m + 1) → ¬ IsPisot (q ^ 2) →
    GapsTendToZero (digitSums m q)

theorem gaps_tendsto_zero_iff_of_feng {m : ℕ} (hm : 1 ≤ m) (hFeng : FengInput m) {q : ℝ}
    (hq : 1 < q) (hqm : q ≤ Real.sqrt (m + 1)) :
    GapsTendToZero (digitSums m q) ↔ ¬ IsPisot q
```

## Differences from the written proof

- The proof of the theorem on the sumset uses no number-field embeddings; only the square-root step of the corollary uses the embeddings of $`\mathbb{Q}(q)`$ into $`\mathbb{C}`$. An element of $`\mathbb Z[\beta]`$ is its integer coefficient vector on the powers of $`\beta`$, and the other conjugates are the other complex roots of the minimal polynomial. The distinguished basis vector of the written proof is the coefficient vector of the Lagrange basis polynomial at $`\beta`$.
- The character form of Kronecker's theorem is proved by comparing Fourier coefficients of Haar measures on the closures of the lines.
- The limit states use the product topology and ultrafilters in place of locally uniform convergence along sequences.
- The finite-fibre statement is proved only for the zero phase, which is all the argument needs.
- In the last step the large points far from the sumset are handled by closures of tails, and one approximating pair is enough.

## Checks

The module compiles under the pinned toolchain with warnings as errors, apart from the notices about the `module` keyword in `lake build`. The seven theorems named above depend only on `propext`, `Classical.choice` and `Quot.sound`. There is no independent mathematical review of the written proof or of the Lean statements. Formalizing the theorem did not turn up an error in the written argument.
