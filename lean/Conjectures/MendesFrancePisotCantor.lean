import Conjectures.MendesFrancePisotCantor.Reduction
import Conjectures.MendesFrancePisotCantor.Angles

/-!
# Mendès France's question on Pisot Cantor sets (Bugeaud, Problem 10.61): partial formalization

Written result: `results/mendes-france-pisot-cantor` (OpenAI Codex and Cinna Davis).

**Theorem (PROOF.md).** For every sufficiently small positive rational `1 - r₀` and sufficiently
large integer `H`, put `t₀ = √2 / H`.  For every sufficiently large prime `p` take nearest
integers `a` to `p / r₀` and `b` to `a t₀`, and let `α` be the real root of
`X^3 - a X^2 + b X - p`.  Then `α > 2` is Pisot, and some `ξ = (α - 1) ∑_{i ≥ 1} ε_i α^{-i}`
with `ε_i ∈ {0, 1}` has `(ξ α^n)_{n ≥ 1}` uniformly distributed modulo one.

What is proved here, with no hypotheses:

* `family_cubicPisot`: the Pisot claims of Section 1 of `ANGLES.md`, in a stronger range:
  for **every** rational `1/2 < r₀ < 1` and **every** integer `H ≥ 2`, for all sufficiently
  large `p` (prime or not) the cubic has a real root, and every real root `α` satisfies
  `α > p ≥ 2` and is a cubic Pisot number (`CubicPisot`, the definition of the Prove2Me goal).
  The underlying lemmas (`Admissible.cubicPisot`, `Admissible.real_root_unique`) also show that
  the real root is unique, lies in `(max p (a - 1), a)` and has the cubic as minimal polynomial.
* `family_b_lt_p` and `family_one_div_le_dist_kC` (with `Angles.lean`): for `H ≥ 3` also
  `b < p` eventually, and for large primes `p` the traces `T_i = Tr(α^{1-i} - α^{-i})` have
  reduced denominator exactly `p^i` (`Ttr_eq_div`), which gives the bound `‖k C‖_ℤ ≥ 1/p` of
  (4) in `ANGLES.md`.
* `family_parameters_close` and `family_dist_k_we`: the asymptotics of `t` and `r` in (2) of
  `ANGLES.md` and the first bound of (4), with explicit constants.
* `uniformPowers_of_ud_G` (in `Reduction.lean`): the deterministic part of the reduction of
  Section 1 of `STATE.md`: if a two-sided letter sequence `d_i = ± 1/2` makes the observable
  `(G_n)_{n ≥ 1}` uniformly distributed modulo one, then the point `ξ` with digits
  `ε_i = d_i + 1/2` lies in the two-digit Cantor set and `(ξ α^n)_{n ≥ 1}` is uniformly
  distributed modulo one.

What is **not** formalized: the existence of such a letter sequence.  In the written proof it
comes from a shift-invariant law under which `G_0` is uniform modulo one (Sections 2–3 of
`STATE.md`, (3), (5) and Section 3 of `ANGLES.md` including the
Baker–Wüstholz bound, `CYCLES.md` and `PROOF.md`) together with the generic-point argument at
the end of Section 1 of `STATE.md`.
The theorems `family_uniformPowers_of` and `unbounded_bases_of` therefore take this existence
statement, `UniformObservable`, as an explicit hypothesis.
-/

namespace MendesFrancePisotCantor

open Filter Topology

noncomputable section

/-- The nearest integer `a` to `p / r₀`. -/
def famA (r₀ : ℚ) (p : ℕ) : ℤ := round ((p : ℝ) / (r₀ : ℝ))

/-- The nearest integer `b` to `a t₀`, where `t₀ = √2 / H`. -/
def famB (r₀ : ℚ) (H p : ℕ) : ℤ := round ((famA r₀ p : ℝ) * (Real.sqrt 2 / H))

/-- For every rational `1/2 < r₀ < 1` and integer `H ≥ 2`, the coefficients of the family are
admissible for all sufficiently large `p`. -/
theorem family_admissible (r₀ : ℚ) (hr₀ : 1 / 2 < r₀) (hr₁ : r₀ < 1) (H : ℕ) (hH : 2 ≤ H) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → Admissible (famA r₀ p) (famB r₀ H p) p := by
  set r : ℝ := (r₀ : ℝ) with hr
  have hr0 : (1 : ℝ) / 2 < r := by
    rw [hr]; have := (Rat.cast_lt (K := ℝ)).mpr hr₀; push_cast at this; exact this
  have hr1 : r < 1 := by
    rw [hr]; have := (Rat.cast_lt (K := ℝ)).mpr hr₁; push_cast at this; exact this
  set t : ℝ := Real.sqrt 2 / H with ht
  have hH' : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hs2 : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by rw [ht, div_lt_one (by linarith)]; linarith
  set δ : ℝ := 1 / r - 1 with hδ
  have hδ0 : 0 < δ := by rw [hδ, sub_pos, lt_div_iff₀ (by linarith)]; linarith
  have hδ1 : δ < 1 := by rw [hδ, sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)]; linarith
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (3 / t + 3 / (1 - t) + 3 / δ + 4)
  refine ⟨P₀, fun p hp => ?_⟩
  have hpR : 3 / t + 3 / (1 - t) + 3 / δ + 4 < p :=
    lt_of_lt_of_le hP₀ (by exact_mod_cast hp)
  have h1 : 0 ≤ 3 / t := by positivity
  have h2 : 0 < 1 - t := by linarith
  have h3 : 0 ≤ 3 / (1 - t) := by positivity
  have h4 : 0 ≤ 3 / δ := by positivity
  have hpt : 3 < (p : ℝ) * t := by
    have : 3 / t < p := by linarith
    rwa [div_lt_iff₀ ht0] at this
  have hpt1 : 3 < (p : ℝ) * (1 - t) := by
    have : 3 / (1 - t) < p := by linarith
    rwa [div_lt_iff₀ h2] at this
  have hpd : 3 < (p : ℝ) * δ := by
    have : 3 / δ < p := by linarith
    rwa [div_lt_iff₀ hδ0] at this
  have hp4 : (4 : ℝ) < p := by linarith
  set A : ℝ := (famA r₀ p : ℝ) with hA
  set B : ℝ := (famB r₀ H p : ℝ) with hB
  have hpr : (p : ℝ) / r = p * (1 + δ) := by rw [hδ]; field_simp; ring
  have hAa := abs_le.mp (abs_sub_round ((p : ℝ) / r))
  have hBb := abs_le.mp (abs_sub_round (A * t))
  have hA1 : (p : ℝ) * (1 + δ) - 1 / 2 ≤ A := by
    rw [hA, famA, ← hr, ← hpr]; linarith
  have hA2 : A ≤ (p : ℝ) * (1 + δ) + 1 / 2 := by
    rw [hA, famA, ← hr, ← hpr]; linarith
  have hB1 : A * t - 1 / 2 ≤ B := by rw [hB, famB, ← hA, ← ht]; linarith
  have hB2 : B ≤ A * t + 1 / 2 := by rw [hB, famB, ← hA, ← ht]; linarith
  have hpd' : 0 ≤ (p : ℝ) * δ := by positivity
  have hpd1 : (p : ℝ) * δ ≤ p := by nlinarith
  constructor
  · -- `1 ≤ b`
    have : (0 : ℝ) < B := by nlinarith
    rw [hB] at this
    have : (0 : ℤ) < famB r₀ H p := by exact_mod_cast this
    omega
  · -- `b + 1 < a`
    have : B + 1 < A := by nlinarith
    rw [hA, hB] at this
    have h' : ((famB r₀ H p + 1 : ℤ) : ℝ) < ((famA r₀ p : ℤ) : ℝ) := by push_cast; exact this
    exact Int.cast_lt.mp h'
  · -- `2 ≤ p`
    have : (2 : ℝ) ≤ p := by linarith
    exact_mod_cast this
  · -- `p^2 + b < a p + 1`
    have hAp : A * p ≥ (p * (1 + δ) - 1 / 2) * p := by nlinarith
    have : (p : ℝ) ^ 2 + B < A * p + 1 := by nlinarith
    rw [hA, hB] at this
    have h' : ((((p : ℤ) ^ 2 + famB r₀ H p : ℤ)) : ℝ) < ((famA r₀ p * (p : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast; exact this
    exact Int.cast_lt.mp h'
  · -- `a < 4 p`
    have : A < 4 * p := by linarith
    rw [hA] at this
    have h' : ((famA r₀ p : ℤ) : ℝ) < ((4 * (p : ℤ) : ℤ) : ℝ) := by push_cast; exact this
    exact Int.cast_lt.mp h'

/-- For `H ≥ 3` (so that `t₀ < r₀`) also `b < p` for all sufficiently large `p`, as claimed in
Section 1 of `ANGLES.md` (`0 < b` is part of `family_admissible`). -/
theorem family_b_lt_p (r₀ : ℚ) (hr₀ : 1 / 2 < r₀) (H : ℕ) (hH : 3 ≤ H) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → famB r₀ H p < p := by
  set r : ℝ := (r₀ : ℝ) with hr
  have hr0 : (1 : ℝ) / 2 < r := by
    rw [hr]; have := (Rat.cast_lt (K := ℝ)).mpr hr₀; push_cast at this; exact this
  set t : ℝ := Real.sqrt 2 / H with ht
  have hH' : (3 : ℝ) ≤ H := by exact_mod_cast hH
  have hs2 : Real.sqrt 2 < 3 / 2 := by
    rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ht0 : 0 < t := by positivity
  have ht12 : t < 1 / 2 := by
    rw [ht, div_lt_iff₀ (by linarith)]; linarith
  have htr : t < r := by linarith
  set ε : ℝ := 1 - t / r with hε
  have hε0 : 0 < ε := by rw [hε, sub_pos, div_lt_one (by linarith)]; exact htr
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨P₀, fun p hp => ?_⟩
  have hpR : 1 / ε < p := lt_of_lt_of_le hP₀ (by exact_mod_cast hp)
  have hpe : 1 < (p : ℝ) * ε := by rwa [div_lt_iff₀ hε0] at hpR
  have hAa := abs_le.mp (abs_sub_round ((p : ℝ) / r))
  have hBb := abs_le.mp (abs_sub_round ((famA r₀ p : ℝ) * t))
  have hA2 : (famA r₀ p : ℝ) ≤ p / r + 1 / 2 := by rw [famA, ← hr]; linarith
  have hB2 : (famB r₀ H p : ℝ) ≤ (famA r₀ p : ℝ) * t + 1 / 2 := by rw [famB, ← ht]; linarith
  have hpt : (p : ℝ) / r * t = p - p * ε := by
    rw [hε]; field_simp; ring
  have hAt := mul_le_mul_of_nonneg_right hA2 ht0.le
  have : (famB r₀ H p : ℝ) < p := by nlinarith
  have h' : ((famB r₀ H p : ℤ) : ℝ) < (((p : ℤ)) : ℝ) := by push_cast; exact this
  exact Int.cast_lt.mp h'

/-- The parameters of the reduction for the real root `α` of an admissible cubic:
`t = β + β̄ = a - α` and `r = β β̄ = p / α`. -/
lemma Admissible.base {a b p : ℤ} (h : Admissible a b p) {α : ℝ} (hα : cubicFun a b p α = 0)
    (hp : (p : ℝ) < α) (ha1 : (a : ℝ) - 1 < α) (ha : α < a) :
    Base α (a - α) (p / α) a b p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast h.two_le_p
  have hα0 : 0 < α := by linarith
  refine ⟨by linarith, by ring, by field_simp, ?_, (div_lt_one hα0).mpr hp, ?_⟩
  · unfold cubicFun at hα; field_simp; linear_combination -hα
  · have := h.disc hp ha1 ha; nlinarith

/-- The complex number `β = betaC (a - α) (p / α)` used in `Coeff.lean` is a nonreal root of the
cubic, so `α, β, β̄` are the three conjugates, `vseq` gives the power sums `β^j + β̄^j` and
`traceInv` the traces `Tr(α^{-j})`. -/
lemma Admissible.betaC_root {a b p : ℤ} (h : Admissible a b p) {α : ℝ}
    (hα : cubicFun a b p α = 0) (hp : (p : ℝ) < α) (ha1 : (a : ℝ) - 1 < α) (ha : α < a) :
    let β := betaC (a - α) (p / α)
    β ^ 3 - (a : ℂ) * β ^ 2 + (b : ℂ) * β - (p : ℂ) = 0 ∧ β.im ≠ 0 := by
  intro β
  have hbase := h.base hα hp ha1 ha
  have hα0 : α ≠ 0 := by have : (2 : ℝ) ≤ p := by exact_mod_cast h.two_le_p
                         linarith
  have hsq := betaC_sq hbase.disc
  refine ⟨?_, ?_⟩
  · rw [factor hα0 hα β]
    have : β ^ 2 + ((α : ℂ) - a) * β + (p : ℂ) / α = 0 := by
      simp only [β]; rw [hsq]; push_cast; ring
    rw [this, mul_zero]
  · simp only [β, betaC]
    exact (Real.sqrt_pos.mpr (by nlinarith [hbase.disc])).ne'

/-- **(4) of `ANGLES.md`, second half, for the family.** For `1/2 < r₀ < 1`, `H ≥ 3` and all
sufficiently large primes `p`, the real root `α` (with `t = a - α`, `r = p / α`) satisfies
`|k C - m| ≥ 1/p` for every `k ≥ 1`, every choice of signs `δ_i = ± 1`, every integer `m`, where
`C = ∑_{i=2}^{2 + v_p(k)} δ_i T_{i-1}` and `T_i = Tr(α^{1-i} - α^{-i})`. -/
theorem family_one_div_le_dist_kC (r₀ : ℚ) (hr₀ : 1 / 2 < r₀) (hr₁ : r₀ < 1) (H : ℕ)
    (hH : 3 ≤ H) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → p.Prime →
      ∀ α : ℝ, cubicFun (famA r₀ p) (famB r₀ H p) p α = 0 →
        ∀ k : ℕ, 0 < k → ∀ δ : ℕ → ℤ, (∀ i, δ i = 1 ∨ δ i = -1) → ∀ m : ℤ,
          1 / (p : ℝ) ≤ |(k : ℝ) * ∑ i ∈ Finset.Icc 2 (2 + padicValNat p k),
            (δ i : ℝ) * Ttr α (famA r₀ p - α) (p / α) (i - 1) - m| := by
  obtain ⟨P₀, hP₀⟩ := family_admissible r₀ hr₀ hr₁ H (by omega)
  obtain ⟨P₁, hP₁⟩ := family_b_lt_p r₀ hr₀ H hH
  refine ⟨max P₀ P₁, fun p hp hprime α hα k hk δ hδ m => ?_⟩
  have h := hP₀ p (le_trans (le_max_left _ _) hp)
  have hb := hP₁ p (le_trans (le_max_right _ _) hp)
  obtain ⟨α', hα', hpα', ha1', ha', -⟩ := h.cubicPisot
  have hαα := h.real_root_unique hα' hpα' ha1' ha' hα
  subst hαα
  have hbase := h.base hα' hpα' ha1' ha'
  push_cast at hbase
  exact one_div_le_dist_kC hbase hprime (by have := h.one_le_b; omega) hb hk δ hδ m

/-- **Arithmetic part of the theorem, unconditional.** For every rational `1/2 < r₀ < 1` and
every integer `H ≥ 2`, for all sufficiently large `p`, with `a = round (p / r₀)` and
`b = round (a √2 / H)`, the cubic `X^3 - a X^2 + b X - p` has a real root, and every real root
`α` satisfies `2 < α`, `p < α` and is a cubic Pisot number. -/
theorem family_cubicPisot (r₀ : ℚ) (hr₀ : 1 / 2 < r₀) (hr₁ : r₀ < 1) (H : ℕ) (hH : 2 ≤ H) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p →
      (∃ α : ℝ, cubicFun (famA r₀ p) (famB r₀ H p) p α = 0) ∧
      ∀ α : ℝ, cubicFun (famA r₀ p) (famB r₀ H p) p α = 0 →
        2 < α ∧ (p : ℝ) < α ∧ CubicPisot α := by
  obtain ⟨P₀, hP₀⟩ := family_admissible r₀ hr₀ hr₁ H hH
  refine ⟨P₀, fun p hp => ?_⟩
  have h := hP₀ p hp
  obtain ⟨α, hα, hpα, ha1, ha, -, hpis⟩ := h.cubicPisot
  refine ⟨⟨α, hα⟩, fun x hx => ?_⟩
  have hxα := h.real_root_unique hα hpα ha1 ha hx
  subst hxα
  have h2 : (2 : ℝ) ≤ ((p : ℤ) : ℝ) := by exact_mod_cast h.two_le_p
  push_cast at hpα h2
  exact ⟨by linarith, hpα, hpis⟩

/-- The unformalized remainder of the proof, as a statement about a single base: some
two-sided sequence of letters `d_i = ± 1/2` makes the observable `G_n` (with `t = a - α`,
`r = p / α`) uniformly distributed modulo one along `n = 1, 2, …`.  In the written proof this
follows from `STATE.md` (Sections 1–3), `ANGLES.md` ((2), (3) and Sections 2–3), `CYCLES.md` and `PROOF.md`. -/
def UniformObservable (a p : ℤ) (α : ℝ) : Prop :=
  ∃ d : ℤ → ℝ, IsLetters d ∧ UD fun i : ℕ => Gobs α (a - α) (p / α) d ((i : ℤ) + 1)

/-- **The theorem of `PROOF.md`, conditional on the unformalized remainder.**  For every rational
`1/2 < r₀ < 1` and integer `H ≥ 2`, for all sufficiently large `p`, every real root `α` of
`X^3 - a X^2 + b X - p` (with `a = round (p / r₀)`, `b = round (a √2 / H)`) is a cubic Pisot
number with `α > 2` and `α > p`; and if `UniformObservable a p α` holds, then some `ξ` in the
two-digit Cantor set has `(ξ α^n)_{n ≥ 1}` uniformly distributed modulo one. -/
theorem family_uniformPowers_of (r₀ : ℚ) (hr₀ : 1 / 2 < r₀) (hr₁ : r₀ < 1) (H : ℕ)
    (hH : 2 ≤ H) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p →
      ∀ α : ℝ, cubicFun (famA r₀ p) (famB r₀ H p) p α = 0 →
        2 < α ∧ (p : ℝ) < α ∧ CubicPisot α ∧
          (UniformObservable (famA r₀ p) p α → ∃ ξ : ℝ, TwoDigit α ξ ∧ UniformPowers α ξ) := by
  obtain ⟨P₀, hP₀⟩ := family_admissible r₀ hr₀ hr₁ H hH
  obtain ⟨P₁, hP₁⟩ := family_cubicPisot r₀ hr₀ hr₁ H hH
  refine ⟨max P₀ P₁, fun p hp α hα => ?_⟩
  have h := hP₀ p (le_trans (le_max_left _ _) hp)
  obtain ⟨h2, hpα, hpis⟩ := (hP₁ p (le_trans (le_max_right _ _) hp)).2 α hα
  refine ⟨h2, hpα, hpis, fun ⟨d, hd, hG⟩ => ?_⟩
  obtain ⟨α', hα', hpα', ha1', ha', -⟩ := h.cubicPisot
  have hαα := h.real_root_unique hα' hpα' ha1' ha' hα
  subst hαα
  have hbase := h.base hα' hpα' ha1' ha'
  exact ⟨xiOf α d, uniformPowers_of_ud_G hbase hd (by simpa using hG)⟩

/-- **The refutation of Bugeaud's Problem 10.61 in the form of the Prove2Me goal, conditional on
the unformalized remainder.**  If for some admissible parameters `r₀, H` the statement
`UniformObservable` holds for arbitrarily large `p`, then there are arbitrarily large cubic
Pisot numbers `α > 2` with a point `x` of the two-digit Cantor set such that `(x α^n)_{n ≥ 1}`
is uniformly distributed modulo one. -/
theorem unbounded_bases_of
    (hrem : ∃ r₀ : ℚ, 1 / 2 < r₀ ∧ r₀ < 1 ∧ ∃ H : ℕ, 2 ≤ H ∧ ∀ P : ℕ, ∃ p : ℕ, P ≤ p ∧
      ∀ α : ℝ, cubicFun (famA r₀ p) (famB r₀ H p) p α = 0 →
        UniformObservable (famA r₀ p) p α)
    (B : ℝ) : ∃ α x : ℝ, 2 < α ∧ B < α ∧ CubicPisot α ∧ TwoDigit α x ∧ UniformPowers α x := by
  obtain ⟨r₀, hr₀, hr₁, H, hH, hall⟩ := hrem
  obtain ⟨P₀, hP₀⟩ := family_uniformPowers_of r₀ hr₀ hr₁ H hH
  obtain ⟨P₁, hP₁⟩ := family_cubicPisot r₀ hr₀ hr₁ H hH
  obtain ⟨N, hN⟩ := exists_nat_gt B
  obtain ⟨p, hp, hU⟩ := hall (max N (max P₀ P₁))
  obtain ⟨⟨α, hα⟩, -⟩ := hP₁ p (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp)
  obtain ⟨h2, hpα, hpis, himp⟩ :=
    hP₀ p (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp) α hα
  obtain ⟨ξ, hξ, hu⟩ := himp (hU α hα)
  have hNp : (N : ℝ) ≤ p := by exact_mod_cast le_trans (le_max_left _ _) hp
  exact ⟨α, ξ, h2, by linarith, hpis, hξ, hu⟩

/-! ### Additions: (2) and the first bound of (4) in `ANGLES.md`, with explicit constants -/

/-- **(2) of `ANGLES.md` for `t` and `r`, with explicit constants.** For all sufficiently large
`p`, every real root `α` of the cubic of the family satisfies `|(a - α) - √2 / H| ≤ 3 / (2 p)`
and `|p / α - r₀| ≤ 3 / (2 p)`. -/
theorem family_parameters_close (r₀ : ℚ) (hr₀ : 1 / 2 < r₀) (hr₁ : r₀ < 1) (H : ℕ)
    (hH : 2 ≤ H) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p →
      ∀ α : ℝ, cubicFun (famA r₀ p) (famB r₀ H p) p α = 0 →
        |((famA r₀ p : ℝ) - α) - Real.sqrt 2 / H| ≤ 3 / (2 * p) ∧
        |(p : ℝ) / α - r₀| ≤ 3 / (2 * p) := by
  obtain ⟨P₀, hP₀⟩ := family_admissible r₀ hr₀ hr₁ H hH
  refine ⟨P₀, fun p hp α hα => ?_⟩
  have h := hP₀ p hp
  obtain ⟨α', hα', hpα, ha1, ha, -⟩ := h.cubicPisot
  have hαα := h.real_root_unique hα' hpα ha1 ha hα
  subst hαα
  have hbase := h.base hα' hpα ha1 ha
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast h.two_le_p
  push_cast at hbase hpα
  have hα0 : 0 < α := by linarith
  have hr0 : (1 : ℝ) / 2 < r₀ := by
    have := (Rat.cast_lt (K := ℝ)).mpr hr₀; push_cast at this; exact this
  have hr1 : (r₀ : ℝ) < 1 := by exact_mod_cast hr₁
  have hH' : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hs2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ht0 : 0 < Real.sqrt 2 / H := by positivity
  have ht1 : Real.sqrt 2 / H < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hAa := abs_le.mp (abs_sub_round ((p : ℝ) / (r₀ : ℝ)))
  have hBb := abs_le.mp (abs_sub_round ((famA r₀ p : ℝ) * (Real.sqrt 2 / H)))
  change -(1 / 2) ≤ (p : ℝ) / r₀ - (famA r₀ p : ℝ) ∧ (p : ℝ) / r₀ - (famA r₀ p : ℝ) ≤ 1 / 2
    at hAa
  change -(1 / 2) ≤ (famA r₀ p : ℝ) * (Real.sqrt 2 / H) - (famB r₀ H p : ℝ) ∧
    (famA r₀ p : ℝ) * (Real.sqrt 2 / H) - (famB r₀ H p : ℝ) ≤ 1 / 2 at hBb
  have hpair := hbase.pair_eq
  have hrlt := hbase.r_lt_one
  have hrpos : 0 < (p : ℝ) / α := by positivity
  set A : ℝ := (famA r₀ p : ℝ)
  set b : ℝ := (famB r₀ H p : ℝ)
  set s : ℝ := Real.sqrt 2 / H
  set r : ℝ := (p : ℝ) / α with hr
  have hle : ∀ x : ℝ, |x| ≤ 3 / 2 → |x / α| ≤ 3 / (2 * p) := by
    intro x hx
    rw [abs_div, abs_of_pos hα0, div_le_div_iff₀ hα0 (by linarith)]
    nlinarith
  constructor
  · have e : (A - α) - s = ((A - α) * s + (b - A * s) - r) / α := by
      rw [eq_div_iff hα0.ne']; linear_combination hpair
    rw [e]
    refine hle _ (abs_le.mpr ⟨?_, ?_⟩)
    · nlinarith [mul_pos (show 0 < A - α by linarith) ht0]
    · nlinarith [mul_lt_mul'' (show A - α < 1 by linarith) ht1 (by linarith) ht0.le]
  · have e : r - r₀ = (r₀ * ((A - α) + ((p : ℝ) / r₀ - A))) / α := by
      rw [hr, eq_div_iff hα0.ne']; field_simp; ring
    rw [e]
    refine hle _ (abs_le.mpr ⟨?_, ?_⟩) <;> nlinarith

/-- **(4) of `ANGLES.md`, first half.** For an admissible cubic with real root `α`, every `k ≥ 1`
and every integer `m`, `|k α - m| ≥ 1 / (25 (p k)^2)`. -/
theorem Admissible.dist_mul_root {a b p : ℤ} (h : Admissible a b p) {α : ℝ}
    (hα : cubicFun a b p α = 0) (hp : (p : ℝ) < α) (ha1 : (a : ℝ) - 1 < α) (ha : α < a)
    {k : ℕ} (hk : 0 < k) (m : ℤ) :
    1 / (25 * ((p : ℝ) * k) ^ 2) ≤ |(k : ℝ) * α - m| := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast h.two_le_p
  have h4 : (a : ℝ) < 4 * p := by exact_mod_cast h.lt_four_mul
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hα0 : 0 < α := by linarith
  have hpk : (2 : ℝ) ≤ p * k := by nlinarith
  rcases le_or_gt 1 |(k : ℝ) * α - m| with h1 | h1
  · refine le_trans ?_ h1
    rw [div_le_one (by positivity)]; nlinarith
  have hbase := h.base hα hp ha1 ha
  -- the quadratic factor of the norm
  set Q : ℝ := (m : ℝ) ^ 2 - (a - α) * k * m + p / α * k ^ 2 with hQ
  have hQpos : 0 < Q := by
    have := hbase.disc
    have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * (m : ℝ) - (a - α) * k), mul_pos hk2 (sub_pos.mpr this)]
  have hnorm : ((m : ℝ) - k * α) * Q =
      ((m ^ 3 - a * k * m ^ 2 + b * k ^ 2 * m - p * k ^ 3 : ℤ) : ℝ) := by
    have e1 := hbase.prod_eq
    have e2 := hbase.pair_eq
    rw [hQ]; push_cast
    linear_combination (k : ℝ) ^ 2 * m * e2 - (k : ℝ) ^ 3 * e1
  have hirr : (m : ℝ) - k * α ≠ 0 := by
    intro h0
    obtain ⟨α', hα', hp', ha1', ha', -, -, -, hdeg, -⟩ := h.cubicPisot
    have := h.real_root_unique hα' hp' ha1' ha' hα
    subst this
    have hrat : α = algebraMap ℚ ℝ ((m : ℚ) / k) := by
      simp only [eq_ratCast]; push_cast
      rw [eq_div_iff (by linarith)]; linarith
    rw [hrat, minpoly.eq_X_sub_C] at hdeg
    simp only [Polynomial.natDegree_X_sub_C] at hdeg
    omega
  have hN : (1 : ℝ) ≤ |((m : ℝ) - k * α) * Q| := by
    have hne : ((m : ℝ) - k * α) * Q ≠ 0 := mul_ne_zero hirr hQpos.ne'
    rw [hnorm] at hne ⊢
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (by exact_mod_cast hne)
  rw [abs_mul, abs_of_pos hQpos, abs_sub_comm] at hN
  have hQle : Q ≤ 25 * ((p : ℝ) * k) ^ 2 := by
    obtain ⟨hm1, hm2⟩ := abs_lt.mp h1
    have hkα : (k : ℝ) * α ≤ 4 * (p * k) := by nlinarith
    have hkα0 : 0 < (k : ℝ) * α := by positivity
    have hr1 := hbase.r_lt_one
    have ht0 : 0 ≤ (a : ℝ) - α := by linarith
    have ht1 : (a : ℝ) - α ≤ 1 := by linarith
    have hkp : 2 * (k : ℝ) ≤ p * k := by nlinarith
    have hm0 : (-1 : ℝ) < m := by linarith
    have hmu : (m : ℝ) + k ≤ 5 * (p * k) := by linarith
    have hsq : Q ≤ (m : ℝ) ^ 2 + k + k ^ 2 := by
      have : -((a - α) * k * m) ≤ (k : ℝ) := by
        have : 0 ≤ (a - α) * k := by positivity
        nlinarith
      nlinarith [sq_nonneg (k : ℝ)]
    have hm' : (m : ℝ) ^ 2 ≤ (4 * (p * k) + 1) ^ 2 := by
      apply sq_le_sq' <;> linarith
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  calc (1 : ℝ) ≤ |(k : ℝ) * α - m| * Q := hN
    _ ≤ _ := by gcongr

/-- **(4) of `ANGLES.md`, first half, for the family.** `‖k w e‖_ℤ ≥ 1 / (25 (p k)^2)` for all
sufficiently large `p`, prime or not, and every `k ≥ 1`. -/
theorem family_dist_k_we (r₀ : ℚ) (hr₀ : 1 / 2 < r₀) (hr₁ : r₀ < 1) (H : ℕ) (hH : 2 ≤ H) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p →
      ∀ α : ℝ, cubicFun (famA r₀ p) (famB r₀ H p) p α = 0 →
        ∀ k : ℕ, 0 < k → ∀ m : ℤ,
          1 / (25 * ((p : ℝ) * k) ^ 2) ≤
            |(k : ℝ) * (wrow (famA r₀ p - α) (p / α) ⬝ᵥ ecol) - m| := by
  obtain ⟨P₀, hP₀⟩ := family_admissible r₀ hr₀ hr₁ H hH
  refine ⟨P₀, fun p hp α hα k hk m => ?_⟩
  have h := hP₀ p hp
  obtain ⟨α', hα', hpα, ha1, ha, -⟩ := h.cubicPisot
  have hαα := h.real_root_unique hα' hpα ha1 ha hα
  subst hαα
  have := h.dist_mul_root hα' hpα ha1 ha hk (m - k * (2 - famA r₀ p))
  have e : (k : ℝ) * (wrow (famA r₀ p - α) (p / α) ⬝ᵥ ecol) - m =
      k * α - ((m - k * (2 - famA r₀ p) : ℤ) : ℝ) := by
    simp [wrow, ecol, dotProduct, Fin.sum_univ_two]; ring
  rw [e]; simpa using this

end

end MendesFrancePisotCantor
