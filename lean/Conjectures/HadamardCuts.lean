/-
Completion of partial Hadamard matrices from sparse cut certificates, after
`results/hadamard-sparse-cut-certificates/PROOF.md`, Sections 1 and 2.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace HadamardCuts

open Finset Matrix

variable {ι α β ρ : Type*} [Fintype ι] [Fintype α] [Fintype β] [Fintype ρ]

/-- `s` is a sign vector. -/
def IsSign (s : ι → ℝ) : Prop := ∀ x, s x = 1 ∨ s x = -1

/-- The residual matrix `n I - Hᵀ H` of the partial Hadamard matrix whose rows are the
all-ones row and the rows of `A`. -/
def residual [DecidableEq ι] (A : α → ι → ℝ) (x y : ι) : ℝ :=
  (if x = y then (Fintype.card ι : ℝ) else 0) - 1 - ∑ a, A a x * A a y

/-- A positive cut representation of the residual distance `(d - Q) / 2`. -/
structure Certificate [DecidableEq ι] (A : α → ι → ℝ) (d : ℕ) (w : β → ℝ)
    (s : β → ι → ℝ) : Prop where
  pos : ∀ l, 0 < w l
  sign : ∀ l, IsSign (s l)
  cuts : ∀ x y, ∑ l, w l * ((1 - s l x * s l y) / 2) = (d - residual A x y) / 2

theorem Certificate.gram [DecidableEq ι] {A : α → ι → ℝ} {d : ℕ} {w : β → ℝ}
    {s : β → ι → ℝ} (h : Certificate A d w s) (x y : ι) :
    ∑ l, w l * (s l x * s l y) = residual A x y + (∑ l, w l - d) := by
  have e : ∑ l, w l * ((1 - s l x * s l y) / 2) =
      (∑ l, w l - ∑ l, w l * (s l x * s l y)) / 2 := by
    rw [← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun l _ => by ring
  have := h.cuts x y
  rw [e] at this
  linarith

/-- A real matrix with `Mᵀ M = n I` and no more rows than columns is square, and its rows
are orthogonal. -/
theorem square_of_gram [DecidableEq ι] [DecidableEq ρ] (M : Matrix ρ ι ℝ) {n : ℝ}
    (n0 : n ≠ 0) (h : Mᵀ * M = n • 1) (le : Fintype.card ρ ≤ Fintype.card ι) :
    Fintype.card ρ = Fintype.card ι ∧ M * Mᵀ = n • 1 := by
  have inj : Function.Injective M.mulVecLin := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have : (Mᵀ * M) *ᵥ v = 0 := by
      rw [← mulVec_mulVec, ← mulVecLin_apply M, hv, mulVec_zero]
    rw [h, smul_mulVec, one_mulVec] at this
    exact (smul_eq_zero.1 this).resolve_left n0
  have ge := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi, Module.finrank_pi] at ge
  have card : Fintype.card ρ = Fintype.card ι := le_antisymm le ge
  refine ⟨card, ?_⟩
  have one : (n⁻¹ • Mᵀ) * M = 1 := by
    rw [Matrix.smul_mul, h, inv_smul_smul₀ n0]
  rw [mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq card.symm), Matrix.mul_smul] at one
  calc M * Mᵀ = n • n⁻¹ • (M * Mᵀ) := (smul_inv_smul₀ n0 _).symm
    _ = n • 1 := by rw [one]

/-- The rows of `A` together with the weighted rows of a certificate. -/
noncomputable def stack (A : α → ι → ℝ) (w : β → ℝ) (s : β → ι → ℝ) :
    Matrix (α ⊕ β) ι ℝ :=
  Matrix.of (Sum.elim A fun l x => √(w l) * s l x)

omit [Fintype ι] in
theorem stack_gram {A : α → ι → ℝ} {w : β → ℝ} {s : β → ι → ℝ} (pos : ∀ l, 0 < w l)
    (x y : ι) : ((stack A w s)ᵀ * stack A w s) x y =
      ∑ a, A a x * A a y + ∑ l, w l * (s l x * s l y) := by
  rw [mul_apply, Fintype.sum_sum_type]
  refine congrArg₂ _ rfl (sum_congr rfl fun l _ => ?_)
  have := Real.mul_self_sqrt (pos l).le
  change √(w l) * s l x * (√(w l) * s l y) = _
  linear_combination (s l x * s l y) * this

/-- **One extra cut.** A certificate with at most `d + 1` cuts and total weight `d + 1`
has exactly `d + 1` cuts, all of weight one, and the rows of `A` together with the sign
vectors of the cuts form a Hadamard matrix. -/
theorem one_extra_cut [DecidableEq ι] [Nonempty ι] {A : α → ι → ℝ} {d : ℕ} {w : β → ℝ}
    {s : β → ι → ℝ} (h : Certificate A d w s)
    (order : Fintype.card α + 1 + d = Fintype.card ι)
    (few : Fintype.card β ≤ d + 1) (mass : ∑ l, w l = d + 1) :
    Fintype.card β = d + 1 ∧ (∀ l, w l = 1) ∧
      (∀ x y, x ≠ y → ∑ a, A a x * A a y + ∑ l, s l x * s l y = 0) ∧
      (∀ l m, l ≠ m → ∑ x, s l x * s m x = 0) ∧ ∀ a l, ∑ x, A a x * s l x = 0 := by
  classical
  have n0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have gram : (stack A w s)ᵀ * stack A w s = (Fintype.card ι : ℝ) • 1 := by
    ext x y
    rw [stack_gram h.pos, h.gram, mass, residual, Matrix.smul_apply, one_apply]
    split_ifs <;> simp <;> ring
  obtain ⟨card, rows⟩ := square_of_gram _ n0 gram (by rw [Fintype.card_sum]; omega)
  rw [Fintype.card_sum] at card
  have entry : ∀ p q, ∑ x, stack A w s p x * stack A w s q x =
      if p = q then (Fintype.card ι : ℝ) else 0 := by
    intro p q
    have := congrFun (congrFun rows p) q
    rw [mul_apply, Matrix.smul_apply, one_apply] at this
    simpa using this
  have weight : ∀ l, w l = 1 := by
    intro l
    have := entry (.inr l) (.inr l)
    rw [ite_eq_left rfl] at this
    have e : ∀ x, stack A w s (.inr l) x * stack A w s (.inr l) x = w l := fun x => by
      change √(w l) * s l x * (√(w l) * s l x) = _
      have q := Real.mul_self_sqrt (h.pos l).le
      rcases h.sign l x with v | v <;> rw [v] <;> linear_combination q
    rw [sum_congr rfl fun x _ => e x, sum_const, card_univ, nsmul_eq_mul] at this
    exact mul_left_cancel₀ n0 (by rw [this, mul_one])
  have plain : ∀ l x, stack A w s (.inr l) x = s l x := fun l x => by
    change √(w l) * s l x = _
    rw [weight, Real.sqrt_one, one_mul]
  refine ⟨by omega, weight, fun x y xy => ?_, fun l m lm => ?_, fun a l => ?_⟩
  · have := h.gram x y
    rw [mass, residual, ite_eq_right xy] at this
    simp only [weight, one_mul] at this
    linarith
  · have := entry (.inr l) (.inr m)
    rw [ite_eq_right (by simpa using lm)] at this
    simpa only [plain] using this
  · have := entry (.inl a) (.inr l)
    rw [ite_eq_right Sum.inl_ne_inr] at this
    simp only [plain] at this
    exact this

/-- In the one-extra-cut situation the all-ones row is a combination of the new rows. -/
theorem ones_expansion [DecidableEq ι] [Nonempty ι] {A : α → ι → ℝ} {d : ℕ} {w : β → ℝ}
    {s : β → ι → ℝ} (h : Certificate A d w s) (rowSum : ∀ a, ∑ x, A a x = 0)
    (mass : ∑ l, w l = d + 1) (weight : ∀ l, w l = 1) (x : ι) :
    ∑ l, (∑ y, s l y) / Fintype.card ι * s l x = 1 := by
  have n0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have each : ∀ y, ∑ l, s l x * s l y =
      (if x = y then (Fintype.card ι : ℝ) else 0) - ∑ a, A a x * A a y := fun y => by
    have := h.gram x y
    rw [mass, residual] at this
    simp only [weight, one_mul] at this
    linarith
  have total : ∑ l, ∑ y, s l x * s l y = Fintype.card ι := by
    rw [sum_comm, sum_congr rfl fun y _ => each y, sum_sub_distrib, sum_comm (γ := ι)]
    simp [← mul_sum, rowSum]
  calc ∑ l, (∑ y, s l y) / Fintype.card ι * s l x
      = (∑ l, ∑ y, s l x * s l y) / Fintype.card ι := by
        rw [sum_div]
        refine sum_congr rfl fun l _ => ?_
        rw [← mul_sum]
        ring
    _ = 1 := by rw [total, div_self n0]

/-- **Exact completion.** A certificate with at most `d` cuts has exactly `d` cuts, all
balanced and of weight one, and their sign vectors complete the partial Hadamard
matrix. -/
theorem exact_completion [DecidableEq ι] [Nonempty ι] {A : α → ι → ℝ} {d : ℕ} {w : β → ℝ}
    {s : β → ι → ℝ} (h : Certificate A d w s) (rowSum : ∀ a, ∑ x, A a x = 0)
    (order : Fintype.card α + 1 + d = Fintype.card ι) (few : Fintype.card β ≤ d) :
    Fintype.card β = d ∧ (∀ l, w l = 1) ∧ (∀ l, ∑ x, s l x = 0) ∧
      (∀ l m, l ≠ m → ∑ x, s l x * s m x = 0) ∧ ∀ a l, ∑ x, A a x * s l x = 0 := by
  classical
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have n0 : n ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set t : ℝ := ∑ l, w l - d with ht
  have cuts : ∀ x y, ∑ a, A a x * A a y + ∑ l, w l * (s l x * s l y) =
      (if x = y then n else 0) - 1 + t := fun x y => by
    rw [h.gram, residual, ← hn, ← ht]
    ring
  -- the total weight is `d`
  have level : t = 0 := by
    have small : ¬Function.Injective (stack A w s).mulVecLin := by
      intro inj
      have := LinearMap.finrank_le_finrank_of_injective inj
      rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_sum] at this
      omega
    rw [injective_iff_map_eq_zero] at small
    push Not at small
    obtain ⟨v, hv, v0⟩ := small
    have zero : ((stack A w s)ᵀ * stack A w s) *ᵥ v = 0 := by
      rw [← mulVec_mulVec, ← mulVecLin_apply (stack A w s), hv, mulVec_zero]
    have each : ∀ x, n * v x + (t - 1) * ∑ y, v y = 0 := by
      intro x
      have := congrFun zero x
      rw [mulVec, dotProduct, Pi.zero_apply] at this
      rw [← this]
      have e : ∀ y, ((stack A w s)ᵀ * stack A w s) x y * v y =
          (if x = y then n * v y else 0) + (t - 1) * v y := fun y => by
        rw [stack_gram h.pos, cuts]
        split_ifs <;> ring
      rw [sum_congr rfl fun y _ => e y, sum_add_distrib, sum_ite_eq, ← mul_sum]
      simp
    have sum : n * t * ∑ y, v y = 0 := by
      have := sum_eq_zero (s := univ) fun x (_ : x ∈ univ) => each x
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, ← hn] at this
      linear_combination this
    rcases mul_eq_zero.1 sum with c | c
    · exact (mul_eq_zero.1 c).resolve_left n0
    · exact absurd (funext fun x => (mul_eq_zero.1 (by simpa [c] using each x)).resolve_left n0)
        v0
  have balanced : ∀ l, ∑ x, s l x = 0 := by
    have total : ∑ l, w l * (∑ x, s l x) ^ 2 = 0 := by
      have e : ∑ l, w l * (∑ x, s l x) ^ 2 =
          ∑ x, ∑ y, ∑ l, w l * (s l x * s l y) := by
        have : ∀ l, w l * (∑ x, s l x) ^ 2 = ∑ x, ∑ y, w l * (s l x * s l y) := fun l => by
          rw [sq, sum_mul_sum, mul_sum]
          exact sum_congr rfl fun x _ => mul_sum _ _ _
        rw [sum_congr rfl fun l _ => this l, sum_comm]
        exact sum_congr rfl fun x _ => sum_comm
      have row : ∀ x, ∑ y, ∑ l, w l * (s l x * s l y) = 0 := by
        intro x
        have each : ∀ y, ∑ l, w l * (s l x * s l y) =
            (if x = y then n else 0) - 1 - ∑ a, A a x * A a y := fun y => by
          have := cuts x y
          rw [level] at this
          linarith
        rw [sum_congr rfl fun y _ => each y, sum_sub_distrib, sum_sub_distrib, sum_ite_eq,
          sum_comm (γ := ι)]
        simp [← mul_sum, rowSum, hn]
      rw [e, sum_eq_zero fun x _ => row x]
    intro l
    have := (sum_eq_zero_iff_of_nonneg fun l _ =>
      mul_nonneg (h.pos l).le (sq_nonneg _)).1 total l (mem_univ l)
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left (h.pos l).ne')
  -- add the all-ones row and apply the one-row count
  let A' : Option α → ι → ℝ := fun a => a.elim (fun _ => 1) A
  have gram : (stack A' w s)ᵀ * stack A' w s = n • 1 := by
    ext x y
    rw [stack_gram h.pos, Fintype.sum_option, Matrix.smul_apply, one_apply]
    have := cuts x y
    rw [level] at this
    simp only [A', Option.elim_none, Option.elim_some, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    linarith
  obtain ⟨card, rows⟩ := square_of_gram _ n0 gram
    (by rw [Fintype.card_sum, Fintype.card_option]; omega)
  rw [Fintype.card_sum, Fintype.card_option] at card
  have entry : ∀ p q, ∑ x, stack A' w s p x * stack A' w s q x =
      if p = q then n else 0 := by
    intro p q
    have := congrFun (congrFun rows p) q
    rw [mul_apply, Matrix.smul_apply, one_apply] at this
    simpa using this
  have weight : ∀ l, w l = 1 := by
    intro l
    have := entry (.inr l) (.inr l)
    rw [ite_eq_left rfl] at this
    have e : ∀ x, stack A' w s (.inr l) x * stack A' w s (.inr l) x = w l := fun x => by
      change √(w l) * s l x * (√(w l) * s l x) = _
      have q := Real.mul_self_sqrt (h.pos l).le
      rcases h.sign l x with v | v <;> rw [v] <;> linear_combination q
    rw [sum_congr rfl fun x _ => e x, sum_const, card_univ, nsmul_eq_mul, ← hn] at this
    exact mul_left_cancel₀ n0 (by rw [this, mul_one])
  have plain : ∀ l x, stack A' w s (.inr l) x = s l x := fun l x => by
    change √(w l) * s l x = _
    rw [weight, Real.sqrt_one, one_mul]
  refine ⟨by omega, weight, balanced, fun l m lm => ?_, fun a l => ?_⟩
  · have := entry (.inr l) (.inr m)
    rw [ite_eq_right (by simpa using lm)] at this
    simpa only [plain] using this
  · have := entry (.inl (some a)) (.inr l)
    rw [ite_eq_right Sum.inl_ne_inr] at this
    simp only [plain] at this
    exact this

/-- **Converse.** A completion by `d` sign rows gives a certificate with unit weights. -/
theorem certificate_of_completion [DecidableEq ι] [DecidableEq α] [DecidableEq β]
    [Nonempty ι] {A : α → ι → ℝ} {d : ℕ} {s : β → ι → ℝ} (rowSign : ∀ a, IsSign (A a))
    (rowSum : ∀ a, ∑ x, A a x = 0) (rowOrtho : ∀ a b, a ≠ b → ∑ x, A a x * A b x = 0)
    (sign : ∀ l, IsSign (s l)) (balanced : ∀ l, ∑ x, s l x = 0)
    (ortho : ∀ l m, l ≠ m → ∑ x, s l x * s m x = 0) (cross : ∀ a l, ∑ x, A a x * s l x = 0)
    (order : Fintype.card α + 1 + d = Fintype.card ι) (card : Fintype.card β = d) :
    Certificate A d (fun _ => 1) s := by
  classical
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have n0 : n ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let M : Matrix (Option α ⊕ β) ι ℝ :=
    Matrix.of (Sum.elim (fun a => a.elim (fun _ => 1) A) s)
  have square : ∀ v : ι → ℝ, IsSign v → ∑ x, v x * v x = n := fun v hv => by
    have : ∀ x, v x * v x = 1 := fun x => by rcases hv x with h | h <;> rw [h] <;> norm_num
    simp [this, hn]
  have rows : M * Mᵀ = n • 1 := by
    ext p q
    rw [mul_apply, Matrix.smul_apply, one_apply]
    simp only [transpose_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rcases p with (_ | a) | l <;> rcases q with (_ | b) | m <;>
      simp only [M, of_apply, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some,
        one_mul, mul_one]
    · simp [hn]
    · simp [rowSum]
    · simp [balanced]
    · simp [rowSum]
    · by_cases ab : a = b
      · subst ab; simp [square _ (rowSign a)]
      · simp [ab, rowOrtho a b ab]
    · simp [cross]
    · simp [balanced]
    · simp [mul_comm (s l _), cross]
    · by_cases lm : l = m
      · subst lm; simp [square _ (sign l)]
      · simp [lm, ortho l m lm]
  have size : Fintype.card (Option α ⊕ β) = Fintype.card ι := by
    rw [Fintype.card_sum, Fintype.card_option]; omega
  have columns : Mᵀ * M = n • 1 := by
    have one : M * (n⁻¹ • Mᵀ) = 1 := by
      rw [Matrix.mul_smul, rows, inv_smul_smul₀ n0]
    rw [mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq size), Matrix.smul_mul] at one
    calc Mᵀ * M = n • n⁻¹ • (Mᵀ * M) := (smul_inv_smul₀ n0 _).symm
      _ = n • 1 := by rw [one]
  refine ⟨fun _ => one_pos, sign, fun x y => ?_⟩
  have := congrFun (congrFun columns x) y
  rw [mul_apply, Matrix.smul_apply, one_apply, Fintype.sum_sum_type, Fintype.sum_option] at this
  simp only [M, transpose_apply, of_apply, Sum.elim_inl, Sum.elim_inr, Option.elim_none,
    Option.elim_some, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
  simp only [one_mul]
  rw [← sum_div, sum_sub_distrib, sum_const, card_univ, card, residual, ← hn, nsmul_eq_mul,
    mul_one]
  linarith

/-! ### The four-row repair -/

theorem square_pairs (a b c d u v w t : ℝ) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
    (hw : w = 1 ∨ w = -1) (ht : t = 1 ∨ t = -1) :
    (a * b * (u * v) + a * c * (u * w) + a * d * (u * t) + b * c * (v * w) +
        b * d * (v * t) + c * d * (w * t)) ^ 2 =
      (a * b) ^ 2 + (a * c) ^ 2 + (a * d) ^ 2 + (b * c) ^ 2 + (b * d) ^ 2 + (c * d) ^ 2 +
        6 * (a * b * c * d) * (u * v * w * t) +
        (2 * a ^ 2 * b * c) * (v * w) + (2 * a ^ 2 * b * d) * (v * t) +
        (2 * a ^ 2 * c * d) * (w * t) + (2 * b ^ 2 * a * c) * (u * w) +
        (2 * b ^ 2 * a * d) * (u * t) + (2 * b ^ 2 * c * d) * (w * t) +
        (2 * c ^ 2 * a * b) * (u * v) + (2 * c ^ 2 * a * d) * (u * t) +
        (2 * c ^ 2 * b * d) * (v * t) + (2 * d ^ 2 * a * b) * (u * v) +
        (2 * d ^ 2 * a * c) * (u * w) + (2 * d ^ 2 * b * c) * (v * w) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    rcases ht with rfl | rfl <;> ring

/-- **Short expansions of the all-ones row.** If the all-ones vector is a combination of at
most four orthogonal sign vectors, then either one coefficient has absolute value one and
the others vanish, or all four have absolute value one half. -/
theorem short_expansion [Nonempty ι] (s : Fin 4 → ι → ℝ) (a : Fin 4 → ℝ)
    (sign : ∀ i, IsSign (s i)) (ortho : ∀ i j, i ≠ j → ∑ x, s i x * s j x = 0)
    (ones : ∀ x, ∑ i, a i * s i x = 1) :
    (∃ i, |a i| = 1 ∧ ∀ j ≠ i, a j = 0) ∨ ∀ i, |a i| = 1 / 2 := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have n0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have sq1 : ∀ i x, s i x ^ 2 = 1 := fun i x => by
    rcases sign i x with h | h <;> rw [h] <;> norm_num
  have expand : ∀ x, ∑ i, a i * s i x =
      a 0 * s 0 x + a 1 * s 1 x + a 2 * s 2 x + a 3 * s 3 x := fun x => by
    rw [Fin.sum_univ_four]
  have o : ∀ i j, i ≠ j → ∑ x, s i x * s j x = 0 := ortho
  -- the squares of the coefficients add to one
  have unit : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 = 1 := by
    have e : ∀ x, (1 : ℝ) = (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2) +
        (2 * a 0 * a 1) * (s 0 x * s 1 x) + (2 * a 0 * a 2) * (s 0 x * s 2 x) +
        (2 * a 0 * a 3) * (s 0 x * s 3 x) + (2 * a 1 * a 2) * (s 1 x * s 2 x) +
        (2 * a 1 * a 3) * (s 1 x * s 3 x) + (2 * a 2 * a 3) * (s 2 x * s 3 x) := fun x => by
      have h := ones x
      rw [expand] at h
      linear_combination (-(a 0 * s 0 x + a 1 * s 1 x + a 2 * s 2 x + a 3 * s 3 x) - 1) * h +
        a 0 ^ 2 * sq1 0 x + a 1 ^ 2 * sq1 1 x + a 2 ^ 2 * sq1 2 x + a 3 ^ 2 * sq1 3 x
    have := sum_congr rfl fun x (_ : x ∈ univ) => e x
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one, ← hn,
      o 0 1 (by decide), o 0 2 (by decide), o 0 3 (by decide), o 1 2 (by decide),
      o 1 3 (by decide), o 2 3 (by decide), mul_zero, add_zero] at this
    exact mul_left_cancel₀ n0.ne' (by linear_combination -this)
  obtain ⟨p, hp⟩ : ∃ p, p = a 0 * a 1 * a 2 * a 3 := ⟨_, rfl⟩
  obtain ⟨e4, he⟩ : ∃ e, e = ∑ x, s 0 x * s 1 x * s 2 x * s 3 x := ⟨_, rfl⟩
  -- the sum of the pairwise terms vanishes at every coordinate
  have pairs : ∀ x, a 0 * a 1 * (s 0 x * s 1 x) + a 0 * a 2 * (s 0 x * s 2 x) +
      a 0 * a 3 * (s 0 x * s 3 x) + a 1 * a 2 * (s 1 x * s 2 x) +
      a 1 * a 3 * (s 1 x * s 3 x) + a 2 * a 3 * (s 2 x * s 3 x) = 0 := fun x => by
    have h := ones x
    rw [expand] at h
    linear_combination ((a 0 * s 0 x + a 1 * s 1 x + a 2 * s 2 x + a 3 * s 3 x + 1) / 2) * h -
      (a 0 ^ 2 / 2) * sq1 0 x - (a 1 ^ 2 / 2) * sq1 1 x - (a 2 ^ 2 / 2) * sq1 2 x -
      (a 3 ^ 2 / 2) * sq1 3 x - (1 / 2) * unit
  obtain ⟨S2, hS⟩ : ∃ S, S = (a 0 * a 1) ^ 2 + (a 0 * a 2) ^ 2 + (a 0 * a 3) ^ 2 +
      (a 1 * a 2) ^ 2 + (a 1 * a 3) ^ 2 + (a 2 * a 3) ^ 2 := ⟨_, rfl⟩
  have average : n * S2 + 6 * p * e4 = 0 := by
    have e : ∀ x, ((0 : ℝ)) ^ 2 = S2 + 6 * p * (s 0 x * s 1 x * s 2 x * s 3 x) +
        (2 * a 0 ^ 2 * a 1 * a 2) * (s 1 x * s 2 x) +
        (2 * a 0 ^ 2 * a 1 * a 3) * (s 1 x * s 3 x) +
        (2 * a 0 ^ 2 * a 2 * a 3) * (s 2 x * s 3 x) +
        (2 * a 1 ^ 2 * a 0 * a 2) * (s 0 x * s 2 x) +
        (2 * a 1 ^ 2 * a 0 * a 3) * (s 0 x * s 3 x) +
        (2 * a 1 ^ 2 * a 2 * a 3) * (s 2 x * s 3 x) +
        (2 * a 2 ^ 2 * a 0 * a 1) * (s 0 x * s 1 x) +
        (2 * a 2 ^ 2 * a 0 * a 3) * (s 0 x * s 3 x) +
        (2 * a 2 ^ 2 * a 1 * a 3) * (s 1 x * s 3 x) +
        (2 * a 3 ^ 2 * a 0 * a 1) * (s 0 x * s 1 x) +
        (2 * a 3 ^ 2 * a 0 * a 2) * (s 0 x * s 2 x) +
        (2 * a 3 ^ 2 * a 1 * a 2) * (s 1 x * s 2 x) := fun x => by
      have z := square_pairs (a 0) (a 1) (a 2) (a 3) _ _ _ _ (sign 0 x) (sign 1 x)
        (sign 2 x) (sign 3 x)
      rw [pairs x] at z
      rw [hS, hp]
      linear_combination z
    have := sum_congr rfl fun x (_ : x ∈ univ) => e x
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_zero, ← hn,
      ← he, o 0 1 (by decide), o 0 2 (by decide), o 0 3 (by decide), o 1 2 (by decide),
      o 1 3 (by decide), o 2 3 (by decide), add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at this
    exact this.symm
  have bound : |e4| ≤ n := by
    rw [he]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    have : ∀ x, |s 0 x * s 1 x * s 2 x * s 3 x| = 1 := fun x => by
      have : ∀ i, |s i x| = 1 := fun i => by
        rcases sign i x with h | h <;> rw [h] <;> simp
      simp [abs_mul, this]
    simp [this, hn]
  have upper : S2 ≤ 6 * |p| := by
    refine le_of_mul_le_mul_left ?_ n0
    have : -(6 * p * e4) ≤ 6 * |p| * n := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      exact mul_le_mul_of_nonneg_left bound (by positivity)
    linear_combination this + average
  have amgm : ∀ u v : ℝ, 2 * |u * v| + (|u| - |v|) ^ 2 = u ^ 2 + v ^ 2 := fun u v => by
    rw [abs_mul]
    linear_combination sq_abs u + sq_abs v
  have h1 := amgm (a 0 * a 1) (a 2 * a 3)
  have h2 := amgm (a 0 * a 2) (a 1 * a 3)
  have h3 := amgm (a 0 * a 3) (a 1 * a 2)
  rw [show a 0 * a 1 * (a 2 * a 3) = p by rw [hp]; ring] at h1
  rw [show a 0 * a 2 * (a 1 * a 3) = p by rw [hp]; ring] at h2
  rw [show a 0 * a 3 * (a 1 * a 2) = p by rw [hp]; ring] at h3
  have gaps : (|a 0 * a 1| - |a 2 * a 3|) ^ 2 + (|a 0 * a 2| - |a 1 * a 3|) ^ 2 +
      (|a 0 * a 3| - |a 1 * a 2|) ^ 2 ≤ 0 := by
    rw [hS] at upper
    linarith
  have z : ∀ u v w : ℝ, u ^ 2 + v ^ 2 + w ^ 2 ≤ 0 → u = 0 ∧ v = 0 ∧ w = 0 := by
    intro u v w h
    have := sq_nonneg u
    have := sq_nonneg v
    have := sq_nonneg w
    refine ⟨?_, ?_, ?_⟩ <;> exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  obtain ⟨g1, g2, g3⟩ := z _ _ _ gaps
  rw [sub_eq_zero] at g1 g2 g3
  by_cases none : ∃ i, a i = 0
  · left
    have p0 : p = 0 := by
      obtain ⟨i, hi⟩ := none
      rw [hp]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi <;> simp [hi]
    have flat : ∀ u v : ℝ, |u| = |v| → 2 * |p| + (|u| - |v|) ^ 2 = u ^ 2 + v ^ 2 →
        u = 0 ∧ v = 0 := by
      intro u v e h
      rw [p0, abs_zero, e, sub_self] at h
      have := sq_nonneg u
      have := sq_nonneg v
      exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith),
        pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩
    obtain ⟨c01, c23⟩ := flat _ _ g1 h1
    obtain ⟨c02, c13⟩ := flat _ _ g2 h2
    obtain ⟨c03, c12⟩ := flat _ _ g3 h3
    have apart : ∀ i j, i ≠ j → a i * a j = 0 := by
      intro i j ij
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd rfl ij
          | assumption
          | rwa [mul_comm]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra all
      push Not at all
      simp [all] at unit
    have rest : ∀ j ≠ i, a j = 0 := fun j ji => (mul_eq_zero.1 (apart j i ji)).resolve_right hi
    refine ⟨i, ?_, rest⟩
    have : ∑ j, a j ^ 2 = 1 := by rw [Fin.sum_univ_four]; exact unit
    rw [sum_eq_single i (fun j _ ji => by simp [rest j ji]) (by simp)] at this
    rcases sq_eq_one_iff.1 this with h | h <;> simp [h]
  · right
    push Not at none
    have pos : ∀ i, 0 < |a i| := fun i => abs_pos.2 (none i)
    simp only [abs_mul] at g1 g2 g3
    have eq : ∀ u v w t : ℝ, 0 < u → 0 < v → 0 < w → 0 < t → u * v = w * t → u * w = v * t →
        v = w := by
      intro u v w t hu hv hw ht e f
      have : (v - w) * (u + t) = 0 := by linear_combination e - f
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    have e12 : |a 1| = |a 2| := eq _ _ _ _ (pos 0) (pos 1) (pos 2) (pos 3) g1 g2
    have e13 : |a 1| = |a 3| := by
      refine eq _ _ _ _ (pos 0) (pos 1) (pos 3) (pos 2) ?_ ?_
      · rw [g1, mul_comm]
      · rw [g3]
    have e01 : |a 0| = |a 1| := by
      rw [← e12, ← e13] at g1
      exact mul_right_cancel₀ (pos 1).ne' g1
    have all : ∀ i, |a i| = |a 0| := by
      intro i
      fin_cases i
      · rfl
      · exact e01.symm
      · exact (e01.trans e12).symm
      · exact (e01.trans e13).symm
    have quarter : ∀ i, a i ^ 2 = a 0 ^ 2 := fun i => by
      rw [← sq_abs, all, sq_abs]
    rw [quarter 1, quarter 2, quarter 3] at unit
    have half : |a 0| = 1 / 2 := by
      have : |a 0| ^ 2 = (1 / 2) ^ 2 := by rw [sq_abs]; linarith
      exact (sq_eq_sq₀ (abs_nonneg _) (by norm_num)).1 this
    exact fun i => (all i).trans half

/-- The orthogonal matrix of the repair. -/
noncomputable def turn (t : Fin 4 → ι → ℝ) : Fin 4 → ι → ℝ :=
  ![fun x => (t 0 x + t 1 x + t 2 x + t 3 x) / 2,
    fun x => (t 0 x + t 1 x - t 2 x - t 3 x) / 2,
    fun x => (t 0 x - t 1 x + t 2 x - t 3 x) / 2,
    fun x => (t 0 x - t 1 x - t 2 x + t 3 x) / 2]

omit [Fintype ι] in
/-- **The repair.** Four sign vectors whose sum is twice the all-ones vector turn into
four sign vectors, one of them all-ones, with the same Gram matrix of columns. -/
theorem turn_spec (t : Fin 4 → ι → ℝ) (sign : ∀ i, IsSign (t i))
    (two : ∀ x, t 0 x + t 1 x + t 2 x + t 3 x = 2) :
    (∀ i, IsSign (turn t i)) ∧ (∀ x, turn t 0 x = 1) ∧
      ∀ x y, ∑ i, turn t i x * turn t i y = ∑ i, t i x * t i y := by
  have one : ∀ x, turn t 0 x = 1 := fun x => by
    change (t 0 x + t 1 x + t 2 x + t 3 x) / 2 = 1
    rw [two]
    norm_num
  refine ⟨fun i x => ?_, one, fun x y => ?_⟩
  · have h := two x
    rcases sign 0 x with h0 | h0 <;> rcases sign 1 x with h1 | h1 <;>
      rcases sign 2 x with h2 | h2 <;> rcases sign 3 x with h3 | h3 <;>
      rw [h0, h1, h2, h3] at h <;>
      first
        | (exfalso; norm_num at h; done)
        | (fin_cases i <;> simp [turn, h0, h1, h2, h3] <;> norm_num)
  · simp only [Fin.sum_univ_four, turn, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring

end HadamardCuts
