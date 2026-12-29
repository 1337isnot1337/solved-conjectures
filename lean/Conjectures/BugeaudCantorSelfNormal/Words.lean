import Conjectures.PisotRajchmanNormality.FullWords
import Mathlib.Data.List.Lex

/-!
# Greedy words

The first `n` greedy digits of a point as a list, the value of a list, and monotonicity of the
digits in the lexicographic order, jointly in the base and in the starting point.
-/

open PisotRajchmanNormality

namespace BugeaudCantorSelfNormal

/-- The first `n` greedy digits of `x` in base `b`. -/
noncomputable def digs (b : ℝ) : ℕ → ℝ → List ℕ
  | 0, _ => []
  | n + 1, x => ⌊b * x⌋₊ :: digs b n (greedy b x)

/-- The value `∑ w_j b^{-j}` of a word, the first letter having weight `b⁻¹`. -/
noncomputable def val (b : ℝ) : List ℕ → ℝ
  | [] => 0
  | a :: w => b⁻¹ * (a + val b w)

@[simp] lemma length_digs (b : ℝ) (n : ℕ) (x : ℝ) : (digs b n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [digs, ih]

lemma digs_add (b : ℝ) (n m : ℕ) (x : ℝ) :
    digs b (n + m) x = digs b n x ++ digs b m ((greedy b)^[n] x) := by
  induction n generalizing x with
  | zero => simp [digs]
  | succ n ih => rw [Nat.succ_add, digs, ih, digs, Function.iterate_succ_apply]; rfl

lemma nfloor_add_greedy {b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) :
    (⌊b * x⌋₊ : ℝ) + greedy b x = b * x := by
  have h := floor_add_greedy b x
  rwa [← natCast_floor_eq_intCast_floor (by positivity)] at h

lemma val_nonneg {b : ℝ} (hb : 0 ≤ b) (w : List ℕ) : 0 ≤ val b w := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih => rw [val]; positivity

/-- The greedy digits are lexicographically monotone in the base and in the point. -/
lemma digs_mono {b b' : ℝ} (hb : 0 ≤ b) (hbb : b ≤ b') (n : ℕ) :
    ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → digs b n x ≤ digs b' n y := by
  induction n with
  | zero => intro x y _ _; exact le_rfl
  | succ n ih =>
    intro x y hx hxy
    have h1 : b * x ≤ b' * y := mul_le_mul hbb hxy hx (hb.trans hbb)
    rw [digs, digs]
    rcases (Nat.floor_mono h1).lt_or_eq with h | h
    · exact (List.cons_lt_cons_iff.2 (Or.inl h)).le
    · have h2 := nfloor_add_greedy hb hx
      have h3 := nfloor_add_greedy (hb.trans hbb) (hx.trans hxy)
      have h4 := ih (greedy_nonneg b x) (y := greedy b' y) (by rw [h] at h2; linarith)
      rw [h]
      rcases h4.lt_or_eq with h5 | h5
      · exact (List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, h5⟩)).le
      · rw [h5]

section

variable {b : ℝ} (hb : 1 < b)
include hb

lemma val_digs (n : ℕ) : ∀ {x : ℝ}, 0 ≤ x →
    val b (digs b n x) = x - (b⁻¹) ^ n * (greedy b)^[n] x := by
  have hb0 : 0 < b := by linarith
  induction n with
  | zero => intro x _; simp [digs, val]
  | succ n ih =>
    intro x hx
    have h := nfloor_add_greedy hb0.le hx
    rw [digs, val, ih (greedy_nonneg b x), Function.iterate_succ_apply, pow_succ]
    have : (⌊b * x⌋₊ : ℝ) = b * x - greedy b x := by linarith
    rw [this]; field_simp; ring

lemma val_digs_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : val b (digs b n x) ≤ x := by
  rw [val_digs hb n hx.1]
  have := (iterate_greedy_mem b hx n).1
  have : 0 ≤ (b⁻¹) ^ n * (greedy b)^[n] x := by positivity
  linarith

/-- The left end point of a cylinder has the digits of the cylinder, and its later orbit. -/
lemma digs_val (n : ℕ) : ∀ {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 →
    digs b n (val b (digs b n x)) = digs b n x := by
  have hb0 : 0 < b := by linarith
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hx
    have hT : greedy b x ∈ Set.Ico (0 : ℝ) 1 := ⟨greedy_nonneg _ _, greedy_lt_one _ _⟩
    set y := val b (digs b n (greedy b x)) with hy
    have hy1 : y ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨val_nonneg hb0.le _, (val_digs_le hb n ⟨hT.1, hT.2.le⟩).trans_lt hT.2⟩
    have e : val b (digs b (n + 1) x) = b⁻¹ * (⌊b * x⌋₊ + y) := rfl
    rw [e, digs, greedy_digit hb _ hy1, mul_inv_cancel_left₀ hb0.ne', add_comm,
      Nat.floor_add_natCast hy1.1, Nat.floor_eq_zero.2 hy1.2, zero_add, hy, ih ⟨hT.1, hT.2.le⟩]
    rfl

/-- On a cylinder the iterate is affine with slope `b ^ n`. -/
lemma iterate_sub {n : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : digs b n x = digs b n y) :
    (greedy b)^[n] x - (greedy b)^[n] y = b ^ n * (x - y) := by
  have h1 := val_digs hb n hx
  rw [h, val_digs hb n hy] at h1
  have h2 : b ^ n * (b⁻¹) ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
  have h3 : b ^ n * (x - y) = (b ^ n * (b⁻¹) ^ n) * ((greedy b)^[n] x - (greedy b)^[n] y) := by
    linear_combination -(b ^ n) * h1
  rw [h3, h2, one_mul]

/-- Points between two points of a cylinder belong to it. -/
lemma digs_eq_of_between {n : ℕ} {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (h : digs b n x = digs b n z) : digs b n y = digs b n z :=
  le_antisymm (digs_mono (by linarith) le_rfl n (hx.trans hxy) hyz)
    (h ▸ digs_mono (by linarith) le_rfl n hx hxy)

end

lemma digs_congr {b b' : ℝ} (n : ℕ) : ∀ {x y : ℝ},
    (∀ i < n, ⌊b * (greedy b)^[i] x⌋₊ = ⌊b' * (greedy b')^[i] y⌋₊) → digs b n x = digs b' n y := by
  induction n with
  | zero => intro x y _; rfl
  | succ n ih =>
    intro x y h
    rw [digs, digs]
    have h0 : ⌊b * x⌋₊ = ⌊b' * y⌋₊ := h 0 n.succ_pos
    rw [h0, ih fun i hi => by simpa only [Function.iterate_succ_apply] using h (i + 1) (by omega)]

end BugeaudCantorSelfNormal
