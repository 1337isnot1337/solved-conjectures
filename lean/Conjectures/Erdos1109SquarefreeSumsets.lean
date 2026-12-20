import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset Real

set_option linter.unusedSectionVars false

namespace Erdos1109SquarefreeSumsets

section Stability

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `bhat μ t = ∑ₓ √(μ x · μ (x + t))`. -/
noncomputable def bhat (μ : G → ℝ) (t : G) : ℝ := ∑ x, √(μ x * μ (x + t))

/-- `shiftDist μ t = ∑ₓ |μ x - μ (x + t)|`, twice the total variation distance between `μ` and
its translate by `t`. -/
noncomputable def shiftDist (μ : G → ℝ) (t : G) : ℝ := ∑ x, |μ x - μ (x + t)|

variable (G) in
/-- The compatible quadruples `a + b = c + d` in `G`. -/
def quadT : Finset (G × G × G × G) :=
  univ.filter (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2)

lemma sum_shift (f : G → ℝ) (t : G) : ∑ x, f (x + t) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

lemma sum_quadT_param1 (F : G × G × G × G → ℝ) :
    ∑ q ∈ quadT G, F q = ∑ b, ∑ c, ∑ d, F (c + d - b, b, c, d) := by
  rw [quadT, Finset.sum_filter]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  have : ∀ a : G, (a + b = c + d) ↔ a = c + d - b := fun a => eq_sub_iff_add_eq.symm
  simp only [this]
  simp

lemma sum_quadT_param2 (F : G × G × G × G → ℝ) :
    ∑ q ∈ quadT G, F q = ∑ a, ∑ c, ∑ d, F (a, c + d - a, c, d) := by
  rw [quadT, Finset.sum_filter]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  have : ∀ b : G, (a + b = c + d) ↔ b = c + d - a := fun b => by
    constructor
    · intro h; rw [← h]; abel
    · intro h; rw [h]; abel
  simp only [this]
  simp

lemma amgm4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a * b * c * d) ^ ((3 : ℝ) / 4) ≤ (b * d * √(a * c) + a * c * √(b * d)) / 2 := by
  set X := √(a * c) with hXdef
  set Y := √(b * d) with hYdef
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hX : X ^ 2 = a * c := Real.sq_sqrt (mul_nonneg ha hc)
  have hY : Y ^ 2 = b * d := Real.sq_sqrt (mul_nonneg hb hd)
  set z := X * Y with hz
  have hz0 : 0 ≤ z := mul_nonneg hX0 hY0
  have habcd : a * b * c * d = z ^ 2 := by
    rw [hz, mul_pow, hX, hY]; ring
  have hpow : (z ^ 2) ^ ((3 : ℝ) / 4) = z * √z := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz0, Real.sqrt_eq_rpow]
    rw [show ((2 : ℕ) : ℝ) * (3 / 4) = 1 + 1 / 2 by norm_num]
    rw [Real.rpow_add' hz0 (by norm_num), Real.rpow_one]
  rw [habcd, hpow, ← hX, ← hY]
  have hsq : √z ≤ (X + Y) / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg (X - Y)]
  have : z * √z ≤ z * ((X + Y) / 2) := mul_le_mul_of_nonneg_left hsq hz0
  calc z * √z ≤ z * ((X + Y) / 2) := this
    _ = (Y ^ 2 * X + X ^ 2 * Y) / 2 := by rw [hz]; ring

variable {μ : G → ℝ}

lemma stepA (h0 : ∀ x, 0 ≤ μ x) :
    ∑ q ∈ quadT G, (μ q.1 * μ q.2.1 * μ q.2.2.1 * μ q.2.2.2) ^ ((3 : ℝ) / 4) ≤
      ∑ x, ∑ y, μ x * μ y * bhat μ (y - x) := by
  have key : ∀ q ∈ quadT G, (μ q.1 * μ q.2.1 * μ q.2.2.1 * μ q.2.2.2) ^ ((3 : ℝ) / 4) ≤
      (μ q.2.1 * μ q.2.2.2 * √(μ q.1 * μ q.2.2.1) + μ q.1 * μ q.2.2.1 * √(μ q.2.1 * μ q.2.2.2))
        / 2 := fun q _ => amgm4 (h0 _) (h0 _) (h0 _) (h0 _)
  refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have e1 : ∑ q ∈ quadT G, μ q.2.1 * μ q.2.2.2 * √(μ q.1 * μ q.2.2.1) =
      ∑ x, ∑ y, μ x * μ y * bhat μ (y - x) := by
    rw [sum_quadT_param1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [bhat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only
    rw [show c + d - b = c + (d - b) by abel, mul_comm (μ (c + (d - b)))]
  have e2 : ∑ q ∈ quadT G, μ q.1 * μ q.2.2.1 * √(μ q.2.1 * μ q.2.2.2) =
      ∑ x, ∑ y, μ x * μ y * bhat μ (y - x) := by
    rw [sum_quadT_param2]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [bhat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only
    rw [show c + d - a = d + (c - a) by abel, mul_comm (μ (d + (c - a)))]
  rw [e1, e2]; ring

lemma sum_shift_mu (h1 : ∑ x, μ x = 1) (t : G) : ∑ x, μ (x + t) = 1 := by
  rw [sum_shift (fun x => μ x) t, h1]

lemma bhat_le_one (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) (t : G) : bhat μ t ≤ 1 := by
  have : ∀ x, √(μ x * μ (x + t)) ≤ (μ x + μ (x + t)) / 2 := by
    intro x
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith [h0 x, h0 (x + t)], ?_⟩
    nlinarith [sq_nonneg (μ x - μ (x + t))]
  calc bhat μ t ≤ ∑ x, (μ x + μ (x + t)) / 2 := Finset.sum_le_sum fun x _ => this x
    _ = 1 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, h1, sum_shift_mu h1]; norm_num

lemma shiftDist_sq (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) (t : G) :
    shiftDist μ t ^ 2 ≤ 8 * (1 - bhat μ t) := by
  set f : G → ℝ := fun x => |√(μ x) - √(μ (x + t))|
  set g : G → ℝ := fun x => √(μ x) + √(μ (x + t))
  have hfg : shiftDist μ t = ∑ x, f x * g x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx := Real.sq_sqrt (h0 x)
    have hxt := Real.sq_sqrt (h0 (x + t))
    simp only [f, g]
    have hg : 0 ≤ √(μ x) + √(μ (x + t)) := by positivity
    rw [← abs_of_nonneg hg, ← abs_mul]
    congr 1
    nlinarith
  have hB : ∀ x, √(μ x * μ (x + t)) = √(μ x) * √(μ (x + t)) := fun x =>
    Real.sqrt_mul (h0 x) _
  have hf2 : ∑ x, f x ^ 2 = 2 - 2 * bhat μ t := by
    have : ∀ x, f x ^ 2 = μ x + μ (x + t) - 2 * √(μ x * μ (x + t)) := by
      intro x
      simp only [f]
      rw [sq_abs, hB, sub_sq, Real.sq_sqrt (h0 x), Real.sq_sqrt (h0 (x + t))]; ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, sum_shift_mu h1,
      bhat, ← Finset.mul_sum]
    ring
  have hg2 : ∑ x, g x ^ 2 = 2 + 2 * bhat μ t := by
    have : ∀ x, g x ^ 2 = μ x + μ (x + t) + 2 * √(μ x * μ (x + t)) := by
      intro x
      simp only [g]
      rw [hB, add_sq, Real.sq_sqrt (h0 x), Real.sq_sqrt (h0 (x + t))]; ring
    simp only [this, Finset.sum_add_distrib, h1, sum_shift_mu h1, bhat, ← Finset.mul_sum]
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ f g
  rw [← hfg, hf2, hg2] at hcs
  have hb1 := bhat_le_one h0 h1 t
  have hf0 : 0 ≤ 2 - 2 * bhat μ t := by
    rw [← hf2]; exact Finset.sum_nonneg fun x _ => sq_nonneg _
  nlinarith

lemma shiftDist_zero : shiftDist μ 0 = 0 := by simp [shiftDist]

lemma shiftDist_neg (t : G) : shiftDist μ (-t) = shiftDist μ t := by
  rw [shiftDist, ← sum_shift (fun x => |μ x - μ (x + -t)|) t, shiftDist]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [add_neg_cancel_right]
  exact abs_sub_comm _ _

lemma shiftDist_add (s t : G) : shiftDist μ (s + t) ≤ shiftDist μ s + shiftDist μ t := by
  have h2 : shiftDist μ t = ∑ x, |μ (x + s) - μ (x + s + t)| := by
    rw [shiftDist, ← sum_shift (fun x => |μ x - μ (x + t)|) s]
  rw [h2, shiftDist, shiftDist, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← add_assoc]
  exact abs_sub_le _ _ _

lemma shiftDist_nonneg (t : G) : 0 ≤ shiftDist μ t :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The constant `η = 1/20000` of the stability inequality. -/
noncomputable def eta : ℝ := 1 / 20000

/-- Markov step: if the inequality fails, there is a centre `d0` around which most mass lies. -/
lemma exists_center (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (hK : 1 - eta < ∑ x, ∑ y, μ x * μ y * bhat μ (y - x)) :
    ∃ d0 : G, 99 / 100 < ∑ y, if shiftDist μ (y - d0) ≤ 1 / 5 then μ y else 0 := by
  set bad : G → ℝ := fun x => ∑ y, if 1 / 5 < shiftDist μ (y - x) then μ y else 0
  have hbad : ∑ x, μ x * bad x < 1 / 100 := by
    have step : ∀ x y, (if 1 / 5 < shiftDist μ (y - x) then μ y else 0) ≤
        μ y * (200 * (1 - bhat μ (y - x))) := by
      intro x y
      have hsq := shiftDist_sq h0 h1 (y - x)
      split_ifs with h
      · have : 1 ≤ 25 * shiftDist μ (y - x) ^ 2 := by nlinarith
        nlinarith [h0 y]
      · have := bhat_le_one h0 h1 (y - x)
        nlinarith [h0 y]
    calc ∑ x, μ x * bad x ≤ ∑ x, ∑ y, μ x * (μ y * (200 * (1 - bhat μ (y - x)))) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => step x y) (h0 x)
      _ = 200 * ((∑ x, μ x) * (∑ y, μ y) - ∑ x, ∑ y, μ x * μ y * bhat μ (y - x)) := by
          rw [Finset.sum_mul_sum, mul_sub, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          ring
      _ < 1 / 100 := by rw [h1]; unfold eta at hK; linarith
  have : ∃ x, bad x < 1 / 100 := by
    by_contra hne
    push Not at hne
    have : ∑ x, μ x * (1 / 100) ≤ ∑ x, μ x * bad x :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hne x) (h0 x)
    rw [← Finset.sum_mul, h1] at this
    linarith
  obtain ⟨d0, hd0⟩ := this
  refine ⟨d0, ?_⟩
  have hsplit : ∑ y, μ y = (∑ y, if shiftDist μ (y - d0) ≤ 1 / 5 then μ y else 0) + bad d0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : shiftDist μ (y - d0) ≤ 1 / 5
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero]
    · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), zero_add]
  linarith

/-- Translation step: a translate of a heavy set by a short shift meets the set. -/
lemma exists_translate (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) (P : G → Prop) [DecidablePred P]
    (hP : 99 / 100 < ∑ y, if P y then μ y else 0) (t : G) (ht : shiftDist μ t ≤ 4 / 5) :
    ∃ y, P y ∧ P (y + t) := by
  by_contra hne
  push Not at hne
  have hlow : (∑ y, if P y then μ y else 0) - shiftDist μ t ≤
      ∑ y, if P y then μ (y + t) else 0 := by
    rw [shiftDist, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs
    · linarith [le_abs_self (μ y - μ (y + t))]
    · linarith [abs_nonneg (μ y - μ (y + t))]
  have hshift : (∑ y, if P y then μ (y + t) else 0) = ∑ z, if P (z + -t) then μ z else 0 := by
    rw [← sum_shift (fun y => if P y then μ (y + t) else 0) (-t)]
    simp
  have hup : (∑ z, if P z then μ z else 0) + (∑ z, if P (z + -t) then μ z else 0) ≤ 1 := by
    rw [← h1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hz : P z
    · have : ¬ P (z + -t) := fun h => hne _ h (by simpa using hz)
      simp [hz, this]
    · split_ifs <;> linarith [h0 z]
  linarith

/-- The "doubled short shifts" `2S`, where `S = {t : shiftDist μ t ≤ 1/5}`. -/
def in2S (μ : G → ℝ) (h : G) : Prop :=
  ∃ s₁ s₂, shiftDist μ s₁ ≤ 1 / 5 ∧ shiftDist μ s₂ ≤ 1 / 5 ∧ s₁ + s₂ = h

lemma in2S_zero : in2S μ 0 := ⟨0, 0, by simp [shiftDist_zero], by simp [shiftDist_zero], by simp⟩

lemma in2S_shiftDist {h : G} (hh : in2S μ h) : shiftDist μ h ≤ 2 / 5 := by
  obtain ⟨s₁, s₂, h1, h2, rfl⟩ := hh
  linarith [shiftDist_add (μ := μ) s₁ s₂]

lemma in2S_add (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) (d0 : G)
    (hd0 : 99 / 100 < ∑ y, if shiftDist μ (y - d0) ≤ 1 / 5 then μ y else 0)
    {a b : G} (ha : in2S μ a) (hb : in2S μ b) : in2S μ (a + b) := by
  have hab : shiftDist μ (a + b) ≤ 4 / 5 := by
    linarith [shiftDist_add (μ := μ) a b, in2S_shiftDist ha, in2S_shiftDist hb]
  obtain ⟨y, hy1, hy2⟩ := exists_translate h0 h1 (fun y => shiftDist μ (y - d0) ≤ 1 / 5) hd0
    (a + b) hab
  refine ⟨y + (a + b) - d0, d0 - y, hy2, ?_, by abel⟩
  rw [show d0 - y = -(y - d0) by abel, shiftDist_neg]
  exact hy1

/-- Averaging the translates: distance to the uniform distribution. -/
lemma uniform_bound (h1 : ∑ x, μ x = 1) :
    ∑ x, |μ x - 1 / (Fintype.card G : ℝ)| ≤
      (1 / (Fintype.card G : ℝ)) * ∑ t, shiftDist μ t := by
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have key : ∀ x, μ x - 1 / (Fintype.card G : ℝ) =
      (1 / (Fintype.card G : ℝ)) * ∑ t, (μ x - μ (x + t)) := by
    intro x
    rw [Finset.sum_sub_distrib]
    have : ∑ t, μ (x + t) = 1 := by
      rw [← h1]; exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
    rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  calc ∑ x, |μ x - 1 / (Fintype.card G : ℝ)|
      ≤ ∑ x, (1 / (Fintype.card G : ℝ)) * ∑ t, |μ x - μ (x + t)| := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [key, abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = (1 / (Fintype.card G : ℝ)) * ∑ t, shiftDist μ t := by
        rw [← Finset.mul_sum, Finset.sum_comm]; rfl

lemma uniform_lower
    (hsupp : 2 * (univ.filter (fun x => μ x ≠ 0)).card ≤ Fintype.card G) :
    1 / 2 ≤ ∑ x, |μ x - 1 / (Fintype.card G : ℝ)| := by
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hcard := Finset.card_filter_add_card_filter_not (s := (univ : Finset G))
    (fun x => μ x = 0)
  simp only [Finset.card_univ] at hcard
  have hz : (Fintype.card G : ℝ) ≤ 2 * (univ.filter (fun x => μ x = 0)).card := by
    have : 2 * (univ.filter (fun x => ¬ μ x = 0)).card ≤ Fintype.card G := hsupp
    have h' : Fintype.card G ≤ 2 * (univ.filter (fun x => μ x = 0)).card := by omega
    exact_mod_cast h'
  calc (1 : ℝ) / 2 ≤ (univ.filter (fun x => μ x = 0)).card * (1 / (Fintype.card G : ℝ)) := by
        rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
        rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hn]
        linarith
    _ = ∑ x ∈ univ.filter (fun x => μ x = 0), |μ x - 1 / (Fintype.card G : ℝ)| := by
        rw [Finset.sum_congr rfl (g := fun _ => 1 / (Fintype.card G : ℝ))]
        · rw [Finset.sum_const, nsmul_eq_mul]
        · intro x hx
          rw [(Finset.mem_filter.mp hx).2, zero_sub, abs_neg, abs_of_pos (by positivity)]
    _ ≤ ∑ x, |μ x - 1 / (Fintype.card G : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => abs_nonneg _)

end Stability

section StabilityZMod

variable {p : ℕ} [hp : Fact p.Prime]

instance instNeZeroSq : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩

/-- Reduction modulo `p` on `ℤ/p²`. -/
abbrev redP (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)

lemma isUnit_of_redP_ne {x : ZMod (p ^ 2)} (h : redP p x ≠ 0) : IsUnit x := by
  rw [← ZMod.natCast_zmod_val x] at h ⊢
  rw [map_natCast] at h
  rw [ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp.out]
  intro hd
  exact h ((ZMod.natCast_eq_zero_iff _ _).mpr hd)

lemma all_of_unit {n : ℕ} [NeZero n] (P : ZMod n → Prop) (hz : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) {x : ZMod n} (hx : P x) (hu : IsUnit x) :
    ∀ g, P g := by
  intro g
  obtain ⟨u, rfl⟩ := hu
  have hg : g = ((g * ↑u⁻¹).val) • (u : ZMod n) := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, Units.inv_mul, mul_one]
  rw [hg]
  generalize (g * ↑u⁻¹).val = k
  induction k with
  | zero => simpa using hz
  | succ k ih => rw [succ_nsmul]; exact hadd _ _ ih hx

/-- **Stability inequality (1)** on `ℤ/p²ℤ`: a probability mass function supported on at most
half the group, with at most `3/4` of its mass in any residue class modulo `p`, satisfies
`∑_{a+b=c+d} (μ(a)μ(b)μ(c)μ(d))^{3/4} ≤ 1 - 1/20000`. -/
theorem stability (μ : ZMod (p ^ 2) → ℝ) (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (hsupp : 2 * (univ.filter (fun x => μ x ≠ 0)).card ≤ p ^ 2)
    (hclass : ∀ r : ZMod p, ∑ x ∈ univ.filter (fun x => redP p x = r), μ x ≤ 3 / 4) :
    ∑ q ∈ quadT (ZMod (p ^ 2)), (μ q.1 * μ q.2.1 * μ q.2.2.1 * μ q.2.2.2) ^ ((3 : ℝ) / 4) ≤
      1 - eta := by
  by_contra hcon
  push Not at hcon
  have hK := hcon.trans_le (stepA h0)
  obtain ⟨d0, hd0⟩ := exists_center h0 h1 hK
  have hclos : ∀ a b, in2S μ a → in2S μ b → in2S μ (a + b) :=
    fun a b ha hb => in2S_add h0 h1 d0 hd0 ha hb
  by_cases hcase : ∃ h, in2S μ h ∧ redP p h ≠ 0
  · obtain ⟨h, hh, hne⟩ := hcase
    have hall := all_of_unit (in2S μ) in2S_zero hclos hh (isUnit_of_redP_ne hne)
    have hcardG : Fintype.card (ZMod (p ^ 2)) = p ^ 2 := ZMod.card _
    have hup := uniform_bound h1
    have hlow := uniform_lower (by rw [hcardG]; exact hsupp)
    have hsum : ∑ t, shiftDist μ t ≤ ∑ _t : ZMod (p ^ 2), (2 / 5 : ℝ) :=
      Finset.sum_le_sum fun t _ => in2S_shiftDist (hall t)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hn : (0 : ℝ) < Fintype.card (ZMod (p ^ 2)) := by exact_mod_cast Fintype.card_pos
    have : (1 / (Fintype.card (ZMod (p ^ 2)) : ℝ)) * ∑ t, shiftDist μ t ≤ 2 / 5 := by
      rw [one_div_mul_eq_div, div_le_iff₀ hn]; linarith
    linarith
  · push Not at hcase
    have hsub : (∑ y, if shiftDist μ (y - d0) ≤ 1 / 5 then μ y else 0) ≤
        ∑ x ∈ univ.filter (fun x => redP p x = redP p d0), μ x := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs with hy hr hr
      · exact le_rfl
      · exfalso
        apply hr
        have h2 : in2S μ (y - d0) := ⟨y - d0, 0, hy, by simp [shiftDist_zero], by simp⟩
        have := hcase _ h2
        rw [map_sub, sub_eq_zero] at this
        exact this
      · exact h0 y
      · exact le_rfl
    have := hclass (redP p d0)
    linarith

end StabilityZMod

section Holder

/-- The number of solutions of `x + y = z + w` with `x ∈ X`, `y ∈ Y`, `z ∈ Z`, `w ∈ W`. -/
def E4 (X Y Z W : Finset ℕ) : ℕ :=
  ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ w ∈ W, if x + y = z + w then 1 else 0

/-- Representation function of differences `x - z = t`, `x ∈ X`, `z ∈ Z`. -/
def rD (X Z : Finset ℕ) (t : ℤ) : ℕ := ∑ x ∈ X, ∑ z ∈ Z, if (x : ℤ) - z = t then 1 else 0

/-- The set of differences `X - Z` in `ℤ`. -/
def diffs (X Z : Finset ℕ) : Finset ℤ := (X ×ˢ Z).image (fun q => (q.1 : ℤ) - q.2)

lemma mem_diffs {X Z : Finset ℕ} {x z : ℕ} (hx : x ∈ X) (hz : z ∈ Z) :
    (x : ℤ) - z ∈ diffs X Z :=
  Finset.mem_image.mpr ⟨(x, z), Finset.mem_product.mpr ⟨hx, hz⟩, rfl⟩

lemma E4_eq_sum (X Y Z W : Finset ℕ) (T : Finset ℤ) (hT : diffs X Z ⊆ T) :
    E4 X Y Z W = ∑ t ∈ T, rD X Z t * rD W Y t := by
  have hprod : ∀ t, rD X Z t * rD W Y t = ∑ x ∈ X, ∑ z ∈ Z, ∑ w ∈ W, ∑ y ∈ Y,
      (if (x : ℤ) - z = t then 1 else 0) * (if (w : ℤ) - y = t then 1 else 0) := by
    intro t
    rw [rD, rD, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum]
  simp only [hprod]
  rw [Finset.sum_comm]
  unfold E4
  refine Finset.sum_congr rfl fun x hx => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hmem := hT (mem_diffs hx hz)
  have : ∀ t : ℤ, ((if (x : ℤ) - z = t then 1 else 0) * if (w : ℤ) - y = t then 1 else 0) =
      if (x : ℤ) - z = t then (if (w : ℤ) - y = (x : ℤ) - z then 1 else 0) else 0 := by
    intro t
    by_cases h : (x : ℤ) - z = t
    · subst h; simp
    · simp [h]
  simp only [this]
  rw [Finset.sum_ite_eq]
  simp only [hmem, ite_true]
  congr 1
  apply propext
  constructor
  · intro h; omega
  · intro h; omega

lemma E4_swap34 (X Y Z W : Finset ℕ) : E4 X Y Z W = E4 X Y W Z := by
  unfold E4
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
  rw [add_comm z w]

lemma E4_sq_le (X Y Z W : Finset ℕ) :
    E4 X Y Z W ^ 2 ≤ E4 X Z X Z * E4 W Y W Y := by
  set T := diffs X Z ∪ diffs W Y
  have h1 := E4_eq_sum X Y Z W T Finset.subset_union_left
  have h2 : E4 X Z X Z = ∑ t ∈ T, rD X Z t * rD X Z t := by
    rw [E4_swap34]; exact E4_eq_sum X Z Z X T Finset.subset_union_left
  have h3 : E4 W Y W Y = ∑ t ∈ T, rD W Y t * rD W Y t := by
    rw [E4_swap34]; exact E4_eq_sum W Y Y W T Finset.subset_union_right
  rw [h1, h2, h3]
  simp only [← sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq T _ _

lemma E4_sq_le' (X Z : Finset ℕ) : E4 X Z X Z ^ 2 ≤ E4 X X X X * E4 Z Z Z Z := by
  have := E4_sq_le X Z X Z
  exact this

/-- The two-fold Cauchy–Schwarz (Hölder) bound
`E(X,Y,Z,W)^4 ≤ E(X) E(Y) E(Z) E(W)`. -/
lemma E4_pow4_le (X Y Z W : Finset ℕ) :
    E4 X Y Z W ^ 4 ≤ E4 X X X X * E4 Y Y Y Y * E4 Z Z Z Z * E4 W W W W := by
  have h1 := E4_sq_le X Y Z W
  have h2 := E4_sq_le X Z X Z
  have h3 := E4_sq_le W Y W Y
  calc E4 X Y Z W ^ 4 = (E4 X Y Z W ^ 2) ^ 2 := by ring
    _ ≤ (E4 X Z X Z * E4 W Y W Y) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = E4 X Z X Z ^ 2 * E4 W Y W Y ^ 2 := by ring
    _ ≤ (E4 X X X X * E4 Z Z Z Z) * (E4 W W W W * E4 Y Y Y Y) := Nat.mul_le_mul h2 h3
    _ = _ := by ring

lemma E4_le_card (X Y Z W : Finset ℕ) : E4 X Y Z W ≤ X.card * Y.card * Z.card := by
  unfold E4
  have : ∀ x y z, (∑ w ∈ W, if x + y = z + w then 1 else 0) ≤ 1 := by
    intro x y z
    rw [Finset.sum_boole]
    simp only [Nat.cast_id]
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    omega
  calc (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ w ∈ W, if x + y = z + w then 1 else 0)
      ≤ ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, 1 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          Finset.sum_le_sum fun z _ => this x y z
    _ = X.card * Y.card * Z.card := by simp [Finset.sum_const, mul_assoc]

end Holder

section Fibers

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (φ : ℕ → G)

/-- The fibre of `U` over the residue `a`. -/
def fib (U : Finset ℕ) (a : G) : Finset ℕ := U.filter (fun x => φ x = a)

lemma E4_fib1 (X Y Z W : Finset ℕ) : E4 X Y Z W = ∑ a, E4 (fib φ X a) Y Z W := by
  unfold E4 fib; exact (Finset.sum_fiberwise X φ _).symm

lemma E4_fib2 (X Y Z W : Finset ℕ) : E4 X Y Z W = ∑ b, E4 X (fib φ Y b) Z W := by
  unfold E4 fib
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (Finset.sum_fiberwise Y φ _).symm

lemma E4_fib3 (X Y Z W : Finset ℕ) : E4 X Y Z W = ∑ c, E4 X Y (fib φ Z c) W := by
  unfold E4 fib
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact (Finset.sum_fiberwise Z φ _).symm

lemma E4_fib4 (X Y Z W : Finset ℕ) : E4 X Y Z W = ∑ d, E4 X Y Z (fib φ W d) := by
  unfold E4 fib
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact (Finset.sum_fiberwise W φ _).symm

lemma energy_decomp (hφ : ∀ x y, φ (x + y) = φ x + φ y) (U : Finset ℕ) :
    E4 U U U U = ∑ q ∈ quadT G,
      E4 (fib φ U q.1) (fib φ U q.2.1) (fib φ U q.2.2.1) (fib φ U q.2.2.2) := by
  rw [quadT, Finset.sum_filter]
  simp only [Fintype.sum_prod_type]
  rw [E4_fib1 φ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [E4_fib2 φ]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [E4_fib3 φ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [E4_fib4 φ]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs with h
  · rfl
  · unfold E4
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy =>
      Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun w hw => ?_
    simp only [fib, Finset.mem_filter] at hx hy hz hw
    rw [ite_eq_right_iff]
    intro hxy
    exfalso
    apply h
    rw [← hx.2, ← hy.2, ← hz.2, ← hw.2, ← hφ, ← hφ, hxy]

end Fibers

section Interpolation

lemma interp {ι : Type*} (T : Finset ι) (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ3 : δ < 3) :
    ∑ i ∈ T, g i ^ ((3 - δ) / 4) ≤
      (∑ i ∈ T, g i ^ ((3 : ℝ) / 4)) ^ (1 - δ / 3) * (T.card : ℝ) ^ (δ / 3) := by
  set θ : ℝ := 1 - δ / 3 with hθ
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  have hθ1 : θ < 1 := by rw [hθ]; linarith
  have hconj : (1 / θ).HolderConjugate (1 / (1 - θ)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [lt_one_div (by norm_num) hθ0]; simpa using hθ1
    · simp only [one_div, inv_inv]; ring
  have h := Real.inner_le_Lp_mul_Lq T (fun i => (g i ^ ((3 : ℝ) / 4)) ^ θ) (fun _ => 1) hconj
  have hl : ∀ i, (g i ^ ((3 : ℝ) / 4)) ^ θ * 1 = g i ^ ((3 - δ) / 4) := by
    intro i
    rw [mul_one, ← Real.rpow_mul (hg i), hθ]
    congr 1; ring
  have hr1 : ∀ i, |(g i ^ ((3 : ℝ) / 4)) ^ θ| ^ (1 / θ) = g i ^ ((3 : ℝ) / 4) := by
    intro i
    have h0 : 0 ≤ g i ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (hg i) _
    rw [abs_of_nonneg (Real.rpow_nonneg h0 _), ← Real.rpow_mul h0, mul_one_div_cancel hθ0.ne',
      Real.rpow_one]
  simp only [hl, hr1, abs_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [one_div_one_div, one_div_one_div] at h
  have : 1 - θ = δ / 3 := by rw [hθ]; ring
  rw [this] at h
  exact h

lemma final_numeric {X C δ P : ℝ} (hX0 : 0 ≤ X) (hX : X ≤ 1 - eta) (hC0 : 0 ≤ C)
    (hCP : C ≤ P ^ 8) (hP : 1 ≤ P) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδP : δ * (8 * Real.log P) ≤ eta) :
    X ^ (1 - δ / 3) * C ^ (δ / 3) ≤ 1 := by
  have hθ : 0 ≤ 1 - δ / 3 := by linarith
  have hη : (0 : ℝ) < eta := by unfold eta; norm_num
  have h1 : X ^ (1 - δ / 3) ≤ Real.exp (-eta * (1 - δ / 3)) := by
    calc X ^ (1 - δ / 3) ≤ (1 - eta) ^ (1 - δ / 3) := Real.rpow_le_rpow hX0 hX hθ
      _ ≤ (Real.exp (-eta)) ^ (1 - δ / 3) := by
          apply Real.rpow_le_rpow (by unfold eta; norm_num) _ hθ
          linarith [Real.add_one_le_exp (-eta)]
      _ = Real.exp (-eta * (1 - δ / 3)) := by rw [← Real.exp_mul]
  have hP8 : (0 : ℝ) < P ^ 8 := by positivity
  have h2 : C ^ (δ / 3) ≤ Real.exp (8 * Real.log P * (δ / 3)) := by
    calc C ^ (δ / 3) ≤ (P ^ 8) ^ (δ / 3) := Real.rpow_le_rpow hC0 hCP (by linarith)
      _ = Real.exp (8 * Real.log P * (δ / 3)) := by
          rw [Real.rpow_def_of_pos hP8, Real.log_pow]; push_cast; ring_nf
  calc X ^ (1 - δ / 3) * C ^ (δ / 3)
      ≤ Real.exp (-eta * (1 - δ / 3)) * Real.exp (8 * Real.log P * (δ / 3)) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hC0 _) (Real.exp_pos _).le
    _ = Real.exp (-eta * (1 - δ / 3) + 8 * Real.log P * (δ / 3)) := by rw [Real.exp_add]
    _ ≤ Real.exp 0 := by
        apply Real.exp_le_exp.mpr
        nlinarith
    _ = 1 := Real.exp_zero

end Interpolation

section Primes

open Chebyshev

/-- For distinct `x, y ∈ [1, N]`, the primes `p ≤ Q` with `x ≡ y (mod p)` have
`∑ log p ≤ log N`. -/
lemma log_sum_primes_le {x y N Q : ℕ} (hxy : x ≠ y) (hx : 1 ≤ x ∧ x ≤ N) (hy : 1 ≤ y ∧ y ≤ N) :
    ∑ p ∈ Nat.primesLE Q, (if (x : ZMod p) = (y : ZMod p) then Real.log p else 0) ≤
      Real.log N := by
  set d : ℕ := if x ≤ y then y - x else x - y with hd
  have hd0 : 0 < d := by rw [hd]; split_ifs <;> omega
  have hdN : d ≤ N := by rw [hd]; split_ifs <;> omega
  set S := (Nat.primesLE Q).filter (fun p => (x : ZMod p) = (y : ZMod p)) with hS
  rw [← Finset.sum_filter]
  have hdvd : ∀ p ∈ S, p ∣ d := by
    intro p hp
    have hmod := (ZMod.natCast_eq_natCast_iff' x y p).mp (Finset.mem_filter.mp hp).2
    apply Nat.dvd_of_mod_eq_zero
    rw [hd]
    split_ifs
    · exact Nat.sub_mod_eq_zero_of_mod_eq hmod.symm
    · exact Nat.sub_mod_eq_zero_of_mod_eq hmod
  have hprime : ∀ p ∈ S, p.Prime := fun p hp =>
    Nat.prime_of_mem_primesLE (Finset.filter_subset _ _ hp)
  have hprod : ∏ p ∈ S, p ∣ d :=
    Finset.prod_primes_dvd d (fun p hp => (hprime p hp).prime) hdvd
  have hprod_le : ∏ p ∈ S, p ≤ d := Nat.le_of_dvd hd0 hprod
  have hprod_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hprime p hp).pos
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (hprime p hp).ne_zero)]
  rw [← Nat.cast_prod]
  apply Real.log_le_log (by exact_mod_cast hprod_pos)
  exact_mod_cast hprod_le.trans hdN

/-- Choice of a prime `p ≤ Q` with small collision probability modulo `p`. -/
lemma exists_good_prime {N Q : ℕ} (U : Finset ℕ) (hU : ∀ x ∈ U, 1 ≤ x ∧ x ≤ N)
    (hu : 2 ≤ U.card) (hQ : 2 ≤ Q) (hθ : 50 * Real.log N ≤ θ Q) :
    ∃ p, p.Prime ∧ p ≤ Q ∧ ∀ r : ZMod p,
      ((U.filter (fun x : ℕ => (x : ZMod p) = r)).card : ℝ) ^ 2 ≤ 13 / 25 * (U.card : ℝ) ^ 2 := by
  set u : ℝ := (U.card : ℝ) with hu_def
  have hu2 : (2 : ℝ) ≤ u := by rw [hu_def]; exact_mod_cast hu
  have hN : 1 ≤ N := by
    obtain ⟨x, hx⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
    exact (hU x hx).1.trans (hU x hx).2
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  set pairs : ℕ → ℝ := fun p =>
    ∑ x ∈ U, ∑ y ∈ U, if (x : ZMod p) = (y : ZMod p) then (1 : ℝ) else 0 with hpairs
  have hθQ : θ (Q : ℝ) = ∑ p ∈ Nat.primesLE Q, Real.log p := theta_eq_sum_primesLE_log Q
  have hθpos : 0 < θ (Q : ℝ) := theta_pos (by exact_mod_cast hQ)
  have hsum : ∑ p ∈ Nat.primesLE Q, Real.log p * pairs p ≤
      θ Q * u + u ^ 2 * Real.log N := by
    have e : ∑ p ∈ Nat.primesLE Q, Real.log p * pairs p =
        ∑ x ∈ U, ∑ y ∈ U, ∑ p ∈ Nat.primesLE Q,
          (if (x : ZMod p) = (y : ZMod p) then Real.log p else 0) := by
      simp only [hpairs, Finset.mul_sum, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    rw [e]
    have hx : ∀ x ∈ U, ∑ y ∈ U, ∑ p ∈ Nat.primesLE Q,
        (if (x : ZMod p) = (y : ZMod p) then Real.log p else 0) ≤ θ Q + u * Real.log N := by
      intro x hxU
      have hterm : ∀ y ∈ U, ∑ p ∈ Nat.primesLE Q,
          (if (x : ZMod p) = (y : ZMod p) then Real.log p else 0) ≤
            (if x = y then θ Q else 0) + Real.log N := by
        intro y hyU
        by_cases hxy : x = y
        · subst hxy
          rw [Finset.sum_congr rfl (fun p _ => ite_eq_left rfl), ← hθQ, ite_eq_left rfl]
          linarith
        · rw [ite_eq_right hxy, zero_add]
          exact log_sum_primes_le hxy (hU x hxU) (hU y hyU)
      calc _ ≤ ∑ y ∈ U, ((if x = y then θ Q else 0) + Real.log N) := Finset.sum_le_sum hterm
        _ = θ Q + u * Real.log N := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hxU, Finset.sum_const,
            nsmul_eq_mul]
    calc _ ≤ ∑ x ∈ U, (θ Q + u * Real.log N) := Finset.sum_le_sum hx
      _ = θ Q * u + u ^ 2 * Real.log N := by
        rw [Finset.sum_const, nsmul_eq_mul, ← hu_def]; ring
  have hex : ∃ p ∈ Nat.primesLE Q, pairs p * θ Q ≤ θ Q * u + u ^ 2 * Real.log N := by
    by_contra hne
    push Not at hne
    have hne' : (Nat.primesLE Q).Nonempty := ⟨2, Nat.mem_primesLE.mpr ⟨hQ, Nat.prime_two⟩⟩
    have hlt : ∑ p ∈ Nat.primesLE Q, Real.log p * (θ Q * u + u ^ 2 * Real.log N) <
        ∑ p ∈ Nat.primesLE Q, Real.log p * (pairs p * θ Q) := by
      apply Finset.sum_lt_sum_of_nonempty hne'
      intro p hp
      have : 0 < Real.log p :=
        Real.log_pos (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt)
      exact mul_lt_mul_of_pos_left (hne p hp) this
    rw [← Finset.sum_mul, ← hθQ] at hlt
    have : ∑ p ∈ Nat.primesLE Q, Real.log p * (pairs p * θ Q) =
        (∑ p ∈ Nat.primesLE Q, Real.log p * pairs p) * θ Q := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_; ring
    rw [this] at hlt
    nlinarith
  obtain ⟨p, hpQ, hp⟩ := hex
  refine ⟨p, Nat.prime_of_mem_primesLE hpQ, Nat.le_of_mem_primesLE hpQ, fun r => ?_⟩
  have hpairs_le : pairs p ≤ 13 / 25 * u ^ 2 := by
    have h1 : pairs p * θ Q ≤ θ Q * u + u ^ 2 * (θ Q / 50) := by
      have : u ^ 2 * Real.log N ≤ u ^ 2 * (θ Q / 50) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h2 : pairs p ≤ u + u ^ 2 / 50 := by
      have : pairs p * θ Q ≤ (u + u ^ 2 / 50) * θ Q := by nlinarith
      exact le_of_mul_le_mul_right this hθpos
    nlinarith
  set Ur := U.filter (fun x : ℕ => (x : ZMod p) = r) with hUr
  have hsq : ((Ur.card : ℝ)) ^ 2 ≤ pairs p := by
    have e : ((Ur.card : ℝ)) ^ 2 = ∑ x ∈ Ur, ∑ y ∈ Ur,
        (if (x : ZMod p) = (y : ZMod p) then (1 : ℝ) else 0) := by
      have : ∀ x ∈ Ur, ∑ y ∈ Ur, (if (x : ZMod p) = (y : ZMod p) then (1 : ℝ) else 0) =
          Ur.card := by
        intro x hx
        rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
        · simp
        · intro y hy
          rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, ite_eq_left rfl]
      rw [Finset.sum_congr rfl this]; simp [sq]
    rw [e, hpairs]
    simp only
    calc ∑ x ∈ Ur, ∑ y ∈ Ur, (if (x : ZMod p) = (y : ZMod p) then (1 : ℝ) else 0)
        ≤ ∑ x ∈ Ur, ∑ y ∈ U, (if (x : ZMod p) = (y : ZMod p) then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) (fun _ _ _ => by split_ifs <;> norm_num)
      _ ≤ ∑ x ∈ U, ∑ y ∈ U, (if (x : ZMod p) = (y : ZMod p) then (1 : ℝ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  linarith

end Primes

section HalfSupport

lemma half_support (A : Finset ℕ) (hsq : ∀ a ∈ A, ∀ b ∈ A, Squarefree (a + b))
    (p : ℕ) [hp : Fact p.Prime] :
    2 * (A.image (fun x : ℕ => (x : ZMod (p ^ 2)))).card ≤ p ^ 2 := by
  set S := A.image (fun x : ℕ => (x : ZMod (p ^ 2)))
  have hdisj : Disjoint S (S.image (fun r => -r)) := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨s, hs, hsr⟩ := Finset.mem_image.mp hr'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
    have h0 : ((a + b : ℕ) : ZMod (p ^ 2)) = 0 := by
      push_cast; rw [← hsr]; ring
    rw [ZMod.natCast_eq_zero_iff, sq] at h0
    exact Nat.squarefree_iff_prime_squarefree.mp (hsq a ha b hb) p hp.out h0
  have hcard : (S ∪ S.image (fun r => -r)).card = 2 * S.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ neg_injective]
    ring
  rw [← hcard]
  calc (S ∪ S.image (fun r => -r)).card ≤ Fintype.card (ZMod (p ^ 2)) := Finset.card_le_univ _
    _ = p ^ 2 := ZMod.card _

end HalfSupport

section Induction

open Chebyshev

set_option maxHeartbeats 1600000 in
/-- **Recursive energy bound (Section 2).** Fix `Q ≥ 2` with `θ(Q) ≥ 50 log N` and an exponent
`δ > 0` with `8 δ log Q ≤ η`. If `A ⊆ [1, N]` has all pair sums (doubles included) squarefree,
then every `U ⊆ A` satisfies `E(U) ≤ |U|^{3-δ}`. The prime used at each step of the induction is
chosen afresh, depending on `U`. -/
theorem energy_le_aux {N Q : ℕ} (hQ : 2 ≤ Q) (hθ : 50 * Real.log N ≤ θ Q) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ * (8 * Real.log Q) ≤ eta) (A : Finset ℕ)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) (hsq : ∀ a ∈ A, ∀ b ∈ A, Squarefree (a + b)) :
    ∀ U ⊆ A, (E4 U U U U : ℝ) ≤ (U.card : ℝ) ^ (3 - δ) := by
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogQ : Real.log 2 ≤ Real.log Q :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hQ)
  have hδ1 : δ ≤ 1 := by
    have : δ * (8 * (1 / 2)) ≤ eta := le_trans (by nlinarith) hδ
    unfold eta at this; linarith
  suffices H : ∀ n, ∀ U ⊆ A, U.card = n → (E4 U U U U : ℝ) ≤ (n : ℝ) ^ (3 - δ) by
    intro U hU; exact H _ U hU rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hUA hUn
  by_cases hn : n ≤ 1
  · have hle := E4_le_card U U U U
    rw [hUn] at hle
    interval_cases n
    · have : E4 U U U U = 0 := by simpa using hle
      rw [this]
      push_cast
      exact Real.rpow_nonneg le_rfl _
    · rw [Nat.cast_one, Real.one_rpow]
      exact_mod_cast (by simpa using hle : E4 U U U U ≤ 1)
  push Not at hn
  have hU : ∀ x ∈ U, 1 ≤ x ∧ x ≤ N := fun x hx => hA x (hUA hx)
  obtain ⟨p, hp, hpQ, hcoll⟩ := exists_good_prime U hU (by omega) hQ hθ
  have : Fact p.Prime := ⟨hp⟩
  set φ : ℕ → ZMod (p ^ 2) := fun x => (x : ZMod (p ^ 2)) with hφ
  have hφadd : ∀ x y, φ (x + y) = φ x + φ y := fun x y => Nat.cast_add x y
  have hred : ∀ x : ℕ, redP p (φ x) = (x : ZMod p) := fun x => map_natCast (redP p) x
  set u : ℝ := (n : ℝ) with hu
  have hu0 : 0 < u := by rw [hu]; exact_mod_cast (by omega : 0 < n)
  set μ : ZMod (p ^ 2) → ℝ := fun a => ((fib φ U a).card : ℝ) / u with hμ
  have hμ0 : ∀ a, 0 ≤ μ a := fun a => by positivity
  have hcard_sum : ∑ a, (fib φ U a).card = U.card := by
    have := Finset.sum_fiberwise U φ (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
    exact this
  have hμ1 : ∑ a, μ a = 1 := by
    simp only [hμ, ← Finset.sum_div]
    rw [← Nat.cast_sum, hcard_sum, hUn, div_self hu0.ne']
  set Ur : ZMod p → Finset ℕ := fun r => U.filter (fun x : ℕ => (x : ZMod p) = r) with hUr
  have hclass_sum : ∀ r, ∑ a ∈ univ.filter (fun a => redP p a = r), (fib φ U a).card =
      (Ur r).card := by
    intro r
    have H : ∀ x ∈ Ur r, φ x ∈ univ.filter (fun a => redP p a = r) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hred]; exact (Finset.mem_filter.mp hx).2
    rw [show (Ur r).card = _ from Finset.card_eq_sum_card_fiberwise H]
    refine Finset.sum_congr rfl fun a ha => ?_
    congr 1
    ext x
    have ha' := (Finset.mem_filter.mp ha).2
    simp only [fib, hUr, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxa⟩
      refine ⟨⟨hx, ?_⟩, hxa⟩
      rw [← ha', ← hxa, hred]
    · rintro ⟨⟨hx, _⟩, hxa⟩
      exact ⟨hx, hxa⟩
  have hUr_sq : ∀ r, ((Ur r).card : ℝ) ^ 2 ≤ 13 / 25 * u ^ 2 := by
    intro r; rw [hu, ← hUn]; exact hcoll r
  have hUr_lt : ∀ r, (Ur r).card < n := by
    intro r
    by_contra h
    push Not at h
    have h' : u ≤ (Ur r).card := by rw [hu]; exact_mod_cast h
    nlinarith [hUr_sq r]
  have hclass : ∀ r, ∑ a ∈ univ.filter (fun a => redP p a = r), μ a ≤ 3 / 4 := by
    intro r
    simp only [hμ, ← Finset.sum_div]
    rw [← Nat.cast_sum, hclass_sum, div_le_iff₀ hu0]
    by_contra h
    push Not at h
    nlinarith [hUr_sq r]
  have hsupp : 2 * (univ.filter (fun a => μ a ≠ 0)).card ≤ p ^ 2 := by
    refine le_trans ?_ (half_support A hsq p)
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro a ha
    have hμa : μ a ≠ 0 := (Finset.mem_filter.mp ha).2
    have hne : (fib φ U a).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      apply hμa
      simp [hμ, h]
    obtain ⟨x, hx⟩ := hne
    simp only [fib, Finset.mem_filter] at hx
    exact Finset.mem_image.mpr ⟨x, hUA hx.1, hx.2⟩
  have hstab := stability μ hμ0 hμ1 hsupp hclass
  have hfib_lt : ∀ a, (fib φ U a).card < n := by
    intro a
    refine lt_of_le_of_lt (Finset.card_le_card ?_) (hUr_lt (redP p a))
    intro x hx
    simp only [fib, Finset.mem_filter] at hx
    simp only [hUr, Finset.mem_filter]
    exact ⟨hx.1, by rw [← hx.2, hred]⟩
  have hIH : ∀ a, (E4 (fib φ U a) (fib φ U a) (fib φ U a) (fib φ U a) : ℝ) ≤
      ((fib φ U a).card : ℝ) ^ (3 - δ) := fun a =>
    ih _ (hfib_lt a) _ ((Finset.filter_subset _ _).trans hUA) rfl
  have hterm : ∀ q : ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2),
      (E4 (fib φ U q.1) (fib φ U q.2.1) (fib φ U q.2.2.1) (fib φ U q.2.2.2) : ℝ) ≤
        u ^ (3 - δ) * (μ q.1 * μ q.2.1 * μ q.2.2.1 * μ q.2.2.2) ^ ((3 - δ) / 4) := by
    intro q
    set ca : ℝ := ((fib φ U q.1).card : ℝ)
    set cb : ℝ := ((fib φ U q.2.1).card : ℝ)
    set cc : ℝ := ((fib φ U q.2.2.1).card : ℝ)
    set cd : ℝ := ((fib φ U q.2.2.2).card : ℝ)
    have hP0 : 0 ≤ ca * cb * cc * cd := by positivity
    have h4 : (E4 (fib φ U q.1) (fib φ U q.2.1) (fib φ U q.2.2.1) (fib φ U q.2.2.2) : ℝ) ^ 4 ≤
        (ca * cb * cc * cd) ^ (3 - δ) := by
      have hc := E4_pow4_le (fib φ U q.1) (fib φ U q.2.1) (fib φ U q.2.2.1) (fib φ U q.2.2.2)
      have hc' : (E4 (fib φ U q.1) (fib φ U q.2.1) (fib φ U q.2.2.1) (fib φ U q.2.2.2) : ℝ) ^ 4
          ≤ (E4 (fib φ U q.1) (fib φ U q.1) (fib φ U q.1) (fib φ U q.1) : ℝ) *
            (E4 (fib φ U q.2.1) (fib φ U q.2.1) (fib φ U q.2.1) (fib φ U q.2.1) : ℝ) *
            (E4 (fib φ U q.2.2.1) (fib φ U q.2.2.1) (fib φ U q.2.2.1) (fib φ U q.2.2.1) : ℝ) *
            (E4 (fib φ U q.2.2.2) (fib φ U q.2.2.2) (fib φ U q.2.2.2) (fib φ U q.2.2.2) : ℝ) := by
        exact_mod_cast hc
      refine hc'.trans ?_
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
        (by positivity), Real.mul_rpow (by positivity) (by positivity)]
      have h1 := hIH q.1
      have h2 := hIH q.2.1
      have h3 := hIH q.2.2.1
      have h4' := hIH q.2.2.2
      gcongr
    have key : u ^ (3 - δ) * (μ q.1 * μ q.2.1 * μ q.2.2.1 * μ q.2.2.2) ^ ((3 - δ) / 4) =
        (ca * cb * cc * cd) ^ ((3 - δ) / 4) := by
      have hprod : μ q.1 * μ q.2.1 * μ q.2.2.1 * μ q.2.2.2 = (ca * cb * cc * cd) / u ^ 4 := by
        simp only [hμ]; field_simp; rfl
      rw [hprod, Real.div_rpow hP0 (by positivity)]
      have : (u ^ 4) ^ ((3 - δ) / 4) = u ^ (3 - δ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; congr 1; push_cast; ring
      rw [this]
      field_simp
    rw [key]
    have hE0 : (0 : ℝ) ≤
        (E4 (fib φ U q.1) (fib φ U q.2.1) (fib φ U q.2.2.1) (fib φ U q.2.2.2) : ℝ) := by
      positivity
    have hR0 : 0 ≤ (ca * cb * cc * cd) ^ ((3 - δ) / 4) := Real.rpow_nonneg hP0 _
    rw [← pow_le_pow_iff_left₀ hE0 hR0 (by norm_num : (4 : ℕ) ≠ 0)]
    rw [← Real.rpow_natCast ((ca * cb * cc * cd) ^ ((3 - δ) / 4)), ← Real.rpow_mul hP0]
    convert h4 using 2
    push_cast; ring
  have hg0 : ∀ q : ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2),
      0 ≤ μ q.1 * μ q.2.1 * μ q.2.2.1 * μ q.2.2.2 := fun q => by
    have := hμ0 q.1; have := hμ0 q.2.1; have := hμ0 q.2.2.1; have := hμ0 q.2.2.2
    positivity
  have hX0 : 0 ≤ ∑ q ∈ quadT (ZMod (p ^ 2)),
      (μ q.1 * μ q.2.1 * μ q.2.2.1 * μ q.2.2.2) ^ ((3 : ℝ) / 4) :=
    by
      apply Finset.sum_nonneg
      intro q _
      exact Real.rpow_nonneg (hg0 q) _
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hcardT : ((quadT (ZMod (p ^ 2))).card : ℝ) ≤ (p : ℝ) ^ 8 := by
    have : (quadT (ZMod (p ^ 2))).card ≤ p ^ 8 := by
      calc (quadT (ZMod (p ^ 2))).card
          ≤ Fintype.card (ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2)) :=
            Finset.card_le_univ _
        _ = p ^ 8 := by simp only [Fintype.card_prod, ZMod.card]; ring
    exact_mod_cast this
  have hδp : δ * (8 * Real.log p) ≤ eta := by
    have hpQ' : (p : ℝ) ≤ Q := by exact_mod_cast hpQ
    have : Real.log p ≤ Real.log Q := Real.log_le_log (by exact_mod_cast hp.pos) hpQ'
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hδ0.le) hδ
  calc (E4 U U U U : ℝ) = ∑ q ∈ quadT (ZMod (p ^ 2)),
        (E4 (fib φ U q.1) (fib φ U q.2.1) (fib φ U q.2.2.1) (fib φ U q.2.2.2) : ℝ) := by
        rw [energy_decomp φ hφadd U]; push_cast; rfl
    _ ≤ ∑ q ∈ quadT (ZMod (p ^ 2)),
        u ^ (3 - δ) * (μ q.1 * μ q.2.1 * μ q.2.2.1 * μ q.2.2.2) ^ ((3 - δ) / 4) :=
        Finset.sum_le_sum fun q _ => hterm q
    _ = u ^ (3 - δ) * ∑ q ∈ quadT (ZMod (p ^ 2)),
        (μ q.1 * μ q.2.1 * μ q.2.2.1 * μ q.2.2.2) ^ ((3 - δ) / 4) := by rw [Finset.mul_sum]
    _ ≤ u ^ (3 - δ) * ((∑ q ∈ quadT (ZMod (p ^ 2)),
        (μ q.1 * μ q.2.1 * μ q.2.2.1 * μ q.2.2.2) ^ ((3 : ℝ) / 4)) ^ (1 - δ / 3) *
          ((quadT (ZMod (p ^ 2))).card : ℝ) ^ (δ / 3)) :=
        mul_le_mul_of_nonneg_left (interp _ _ hg0 hδ0 (by linarith)) (Real.rpow_nonneg hu0.le _)
    _ ≤ u ^ (3 - δ) * 1 :=
        mul_le_mul_of_nonneg_left (final_numeric hX0 hstab (by positivity) hcardT hp1 hδ0 hδ1 hδp)
          (Real.rpow_nonneg hu0.le _)
    _ = (n : ℝ) ^ (3 - δ) := by rw [mul_one]

end Induction

section Main

open Chebyshev

/-- The additive energy of a finite set `A` of natural numbers: the number of ordered
quadruples `(a, b, c, d) ∈ A⁴` with `a + b = c + d`. -/
def additiveEnergy (A : Finset ℕ) : ℕ :=
  ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2) |>.card

lemma additiveEnergy_eq_E4 (A : Finset ℕ) : additiveEnergy A = E4 A A A A := by
  simp only [additiveEnergy, E4, Finset.card_filter, Finset.sum_product]

/-- The concrete definition agrees with Mathlib's `Finset.addEnergy A A`. -/
lemma additiveEnergy_eq_addEnergy (A : Finset ℕ) : additiveEnergy A = A.addEnergy A := by
  rw [additiveEnergy_eq_E4, Finset.addEnergy]
  simp only [E4, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

lemma theta_ge_half {n : ℕ} (hn : 2 ^ 24 ≤ n) : (n : ℝ) / 2 ≤ θ n := by
  have hth := theta_ge n
  set x : ℝ := (n : ℝ) with hx
  have hx24 : (2 : ℝ) ^ 24 ≤ x := by rw [hx]; exact_mod_cast hn
  have hx0 : 0 ≤ x := by positivity
  set s : ℝ := x ^ ((1 : ℝ) / 4) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hx0 _
  have hs4 : s ^ 4 = x := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hs64 : 64 ≤ s := by
    by_contra h
    push Not at h
    have : s ^ 4 < 64 ^ 4 := pow_lt_pow_left₀ h hs0 (by norm_num)
    rw [hs4] at this
    norm_num at this hx24
    linarith
  have hsqrt : √x = s ^ 2 := by
    rw [Real.sqrt_eq_rpow, hs, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hlog : Real.log x ≤ 4 * s := by
    have := Real.log_le_rpow_div hx0 (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← hs] at this; linarith
  have hlog1 : Real.log (x + 1) ≤ 1 + 4 * s := by
    have h1 : Real.log (x + 1) ≤ Real.log (2 * x) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have := Real.log_two_lt_d9
    linarith
  have hlog2 := Real.log_two_gt_d9
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hterm : 2 * √x * Real.log x ≤ 8 * s ^ 3 := by
    rw [hsqrt]
    have : 2 * s ^ 2 * Real.log x ≤ 2 * s ^ 2 * (4 * s) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    nlinarith
  have hpoly : 1 + 4 * s + 8 * s ^ 3 ≤ s ^ 4 * (Real.log 2 - 1 / 2) := by
    have h3 : 64 * s ^ 3 ≤ s ^ 4 := by nlinarith [pow_nonneg hs0 3]
    have h1 : 1 + 4 * s ≤ s ^ 3 := by nlinarith
    nlinarith
  have hfin : x * Real.log 2 - (1 + 4 * s) - 8 * s ^ 3 ≤ θ x := by linarith
  rw [← hs4] at hfin ⊢
  nlinarith

/-- The energy bound with its exponent made explicit: for `N ≥ ⌈exp(2²⁴)⌉` there is
`δ ∈ (0, 1/1000]` with `δ ≥ (η/16)/log log N` and `E(A) ≤ |A|^{3-δ}` for every admissible `A`. -/
theorem energy_params (N : ℕ) (hN : ⌈Real.exp (2 ^ 24)⌉₊ ≤ N) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 1000 ∧ eta / 16 / Real.log (Real.log N) ≤ δ ∧
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → (∀ a ∈ A, ∀ b ∈ A, Squarefree (a + b)) →
        (E4 A A A A : ℝ) ≤ (A.card : ℝ) ^ (3 - δ) := by
  have hη : (0 : ℝ) < eta := by unfold eta; norm_num
  have hNexp : Real.exp (2 ^ 24) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hNexp
  set L : ℝ := Real.log N with hL
  have hL24 : (2 : ℝ) ^ 24 ≤ L := (Real.le_log_iff_exp_le hNpos).mpr hNexp
  have hL0 : 0 < L := by linarith
  set Q : ℕ := ⌈100 * L⌉₊ with hQ
  have hQge : 100 * L ≤ (Q : ℝ) := Nat.le_ceil _
  have hQle : (Q : ℝ) ≤ 101 * L := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 100 * L)
    rw [← hQ] at this
    have : (1 : ℝ) ≤ L := by linarith
    linarith
  have hQ24 : 2 ^ 24 ≤ Q := by
    have : (2 : ℝ) ^ 24 ≤ (Q : ℝ) := by linarith
    exact_mod_cast this
  have hQ2 : 2 ≤ Q := le_trans (by norm_num) hQ24
  have hθ : 50 * Real.log N ≤ θ Q := by
    have := theta_ge_half hQ24
    rw [← hL]; linarith
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hlogQ0 : 0 < Real.log Q := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hlogQ2 : 1 / 2 ≤ Real.log Q := by
    have h2 : Real.log 2 ≤ Real.log Q := Real.log_le_log (by norm_num) (by exact_mod_cast hQ2)
    have := Real.log_two_gt_d9
    linarith
  set LL : ℝ := Real.log L with hLL
  have hLL : Real.log 101 ≤ LL := Real.log_le_log (by norm_num) (by linarith)
  have hLLpos : 0 < LL := lt_of_lt_of_le (Real.log_pos (by norm_num)) hLL
  have hlogQ : Real.log Q ≤ 2 * LL := by
    have h1 : Real.log Q ≤ Real.log (101 * L) := Real.log_le_log hQpos hQle
    rw [Real.log_mul (by norm_num) hL0.ne'] at h1
    linarith
  set δ : ℝ := eta / (8 * Real.log Q) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδeq : δ * (8 * Real.log Q) = eta := by
    rw [hδ]; field_simp
  refine ⟨δ, hδ0, ?_, ?_, ?_⟩
  · rw [hδ, div_le_iff₀ (by positivity)]; unfold eta; nlinarith
  · rw [hδ, div_div]
    apply div_le_div_of_nonneg_left hη.le (by positivity)
    linarith
  · intro A hAN hsq
    have hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N := fun a ha => Finset.mem_Icc.mp (hAN ha)
    exact energy_le_aux hQ2 hθ hδ0 hδeq.le A hA hsq A le_rfl

/-- **Main theorem (energy bound).** There are absolute constants `c > 0` and `N₀` such that
for every `N ≥ N₀` and every `A ⊆ [1, N]` all of whose pair sums `a + b` (`a, b ∈ A`, including
`a = b`) are squarefree, the additive energy satisfies
`E(A) ≤ |A|^{3 - c / log log N}`. -/
theorem energy_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ a ∈ A, ∀ b ∈ A, Squarefree (a + b)) →
        (additiveEnergy A : ℝ) ≤ (A.card : ℝ) ^ (3 - c / Real.log (Real.log N)) := by
  refine ⟨eta / 16, by unfold eta; norm_num, ⌈Real.exp (2 ^ 24)⌉₊, ?_⟩
  intro N hN A hAN hsq
  obtain ⟨δ, hδ0, -, hcδ, hmain⟩ := energy_params N hN
  rw [additiveEnergy_eq_E4]
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · have : A = ∅ := Finset.card_eq_zero.mp h0
    subst this
    simp only [E4, Finset.sum_empty, Nat.cast_zero, Finset.card_empty]
    exact Real.rpow_nonneg le_rfl _
  · refine (hmain A hAN hsq).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos)
    linarith

end Main

section Parseval

/-- `eC x = exp(2π i x)`. -/
noncomputable def eC (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

/-- The exponential sum `S_A(t) = ∑_{a ∈ A} e(a t)`. -/
noncomputable def expSum (A : Finset ℕ) (t : ℝ) : ℂ := ∑ a ∈ A, eC (a * t)

lemma eC_conj (x : ℝ) : (starRingEnd ℂ) (eC x) = eC (-x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma eC_zero : eC 0 = 1 := by simp [eC]

lemma eC_int_mul_nat (q : ℕ) (d : ℤ) (k : ℕ) : eC (d * k / q) = (eC (1 / q) ^ d) ^ k := by
  unfold eC
  rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma geom_eC (q : ℕ) (hq : 0 < q) (d : ℤ) :
    ∑ k ∈ range q, eC (d * k / q) = if (q : ℤ) ∣ d then (q : ℂ) else 0 := by
  have hE : eC (1 / q) = Complex.exp (2 * π * Complex.I / q) := by
    unfold eC; congr 1; push_cast; ring
  have hζ : IsPrimitiveRoot (eC (1 / q)) q := by
    rw [hE]; exact Complex.isPrimitiveRoot_exp q hq.ne'
  rw [Finset.sum_congr rfl (fun k _ => eC_int_mul_nat q d k)]
  split_ifs with h
  · have : eC (1 / q) ^ d = 1 := (hζ.zpow_eq_one_iff_dvd d).mpr h
    rw [this]; simp
  · have hne : eC (1 / q) ^ d ≠ 1 := fun h' => h ((hζ.zpow_eq_one_iff_dvd d).mp h')
    rw [geom_sum_eq hne]
    have : (eC (1 / q) ^ d) ^ q = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    rw [this, sub_self, zero_div]

lemma norm_sq_eq_re (z : ℂ) : ‖z‖ ^ 2 = (z * (starRingEnd ℂ) z).re := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Parseval's identity for the sample points `k/q`. -/
lemma parseval (A : Finset ℕ) (q : ℕ) (hq : 0 < q) :
    ∑ k ∈ range q, ‖expSum A (k / q)‖ ^ 2 =
      q * ((A ×ˢ A).filter (fun x => (x.1 : ZMod q) = x.2)).card := by
  simp_rw [norm_sq_eq_re]
  rw [← Complex.re_sum]
  have hterm : ∀ k : ℕ, expSum A (k / q) * (starRingEnd ℂ) (expSum A (k / q)) =
      ∑ a ∈ A, ∑ b ∈ A, eC (((a : ℤ) - b : ℤ) * k / q) := by
    intro k
    rw [expSum, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [eC_conj, ← eC_add]
    congr 1; push_cast; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have h2 : ∀ a ∈ A, ∑ k ∈ range q, ∑ b ∈ A, eC (((a : ℤ) - b : ℤ) * k / q) =
      ∑ b ∈ A, if (a : ZMod q) = b then (q : ℂ) else 0 := by
    intro a _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [geom_eC q hq]
    congr 1
    apply propext
    rw [← Int.cast_natCast (R := ZMod q) a, ← Int.cast_natCast (R := ZMod q) b,
      ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]
  rw [Finset.sum_congr rfl h2, Finset.card_filter, Finset.sum_product]
  simp only [Complex.re_sum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

/-- With at most half the residues occupied, the number of congruent pairs is at least
`2 m² / q`. -/
lemma pairs_lower (A : Finset ℕ) (q : ℕ)
    (hhalf : 2 * (A.image (fun x : ℕ => (x : ZMod q))).card ≤ q) :
    2 * A.card ^ 2 ≤ q * ((A ×ˢ A).filter (fun x => (x.1 : ZMod q) = x.2)).card := by
  set img := A.image (fun x : ℕ => (x : ZMod q))
  set mr : ZMod q → ℕ := fun r => (A.filter (fun x : ℕ => (x : ZMod q) = r)).card
  have hmaps : ∀ a ∈ A, (a : ZMod q) ∈ img := fun a ha => Finset.mem_image_of_mem _ ha
  have hpairs : ((A ×ˢ A).filter (fun x => (x.1 : ZMod q) = x.2)).card =
      ∑ r ∈ img, mr r ^ 2 := by
    rw [Finset.card_filter, Finset.sum_product]
    have : ∀ a ∈ A, (∑ b ∈ A, if (a : ZMod q) = (b : ZMod q) then 1 else 0) = mr (a : ZMod q) := by
      intro a _
      rw [Finset.sum_boole]
      simp only [Nat.cast_id, mr]
      congr 1
      ext b; simp [eq_comm]
    rw [Finset.sum_congr rfl this]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => mr r)]
    · rw [Finset.sum_const, smul_eq_mul, sq]
    · intro a ha; rw [(Finset.mem_filter.mp ha).2]
  have hm : A.card = ∑ r ∈ img, mr r := Finset.card_eq_sum_card_fiberwise hmaps
  have hcs := sq_sum_le_card_mul_sum_sq (s := img) (f := mr)
  rw [← hm, ← hpairs] at hcs
  calc 2 * A.card ^ 2 ≤ 2 * (img.card * ((A ×ˢ A).filter (fun x => (x.1 : ZMod q) = x.2)).card) :=
        Nat.mul_le_mul_left 2 hcs
    _ = (2 * img.card) * ((A ×ˢ A).filter (fun x => (x.1 : ZMod q) = x.2)).card := by ring
    _ ≤ q * ((A ×ˢ A).filter (fun x => (x.1 : ZMod q) = x.2)).card := Nat.mul_le_mul_right _ hhalf

lemma expSum_zero (A : Finset ℕ) : expSum A 0 = A.card := by
  simp [expSum, eC_zero]

/-- The sample sum at a single prime: `∑_{1 ≤ k < p²} |S(k/p²)|² ≥ m²`. -/
lemma sample_sum_prime (A : Finset ℕ) (hsq : ∀ a ∈ A, ∀ b ∈ A, Squarefree (a + b))
    (p : ℕ) (hp : p.Prime) :
    (A.card : ℝ) ^ 2 ≤ ∑ k ∈ Finset.Ico 1 (p ^ 2), ‖expSum A (k / (p ^ 2 : ℕ))‖ ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hq : 0 < p ^ 2 := pow_pos hp.pos 2
  have hpar := parseval A (p ^ 2) hq
  have hlow := pairs_lower A (p ^ 2) (half_support A hsq p)
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hq] at hpar
  simp only [Nat.cast_zero, zero_div, expSum_zero, Complex.norm_natCast, zero_add] at hpar
  have hlow' : 2 * (A.card : ℝ) ^ 2 ≤
      ((p ^ 2 : ℕ) : ℝ) * ((A ×ˢ A).filter (fun x => (x.1 : ZMod (p ^ 2)) = x.2)).card := by
    exact_mod_cast hlow
  linarith

end Parseval

section SizeHypotheses

/-- **Hypothesis (sup estimate).** The classical Sobolev–Gallagher estimate for trigonometric
polynomials of degree at most `2N`, sampled at one point in each of the `N` intervals
`[j/N, (j+1)/N]`: there is an absolute constant `C₁` with
`∑_j |T(t_j)|² ≤ C₁ N ∑_k |c_k|²` for `T(t) = ∑_{k ≤ 2N} c_k e(kt)`.
(It follows from `sup_I |T|² ≤ N ∫_I |T|² + 2 ∫_I |T T'|`, Parseval and Bernstein's inequality;
it is not proved here.) -/
def SupEstimate : Prop :=
  ∃ C₁ : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ (c : ℕ → ℂ) (t : ℕ → ℝ),
    (∀ j < N, (j : ℝ) / N ≤ t j ∧ t j ≤ (j + 1) / N) →
    ∑ j ∈ range N, ‖∑ k ∈ range (2 * N + 1), c k * eC (k * t j)‖ ^ 2 ≤
      C₁ * N * ∑ k ∈ range (2 * N + 1), ‖c k‖ ^ 2

/-- The sample set: pairs `(p, k)` with `p` prime, `3 ≤ p ≤ X` and `1 ≤ k < p²`; the pair
represents the point `k/p²` (fractions need not be reduced). -/
noncomputable def sampleSet (X : ℝ) : Finset (ℕ × ℕ) :=
  ((range (⌊X⌋₊ + 1)) ×ˢ (range (⌊X⌋₊ ^ 2))).filter
    (fun q => q.1.Prime ∧ 3 ≤ q.1 ∧ 1 ≤ q.2 ∧ q.2 < q.1 ^ 2)

/-- The minor `p_i² a_j − p_j² a_i` of two sample points `(p_i, a_i)` and `(p_j, a_j)`. -/
def minor (P R : ℕ × ℕ) : ℤ := (P.1 : ℤ) ^ 2 * R.2 - (R.1 : ℤ) ^ 2 * P.2

/-- Yu's quadruples: increasing quadruples `a_i/p_i²` of sample points on distinct prime bases
with `0 < p_i² a_j − p_j² a_i ≤ Y` for every `i < j`. -/
noncomputable def yuQuadruples (X Y : ℝ) : Finset (Fin 4 → ℕ × ℕ) :=
  (Fintype.piFinset fun _ => sampleSet X).filter fun P =>
    ∀ i j : Fin 4, i < j →
      (P i).1 ≠ (P j).1 ∧ 0 < minor (P i) (P j) ∧ (minor (P i) (P j) : ℝ) ≤ Y

/-- **Hypothesis (Yu, Lemma 4, 11 December version).** For `X^{1/8} ≤ Y ≤ X^{1/2}` the number
of Yu quadruples is `O(Y⁴ (log 2X)^{C₀})`. This is an external, unrefereed preprint estimate
(Yu, 11 December Zenodo version; the 12 December revision was not compared). It is not proved
here. -/
def YuLemma4 : Prop :=
  ∃ C₀ K : ℝ, ∀ X Y : ℝ, 2 ≤ X → X ^ ((1 : ℝ) / 8) ≤ Y → Y ≤ X ^ ((1 : ℝ) / 2) →
    ((yuQuadruples X Y).card : ℝ) ≤ K * Y ^ 4 * Real.log (2 * X) ^ C₀

lemma mem_sampleSet {X : ℝ} (hX : 0 ≤ X) {q : ℕ × ℕ} :
    q ∈ sampleSet X ↔ q.1.Prime ∧ 3 ≤ q.1 ∧ (q.1 : ℝ) ≤ X ∧ 1 ≤ q.2 ∧ q.2 < q.1 ^ 2 := by
  unfold sampleSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, _⟩, hp, h3, hk1, hk2⟩
    refine ⟨hp, h3, ?_, hk1, hk2⟩
    have : q.1 ≤ ⌊X⌋₊ := by omega
    exact (Nat.le_floor_iff hX).mp this
  · rintro ⟨hp, h3, hX', hk1, hk2⟩
    have h1 : q.1 ≤ ⌊X⌋₊ := (Nat.le_floor_iff hX).mpr hX'
    refine ⟨⟨by omega, ?_⟩, hp, h3, hk1, hk2⟩
    calc q.2 < q.1 ^ 2 := hk2
      _ ≤ ⌊X⌋₊ ^ 2 := Nat.pow_le_pow_left h1 2

end SizeHypotheses

section Sampling

/-- The real point `k/p²` represented by `q = (p, k)`. -/
noncomputable def val (q : ℕ × ℕ) : ℝ := (q.2 : ℝ) / ((q.1 ^ 2 : ℕ) : ℝ)

/-- Index of the interval `[j/N, (j+1)/N)` containing `k/p²`. -/
def idx (N : ℕ) (q : ℕ × ℕ) : ℕ := N * q.2 / q.1 ^ 2

lemma idx_bounds (N : ℕ) (q : ℕ × ℕ) (hp : 0 < q.1) :
    idx N q * q.1 ^ 2 ≤ N * q.2 ∧ N * q.2 < (idx N q + 1) * q.1 ^ 2 := by
  have hp2 : 0 < q.1 ^ 2 := pow_pos hp 2
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  have := Nat.lt_div_mul_add (a := N * q.2) hp2
  unfold idx; linarith

lemma idx_lt (N : ℕ) (hN : 0 < N) (q : ℕ × ℕ) (hk : q.2 < q.1 ^ 2) : idx N q < N := by
  unfold idx
  rw [Nat.div_lt_iff_lt_mul (by
    rcases Nat.eq_zero_or_pos q.1 with h | h
    · simp [h] at hk
    · exact pow_pos h 2)]
  exact Nat.mul_lt_mul_of_pos_left hk hN

lemma val_mem (N : ℕ) (hN : 0 < N) (q : ℕ × ℕ) (hp : 0 < q.1) :
    (idx N q : ℝ) / N ≤ val q ∧ val q ≤ (idx N q + 1) / N := by
  obtain ⟨h1, h2⟩ := idx_bounds N q hp
  have hp2 : (0 : ℝ) < ((q.1 ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos hp 2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1' : (idx N q : ℝ) * ((q.1 ^ 2 : ℕ) : ℝ) ≤ N * q.2 := by exact_mod_cast h1
  have h2' : (N : ℝ) * q.2 ≤ ((idx N q : ℝ) + 1) * ((q.1 ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast h2.le
  unfold val
  constructor
  · rw [div_le_div_iff₀ hN' hp2]; linarith
  · rw [div_le_div_iff₀ hp2 hN']; linarith

/-- The sample points: `val` is injective on the sample set. -/
lemma val_injOn {X : ℝ} (hX : 0 ≤ X) : Set.InjOn val (sampleSet X : Set (ℕ × ℕ)) := by
  intro q hq r hr hqr
  rw [Finset.mem_coe, mem_sampleSet hX] at hq hr
  obtain ⟨hp, -, -, hk1, hk2⟩ := hq
  obtain ⟨hp', -, -, hl1, hl2⟩ := hr
  unfold val at hqr
  have hq2 : (0 : ℝ) < ((q.1 ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos 2
  have hr2 : (0 : ℝ) < ((r.1 ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos hp'.pos 2
  rw [div_eq_div_iff hq2.ne' hr2.ne'] at hqr
  have hnat : q.2 * r.1 ^ 2 = r.2 * q.1 ^ 2 := by exact_mod_cast hqr
  by_cases hpp : q.1 = r.1
  · have : q.2 = r.2 := by
      rw [hpp] at hnat
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp'.pos 2) hnat
    exact Prod.ext hpp this
  · exfalso
    have hcop : Nat.Coprime (q.1 ^ 2) (r.1 ^ 2) :=
      Nat.Coprime.pow 2 2 ((Nat.coprime_primes hp hp').mpr hpp)
    have hdvd : q.1 ^ 2 ∣ q.2 * r.1 ^ 2 := ⟨r.2, by rw [hnat]; ring⟩
    have := hcop.dvd_of_dvd_mul_right hdvd
    have := Nat.le_of_dvd (by omega) this
    omega

/-- Two distinct sample points in one interval: distinct primes, positive minor, and
`N · minor < p² p'²`. -/
lemma pair_props {X : ℝ} (hX : 0 ≤ X) {N : ℕ} (hXN : X ^ 2 < N) {q r : ℕ × ℕ}
    (hq : q ∈ sampleSet X) (hr : r ∈ sampleSet X) (hidx : idx N q = idx N r)
    (hlt : val q < val r) :
    q.1 ≠ r.1 ∧ 0 < minor q r ∧ (N : ℤ) * minor q r < (q.1 : ℤ) ^ 2 * (r.1 : ℤ) ^ 2 := by
  rw [mem_sampleSet hX] at hq hr
  obtain ⟨hp, -, hpX, hk1, hk2⟩ := hq
  obtain ⟨hp', -, hpX', hl1, hl2⟩ := hr
  have hq2 : (0 : ℝ) < ((q.1 ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos 2
  have hr2 : (0 : ℝ) < ((r.1 ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos hp'.pos 2
  have hmin : 0 < minor q r := by
    unfold val at hlt
    rw [div_lt_div_iff₀ hq2 hr2] at hlt
    have : q.2 * r.1 ^ 2 < r.2 * q.1 ^ 2 := by exact_mod_cast hlt
    unfold minor
    have : (q.2 : ℤ) * (r.1 : ℤ) ^ 2 < (r.2 : ℤ) * (q.1 : ℤ) ^ 2 := by exact_mod_cast this
    linarith
  obtain ⟨a1, a2⟩ := idx_bounds N q hp.pos
  obtain ⟨b1, b2⟩ := idx_bounds N r hp'.pos
  rw [hidx] at a1 a2
  set j := idx N r
  have a1' : (j : ℤ) * (q.1 : ℤ) ^ 2 ≤ N * q.2 := by exact_mod_cast a1
  have a2' : (N : ℤ) * q.2 < (j + 1) * (q.1 : ℤ) ^ 2 := by exact_mod_cast a2
  have b1' : (j : ℤ) * (r.1 : ℤ) ^ 2 ≤ N * r.2 := by exact_mod_cast b1
  have b2' : (N : ℤ) * r.2 < (j + 1) * (r.1 : ℤ) ^ 2 := by exact_mod_cast b2
  have hP : (0 : ℤ) < (q.1 : ℤ) ^ 2 := by have := hp.pos; positivity
  have hR : (0 : ℤ) < (r.1 : ℤ) ^ 2 := by have := hp'.pos; positivity
  have hbound : (N : ℤ) * minor q r < (q.1 : ℤ) ^ 2 * (r.1 : ℤ) ^ 2 := by
    unfold minor
    have e1 : (q.1 : ℤ) ^ 2 * (N * r.2) < (q.1 : ℤ) ^ 2 * ((j + 1) * (r.1 : ℤ) ^ 2) :=
      mul_lt_mul_of_pos_left b2' hP
    have e2 : (r.1 : ℤ) ^ 2 * (j * (q.1 : ℤ) ^ 2) ≤ (r.1 : ℤ) ^ 2 * (N * q.2) :=
      mul_le_mul_of_nonneg_left a1' hR.le
    nlinarith
  refine ⟨?_, hmin, hbound⟩
  intro hpp
  have hpq : (q.1 : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hpX 2
  have hpN : (q.1 : ℤ) ^ 2 < N := by
    have : (q.1 : ℝ) ^ 2 < N := lt_of_le_of_lt hpq hXN
    exact_mod_cast this
  unfold minor at hmin hbound
  rw [← hpp] at hmin hbound
  have hdiff : 0 < (r.2 : ℤ) - q.2 := by nlinarith
  have : (N : ℤ) * (q.1 : ℤ) ^ 2 * ((r.2 : ℤ) - q.2) < (q.1 : ℤ) ^ 2 * (q.1 : ℤ) ^ 2 := by
    nlinarith
  have h3 : (N : ℤ) * ((r.2 : ℤ) - q.2) < (q.1 : ℤ) ^ 2 := by
    have : (q.1 : ℤ) ^ 2 * ((N : ℤ) * ((r.2 : ℤ) - q.2)) < (q.1 : ℤ) ^ 2 * (q.1 : ℤ) ^ 2 := by
      nlinarith
    exact lt_of_mul_lt_mul_left this hP.le
  nlinarith

end Sampling

section Counting

/-- Sample points in the interval of index `j`. -/
noncomputable def sfib (X : ℝ) (N j : ℕ) : Finset (ℕ × ℕ) :=
  (sampleSet X).filter (fun q => idx N q = j)

/-- Yu quadruples whose first point lies in the interval of index `j`. -/
noncomputable def yuFib (X Y : ℝ) (N j : ℕ) : Finset (Fin 4 → ℕ × ℕ) :=
  (yuQuadruples X Y).filter (fun P => idx N (P 0) = j)

lemma descFactorial_le_yuFib {X : ℝ} (hX : 0 ≤ X) {N : ℕ} (hN : 0 < N) (hXN : X ^ 2 < N)
    (j : ℕ) : (sfib X N j).card.descFactorial 4 ≤ 24 * (yuFib X (X ^ 4 / N) N j).card := by
  classical
  set Fj := sfib X N j with hFj
  have hcard : Fintype.card (Fin 4 ↪ Fj) = Fj.card.descFactorial 4 := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
  rw [← hcard, ← Finset.card_univ]
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
  rw [← hperm, ← Finset.card_product]
  set g : (Fin 4 ↪ Fj) → Fin 4 → ℕ × ℕ := fun f i => ((f i : Fj) : ℕ × ℕ) with hg
  set σ : (Fin 4 ↪ Fj) → Equiv.Perm (Fin 4) := fun f => Tuple.sort (val ∘ g f) with hσ
  have hgF : ∀ f i, g f i ∈ sampleSet X := fun f i =>
    (Finset.mem_filter.mp (f i).2).1
  have hgidx : ∀ f i, idx N (g f i) = j := fun f i => (Finset.mem_filter.mp (f i).2).2
  have hginj : ∀ f, Function.Injective (g f) := by
    intro f a b hab
    exact f.injective (Subtype.ext hab)
  refine Finset.card_le_card_of_injOn (fun f => (σ f, g f ∘ σ f)) ?_ ?_
  · intro f _
    simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ, true_and,
      Finset.mem_coe]
    have hmono : Monotone (val ∘ (g f ∘ σ f)) := Tuple.monotone_sort (val ∘ g f)
    have hinj : Function.Injective (val ∘ (g f ∘ σ f)) := by
      intro a b hab
      have h1 : g f (σ f a) = g f (σ f b) :=
        val_injOn hX (Finset.mem_coe.mpr (hgF f _)) (Finset.mem_coe.mpr (hgF f _)) hab
      exact (σ f).injective (hginj f h1)
    have hsm : StrictMono (val ∘ (g f ∘ σ f)) := hmono.strictMono_of_injective hinj
    simp only [yuFib, yuQuadruples, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨⟨fun i => hgF f _, ?_⟩, hgidx f _⟩
    intro a b hab
    have hlt : val (g f (σ f a)) < val (g f (σ f b)) := hsm hab
    obtain ⟨hne, hpos, hbd⟩ := pair_props hX hXN (hgF f _) (hgF f _)
      ((hgidx f _).trans (hgidx f _).symm) hlt
    refine ⟨hne, hpos, ?_⟩
    have hq := (mem_sampleSet hX).mp (hgF f (σ f a))
    have hr := (mem_sampleSet hX).mp (hgF f (σ f b))
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [Function.comp]
    rw [le_div_iff₀ hN']
    have hbd' : (N : ℝ) * (minor (g f (σ f a)) (g f (σ f b)) : ℝ) <
        ((g f (σ f a)).1 : ℝ) ^ 2 * ((g f (σ f b)).1 : ℝ) ^ 2 := by exact_mod_cast hbd
    have h1 : ((g f (σ f a)).1 : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hq.2.2.1 2
    have h2 : ((g f (σ f b)).1 : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hr.2.2.1 2
    have h3 : ((g f (σ f a)).1 : ℝ) ^ 2 * ((g f (σ f b)).1 : ℝ) ^ 2 ≤ X ^ 2 * X ^ 2 :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    nlinarith
  · intro f _ f' _ hff
    simp only [Prod.mk.injEq] at hff
    obtain ⟨h1, h2⟩ := hff
    have hgg : g f = g f' := by
      funext i
      have := congrFun h2 ((σ f)⁻¹ i)
      simp only [Function.comp] at this
      have hσi : (σ f) ((σ f)⁻¹ i) = i := (σ f).apply_symm_apply i
      rw [← h1, hσi] at this
      exact this
    exact Function.Embedding.ext (fun i => Subtype.ext (congrFun hgg i))

lemma sum_yuFib_le (X Y : ℝ) (N : ℕ) :
    ∑ j ∈ range N, (yuFib X Y N j).card ≤ (yuQuadruples X Y).card := by
  set s := (yuQuadruples X Y).filter (fun P => idx N (P 0) ∈ range N)
  have hmaps : ∀ P ∈ s, idx N (P 0) ∈ range N := fun P hP => (Finset.mem_filter.mp hP).2
  have := Finset.card_eq_sum_card_fiberwise hmaps
  calc ∑ j ∈ range N, (yuFib X Y N j).card = ∑ j ∈ range N, (s.filter
        (fun P => idx N (P 0) = j)).card := by
        refine Finset.sum_congr rfl fun j hj => ?_
        congr 1
        ext P
        simp only [yuFib, s, Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hj⟩, h2⟩
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    _ = s.card := this.symm
    _ ≤ (yuQuadruples X Y).card := Finset.card_filter_le _ _

lemma pow4_le_descFactorial {n : ℕ} (hn : 4 ≤ n) : n ^ 4 ≤ 256 * n.descFactorial 4 := by
  have h := Nat.pow_sub_le_descFactorial n 4
  have h2 : n ≤ 4 * (n + 1 - 4) := by omega
  calc n ^ 4 ≤ (4 * (n + 1 - 4)) ^ 4 := Nat.pow_le_pow_left h2 4
    _ = 256 * (n + 1 - 4) ^ 4 := by ring
    _ ≤ 256 * n.descFactorial 4 := Nat.mul_le_mul_left _ h

end Counting

section Chain

/-- In each interval choose the sample point maximizing `|S|²` (or the left endpoint if the
interval contains no sample point). -/
noncomputable def tpt (A : Finset ℕ) (X : ℝ) (N j : ℕ) : ℝ :=
  if h : (sfib X N j).Nonempty then
    val (Classical.choose (Finset.exists_max_image (sfib X N j)
      (fun q => ‖expSum A (val q)‖ ^ 2) h))
  else (j : ℝ) / N

lemma tpt_mem (A : Finset ℕ) {X : ℝ} (hX : 0 ≤ X) {N : ℕ} (hN : 0 < N) (j : ℕ) :
    (j : ℝ) / N ≤ tpt A X N j ∧ tpt A X N j ≤ (j + 1) / N := by
  unfold tpt
  split_ifs with h
  · obtain ⟨hq, -⟩ := Classical.choose_spec (Finset.exists_max_image (sfib X N j)
      (fun q => ‖expSum A (val q)‖ ^ 2) h)
    have hqF := Finset.mem_filter.mp hq
    have hp := ((mem_sampleSet hX).mp hqF.1).1.pos
    have := val_mem N hN _ hp
    rw [hqF.2] at this
    exact this
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    exact ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hN'.le⟩

lemma le_tpt (A : Finset ℕ) (X : ℝ) (N j : ℕ) {q : ℕ × ℕ} (hq : q ∈ sfib X N j) :
    ‖expSum A (val q)‖ ^ 2 ≤ ‖expSum A (tpt A X N j)‖ ^ 2 := by
  have h : (sfib X N j).Nonempty := ⟨q, hq⟩
  unfold tpt
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact (Classical.choose_spec (Finset.exists_max_image (sfib X N j)
      (fun q => ‖expSum A (val q)‖ ^ 2) h)).2 q hq

lemma sample_le (A : Finset ℕ) {X : ℝ} (hX : 0 ≤ X) {N : ℕ} (hN : 0 < N) :
    ∑ q ∈ sampleSet X, ‖expSum A (val q)‖ ^ 2 ≤
      ∑ j ∈ range N, ((sfib X N j).card : ℝ) * ‖expSum A (tpt A X N j)‖ ^ 2 := by
  have hmaps : ∀ q ∈ sampleSet X, idx N q ∈ range N := by
    intro q hq
    exact Finset.mem_range.mpr (idx_lt N hN q ((mem_sampleSet hX).mp hq).2.2.2.2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun j _ => ?_
  calc ∑ q ∈ (sampleSet X).filter (fun q => idx N q = j), ‖expSum A (val q)‖ ^ 2
      ≤ ∑ _q ∈ sfib X N j, ‖expSum A (tpt A X N j)‖ ^ 2 :=
        Finset.sum_le_sum fun q hq => le_tpt A X N j hq
    _ = ((sfib X N j).card : ℝ) * ‖expSum A (tpt A X N j)‖ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- The primes `3 ≤ p ≤ X`. -/
noncomputable def primesUpTo (X : ℝ) : Finset ℕ := (Nat.primesLE ⌊X⌋₊).filter (fun p => 3 ≤ p)

lemma primes_mul_sq_le (A : Finset ℕ) (hsq : ∀ a ∈ A, ∀ b ∈ A, Squarefree (a + b))
    {X : ℝ} (hX : 0 ≤ X) :
    ((primesUpTo X).card : ℝ) * (A.card : ℝ) ^ 2 ≤
      ∑ q ∈ sampleSet X, ‖expSum A (val q)‖ ^ 2 := by
  have hmaps : ∀ q ∈ sampleSet X, q.1 ∈ primesUpTo X := by
    intro q hq
    obtain ⟨hp, h3, hpX, -, -⟩ := (mem_sampleSet hX).mp hq
    simp only [primesUpTo, Finset.mem_filter, Nat.mem_primesLE]
    exact ⟨⟨(Nat.le_floor_iff hX).mpr hpX, hp⟩, h3⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [show ((primesUpTo X).card : ℝ) * (A.card : ℝ) ^ 2 = ∑ _p ∈ primesUpTo X, (A.card : ℝ) ^ 2
    by rw [Finset.sum_const, nsmul_eq_mul]]
  refine Finset.sum_le_sum fun p hp => ?_
  simp only [primesUpTo, Finset.mem_filter, Nat.mem_primesLE] at hp
  obtain ⟨⟨hpX, hpp⟩, hp3⟩ := hp
  have hfib : (sampleSet X).filter (fun q => q.1 = p) =
      (Finset.Ico 1 (p ^ 2)).image (fun k => (p, k)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ico, mem_sampleSet hX]
    constructor
    · rintro ⟨⟨-, -, -, hk1, hk2⟩, rfl⟩
      exact ⟨q.2, ⟨hk1, hk2⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      exact ⟨⟨hpp, hp3, (Nat.le_floor_iff hX).mp hpX, hk1, hk2⟩, rfl⟩
  rw [hfib, Finset.sum_image (fun a _ b _ h => (Prod.mk.injEq _ _ _ _ ▸ h).2)]
  exact sample_sum_prime A hsq p hpp

lemma sumL_le {C₁ : ℝ} (hC₁ : ∀ N : ℕ, 1 ≤ N → ∀ (c : ℕ → ℂ) (t : ℕ → ℝ),
      (∀ j < N, (j : ℝ) / N ≤ t j ∧ t j ≤ (j + 1) / N) →
      ∑ j ∈ range N, ‖∑ k ∈ range (2 * N + 1), c k * eC (k * t j)‖ ^ 2 ≤
        C₁ * N * ∑ k ∈ range (2 * N + 1), ‖c k‖ ^ 2)
    (A : Finset ℕ) {N : ℕ} (hN : 1 ≤ N) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) {X : ℝ} (hX : 0 ≤ X) :
    ∑ j ∈ range N, ‖expSum A (tpt A X N j)‖ ^ 2 ≤ C₁ * N * A.card := by
  have hsub : A ⊆ range (2 * N + 1) := fun a ha => by
    have := hA a ha; rw [Finset.mem_range]; omega
  have h := hC₁ N hN (fun k => if k ∈ A then 1 else 0) (tpt A X N)
    (fun j _ => tpt_mem A hX (by omega) j)
  have e1 : ∀ t : ℝ, ∑ k ∈ range (2 * N + 1), (if k ∈ A then (1 : ℂ) else 0) * eC (k * t) =
      expSum A t := by
    intro t
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    rfl
  have e2 : ∑ k ∈ range (2 * N + 1), ‖(if k ∈ A then (1 : ℂ) else 0)‖ ^ 2 = A.card := by
    have : ∀ k, ‖(if k ∈ A then (1 : ℂ) else 0)‖ ^ 2 = if k ∈ A then (1 : ℝ) else 0 := by
      intro k; split_ifs <;> simp
    simp only [this]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    simp
  simp only [e1, e2] at h
  exact h

/-- Representation numbers `r(k) = #{(a, b) ∈ A² : a + b = k}`. -/
def repr2 (A : Finset ℕ) (k : ℕ) : ℕ := ((A ×ˢ A).filter (fun x => x.1 + x.2 = k)).card

lemma sum_repr2_sq (A : Finset ℕ) {N : ℕ} (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) :
    ∑ k ∈ range (2 * N + 1), repr2 A k ^ 2 = additiveEnergy A := by
  set R := range (2 * N + 1)
  have hmaps : ∀ z ∈ ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2), z.1.1 + z.1.2 ∈ R := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_product] at hz
    have := hA _ hz.1.1.1; have := hA _ hz.1.1.2
    rw [Finset.mem_range]; omega
  rw [additiveEnergy, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [repr2, sq, ← Finset.card_product]
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨hx, hxk⟩, ⟨hy, hyk⟩⟩
    exact ⟨⟨⟨hx, hy⟩, by omega⟩, hxk⟩
  · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hxk⟩
    exact ⟨⟨hx, hxk⟩, ⟨hy, by omega⟩⟩

lemma sumL2_le {C₁ : ℝ} (hC₁ : ∀ N : ℕ, 1 ≤ N → ∀ (c : ℕ → ℂ) (t : ℕ → ℝ),
      (∀ j < N, (j : ℝ) / N ≤ t j ∧ t j ≤ (j + 1) / N) →
      ∑ j ∈ range N, ‖∑ k ∈ range (2 * N + 1), c k * eC (k * t j)‖ ^ 2 ≤
        C₁ * N * ∑ k ∈ range (2 * N + 1), ‖c k‖ ^ 2)
    (A : Finset ℕ) {N : ℕ} (hN : 1 ≤ N) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) {X : ℝ} (hX : 0 ≤ X) :
    ∑ j ∈ range N, (‖expSum A (tpt A X N j)‖ ^ 2) ^ 2 ≤ C₁ * N * (E4 A A A A : ℝ) := by
  have h := hC₁ N hN (fun k => (repr2 A k : ℂ)) (tpt A X N)
    (fun j _ => tpt_mem A hX (by omega) j)
  have e1 : ∀ t : ℝ, ∑ k ∈ range (2 * N + 1), (repr2 A k : ℂ) * eC (k * t) =
      expSum A t ^ 2 := by
    intro t
    have hmaps : ∀ x ∈ A ×ˢ A, x.1 + x.2 ∈ range (2 * N + 1) := by
      intro x hx
      rw [Finset.mem_product] at hx
      have := hA _ hx.1; have := hA _ hx.2
      rw [Finset.mem_range]; omega
    rw [sq, expSum, Finset.sum_mul_sum, ← Finset.sum_product',
      ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [repr2, Finset.sum_congr rfl (g := fun _ => eC (k * t)), Finset.sum_const, nsmul_eq_mul]
    intro x hx
    rw [← eC_add, ← (Finset.mem_filter.mp hx).2]
    push_cast; ring_nf
  have e2 : ∑ k ∈ range (2 * N + 1), ‖(repr2 A k : ℂ)‖ ^ 2 = (E4 A A A A : ℝ) := by
    simp only [Complex.norm_natCast]
    rw [← additiveEnergy_eq_E4, ← sum_repr2_sq A hA]
    push_cast; rfl
  simp only [e1, e2, norm_pow] at h
  calc ∑ j ∈ range N, (‖expSum A (tpt A X N j)‖ ^ 2) ^ 2
      = ∑ j ∈ range N, (‖expSum A (tpt A X N j)‖ ^ 2) ^ 2 := rfl
    _ ≤ C₁ * N * (E4 A A A A : ℝ) := by
        convert h using 2

lemma holder4 {ι : Type*} (s : Finset ι) (a L : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hL : ∀ i, 0 ≤ L i) :
    (∑ i ∈ s, a i * L i) ^ 4 ≤ (∑ i ∈ s, a i ^ 4) * (∑ i ∈ s, L i) ^ 2 * ∑ i ∈ s, L i ^ 2 := by
  have h1 : (∑ i ∈ s, a i * L i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2 * L i) * ∑ i ∈ s, L i := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => a i * √(L i)) (fun i => √(L i))
    have e1 : ∀ i, a i * √(L i) * √(L i) = a i * L i := fun i => by
      rw [mul_assoc, Real.mul_self_sqrt (hL i)]
    have e2 : ∀ i, (a i * √(L i)) ^ 2 = a i ^ 2 * L i := fun i => by
      rw [mul_pow, Real.sq_sqrt (hL i)]
    have e3 : ∀ i, √(L i) ^ 2 = L i := fun i => Real.sq_sqrt (hL i)
    simp only [e1, e2, e3] at this
    exact this
  have h2 : (∑ i ∈ s, a i ^ 2 * L i) ^ 2 ≤ (∑ i ∈ s, a i ^ 4) * ∑ i ∈ s, L i ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => a i ^ 2) L
    simp only [← pow_mul] at this
    exact this
  have hS0 : 0 ≤ ∑ i ∈ s, a i * L i := Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hL i)
  have hT0 : 0 ≤ ∑ i ∈ s, a i ^ 2 * L i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hL i)
  have hU0 : 0 ≤ ∑ i ∈ s, L i := Finset.sum_nonneg fun i _ => hL i
  calc (∑ i ∈ s, a i * L i) ^ 4 = ((∑ i ∈ s, a i * L i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, a i ^ 2 * L i) * ∑ i ∈ s, L i) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (∑ i ∈ s, a i ^ 2 * L i) ^ 2 * (∑ i ∈ s, L i) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, a i ^ 4) * ∑ i ∈ s, L i ^ 2) * (∑ i ∈ s, L i) ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = _ := by ring

end Chain

section Dichotomy

/-- **Section 3 (fourth moment at crowded fractions).** Under the two analytic hypotheses
(in the explicit forms `hC₁`, `hYu`), for `2 ≤ X`, `X² < N` and `Y = X⁴/N` in Yu's range,
with `π' = #{3 ≤ p ≤ X prime}`, `m = |A|`, `E = E(A)`:
either `π' m² ≤ 24 C₁ N m` or `(π' m²)⁴ ≤ 16 · 6144 K Y⁴ (log 2X)^{C₀} (C₁ N m)² (C₁ N E)`. -/
theorem dichotomy {C₁ C₀ K : ℝ}
    (hC₁ : ∀ N : ℕ, 1 ≤ N → ∀ (c : ℕ → ℂ) (t : ℕ → ℝ),
      (∀ j < N, (j : ℝ) / N ≤ t j ∧ t j ≤ (j + 1) / N) →
      ∑ j ∈ range N, ‖∑ k ∈ range (2 * N + 1), c k * eC (k * t j)‖ ^ 2 ≤
        C₁ * N * ∑ k ∈ range (2 * N + 1), ‖c k‖ ^ 2)
    (hYu : ∀ X Y : ℝ, 2 ≤ X → X ^ ((1 : ℝ) / 8) ≤ Y → Y ≤ X ^ ((1 : ℝ) / 2) →
      ((yuQuadruples X Y).card : ℝ) ≤ K * Y ^ 4 * Real.log (2 * X) ^ C₀)
    {N : ℕ} {X : ℝ} (hX2 : 2 ≤ X) (hXN : X ^ 2 < N)
    (hY1 : X ^ ((1 : ℝ) / 8) ≤ X ^ 4 / N) (hY2 : X ^ 4 / N ≤ X ^ ((1 : ℝ) / 2))
    (A : Finset ℕ) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N)
    (hsq : ∀ a ∈ A, ∀ b ∈ A, Squarefree (a + b)) :
    ((primesUpTo X).card : ℝ) * (A.card : ℝ) ^ 2 ≤ 24 * C₁ * N * A.card ∨
      (((primesUpTo X).card : ℝ) * (A.card : ℝ) ^ 2) ^ 4 ≤
        16 * (6144 * (K * (X ^ 4 / N) ^ 4 * Real.log (2 * X) ^ C₀)) *
          (C₁ * N * A.card) ^ 2 * (C₁ * N * (E4 A A A A : ℝ)) := by
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < N := by nlinarith
    exact_mod_cast this.le
  have hN0 : 0 < N := by omega
  set M := ((primesUpTo X).card : ℝ) * (A.card : ℝ) ^ 2 with hM
  set L : ℕ → ℝ := fun j => ‖expSum A (tpt A X N j)‖ ^ 2 with hL
  set n : ℕ → ℝ := fun j => ((sfib X N j).card : ℝ) with hn
  set a : ℕ → ℝ := fun j => if 12 ≤ (sfib X N j).card then n j else 0 with ha
  have hL0 : ∀ j, 0 ≤ L j := fun j => sq_nonneg _
  have ha0 : ∀ j, 0 ≤ a j := fun j => by
    simp only [ha, hn]; split_ifs <;> positivity
  have hM1 : M ≤ ∑ j ∈ range N, n j * L j :=
    (primes_mul_sq_le A hsq hX0).trans (sample_le A hX0 hN0)
  have hsplit : ∑ j ∈ range N, n j * L j ≤
      12 * ∑ j ∈ range N, L j + ∑ j ∈ range N, a j * L j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [ha, hn]
    split_ifs with h
    · nlinarith [hL0 j]
    · push Not at h
      have : ((sfib X N j).card : ℝ) ≤ 12 := by exact_mod_cast h.le
      nlinarith [hL0 j]
  have hW := holder4 (range N) a L ha0 hL0
  have hA4 : ∑ j ∈ range N, a j ^ 4 ≤ 6144 * ((yuQuadruples X (X ^ 4 / N)).card : ℝ) := by
    calc ∑ j ∈ range N, a j ^ 4 ≤ ∑ j ∈ range N, 6144 * ((yuFib X (X ^ 4 / N) N j).card : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          simp only [ha, hn]
          split_ifs with h
          · have h1 := pow4_le_descFactorial (by omega : 4 ≤ (sfib X N j).card)
            have h2 := descFactorial_le_yuFib hX0 hN0 hXN j
            have : (sfib X N j).card ^ 4 ≤ 6144 * (yuFib X (X ^ 4 / N) N j).card := by omega
            exact_mod_cast this
          · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
      _ = 6144 * ((∑ j ∈ range N, (yuFib X (X ^ 4 / N) N j).card : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]; push_cast; rfl
      _ ≤ 6144 * ((yuQuadruples X (X ^ 4 / N)).card : ℝ) := by
          have := sum_yuFib_le X (X ^ 4 / N) N
          have : ((∑ j ∈ range N, (yuFib X (X ^ 4 / N) N j).card : ℕ) : ℝ) ≤
              ((yuQuadruples X (X ^ 4 / N)).card : ℝ) := by exact_mod_cast this
          linarith
  have hYuc := hYu X (X ^ 4 / N) hX2 hY1 hY2
  have hS1 : ∑ j ∈ range N, L j ≤ C₁ * N * A.card := sumL_le hC₁ A hN1 hA hX0
  have hS2 : ∑ j ∈ range N, L j ^ 2 ≤ C₁ * N * (E4 A A A A : ℝ) := sumL2_le hC₁ A hN1 hA hX0
  have hS10 : 0 ≤ ∑ j ∈ range N, L j := Finset.sum_nonneg fun j _ => hL0 j
  have hS20 : 0 ≤ ∑ j ∈ range N, L j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hA40 : 0 ≤ ∑ j ∈ range N, a j ^ 4 := Finset.sum_nonneg fun j _ => by positivity
  have hW0 : 0 ≤ ∑ j ∈ range N, a j * L j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (ha0 j) (hL0 j)
  have hM0 : 0 ≤ M := by positivity
  by_cases hcase : M ≤ 24 * C₁ * N * A.card
  · exact Or.inl hcase
  · right
    push Not at hcase
    have hWM : M ≤ 2 * ∑ j ∈ range N, a j * L j := by linarith
    have hM4 : M ^ 4 ≤ 16 * (∑ j ∈ range N, a j * L j) ^ 4 := by
      have := pow_le_pow_left₀ hM0 hWM 4
      calc M ^ 4 ≤ (2 * ∑ j ∈ range N, a j * L j) ^ 4 := this
        _ = 16 * (∑ j ∈ range N, a j * L j) ^ 4 := by ring
    have hYu0 : 0 ≤ ((yuQuadruples X (X ^ 4 / N)).card : ℝ) := by positivity
    calc M ^ 4 ≤ 16 * (∑ j ∈ range N, a j * L j) ^ 4 := hM4
      _ ≤ 16 * ((∑ j ∈ range N, a j ^ 4) * (∑ j ∈ range N, L j) ^ 2 *
            ∑ j ∈ range N, L j ^ 2) := by linarith
      _ ≤ 16 * ((6144 * (K * (X ^ 4 / N) ^ 4 * Real.log (2 * X) ^ C₀)) *
            (C₁ * N * A.card) ^ 2 * (C₁ * N * (E4 A A A A : ℝ))) := by
          have hK0 : 0 ≤ 6144 * (K * (X ^ 4 / N) ^ 4 * Real.log (2 * X) ^ C₀) := by
            linarith
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul _ hS2 hS20 (mul_nonneg hK0 (sq_nonneg _))
          apply mul_le_mul _ (pow_le_pow_left₀ hS10 hS1 2) (sq_nonneg _) hK0
          linarith
      _ = _ := by ring

end Dichotomy

section PrimeCount

open Chebyshev

lemma log_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * √x := by
  have := Real.log_le_rpow_div hx (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.sqrt_eq_rpow]; linarith

/-- Chebyshev-type lower bound from Mathlib's `theta_ge`: for `X ≥ 2²⁵` the number of primes
`3 ≤ p ≤ X` is at least `X / (8 log X)`. -/
lemma primesUpTo_ge {X : ℝ} (hX : 2 ^ 25 ≤ X) :
    X / (8 * Real.log X) ≤ ((primesUpTo X).card : ℝ) := by
  have hX0 : 0 ≤ X := by linarith
  set n := ⌊X⌋₊ with hn
  have hn24 : 2 ^ 24 ≤ n := by
    rw [hn]; apply Nat.le_floor; push_cast; linarith
  have hnX : (n : ℝ) ≤ X := Nat.floor_le hX0
  have hnX' : X - 1 < (n : ℝ) := by have := Nat.lt_floor_add_one X; rw [← hn] at this; linarith
  have hn1 : (2 : ℝ) ≤ n := by
    have : (2 : ℕ) ≤ n := le_trans (by norm_num) hn24
    exact_mod_cast this
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hlogX : Real.log n ≤ Real.log X := Real.log_le_log (by linarith) hnX
  have hth := theta_ge_half hn24
  have hθle : θ (n : ℝ) ≤ (Nat.primesLE n).card * Real.log n := by
    rw [theta_eq_sum_primesLE_log]
    have : ∀ p ∈ Nat.primesLE n, Real.log p ≤ Real.log n := fun p hp =>
      Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos)
        (by exact_mod_cast Nat.le_of_mem_primesLE hp)
    calc ∑ p ∈ Nat.primesLE n, Real.log p ≤ ∑ _p ∈ Nat.primesLE n, Real.log n :=
          Finset.sum_le_sum this
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcount : ((Nat.primesLE n).card : ℝ) ≤ (primesUpTo X).card + 1 := by
    have h := Finset.card_filter_add_card_filter_not (s := Nat.primesLE n) (fun p => 3 ≤ p)
    have h2 : ((Nat.primesLE n).filter (fun p => ¬ 3 ≤ p)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [Finset.mem_filter, Nat.mem_primesLE] at ha hb
      have := ha.1.2.two_le; have := hb.1.2.two_le
      omega
    have : (Nat.primesLE n).card ≤ (primesUpTo X).card + 1 := by
      rw [primesUpTo, ← hn]; omega
    exact_mod_cast this
  have hlogX0 : 0 < Real.log X := lt_of_lt_of_le hlogn hlogX
  have hA : (n : ℝ) / (2 * Real.log n) ≤ (Nat.primesLE n).card := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hB : X / (4 * Real.log X) ≤ (n : ℝ) / (2 * Real.log n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : X ≤ 2 * n := by linarith
    nlinarith
  have hC : 1 ≤ X / (8 * Real.log X) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := log_le_two_sqrt hX0
    have h2 : 16 ≤ √X := by
      rw [show (16 : ℝ) = √(16 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have h3 : √X * √X = X := Real.mul_self_sqrt hX0
    nlinarith
  have : X / (8 * Real.log X) = X / (4 * Real.log X) - X / (8 * Real.log X) := by
    field_simp; ring
  linarith

end PrimeCount

section Optimization

lemma X_facts {N : ℝ} (hN : 2 ^ 100 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 1000)
    {X : ℝ} (hX : X = N ^ ((4 + β) / (15 + β))) :
    2 ^ 25 ≤ X ∧ X ^ 2 < N ∧ X ^ ((1 : ℝ) / 8) ≤ X ^ 4 / N ∧ X ^ 4 / N ≤ X ^ ((1 : ℝ) / 2) ∧
      N / X = N ^ (11 / (15 + β)) ∧
      (X ^ 4 / N) ^ 4 * N ^ 3 / X ^ 4 = (N ^ (11 / (15 + β))) ^ (3 + β) := by
  have hN1 : 1 < N := by linarith
  have hN0 : 0 < N := by linarith
  set e := (4 + β) / (15 + β) with he
  have hd : 0 < 15 + β := by linarith
  have he1 : 4 / 15 ≤ e := by rw [he, le_div_iff₀ hd]; linarith
  have he2 : e ≤ 2 / 7 := by rw [he, div_le_iff₀ hd]; linarith
  have hpow : ∀ (a : ℝ) (k : ℕ), (N ^ a) ^ k = N ^ (a * k) := fun a k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
  have hX4N : X ^ 4 / N = N ^ (e * 4 - 1) := by
    rw [hX, hpow, Real.rpow_sub hN0, Real.rpow_one]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (2 : ℝ) ^ 25 = ((2 : ℝ) ^ 100) ^ ((1 : ℝ) / 4) := by
      rw [show ((2 : ℝ) ^ 100) = (2 : ℝ) ^ ((100 : ℕ) : ℝ) by rw [Real.rpow_natCast],
        ← Real.rpow_mul (by norm_num),
        show ((100 : ℕ) : ℝ) * (1 / 4) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h1, hX]
    calc ((2 : ℝ) ^ 100) ^ ((1 : ℝ) / 4) ≤ N ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) hN (by norm_num)
      _ ≤ N ^ e := Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
  · rw [hX, hpow]
    calc N ^ (e * ((2 : ℕ) : ℝ)) < N ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hN1 (by push_cast; linarith)
      _ = N := Real.rpow_one N
  · rw [hX4N, hX, ← Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1.le (by nlinarith)
  · rw [hX4N, hX, ← Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1.le (by nlinarith)
  · rw [hX, div_eq_iff (Real.rpow_pos_of_pos hN0 _).ne', ← Real.rpow_add hN0]
    conv_lhs => rw [← Real.rpow_one N]
    congr 1
    rw [he]; field_simp; ring
  · rw [hX4N, hX, hpow, hpow, ← Real.rpow_mul hN0.le]
    rw [show N ^ 3 = N ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
    rw [← Real.rpow_add hN0, div_eq_iff (Real.rpow_pos_of_pos hN0 _).ne', ← Real.rpow_add hN0]
    congr 1
    rw [he]; field_simp; push_cast; ring

set_option maxHeartbeats 1600000 in
/-- **Section 4 (optimization), for a single `N`.** If `E(A) ≤ m^{3-β}` with `0 ≤ β ≤ 1/1000`,
then with `X = N^{(4+β)/(15+β)}` the dichotomy of Section 3 gives
`m ≤ K₃ (log N)^{4+C₀} N^{11/(15+β)}` for an explicit constant `K₃`. -/
theorem size_given_energy {C₁ C₀ K : ℝ} (hC1 : 1 ≤ C₁) (hK1 : 1 ≤ K) (hC00 : 0 ≤ C₀)
    (hC₁ : ∀ N : ℕ, 1 ≤ N → ∀ (c : ℕ → ℂ) (t : ℕ → ℝ),
      (∀ j < N, (j : ℝ) / N ≤ t j ∧ t j ≤ (j + 1) / N) →
      ∑ j ∈ range N, ‖∑ k ∈ range (2 * N + 1), c k * eC (k * t j)‖ ^ 2 ≤
        C₁ * N * ∑ k ∈ range (2 * N + 1), ‖c k‖ ^ 2)
    (hYu : ∀ X Y : ℝ, 2 ≤ X → X ^ ((1 : ℝ) / 8) ≤ Y → Y ≤ X ^ ((1 : ℝ) / 2) →
      ((yuQuadruples X Y).card : ℝ) ≤ K * Y ^ 4 * Real.log (2 * X) ^ C₀)
    {N : ℕ} (hN : (2 : ℝ) ^ 100 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 1000)
    (A : Finset ℕ) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N)
    (hsq : ∀ a ∈ A, ∀ b ∈ A, Squarefree (a + b)) (hm : 1 ≤ A.card)
    (hE : (E4 A A A A : ℝ) ≤ (A.card : ℝ) ^ (3 - β)) :
    (A.card : ℝ) ≤ (192 * C₁ + 4096 * 98304 * K * C₁ ^ 3) * Real.log N ^ (4 + C₀) *
      (N : ℝ) ^ (11 / (15 + β)) := by
  set Nr : ℝ := (N : ℝ) with hNr
  have hN1 : 1 < Nr := by linarith
  have hN0 : 0 < Nr := by linarith
  set X : ℝ := Nr ^ ((4 + β) / (15 + β)) with hX
  obtain ⟨hX25, hXN, hY1, hY2, hNX, hYZ⟩ := X_facts hN hβ0 hβ1 hX
  set Z : ℝ := Nr ^ (11 / (15 + β)) with hZ
  have hZ0 : 0 < Z := Real.rpow_pos_of_pos hN0 _
  have hX2 : (2 : ℝ) ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hXle : X ≤ Nr := by nlinarith
  have h2X : 2 * X ≤ Nr := by nlinarith
  have hlogX0 : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogXN : Real.log X ≤ Real.log Nr := Real.log_le_log hX0 hXle
  have hlog2X0 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hlog2XN : Real.log (2 * X) ≤ Real.log Nr := Real.log_le_log (by linarith) h2X
  have hlogN1 : 1 ≤ Real.log Nr := by
    rw [Real.le_log_iff_exp_le hN0]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  set m : ℝ := (A.card : ℝ) with hm_def
  have hm1 : (1 : ℝ) ≤ m := by rw [hm_def]; exact_mod_cast hm
  have hm0 : 0 < m := by linarith
  set P : ℝ := ((primesUpTo X).card : ℝ) with hP
  set P0 : ℝ := X / (8 * Real.log X) with hP0
  have hPP0 : P0 ≤ P := primesUpTo_ge hX25
  have hP00 : 0 < P0 := by positivity
  set K₃ : ℝ := 192 * C₁ + 4096 * 98304 * K * C₁ ^ 3 with hK₃
  set W0 : ℝ := Real.log Nr ^ (4 + C₀) with hW0
  have hlogW : Real.log Nr ≤ W0 := by
    calc Real.log Nr = Real.log Nr ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ W0 := Real.rpow_le_rpow_of_exponent_le hlogN1 (by linarith)
  have hW01 : 1 ≤ W0 := le_trans hlogN1 hlogW
  have hC13 : 1 ≤ C₁ ^ 3 := one_le_pow₀ hC1
  rcases dichotomy hC₁ hYu hX2 hXN hY1 hY2 A hA hsq with h | h
  · -- Case 1
    have h1 : P0 * m ≤ 24 * C₁ * Nr := by
      have : P0 * m ^ 2 ≤ 24 * C₁ * Nr * m :=
        le_trans (mul_le_mul_of_nonneg_right hPP0 (sq_nonneg _)) h
      nlinarith
    have h2 : m * X ≤ 192 * C₁ * Nr * Real.log X := by
      rw [hP0] at h1
      have h1' : X * m ≤ 24 * C₁ * Nr * (8 * Real.log X) := by
        have := h1
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
        linarith
      linarith
    have h3 : m ≤ 192 * C₁ * Z * Real.log X := by
      rw [← hNX]
      rw [show 192 * C₁ * (Nr / X) * Real.log X = (192 * C₁ * Nr * Real.log X) / X by ring]
      rw [le_div_iff₀ hX0]; exact h2
    calc m ≤ 192 * C₁ * Z * Real.log X := h3
      _ ≤ 192 * C₁ * Z * W0 := by
          apply mul_le_mul_of_nonneg_left (hlogXN.trans hlogW); positivity
      _ ≤ K₃ * W0 * Z := by
          have : 192 * C₁ ≤ K₃ := by rw [hK₃]; nlinarith
          have hWZ : 0 ≤ W0 * Z := by positivity
          calc 192 * C₁ * Z * W0 = (192 * C₁) * (W0 * Z) := by ring
            _ ≤ K₃ * (W0 * Z) := mul_le_mul_of_nonneg_right this hWZ
            _ = K₃ * W0 * Z := by ring
  · -- Case 2
    have hE0 : (0 : ℝ) ≤ (E4 A A A A : ℝ) := by positivity
    set Y : ℝ := X ^ 4 / Nr with hY
    have hY0 : 0 ≤ Y := by positivity
    have hYu0 : 0 ≤ K * Y ^ 4 * Real.log (2 * X) ^ C₀ := by positivity
    -- upper bound with E replaced
    have hup : (P0 * m ^ 2) ^ 4 ≤ 98304 * K * C₁ ^ 3 * Y ^ 4 * Real.log (2 * X) ^ C₀ * Nr ^ 3 *
        (m ^ 2 * m ^ (3 - β)) := by
      have hl : (P0 * m ^ 2) ^ 4 ≤ (P * m ^ 2) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hPP0 (sq_nonneg _)) 4
      have hr : 16 * (6144 * (K * Y ^ 4 * Real.log (2 * X) ^ C₀)) * (C₁ * Nr * m) ^ 2 *
          (C₁ * Nr * (E4 A A A A : ℝ)) ≤
          16 * (6144 * (K * Y ^ 4 * Real.log (2 * X) ^ C₀)) * (C₁ * Nr * m) ^ 2 *
          (C₁ * Nr * m ^ (3 - β)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left hE (by positivity)
      calc (P0 * m ^ 2) ^ 4 ≤ (P * m ^ 2) ^ 4 := hl
        _ ≤ _ := h.trans hr
        _ = _ := by ring
    have hm6 : m ^ 2 * m ^ (3 - β) * m ^ (3 + β) = m ^ 8 := by
      rw [mul_assoc, ← Real.rpow_add hm0]
      rw [show (3 - β) + (3 + β) = ((6 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      ring
    have hpos : 0 < m ^ 2 * m ^ (3 - β) := by positivity
    have hmain : P0 ^ 4 * m ^ (3 + β) ≤
        98304 * K * C₁ ^ 3 * Y ^ 4 * Real.log (2 * X) ^ C₀ * Nr ^ 3 := by
      have : (P0 ^ 4 * m ^ (3 + β)) * (m ^ 2 * m ^ (3 - β)) ≤
          (98304 * K * C₁ ^ 3 * Y ^ 4 * Real.log (2 * X) ^ C₀ * Nr ^ 3) *
            (m ^ 2 * m ^ (3 - β)) := by
        calc (P0 ^ 4 * m ^ (3 + β)) * (m ^ 2 * m ^ (3 - β))
            = (P0 * m ^ 2) ^ 4 := by
              rw [mul_pow, ← pow_mul, show 2 * 4 = 8 by norm_num, ← hm6]; ring
          _ ≤ _ := hup
          _ = _ := by ring
      exact le_of_mul_le_mul_right this hpos
    have hP04 : P0 ^ 4 = X ^ 4 / (4096 * Real.log X ^ 4) := by
      rw [hP0, div_pow, mul_pow]; norm_num
    have hlogs : Real.log X ^ 4 * Real.log (2 * X) ^ C₀ ≤ W0 := by
      have e1 : Real.log X ^ 4 ≤ Real.log Nr ^ ((4 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hlogX0.le hlogXN 4
      have e2 : Real.log (2 * X) ^ C₀ ≤ Real.log Nr ^ C₀ :=
        Real.rpow_le_rpow hlog2X0 hlog2XN hC00
      calc Real.log X ^ 4 * Real.log (2 * X) ^ C₀ ≤
            Real.log Nr ^ ((4 : ℕ) : ℝ) * Real.log Nr ^ C₀ :=
            mul_le_mul e1 e2 (by positivity) (by positivity)
        _ = W0 := by
            rw [hW0, ← Real.rpow_add (by linarith)]; push_cast; ring_nf
    set K₂ : ℝ := 4096 * 98304 * K * C₁ ^ 3 with hK₂
    have hK₂1 : 1 ≤ K₂ := by rw [hK₂]; nlinarith
    have hbound : m ^ (3 + β) ≤ K₂ * W0 * Z ^ (3 + β) := by
      rw [← hYZ]
      have hX4 : 0 < X ^ 4 := by positivity
      have hstep : m ^ (3 + β) ≤ (4096 * Real.log X ^ 4) *
          (98304 * K * C₁ ^ 3 * Y ^ 4 * Real.log (2 * X) ^ C₀ * Nr ^ 3) / X ^ 4 := by
        rw [le_div_iff₀ hX4]
        rw [hP04] at hmain
        have := hmain
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
        linarith
      calc m ^ (3 + β) ≤ (4096 * Real.log X ^ 4) *
            (98304 * K * C₁ ^ 3 * Y ^ 4 * Real.log (2 * X) ^ C₀ * Nr ^ 3) / X ^ 4 := hstep
        _ = K₂ * (Real.log X ^ 4 * Real.log (2 * X) ^ C₀) * (Y ^ 4 * Nr ^ 3 / X ^ 4) := by
            rw [hK₂]; ring
        _ ≤ K₂ * W0 * (Y ^ 4 * Nr ^ 3 / X ^ 4) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hlogs (by positivity)
    have hW1 : 1 ≤ K₂ * W0 := by nlinarith
    have hfinal : m ≤ K₂ * W0 * Z := by
      by_contra hc
      push Not at hc
      have hb : 0 < 3 + β := by linarith
      have h1 : (K₂ * W0 * Z) ^ (3 + β) < m ^ (3 + β) :=
        Real.rpow_lt_rpow (by positivity) hc hb
      have h2 : (K₂ * W0) * Z ^ (3 + β) ≤ (K₂ * W0 * Z) ^ (3 + β) := by
        rw [Real.mul_rpow (by positivity) hZ0.le]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hZ0.le _)
        calc K₂ * W0 = (K₂ * W0) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (K₂ * W0) ^ (3 + β) := Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)
      linarith
    calc m ≤ K₂ * W0 * Z := hfinal
      _ ≤ K₃ * W0 * Z := by
          apply mul_le_mul_of_nonneg_right _ hZ0.le
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          rw [hK₃, hK₂]; nlinarith

end Optimization

section SizeBound

open Filter Asymptotics

lemma eventually_log_bound {K₃ c₀ c' : ℝ} (hK : 1 ≤ K₃) (hc₀ : 0 ≤ c₀) (hc' : 0 < c') :
    ∀ᶠ N : ℕ in atTop, 0 < Real.log (Real.log N) ∧
      Real.log K₃ + c₀ * Real.log (Real.log N) ≤ c' * Real.log N / Real.log (Real.log N) := by
  have hlK : 0 ≤ Real.log K₃ := Real.log_nonneg hK
  have hL : ∀ᶠ L : ℝ in atTop, 0 < Real.log L ∧
      Real.log K₃ + c₀ * Real.log L ≤ c' * L / Real.log L := by
    have h1 := (isLittleO_log_rpow_rpow_atTop 2 one_pos).bound
      (c := c' / (2 * (c₀ + 1))) (by positivity)
    have h2 := Real.isLittleO_log_id_atTop.bound (c := c' / (2 * (Real.log K₃ + 1)))
      (by positivity)
    filter_upwards [h1, h2, eventually_gt_atTop (Real.exp 1)] with L hL1 hL2 hL3
    have hL0 : 0 < L := lt_trans (Real.exp_pos 1) hL3
    have hlog1 : 1 < Real.log L := by
      rw [Real.lt_log_iff_exp_lt hL0]; exact hL3
    have hlog0 : 0 < Real.log L := by linarith
    refine ⟨hlog0, ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog0.le _),
      abs_of_nonneg (Real.rpow_nonneg hL0.le _), Real.rpow_one] at hL1
    rw [show Real.log L ^ (2 : ℝ) = Real.log L ^ 2 by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]] at hL1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlog0, id, abs_of_pos hL0] at hL2
    rw [le_div_iff₀ hlog0]
    have e1 : c₀ * Real.log L ^ 2 ≤ c' / 2 * L := by
      have : c₀ * Real.log L ^ 2 ≤ c₀ * (c' / (2 * (c₀ + 1)) * L) :=
        mul_le_mul_of_nonneg_left hL1 hc₀
      have h3 : c₀ * (c' / (2 * (c₀ + 1)) * L) ≤ c' / 2 * L := by
        rw [show c₀ * (c' / (2 * (c₀ + 1)) * L) = (c₀ / (c₀ + 1)) * (c' / 2 * L) by
          field_simp]
        have : c₀ / (c₀ + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        have : 0 ≤ c' / 2 * L := by positivity
        nlinarith
      linarith
    have e2 : Real.log K₃ * Real.log L ≤ c' / 2 * L := by
      have : Real.log K₃ * Real.log L ≤ Real.log K₃ * (c' / (2 * (Real.log K₃ + 1)) * L) :=
        mul_le_mul_of_nonneg_left hL2 hlK
      have h3 : Real.log K₃ * (c' / (2 * (Real.log K₃ + 1)) * L) ≤ c' / 2 * L := by
        rw [show Real.log K₃ * (c' / (2 * (Real.log K₃ + 1)) * L) =
          (Real.log K₃ / (Real.log K₃ + 1)) * (c' / 2 * L) by field_simp]
        have : Real.log K₃ / (Real.log K₃ + 1) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        have : 0 ≤ c' / 2 * L := by positivity
        nlinarith
      linarith
    nlinarith
  have htend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact htend.eventually hL

/-- **Main theorem (size bound), conditional on two external analytic inputs**
(a classical analytic estimate and an unrefereed preprint lemma).
Assume the sup estimate `SupEstimate` (Sobolev–Gallagher type, for trigonometric polynomials of
degree `≤ 2N`) and Yu's Lemma 4 (`YuLemma4`). Then there are absolute constants `c' > 0` and
`N₀` such that for every `N ≥ N₀` and every `A ⊆ [1, N]` with all pair sums (doubles included)
squarefree, `|A| ≤ N^{11/15 - c' / log log N}`. -/
theorem size_bound_of_supEstimate_of_yuLemma4 (hS : SupEstimate) (hY : YuLemma4) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ a ∈ A, ∀ b ∈ A, Squarefree (a + b)) →
        (A.card : ℝ) ≤ (N : ℝ) ^ (11 / 15 - c' / Real.log (Real.log N)) := by
  obtain ⟨C₁, hC₁⟩ := hS
  obtain ⟨C₀, K, hYu⟩ := hY
  set C₁' := max C₁ 1 with hC₁'
  set K' := max K 1 with hK'
  set C₀' := max C₀ 0 with hC₀'
  have hC1' : 1 ≤ C₁' := le_max_right _ _
  have hK1' : 1 ≤ K' := le_max_right _ _
  have hC00' : 0 ≤ C₀' := le_max_right _ _
  have hC₁'' : ∀ N : ℕ, 1 ≤ N → ∀ (c : ℕ → ℂ) (t : ℕ → ℝ),
      (∀ j < N, (j : ℝ) / N ≤ t j ∧ t j ≤ (j + 1) / N) →
      ∑ j ∈ range N, ‖∑ k ∈ range (2 * N + 1), c k * eC (k * t j)‖ ^ 2 ≤
        C₁' * N * ∑ k ∈ range (2 * N + 1), ‖c k‖ ^ 2 := by
    intro N hN c t ht
    refine (hC₁ N hN c t ht).trans ?_
    have : 0 ≤ (N : ℝ) * ∑ k ∈ range (2 * N + 1), ‖c k‖ ^ 2 := by positivity
    calc C₁ * N * ∑ k ∈ range (2 * N + 1), ‖c k‖ ^ 2
        = C₁ * ((N : ℝ) * ∑ k ∈ range (2 * N + 1), ‖c k‖ ^ 2) := by ring
      _ ≤ C₁' * ((N : ℝ) * ∑ k ∈ range (2 * N + 1), ‖c k‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) this
      _ = _ := by ring
  have hYu' : ∀ X Y : ℝ, 2 ≤ X → X ^ ((1 : ℝ) / 8) ≤ Y → Y ≤ X ^ ((1 : ℝ) / 2) →
      ((yuQuadruples X Y).card : ℝ) ≤ K' * Y ^ 4 * Real.log (2 * X) ^ C₀' := by
    intro X Y hX h1 h2
    refine (hYu X Y hX h1 h2).trans ?_
    have hlog : 1 ≤ Real.log (2 * X) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith
    have ha : Real.log (2 * X) ^ C₀ ≤ Real.log (2 * X) ^ C₀' :=
      Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)
    have h0 : 0 ≤ Y ^ 4 * Real.log (2 * X) ^ C₀ := by
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Real.log (2 * X)) C₀
      positivity
    calc K * Y ^ 4 * Real.log (2 * X) ^ C₀ = K * (Y ^ 4 * Real.log (2 * X) ^ C₀) := by ring
      _ ≤ K' * (Y ^ 4 * Real.log (2 * X) ^ C₀) := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
      _ ≤ K' * (Y ^ 4 * Real.log (2 * X) ^ C₀') := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul_of_nonneg_left ha (by positivity)
      _ = _ := by ring
  set K₃ : ℝ := 192 * C₁' + 4096 * 98304 * K' * C₁' ^ 3 with hK₃
  have hK₃1 : 1 ≤ K₃ := by
    have : 1 ≤ C₁' ^ 3 := one_le_pow₀ hC1'
    rw [hK₃]; nlinarith
  have hη : (0 : ℝ) < eta := by unfold eta; norm_num
  set c' : ℝ := 11 * eta / 7680 with hc'
  have hc'0 : 0 < c' := by positivity
  refine ⟨c', hc'0, ?_⟩
  have hev := eventually_log_bound (c₀ := 4 + C₀') hK₃1 (by linarith) hc'0
  have hev2 : ∀ᶠ N : ℕ in atTop, ⌈Real.exp (2 ^ 24)⌉₊ ≤ N ∧ (2 : ℝ) ^ 100 ≤ N :=
    (eventually_ge_atTop _).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((2 : ℝ) ^ 100)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev.and hev2)
  refine ⟨N₀, fun N hN A hAN hsq => ?_⟩
  obtain ⟨⟨hLL0, hlogb⟩, hNe, hN100⟩ := hN₀ N hN
  have hNpos : (0 : ℝ) < N := by linarith
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [h0, Nat.cast_zero]; exact Real.rpow_nonneg hNpos.le _
  obtain ⟨δ, hδ0, hδ1, hcδ, hEδ⟩ := energy_params N hNe
  have hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N := fun a ha => Finset.mem_Icc.mp (hAN ha)
  have hbound := size_given_energy hC1' hK1' hC00' hC₁'' hYu' hN100 hδ0.le hδ1 A hA hsq hpos
    (hEδ A hAN hsq)
  set LL := Real.log (Real.log N) with hLLdef
  -- `K₃ (log N)^{4+C₀'} ≤ N^{c'/LL}`
  have hlogN0 : 0 < Real.log N := Real.log_pos (by linarith)
  have hfac : K₃ * Real.log N ^ (4 + C₀') ≤ (N : ℝ) ^ (c' / LL) := by
    rw [Real.rpow_def_of_pos hNpos, Real.rpow_def_of_pos hlogN0]
    rw [show K₃ * Real.exp (Real.log (Real.log N) * (4 + C₀')) =
      Real.exp (Real.log K₃ + Real.log (Real.log N) * (4 + C₀')) by
        rw [Real.exp_add, Real.exp_log (by linarith)]]
    apply Real.exp_le_exp.mpr
    rw [← hLLdef]
    have : Real.log N * (c' / LL) = c' * Real.log N / LL := by ring
    rw [this]; linarith
  -- exponent comparison
  have hexp : 11 / (15 + δ) ≤ 11 / 15 - 2 * c' / LL := by
    have h1 : 2 * c' / LL ≤ 11 * δ / 240 := by
      rw [hc']
      have : eta / 16 / LL ≤ δ := hcδ
      have e : 2 * (11 * eta / 7680) / LL = 11 / 240 * (eta / 16 / LL) := by ring
      rw [e]; nlinarith
    have h2 : 11 / (15 + δ) + 11 * δ / 240 ≤ 11 / 15 := by
      rw [div_add_div _ _ (by linarith) (by norm_num), div_le_div_iff₀ (by positivity)
        (by norm_num)]
      nlinarith
    linarith
  have hNge1 : (1 : ℝ) ≤ N := by linarith
  calc (A.card : ℝ) ≤ K₃ * Real.log N ^ (4 + C₀') * (N : ℝ) ^ (11 / (15 + δ)) := hbound
    _ ≤ (N : ℝ) ^ (c' / LL) * (N : ℝ) ^ (11 / 15 - 2 * c' / LL) := by
        apply mul_le_mul hfac (Real.rpow_le_rpow_of_exponent_le hNge1 hexp)
          (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hNpos.le _)
    _ = (N : ℝ) ^ (11 / 15 - c' / LL) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring

end SizeBound

end Erdos1109SquarefreeSumsets

