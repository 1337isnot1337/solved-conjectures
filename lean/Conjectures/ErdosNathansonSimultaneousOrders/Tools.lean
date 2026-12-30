import Conjectures.ErdosNathansonSimultaneousOrders.Auxiliary
import Mathlib.Data.ZMod.Basic

/-!
# Choosing large values in a residue class away from a thin set
-/

namespace ErdosNathansonSimultaneousOrders

open Finset Filter

/-- The number of elements of `R` up to `X`. -/
noncomputable def cnt (R : Set ℕ) (X : ℕ) : ℕ := (R ∩ Set.Iic X).ncard

lemma card_filter_range_eq_cnt (R : Set ℕ) [DecidablePred (· ∈ R)] (X : ℕ) :
    ((range (X + 1)).filter (· ∈ R)).card = cnt R X := by
  rw [cnt, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [and_comm]

/-- A power saving in the count of `R`. -/
def Thin (R : Set ℕ) (α : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, (cnt R X : ℝ) ≤ C * (X : ℝ) ^ α

lemma eventually_rpow_lt (A : ℝ) {e δ : ℝ} (he : e < 1) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, A * (X : ℝ) ^ e < δ * X := by
  have h : Tendsto (fun X : ℕ => A * (X : ℝ) ^ (-(1 - e))) atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show 0 < 1 - e by linarith)).comp
      tendsto_natCast_atTop_atTop).const_mul A
  filter_upwards [h.eventually_lt_const hδ, eventually_gt_atTop 0] with X hX hX0
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX0
  have h1 : (X : ℝ) ^ e = (X : ℝ) ^ (-(1 - e)) * X := by
    conv_rhs => arg 2; rw [← Real.rpow_one (X : ℝ)]
    rw [← Real.rpow_add hX']; congr 1; ring
  rw [h1, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hX hX'

/-- `A + B (cnt R (k X) + 1) ^ n` is eventually smaller than `X / m` if `n α < 1`. -/
lemma eventually_cnt_small {R : Set ℕ} {α : ℝ} (hR : Thin R α) (hα : 0 ≤ α) {n : ℕ}
    (hn : (n : ℝ) * α < 1) (A B k m : ℕ) (hm : 0 < m) :
    ∀ᶠ X : ℕ in atTop, A + B * (cnt R (k * X) + 1) ^ n < X / m := by
  obtain ⟨C, hC0, hC⟩ := hR
  set D : ℝ := (A : ℝ) + B * (C * (k : ℝ) ^ α + 1) ^ n + 2 with hD
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  filter_upwards [eventually_rpow_lt D hn (show (0 : ℝ) < 1 / m by positivity),
    eventually_ge_atTop 1] with X hX hX1
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have h1 : (1 : ℝ) ≤ (X : ℝ) ^ α := Real.one_le_rpow hX' hα
  have h2 : (cnt R (k * X) : ℝ) + 1 ≤ (C * (k : ℝ) ^ α + 1) * (X : ℝ) ^ α := by
    have := hC (k * X)
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← mul_assoc] at this
    rw [add_mul, one_mul]
    exact add_le_add this h1
  have h3 : ((cnt R (k * X) : ℝ) + 1) ^ n ≤
      (C * (k : ℝ) ^ α + 1) ^ n * (X : ℝ) ^ ((n : ℝ) * α) := by
    refine (pow_le_pow_left₀ (by positivity) h2 n).trans_eq ?_
    rw [mul_pow, mul_comm (n : ℝ), Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  have h4 : (1 : ℝ) ≤ (X : ℝ) ^ ((n : ℝ) * α) :=
    Real.one_le_rpow hX' (mul_nonneg (Nat.cast_nonneg _) hα)
  have h5 : ((A + B * (cnt R (k * X) + 1) ^ n : ℕ) : ℝ) + 2 ≤ D * (X : ℝ) ^ ((n : ℝ) * α) := by
    push_cast
    have hA : (A : ℝ) ≤ A * (X : ℝ) ^ ((n : ℝ) * α) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) h4
    have hB := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) B)
    rw [hD, add_mul, add_mul, mul_assoc (B : ℝ)]
    linarith
  have h6 : (X : ℝ) / m < ((X / m : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hm']
    have := Nat.lt_mul_div_succ X hm
    have h7 : (X : ℝ) < (m : ℝ) * (((X / m : ℕ) : ℝ) + 1) := by exact_mod_cast this
    linarith
  have h8 : ((A + B * (cnt R (k * X) + 1) ^ n : ℕ) : ℝ) < ((X / m : ℕ) : ℝ) := by
    rw [one_div_mul_eq_div] at hX
    linarith
  exact_mod_cast h8

/-- A residue class has many members in `[X, 2X]`. -/
lemma exists_in_class {Q X : ℕ} [NeZero Q] (ρ : ZMod Q) (Bad : Finset ℕ) (h : Bad.card < X / Q) :
    ∃ x, X ≤ x ∧ x ≤ 2 * X ∧ (x : ZMod Q) = ρ ∧ x ∉ Bad := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  set f : ℕ → ℕ := fun k => X + (ρ - (X : ZMod Q)).val + Q * k with hf
  have hinj : Function.Injective f := fun a b hab =>
    Nat.eq_of_mul_eq_mul_left hQ (Nat.add_left_cancel hab)
  obtain ⟨x, hx, hxB⟩ : ∃ x ∈ (range (X / Q)).image f, x ∉ Bad := by
    refine exists_mem_notMem_of_card_lt_card ?_
    rwa [card_image_of_injective _ hinj, card_range]
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
  refine ⟨f k, by simp only [hf]; omega, ?_, ?_, hxB⟩
  · have h1 : (ρ - (X : ZMod Q)).val < Q := ZMod.val_lt _
    have h2 : Q * (k + 1) ≤ Q * (X / Q) := Nat.mul_le_mul_left _ (mem_range.1 hk)
    have h3 := Nat.mul_div_le X Q
    rw [Nat.mul_add, mul_one] at h2
    simp only [hf]
    omega
  · simp only [hf]
    push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    ring

/-- A large new element outside a thin set keeping a finite set Sidon. -/
lemma exists_new {R : Set ℕ} {α : ℝ} (hR : Thin R α) (hα : 0 ≤ α) (hα1 : α < 1) (G : Finset ℕ)
    (hG : Sidon (↑G : Set ℕ)) (B0 : ℕ) :
    ∃ a, B0 < a ∧ a ∉ R ∧ a ∉ G ∧ Sidon (↑(insert a G) : Set ℕ) := by
  classical
  set Bad : Finset ℕ := (G ×ˢ G ×ˢ G).image (fun p => p.2.1 + p.2.2 - p.1) ∪
    (G ×ˢ G).image (fun p => (p.1 + p.2) / 2) ∪ G with hBad
  have h := eventually_cnt_small hR hα (n := 1) (by simpa using hα1) Bad.card 1 2 1 one_pos
  obtain ⟨X, hX, hXB⟩ := (h.and (eventually_gt_atTop B0)).exists
  rw [pow_one, one_mul, Nat.div_one] at hX
  set Bad' := Bad ∪ (range (2 * X + 1)).filter (· ∈ R) with hBad'
  have hc : Bad'.card < X / 1 := by
    rw [Nat.div_one]
    refine lt_of_le_of_lt (card_union_le _ _) ?_
    rw [card_filter_range_eq_cnt]
    omega
  obtain ⟨a, ha1, ha2, -, ha⟩ := exists_in_class (Q := 1) 0 Bad' hc
  rw [hBad', mem_union, not_or, mem_filter, mem_range] at ha
  obtain ⟨haB, haR⟩ := ha
  have haG : a ∉ G := fun h => haB (mem_union_right _ h)
  refine ⟨a, by omega, fun h => haR ⟨by omega, h⟩, haG,
    sidon_insert hG haG (fun x hx y hy z hz h => ?_) (fun y hy z hz h => ?_)⟩
  · exact haB (mem_union_left _ (mem_union_left _ (mem_image.2
      ⟨(x, y, z), mem_product.2 ⟨hx, mem_product.2 ⟨hy, hz⟩⟩, by dsimp only; omega⟩)))
  · exact haB (mem_union_left _ (mem_union_right _ (mem_image.2
      ⟨(y, z), mem_product.2 ⟨hy, hz⟩, by dsimp only; omega⟩)))

end ErdosNathansonSimultaneousOrders
