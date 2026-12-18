module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteWeights.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteDecoder
public import Conjectures.Erdos66RemoteCyclic
public import Mathlib.Data.Fintype.BigOperators

/-! Weighted transport of old tests. All 32 borrows are allowed.
Multiplicities are retained in the transport even when the old points
or their translates have equal images. -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

variable {q : ℕ} {P D : Finset ℕ} {F : Type*} [Field F]

def scale (q : ℕ) (P : Finset ℕ) : ℝ :=
  if (P.card : ℝ) ≤ √(q : ℝ) then 1 else √(q : ℝ) / P.card

theorem scale_pos (hq : 0 < q) (P : Finset ℕ) : 0 < scale q P := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  unfold scale
  split_ifs with h
  · exact zero_lt_one
  · exact div_pos (Real.sqrt_pos.mpr hq') ((Real.sqrt_nonneg _).trans_lt (lt_of_not_ge h))

theorem scale_bounds (q : ℕ) (P : Finset ℕ) : scale q P ∈ Set.Icc (0 : ℝ) 1 := by
  unfold scale
  split_ifs with h
  · exact ⟨zero_le_one,le_rfl⟩
  · have hs := (Real.sqrt_nonneg _).trans_lt (lt_of_not_ge h)
    exact ⟨by positivity, (div_le_one hs).mpr (le_of_not_ge h)⟩

theorem scale_total (q : ℕ) (P : Finset ℕ) : P.card * scale q P ≤ √(q : ℝ) := by
  unfold scale
  split_ifs with h
  · simpa using h
  · have hs := (Real.sqrt_nonneg _).trans_lt (lt_of_not_ge h)
    rw [mul_div_cancel₀ _ hs.ne']

theorem unscale {a b : ℝ} (hq : 0 < q) (hb : 0 ≤ b) (h : a*scale q P ≤ b) :
    a ≤ b * (1+P.card / √(q : ℝ)) := by
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)
  have hs : 1 ≤ (1+P.card / √(q : ℝ)) * scale q P := by
    unfold scale
    split_ifs with h'
    · rw [mul_one]
      exact le_add_of_nonneg_right (by positivity)
    · have hp := hsq.trans (lt_of_not_ge h')
      rw [add_mul, div_mul_div_cancel₀ hsq.ne', div_self hp.ne']
      exact le_add_of_nonneg_left (by positivity)
  rw [← mul_le_mul_iff_left₀ (scale_pos hq P), mul_assoc]
  exact h.trans (le_mul_of_one_le_right hb hs)

namespace Decoder

variable (R : Decoder F q)

def weight (P : Finset ℕ) (x : Planes F) : ℝ :=
  ∑ h ∈ R.H, ∑ y ∈ P, if R.π y + h = x then scale q P else 0

theorem weight_nonneg (P : Finset ℕ) (x : Planes F) : 0 ≤ R.weight P x :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by
    split_ifs <;> first | exact (scale_bounds q P).1 | exact le_rfl

theorem weight_le (hp : ∀ y ∈ P, y < q) (x : Planes F) :
    R.weight P x ≤ (R.H.card : ℝ) * R.K := by
  rw [weight, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun h _ ↦ ?_
  calc
    _ ≤ ∑ y ∈ P, if R.π y = x - h then (1 : ℝ) else 0 := by
      refine sum_le_sum fun y _ ↦ ?_
      simp only [← eq_sub_iff_add_eq]
      split_ifs <;> first | exact (scale_bounds q P).2 | exact le_rfl
    _ ≤ (R.K : ℝ) := by
      rw [sum_boole]
      exact Nat.cast_le.mpr ((card_le_card
        (filter_subset_filter _ (show P ⊆ range q from fun y hy ↦ mem_range.mpr (hp y hy)))).trans
          (R.size _))

variable [Fintype F]

theorem weight_sum (P : Finset ℕ) (g : Planes F → ℝ) :
    (∑ x, R.weight P x * g x) = ∑ y ∈ P, ∑ h ∈ R.H, scale q P * g (R.π y + h) := by
  simp only [weight,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [sum_comm]
  simp

theorem weight_total (P : Finset ℕ) :
    (∑ x, R.weight P x) ≤ (R.H.card : ℝ) * √(q : ℝ) := by
  have h := R.weight_sum P (fun _ ↦ 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at h
  rw [h,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (scale_total q P) (Nat.cast_nonneg _)

/-- The ordinary target n ignores the slope indices. Each admissible pair
gives one actual borrow and contributes its full scaled weight. -/
theorem weighted_pairs (hd : ∀ x ∈ D, x < q) (hp : ∀ y ∈ P, y < q)
    {A : Planes F → Prop} (ha : ∀ x ∈ D, A (R.π x)) (n : ℕ) :
    (sumPairs D P n).card * scale q P ≤
      ∑ z, if A (R.π n - z) then R.weight P z else 0 := by
  let g := fun z ↦ if A (R.π n - z) then (1 : ℝ) else 0
  have hg (z : Planes F) : 0 ≤ g z := by unfold g; split_ifs <;> simp
  have he : (∑ z, if A (R.π n - z) then R.weight P z else 0) =
      ∑ z, R.weight P z * g z := by simp [g,mul_ite]
  rw [he,R.weight_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum_of_injOn Prod.snd ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' he
    have he₁ : x+y=n := (mem_filter.mp h).2
    have he₂ : x'+y'=n := (mem_filter.mp h').2
    change y=y' at he
    exact Prod.ext (show x=x' by omega) he
  · exact image_subset_iff.mpr fun _ h ↦ (mem_product.mp (mem_filter.mp h).1).2
  · rintro ⟨x,y⟩ h
    obtain ⟨h',he⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp h'
    obtain ⟨u,hu,hu'⟩ := R.borrow x (hd x hx) y (hp y hy)
    change x+y=n at he
    rw [he,← sub_add_eq_sub_sub] at hu'
    refine le_trans ?_ (single_le_sum (f := fun u ↦ scale q P * g (R.π y + u))
      (fun u _ ↦ mul_nonneg (scale_bounds q P).1 (hg _)) hu)
    simp [g,hu',ha x hx]
  · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (scale_bounds q P).1 (hg _)

theorem cyclic_of_weights (hq : 0 < q) (hd : ∀ x ∈ D, x < q) (hp : ∀ y ∈ P, y < q)
    {A : Planes F → Prop} (ha : ∀ x ∈ D, A (R.π x)) {B : ℝ} (hb : 0 ≤ B)
    (hw : ∀ v, (∑ z, if A (v - z) then R.weight P z else 0) ≤ B) :
    CyclicBound q P D (2*B * (1 + P.card / √(q : ℝ))) := by
  apply CyclicBound.swap
  intro v _
  have hs : cyclicPairs q D P v ⊆ sumPairs D P v ∪ sumPairs D P (v+q) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨⟨hx,hy⟩,he⟩ := mem_cyclicPairs.mp hxy
    change (x+y)%q = v at he
    have hm := mk_mem_product hx hy
    by_cases hl : x+y < q
    · rw [Nat.mod_eq_of_lt hl] at he
      exact mem_union_left _ (mem_filter.mpr ⟨hm,he⟩)
    · have hx' := hd x hx
      have hy' := hp y hy
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (show x+y-q<q by omega)] at he
      exact mem_union_right _ (mem_filter.mpr ⟨hm,show x+y=v+q by omega⟩)
  apply unscale hq (by positivity)
  have hcard := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hs).trans (card_union_le _ _))
  rw [Nat.cast_add] at hcard
  apply (mul_le_mul_of_nonneg_right hcard (scale_bounds q P).1).trans
  rw [add_mul, two_mul]
  exact add_le_add ((R.weighted_pairs hd hp ha v).trans (hw _))
    ((R.weighted_pairs hd hp ha (v+q)).trans (hw _))

end Decoder
end Erdos66.Remote
