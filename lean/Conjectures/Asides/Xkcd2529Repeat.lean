import Conjectures.Asides.Xkcd2529Selected
import Conjectures.Asides.Xkcd2529Rare

/-! # One cheap event cannot hold on nearly every disjoint block -/

namespace MarbleWalk
open Finset Filter
open scoped Classical
noncomputable section

theorem weight_union_bound {ι : Type} {n : ℕ} {P : Path → Prop}
    (s : Finset ι) (A : ι → Path → Prop)
    (h : ∀ w, SAW n w → P w → ∃ i ∈ s, A i w) {z : ℝ}
    (ha : ∀ i ∈ s, weight n (A i) ≤ z) :
    weight n P ≤ (s.card:ℝ) * z := by
  rw [weight_eq]
  apply (mul_le_mul_of_nonneg_left (chance_cover s A h) (weight_nonneg _ _)).trans
  rw [Finset.mul_sum]
  refine (sum_le_card_nsmul s _ z ?_).trans_eq (nsmul_eq_mul _ _)
  intro i hi
  rw [← weight_eq]
  exact ha i hi

theorem excess_exists (m : ℕ) : ∃ u : ℝ, 0 ≤ u ∧ Excess m u := by
  obtain ⟨i,_,hi⟩ := (range (m+1)).exists_max_image (fun j => logCount j - j*Real.log μ)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  exact ⟨_,sub_nonneg.mpr (count_floor i),fun j hj => hi j (mem_range.mpr (by omega))⟩

namespace Patterns

def escapes (m n : ℕ) (P : Path → Prop) (w : Path) :=
  (range (n/m)).filter fun j => ¬P (piece w (m*j) (m+1))

variable {P : Path → Prop} {m n : ℕ} {u : ℝ}

private theorem restrict (hm : 0 < m) (hl : LocalEvent P) (hp : weight m P ≤ Real.exp (-4))
    (ex : Excess m u) {S : Finset ℕ} (hs : S ⊆ range (n/m)) :
    weight n (Selected m S P) ≤
      Real.exp (u + ((n/m:ℕ):ℝ)*u + (S.card:ℝ)*(-4-u)) := by
  have h : weight m P ≤ Real.exp u * Real.exp (-4-u) := by
    rw [← Real.exp_add,add_sub_cancel]
    exact hp
  have e := selected_weight_raw hl ex h hs
  have split : weight n (Selected m S P) ≤
      weight (n%m) (fun _ => True) * weight (m*(n/m)) (Selected m S P) := by
    conv => lhs; arg 1; rw [← Nat.mod_add_div n m]
    apply split_weight
    intro a b ha hb H
    refine ⟨trivial,fun j hj => ?_⟩
    have he : m*j+(m+1) ≤ m*(n/m)+1 := by
      rw [← Nat.add_assoc,← Nat.mul_succ]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left m (mem_range.mp (hs hj))) 1
    have he' := H j hj
    rw [piece_of_left ha hb he] at he'
    exact hl _ _ he'
  apply split.trans
  apply (mul_le_mul (ex.bound (Nat.mod_lt _ hm).le) e (weight_nonneg _ _) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,add_assoc u]

theorem repeat_rare (hm : 0 < m) (hl : LocalEvent P) (hp : weight m P ≤ Real.exp (-4)) :
    ∃ α : ℝ, 0 < α ∧ Rare (fun n w => ((escapes m n P w).card:ℝ) ≤ α*n) := by
  obtain ⟨u,hu,ex⟩ := excess_exists m
  let α := (1 / (m:ℝ)) / (4+u)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h₀ : 0 < 4+u := by positivity
  have hα : α*(4+u) = 1/m := div_mul_cancel₀ _ h₀.ne'
  refine ⟨α,by unfold α; positivity,Rare.of_bound (C := u+3) (c := 1/(m:ℝ)) (by positivity) ?_⟩
  refine Eventually.of_forall fun n => ?_
  let k := n/m
  let T := (range k).powerset.filter fun S => (k:ℝ) - (S.card:ℝ) ≤ α*n
  have hT : (T.card:ℝ) ≤ (2:ℝ)^k := by
    have h : T.card ≤ (range k).powerset.card := card_filter_le _ _
    rw [card_powerset,card_range] at h
    exact_mod_cast h
  have hk : (1/(m:ℝ))*n < (k:ℝ)+1 := by
    rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ hm']
    have : n < (k+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self k)
    exact_mod_cast this
  have hB : weight n (fun w => ((escapes m n P w).card:ℝ) ≤ α*n) ≤
      (T.card:ℝ)*Real.exp (u+1 - 3*k) := by
    apply weight_union_bound T (fun S => Selected m S P)
    · intro w _ hw
      let S := (range k).filter fun j => P (piece w (m*j) (m+1))
      have e : S.card + (escapes m n P w).card = k :=
        (card_filter_add_card_filter_not (s := range k) (fun j => P (piece w (m*j) (m+1)))).trans (card_range _)
      have e' : (S.card:ℝ) + ((escapes m n P w).card:ℝ) = k := by exact_mod_cast e
      exact ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),by linarith⟩,
        fun _ hj => (mem_filter.mp hj).2⟩
    · intro S hS
      obtain ⟨hs,hc⟩ := mem_filter.mp hS
      apply (restrict hm hl hp ex (mem_powerset.mp hs)).trans
      rw [Real.exp_le_exp]
      change u + (k:ℝ)*u + (S.card:ℝ)*(-4-u) ≤ _
      linarith [mul_le_mul_of_nonneg_right hc h₀.le,congrArg (· * (n:ℝ)) hα]
  apply hB.trans
  apply (mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le).trans
  rw [← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k),Nat.cast_nonneg (α := ℝ) k]

end Patterns
end
end MarbleWalk
