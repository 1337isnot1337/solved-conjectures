import Conjectures.CliqueFreePackingSharpFlags

/-! # Expected normalized retention on a row, column or cell -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

variable {I : Type}

def ratio (q : I → ℝ) (S U : Finset I) :=
  idleMass q U / (1 - ∑ i ∈ S, q i)

theorem clear_expect [Fintype I] [DecidableEq I] (q : I → ℝ) (X : Finset I) (d : ℝ) :
    mean (law q) (fun ω => clear X ω / d) = idleMass q X / d := by
  have a (ω : I → Bool) : quiet ∅ ω := by simp [quiet]
  have e : mean (law q) (fun ω => clear X ω) = idleMass q X := by
    simpa only [a,and_true,clear,show idleMass q ∅ = 1 by simp [idleMass],mul_one] using
      quiet_mean q (U:=X) (N:=∅) (by simp) 1
  unfold mean at e ⊢
  simp only [← mul_div_assoc,← sum_div,e]

theorem product_close {θ x y c d : ℝ} (hx : 1 ≤ x ∧ x ≤ 1+c*θ^2)
    (hy : 1 ≤ y ∧ y ≤ 1+d*θ^2) (hc : 0 ≤ c) (hy' : y ≤ 2) :
    1 ≤ x*y ∧ x*y ≤ 1+(2*c+d)*θ^2 := by
  refine ⟨one_le_mul_of_one_le_of_one_le hx.1 hy.1,?_⟩
  have e := mul_le_mul_of_nonneg_right hx.2 (zero_le_one.trans hy.1)
  have h := mul_le_mul_of_nonneg_left hy' (mul_nonneg hc (sq_nonneg θ))
  linarith only [e,h,hy.2]

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {N : Cell B k V → Finset (Cell B k V)} {q : Cell B k V → ℝ}
    {D : B → Board k V} {θ : ℝ} {i j : Cell B k V}

theorem Neighbors.away (h : Neighbors N D) (i : Cell B k V)
    {S : Finset (Cell B k V)} (hs : S ⊆ support D i.1) : Disjoint (N i) S := by
  exact disjoint_left.mpr fun j hj h' => h.external i j hj (mem_filter.mp (hs h')).2.1.symm

theorem different_axes (D : B → Board k V) (i : Cell B k V) {j : Cell B k V}
    (hr : j ∈ rowSet D i) (hc : j ∈ colSet D i) : j = i :=
  Prod.ext (mem_filter.mp (resource_iff.mp hr).1).2.1
    (Prod.ext (resource_iff.mp hr).2 (resource_iff.mp hc).2)

theorem row_subset (D : B → Board k V) (i : Cell B k V) :
    rowSet D i ⊆ support D i.1 := fun _ hj => (resource_iff.mp hj).1

theorem col_subset (D : B → Board k V) (i : Cell B k V) :
    colSet D i ⊆ support D i.1 := fun _ hj => (resource_iff.mp hj).1

namespace Rare
variable (h : Rare N q D θ)
include h

theorem ratio_bound {S : Finset (Cell B k V)} (hs : ∑ j ∈ S, q j ≤ θ) :
    1 ≤ ratio q S S ∧ ratio q S S ≤ 1+2*θ^2 := by
  have a : 0 ≤ ∑ j ∈ S, q j := sum_nonneg fun _ _ => h.nonneg _
  have hi := pow_le_pow_left₀ a hs 2
  have hp : 0 < 1-∑ j ∈ S, q j := by linarith only [hs,h.small]
  obtain ⟨lo,up,_⟩ := idle_bounds h.nonneg (fun j => (h.lt_one j).le) S
  rw [ratio,le_div_iff₀ hp,one_mul,div_le_iff₀ hp]
  exact ⟨lo,up.trans (by
    linarith only [hi,mul_nonneg (sq_nonneg θ)
      (show 0 ≤ 1-2*(∑ j ∈ S, q j) by linarith only [hs,h.small])])⟩

variable [DecidableEq B] [DecidableEq V]

theorem erased_ratio {S : Finset (Cell B k V)} (hi : i ∈ S) (hs : ∑ j ∈ S, q j ≤ θ) :
    1 ≤ ratio q S (S.erase i) ∧ ratio q S (S.erase i) ≤ 1+3*θ^2 := by
  have a : 0 ≤ ∑ j ∈ S.erase i, q j := sum_nonneg fun _ _ => h.nonneg _
  have e := sum_erase_add S q hi
  have hh := sum_le_sum_of_subset_of_nonneg (erase_subset i S) (fun j _ _ => h.nonneg j)
  have hi' := pow_le_pow_left₀ a (hh.trans hs) 2
  have hp : 0 < 1-∑ j ∈ S, q j := by linarith only [hs,h.small]
  obtain ⟨lo,up,_⟩ := idle_bounds h.nonneg (fun j => (h.lt_one j).le) (S.erase i)
  rw [ratio,le_div_iff₀ hp,one_mul,div_le_iff₀ hp]
  exact ⟨(sub_le_sub_left hh _).trans lo,up.trans (by
    linarith only [hi',h.tiny i,e,mul_nonneg (sq_nonneg θ)
      (show 0 ≤ 1-3*(∑ j ∈ S, q j) by linarith only [hs,h.small])])⟩

theorem retain_mean {S : Finset (Cell B k V)} (hs : ∑ j ∈ S, q j ≤ θ) :
    1 ≤ mean (law q) (retain q S) ∧ mean (law q) (retain q S) ≤ 1+2*θ^2 := by
  unfold retain
  rw [clear_expect]
  exact h.ratio_bound hs

theorem test_mean (hn : Neighbors N D) (z : Fin k ⊕ V) (i : Cell B k V) :
    1 ≤ mean (law q) (testFlag N q D z i) ∧
      mean (law q) (testFlag N q D z i) ≤ 1+2*θ^2 := by
  let U := opposite D z i
  have e : testFlag N q D z i = resourceTest q (∑ j ∈ U, q j) (N i) U := by
    funext ω
    exact mul_comm _ _
  rw [e,resource_identity h.lt_one _ (hn.away i (opposite_subset D z i))]
  exact h.ratio_bound (opposite_rate z h)

end Rare
end
end CliqueFreePacking.Sharp
