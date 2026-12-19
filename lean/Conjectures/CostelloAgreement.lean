import Conjectures.CostelloCompatibility
import Conjectures.CostelloSmooth

namespace Costello
open Finset
noncomputable section

open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {a : I → ℤ}
    {q p : ℕ} [NeZero q] [NeZero p] {s : Finset (ZMod q)}

theorem transferred_mono (ha : Rich a) (hu : InvertibleAt a p)
    (F : s → ZMod p) (f : ZMod q → ℝ) :
    (mono a (transport F f):ℂ) =
      (∑ x : I → s × s, if Fits a (fun i => rightFreq F (x i))
        then ∏ i, hat f (leftFreq (x i)) else 0) / (s.card:ℂ)^Fintype.card I := by
  rw [mono_hat]
  simp only [transport_hat,prod_div_distrib,prod_const,card_univ,Fintype.prod_sum,← sum_div]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun x _ => match_sum ha hu _ _

theorem agreement (ha : Rich a) (hu : InvertibleAt a q) (hv : InvertibleAt a p)
    {F : s → ZMod p} (hF : Preserves a s F) (f : ZMod q → ℝ) :
    mono a (transport F f) = mono a (smooth s f) := by
  apply Complex.ofReal_injective
  rw [smooth,transferred_mono ha hv,transferred_mono ha hu]
  congr 1
  apply sum_congr rfl
  intro x _
  have he : Fits a (fun i => rightFreq F (x i)) ↔
      Fits a (fun i => rightFreq (s:=s) Subtype.val (x i)) := by
    unfold Fits
    exact forall_congr' fun i => forall_congr' fun j => hF.compatible i j _ _ _ _
  simp only [he]

end
end Costello
