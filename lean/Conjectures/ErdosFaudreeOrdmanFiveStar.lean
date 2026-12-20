import Conjectures.ErdosFaudreeOrdmanFiveGram
import Conjectures.ErdosFaudreeOrdmanCappedProfile
import Conjectures.ErdosFaudreeOrdmanStarForms

/-! The large star provides the numerical hypotheses for the
five-cover linear certificate. -/

namespace ErdosFaudreeOrdmanRectangle.Five
open Finset Lift ErdosFaudreeOrdmanRectangle.Star
noncomputable section

def box : Box := ⟨5,650,5,28,500,10000,4500,5000,95918,17698,815595,0,false⟩

variable {Y : Face → Face → ℝ} {x : Face → ℝ}

private theorem repeat_center (h : Dual (masks 5) Y) (i : Fin 5) :
    2*clipped Y univ {i} + clipped Y univ univ ≤ 1 := by
  have mem (a : Fin 3) : (![univ,univ,{i}] a : Face) ∈ masks 5 i := by
    fin_cases a <;> simp [masks]
  have p := h.clipped_profile (by decide : 3 ≤ 5) ![univ,univ,{i}]
    (fun a b _ => ⟨i,mem a,mem b⟩)
  simp [Fin.sum_univ_succ] at p
  linarith only [p,h.clipped_sym univ {i}]

theorem Large.inputs (a : Large Y x) (h : Dual (masks 5) Y) : Inputs box Y := by
  have lower : 9/2 ≤ ∑ i : Fin 5, clipped Y univ {i} :=
    a.2.2.trans (sum_le_sum fun _ _ => le_clipped _ _ _)
  have upper := sum_le_sum (s:=univ) (fun (i : Fin 5) _ => h.clipped_le univ {i})
  have limit := sum_le_sum (s:=univ) (fun (i : Fin 5) _ => repeat_center h i)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    at limit upper
  push_cast at limit upper
  constructor
  · intro i
    change Fin 5 at i
    change ((650:ℕ):ℝ) ≤ 1000*clipped Y univ {i}
    push_cast
    linarith only [(a.2.1 i).2,le_clipped Y univ {i}]
  · change ((500:ℕ):ℝ) ≤ -1000*clipped Y univ univ
    push_cast
    linarith only [limit,lower]
  · change -1000*clipped Y univ univ ≤ ((10000:ℕ):ℝ)
    push_cast
    linarith only [clipped_ge Y univ univ]
  · change ((4500:ℕ):ℝ) ≤ 1000*(∑ i : Fin 5, clipped Y univ {i})
    push_cast
    linarith only [lower]
  · change 1000*(∑ i : Fin 5, clipped Y univ {i}) ≤ ((5000:ℕ):ℝ)
    push_cast
    linarith only [upper]
  simp [box]

end
end ErdosFaudreeOrdmanRectangle.Five
