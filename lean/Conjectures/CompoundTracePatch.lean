import Conjectures.CompoundTraceBipartite

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}


theorem congr (hE : ∀ i ∈ R, ∀ j ∈ C, E i j = F i j)
    (hr : ∀ i ∈ R, r i = u i) (hc : ∀ j ∈ C, c j = v j) :
    Z E r c R C = Z F u v R C := by
  apply sum_congr rfl
  intro M hM
  have h := mem_family.mp hM
  have he : (∏ p ∈ M, E p.1 p.2) = ∏ p ∈ M, F p.1 p.2 :=
    prod_congr rfl fun p hp => hE _ (h.cell hp).1 _ (h.cell hp).2
  unfold weight
  rw [he,prod_congr (s₁:=R \ rows M) rfl (fun i hi => hr i (mem_sdiff.mp hi).1),
    prod_congr (s₁:=C \ cols M) rfl (fun j hj => hc j (mem_sdiff.mp hj).1)]

theorem row_change (hi : i ∈ R) (h0 : r i = 0) (hu : ∀ k, k ≠ i → u k = r k) :
    Z E u c R C = Z E r c R C + u i * Z E r c (R.erase i) C := by
  have he (T : Finset I) : Z E u c (R.erase i) T = Z E r c (R.erase i) T :=
    congr (fun _ _ _ _ => rfl) (fun k hk => hu k (mem_erase.mp hk).1) (fun _ _ => rfl)
  rw [expand_row E u c hi,expand_row E r c hi,h0,zero_mul,zero_add,add_comm]
  simp only [he]

theorem col_change (hj : j ∈ C) (h0 : c j = 0) (hv : ∀ k, k ≠ j → v k = c k) :
    Z E r v R C = Z E r c R C + v j * Z E r c R (C.erase j) := by
  rw [transpose,transpose E r c,transpose E r c]
  exact row_change hj h0 hv

def wire (E : I → I → ℝ) (i j : I) := fun a b =>
  E a b + if (a,b) = (i,j) then 1 else 0

theorem wire_pos (hE : Positive E) (i j : I) : Positive (wire E i j) :=
  fun a b => add_nonneg (hE a b) (by split <;> norm_num)

theorem attach (E : I → I → ℝ) (hi : i ∈ R) (hj : j ∈ C) :
    Z (wire E i j) r c R C = Z E r c R C + Z E r c (R.erase i) (C.erase j) := by
  have he (T : Finset I) :
      Z (wire E i j) r c (R.erase i) T = Z E r c (R.erase i) T :=
    congr (fun k hk _ _ => by simp [wire,(mem_erase.mp hk).1])
      (fun _ _ => rfl) (fun _ _ => rfl)
  rw [expand_row _ r c hi, expand_row E r c hi C]
  simp only [he,wire,Prod.mk.injEq,true_and,add_mul,sum_add_distrib]
  simp [hj,add_assoc]

end
end CompoundTrace
