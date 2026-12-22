import Conjectures.CostelloUnits

namespace Costello
open Finset
noncomputable section

open scoped Classical

variable {q : ℕ} {I : Type}
  {a : I → ℤ}

def Fits (a : I → ℤ) (w : I → ZMod q) :=
  ∀ i j, (a i:ZMod q)*w j = (a j:ZMod q)*w i

theorem fits_of_eq {w : I → ZMod q} {t : ZMod q} (h : ∀ i, w i = (a i:ZMod q)*t) :
    Fits a w := by
  intro i j
  rw [h,h];ring

theorem fits_iff (ha : Rich a) (hu : InvertibleAt a q) (w : I → ZMod q) :
    Fits a w ↔ ∃! t, ∀ i, w i = (a i:ZMod q)*t := by
  obtain ⟨m,_,_,_,_,_,hm,_⟩ := ha
  obtain ⟨u,he⟩ := hu m hm
  have hh : Function.Bijective (fun x : ZMod q => (a m:ZMod q)*x) := by
    rw [← he];exact u.mulLeft.bijective
  constructor
  · intro hw
    obtain ⟨t,ht⟩ := hh.2 (w m)
    refine ⟨t,fun i => hh.1 ?_,fun s hs => hh.1 ((hs m).symm.trans ht.symm)⟩
    dsimp at ht ⊢
    rw [hw m i,← ht];ring
  · rintro ⟨t,ht,_⟩
    exact fits_of_eq ht

theorem match_sum [NeZero q] [Fintype I] (ha : Rich a) (hu : InvertibleAt a q)
    (w : I → ZMod q) (f : I → ℂ) :
    (∑ t, ∏ i, if w i = (a i:ZMod q)*t then f i else 0) =
      if Fits a w then ∏ i, f i else 0 := by
  have hz (t : ZMod q) (h : ¬∀ i, w i = (a i:ZMod q)*t) :
      (∏ i, if w i = (a i:ZMod q)*t then f i else 0) = 0 := by
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  split
  · rename_i h
    obtain ⟨t,ht,he⟩ := (fits_iff ha hu w).mp h
    rw [sum_eq_single_of_mem t (mem_univ _)]
    · exact prod_congr rfl fun i _ => ite_eq_left (ht i)
    · exact fun s _ hne => hz s fun hs => hne (he s hs)
  · rename_i h
    exact sum_eq_zero fun t _ => hz t fun ht => h (fits_of_eq ht)

end
end Costello
