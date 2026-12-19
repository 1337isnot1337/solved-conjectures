import Conjectures.OddEquationQuota

namespace OddEquation
open Finset
noncomputable section

variable {n r : ℕ}

def excess (χ : Fin n → Fin r) (c : Fin r) := pop χ c - quota n c
def debt (χ : Fin n → Fin r) := ∑ c, excess χ c

theorem balanced_of_quota {χ : Fin n → Fin r} (h : ∀ c, pop χ c = quota n c) :
    Balanced χ := by
  intro c d
  rw [h,h,quota,quota]
  split_ifs <;> omega

theorem over_under (hr : 0 < r) (χ : Fin n → Fin r) (hn : ¬Balanced χ) :
    ∃ c d, quota n c < pop χ c ∧ pop χ d < quota n d := by
  have he : (∑ c, pop χ c) = ∑ c : Fin r, quota n c := (pop_sum χ).trans (quota_sum hr n).symm
  have h : ∃ c, quota n c < pop χ c := by
    by_contra! hh
    apply hn
    apply balanced_of_quota
    intro c
    exact (hh c).eq_or_lt.resolve_right fun hlt =>
      he.not_lt (sum_lt_sum (fun d _ => hh d) ⟨c,mem_univ _,hlt⟩)
  obtain ⟨c,hc⟩ := h
  have hd : ∃ d, pop χ d < quota n d := by
    by_contra! hh
    exact he.not_gt (sum_lt_sum (fun d _ => hh d) ⟨c,mem_univ _,hc⟩)
  obtain ⟨d,hd⟩ := hd
  exact ⟨c,d,hc,hd⟩

theorem edit_pop (χ : Fin n → Fin r) (j : Fin n) (d c : Fin r) :
    pop (Function.update χ j d) c + (if c = χ j then 1 else 0) =
      pop χ c + (if c = d then 1 else 0) := by
  simp only [pop,← sum_boole_nat]
  rw [← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (fun i => if c = χ i then 1 else 0)
    (mem_univ j),Function.update_self]
  have he : (∑ i ∈ univ.erase j, if c = Function.update χ j d i then 1 else 0) =
      ∑ i ∈ univ.erase j, if c = χ i then 1 else 0 :=
    sum_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [he];omega

theorem reduce_debt (hr : 0 < r) (χ : Fin n → Fin r) (hn : ¬Balanced χ) :
    ∃ (ψ : Fin n → Fin r) (j : Fin n), Off j (indicate ψ) (indicate χ) ∧ debt ψ < debt χ := by
  obtain ⟨a,b,ha,hb⟩ := over_under hr χ hn
  have hne : a ≠ b := fun h => (h ▸ ha : quota n b < pop χ b).not_gt hb
  have hp : 0 < pop χ a := by omega
  obtain ⟨j,hj⟩ := card_pos.mp hp
  have he := (mem_filter.mp hj).2
  let ψ := Function.update χ j b
  have h (c : Fin r) : pop ψ c + (if c = a then 1 else 0) =
      pop χ c + (if c = b then 1 else 0) := by rw [he];exact edit_pop _ _ _ _
  refine ⟨ψ,j,fun c i hi => ?_,sum_lt_sum ?_ ⟨a,mem_univ _,?_⟩⟩
  · simp [indicate,ψ,hi]
  · intro c _
    have h' := h c
    unfold excess
    by_cases hu : c = b
    · subst c;simp [hne.symm] at h';omega
    · rw [ite_eq_right hu] at h'
      omega
  · have h' := h a
    simp [hne] at h'
    unfold excess
    omega

end
end OddEquation
