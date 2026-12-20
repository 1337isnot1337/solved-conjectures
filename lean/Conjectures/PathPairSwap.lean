import Conjectures.PathPairLoad

namespace PathPair.Price
open Finset Real
open scoped Classical
noncomputable section

variable {I A P : Type} [DecidableEq I] [DecidableEq P]
  {t : ℝ} {S : Finset P} {p : P}

/-- For a single resource, subtract the benefit of removing the old
request and add at most the toll of the new request. -/
theorem swap_resource (ht : 0 < t) (C : I → ℕ) (hp : p ∈ S)
    (R : P → A → Finset I) (f : P → Option A) (a : Option A) (i : I) :
    potential t (C i) (load R S (Function.update f p a) i) +
      (if i ∈ route R p (f p) then credit t (C i) (load R S f i) else 0) ≤
    potential t (C i) (load R S f i) +
      (if i ∈ route R p a then toll t (C i) (load R S f i) else 0) := by
  rw [swap_visit hp,add_visit hp R f]
  split_ifs
  · exact add_le_add le_rfl (increment ht _ _)
  · simp only [add_zero,step,le_refl]
  · simp only [add_zero,next_credit,step,le_refl]
  · exact le_rfl

theorem swap_expense [Fintype I] (ht : 0 < t) (C : I → ℕ) (hp : p ∈ S)
    (R : P → A → Finset I) (f : P → Option A) (a : Option A) :
    expense t C R S (Function.update f p a) +
        charge R (fun i => credit t (C i) (load R S f i)) p (f p) ≤
      expense t C R S f + charge R (fun i => toll t (C i) (load R S f i)) p a := by
  have h := sum_le_sum (s := univ) fun i _ => swap_resource ht C hp R f a i
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter] at h
  simp only [filter_mem_eq_inter,univ_inter] at h
  unfold expense charge
  linarith only [h,swap_fee hp f a]

end
end PathPair.Price
