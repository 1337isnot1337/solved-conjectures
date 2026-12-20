import Conjectures.ABSSBackPair

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)
variable (ω : V → Option V)

theorem update_range {a : Cell V} (v : S.allowed a) :
    0 ≤ (A.update ω).w a ∧ (A.update ω).w a ≤ A.clip a := by
  simp only [update]
  split <;> simp [(A.between v).1]

theorem score_new {b : Bool} {x : V} (hx : x ∈ S.live b) :
    (A.update ω).score b x ≤ (A.pairsTest b x).total A ω +
      ((A.spill ω b x).card:ℝ)*A.K^2 := by
  let F (a : State.Arc V) :=
    if ¬probed A.P (edgeTest G b (cell b x a.1) a.2) ω then
      A.clip (cell b x a.1)*A.clip a.2 else 0
  let H (a : State.Arc V) := if a ∈ A.spill ω b x then A.K^2 else 0
  have total : (∑ a ∈ S.arcs b x, H a) = ((A.spill ω b x).card:ℝ)*A.K^2 := by
    unfold H
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have k : (S.arcs b x).filter (fun a => a ∈ A.spill ω b x) = A.spill ω b x := by
      ext
      simp only [mem_filter,spill,and_self_left]
    rw [k]
  have valid (a : State.Arc V) (ha : a ∈ S.arcs b x) :
      S.allowed (cell b x a.1) ∧ S.allowed a.2 :=
    ⟨S.valid.mpr ⟨hx,(S.arc.mp ha).1⟩,(S.arc.mp ha).2.1⟩
  have nf (a : State.Arc V) (ha : a ∈ S.arcs b x) : 0 ≤ F a := by
    have v := valid a ha
    exact ite_nonneg (A.clip_product v.1 v.2).1 le_rfl
  have nh (a : State.Arc V) : 0 ≤ H a := ite_nonneg (sq_nonneg _) le_rfl
  rw [← total]
  change _ ≤ (∑ a ∈ S.arcs b x, F a) + _
  rw [← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (A.arc_sub ω)
    (fun a h _ => add_nonneg (nf a h) (nh a)))
  apply sum_le_sum
  intro a ha
  have m := A.arc_sub ω ha
  have v := valid a m
  have u := A.update_range ω v.1
  have w := A.update_range ω v.2
  have hi := mul_le_mul u.2 w.2 w.1 (A.between v.1).1
  by_cases sp : a ∈ A.spill ω b x
  · apply le_add_of_nonneg_of_le (nf _ m)
    rw [show H a = A.K^2 from ite_eq_left sp]
    exact hi.trans (A.clip_product v.1 v.2).2
  apply le_add_of_le_of_nonneg _ (nh a)
  by_cases p : 0 < (A.update ω).w (cell b x a.1)
  · by_cases q : 0 < (A.update ω).w a.2
    · unfold F
      rw [ite_eq_left (A.arc_ok ω ha p q sp)]
      exact hi
    exact (mul_nonpos_of_nonneg_of_nonpos u.1 (not_lt.mp q)).trans (nf _ m)
  exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp p) w.1).trans (nf _ m)

end Round

end
end ABSS
