import Conjectures.PCFLocalBound
import Conjectures.PCFProbLocal

/-! Apply the finite symmetric local lemma to test events on independent
vertex tapes. Disjointness from the support of each distant event gives
independence from the whole conjunction. -/

namespace PCF
open Finset CliqueFreePacking
open scoped Classical
noncomputable section

private theorem prob_member {Ω : Type} [Fintype Ω] (S : Finset Ω) :
    Sampling.prob uni S = prob (fun ω => ω ∈ S) := by
  unfold Sampling.prob prob avg Drift.mean
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  congr 1
  ext x
  simp

variable {V C W : Type} [DecidableEq V] [Fintype V] [Fintype W] [Nonempty W]
  {N : V → Finset V} {A : V → Finset C} {B T : Finset (Finset V)}
  {Q L M : ℕ} {K ξ : ℝ}

theorem Data.simultaneous (h : Data N A T B Q L M K ξ) (hq : 2 ≤ Q) (r : ℕ)
    (bad : Finset V → (V → W) → Prop)
    (loc : ∀ S ∈ T, Reads (reach N B r S) (bad S))
    (rare : ∀ S ∈ T, 4*((Q:ℝ)^(6*r+2)+1)*prob (bad S) ≤ 1) :
    ∃ ω, ∀ S ∈ T, ¬ bad S ω := by
  let ok (S : T) (ω : V → W) := ¬ bad S.val ω
  suffices ∃ ω, ∀ S : T, ok S ω by
    obtain ⟨ω,hω⟩ := this
    exact ⟨ω,fun S hS => hω ⟨S,hS⟩⟩
  refine Sampling.symmetric (ok:=ok) uni_nonneg uni_sum (dependencies N B T r)
    (Q^(6*r+2)) (h.dependency_card hq r) ?_ ?_
  · intro S U _ dis
    simp only [prob_member,mem_inter,Sampling.bad,mem_filter,mem_univ,true_and,ok,
      not_not,Sampling.mem_avoid]
    apply prob_separate (loc _ S.property)
    intro u v eq
    refine forall_congr' fun D => forall_congr' fun hd => not_congr
      (loc _ D.property u v fun x hx => eq x ?_)
    intro hs
    exact disjoint_left.mp dis hd (mem_filter.mpr ⟨mem_univ _,
      not_disjoint_iff.mpr ⟨x,hs,hx⟩⟩)
  · intro S
    simp only [prob_member,Sampling.bad,mem_filter,mem_univ,true_and,ok,not_not,Nat.cast_pow]
    exact rare _ S.property

end
end PCF
