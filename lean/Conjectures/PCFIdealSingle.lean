import Conjectures.PCFIdealEvent

/-! Inside the group, injectivity rules out every collision.
Only the other members of U contribute to a failure at x. -/

namespace PCF
open Finset Real
noncomputable section

variable {V D : Type} [DecidableEq V] [DecidableEq D]

open scoped Classical
variable {Ω : Type} [Fintype Ω] {M : System V D} {F : Ω → V → Option D}
  {x y : V} {c d : D} {Q : ℕ}

theorem System.Law.single (h : M.Law F) {U : Finset V} (hx : x ∈ U) :
    prob (avoids F x (U \ M.group x)) ≤ prob (fun ω => x ∈ singles (F ω) U) := by
  refine prob_mono fun ω avoid => ?_
  obtain ⟨c,hc⟩ := h.full ω x
  refine mem_filter.mpr ⟨hx,by simp [hc],fun y hy eq => ?_⟩
  by_cases same : y ∈ M.group x
  · exact (h.valid ω).inj _ _ same _ hc (eq.trans hc)
  exact (avoid y (mem_sdiff.mpr ⟨hy,same⟩) eq).elim

theorem expected_singletons (F : Ω → V → Option D) (U : Finset V) :
    avg (fun ω => ((singles (F ω) U).card:ℝ)) =
      ∑ i ∈ U, prob (fun ω => i ∈ singles (F ω) U) := by
  unfold prob
  rw [← avg_sum]
  congr 1
  funext ω
  have e : U.filter (fun i => i ∈ singles (F ω) U) = singles (F ω) U := by
    ext i
    simp [singles]
  have aux : (∑ i ∈ U, if i ∈ singles (F ω) U then (1:ℝ) else 0) =
      (singles (F ω) U).card := by rw [← sum_filter,e]; simp
  rw [← aux]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ singles (F ω) U <;> simp [h]

end
end PCF
