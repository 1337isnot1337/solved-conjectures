import Conjectures.ABSSFlowProduct

/-! An asymmetric local lemma on independent coordinates and events that read two coordinates. -/

namespace ABSS.Flow
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {cost : V × V → ℝ}
variable {S : Type} [Fintype S] {p : V → S → ℝ}

theorem avoid_pairs (bad : V × V → (V → S) → Prop)
    (nn : ∀ z s, 0 ≤ p z s) (one : ∀ z, ∑ s, p z s = 1)
    (reads : ∀ (e : V × V) (x y : V → S), x e.1 = y e.1 → x e.2 = y e.2 → (bad e x ↔ bad e y))
    (sym : ∀ x y, cost (x,y) = cost (y,x))
    (row : ∀ x, ∑ y, cost (x,y) ≤ 1/16)
    (bound : ∀ e, chance (law p) (bad e) ≤ cost e) :
    ∃ ω, (∀ z, 0 < p z (ω z)) ∧ ∀ x y, ¬ bad (x,y) ω := by
  have nonneg := law_nonneg nn
  have cn (e) := (chance_nonneg nonneg _).trans (bound e)
  have rare (e) (T : Finset (V × V)) (h : Disjoint T (near e)) :
      chance (law p) (fun ω => bad e ω ∧ avoid bad T ω) ≤
        cost e * chance (law p) (avoid bad T) := by
    refine (law_independent one {e.1,e.2} (bad e) (avoid bad T) ?_ ?_).trans_le
      (mul_le_mul_of_nonneg_right (bound e) (chance_nonneg nonneg _))
    · exact fun x y a => reads e x y (a _ (by simp)) (a _ (by simp))
    intro x y a
    have eq (f) (hf : f ∈ T) : bad f x ↔ bad f y := by
      obtain ⟨l,r⟩ := separate (show f ∉ near e from disjoint_left.mp h hf)
      exact reads f x y (a _ l) (a _ r)
    exact ⟨fun b f hf => (eq f hf).not.mp (b f hf),
      fun b f hf => (eq f hf).not.mpr (b f hf)⟩
  obtain ⟨ω,hw,good⟩ := local_lemma (law_sum one) nonneg near cn
    (near_budget cn sym row) rare (by intro e; simp [near])
  refine ⟨ω,?_,fun x y => good (x,y)⟩
  intro z
  exact lt_of_le_of_ne (nn z _) (fun h =>
    hw.ne' (prod_eq_zero (mem_univ z) h.symm))

end
end ABSS.Flow
