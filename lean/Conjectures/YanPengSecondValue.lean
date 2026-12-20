import Conjectures.YanPengSecondMissing
import Conjectures.YanPengSecondWeighted

/-! A maximizer reaching the deleted-clique value has at most t−1
positive entries. This includes equality at the comparison value. -/

namespace YanPengSparsePerfection

open Finset

variable {r t : ℕ} {V : Type} [Fintype V] [DecidableEq V]
  {G : Finset (Finset V)} {F : Finset (Finset (Fin t))}
  {e : Finset (Fin (t-1))}

theorem ShiftedCriterion.support_small (criterion : ShiftedCriterion r t F)
    (hr : 3 ≤ r) (hG : IsUniform r G) (free : ¬ Embeds F G)
    {x : V → ℝ} (hx : x ∈ simplex V) (best : IsMaxOn (lagPoly r G) (simplex V) x)
    (high : dval r (t-2) ≤ lagPoly r G x) :
    (univ.filter fun i => 0 < x i).card ≤ t-1 := by
  by_contra! low
  exact free (criterion G x hG hx (by omega)
    (fun _ hi => high.trans (lagPoly_le_link_of_max (by omega) hG hx best hi)))

theorem ShiftedCriterion.second_bound (criterion : ShiftedCriterion r t F)
    (hr : 3 ≤ r) (ht : r*r+2 ≤ t) (big : r.factorial+1 ≤ t)
    (he : e.card = r) (hG : IsUniform r G) (free : ¬ Embeds F G)
    (no : ¬ Embeds (complete r (t-1)) G) :
    lagrangian r G ≤ lagrangian r (deleted r e) := by
  have base : dval r (t-2) ≤ lagrangian r (deleted r e) := by
    rw [show t-2 = t-1-1 by omega]
    exact deleted_threshold hr (by omega) (by omega) he
  rcases isEmpty_or_nonempty V with h|h
  · have empty : simplex V = ∅ := by ext; simp [simplex]
    rw [lagrangian,empty,Set.image_empty,Real.sSup_empty]
    exact (dval_nonneg _ _).trans base
  obtain ⟨x,hx,best,eq⟩ := exists_maximizer r G
  rw [eq]
  by_cases high : dval r (t-2) ≤ lagPoly r G x
  · exact support_deleted hr (by omega) (by omega) hG hx no he
      (criterion.support_small hr hG free hx best high)
  exact (lt_of_not_ge high).le.trans base

end YanPengSparsePerfection
