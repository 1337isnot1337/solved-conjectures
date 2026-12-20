import Conjectures.YanPengSymRestrict
import Conjectures.YanPengSecondWeighted

/-! The positive-weight link criterion implies the upper bound on
any F-free finite host by induction after restricting a maximizer to its support. -/

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t q : ℕ}
  {G : Graph V} {F : Graph (Fin t)} {p p' : V → V} {W U e : Finset V} {x y : V}


theorem criterion_upper (hr : 3 ≤ r) (ht : 2 ≤ t) (crit : LinkCriterion r t F)
    (q : ℕ) (H : Graph (Fin q)) (hu : IsUniform r H) (free : ¬ Embeds F H)
    {z : Fin q → ℝ} (hz : z ∈ simplex (Fin q)) :
    lagPoly r H z ≤ dval r (t-1) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    have pos := support_pos hz
    have card : (univ : Finset (Fin q)).card = q := by simp
    have p : 0 < q := (pos.trans_le (card_filter_le _ _)).trans_eq card
    have : Nonempty (Fin q) := ⟨⟨0,p⟩⟩
    obtain ⟨w,hw,mx,_⟩ := exists_maximizer r H
    refine (mx hz).trans ?_
    by_cases full : ∀ i, 0 < w i
    · by_cases size : t ≤ q
      · by_contra! high
        apply free (crit H w hu hw (by simpa using size) full ?_)
        intro i
        exact (sub_le_self _ (by positivity)).trans (high.le.trans
          (lagPoly_le_link_of_max (by omega) hu hw mx (full i)))
      refine (lagPoly_le_complete hu hw.1).trans
        ((clique_bound (by omega : 2 ≤ r) hw.1 hw.2).trans (dval_mono (support_pos hw) ?_))
      exact (card_filter_le _ _).trans (by omega)
    let S := univ.filter fun i => 0 < w i
    have small : S.card < q := by
      refine LT.lt.trans_eq (card_lt_card ?_) card
      refine ⟨filter_subset _ _,fun h => full (fun i => ?_)⟩
      exact (mem_filter.mp (h (mem_univ i))).2
    obtain ⟨a,eq⟩ := label_set S rfl
    rw [labeled_support hu hw a eq]
    refine ih S.card small _ (labeled_uniform _ _ _) ?_ (support_pull hw a eq)
    intro emb
    obtain ⟨φ,core⟩ := labeled_embeds emb
    exact free ⟨_,core.1,core.2⟩

end
end YanPengSparsePerfection.Turan
