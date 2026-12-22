import Conjectures.YanPengSymImprove
import Conjectures.YanPengSymWeights
import Conjectures.YanPengSymTerminal

/-! The edge bound for a saturated labeling, and hence for every
weakly free graph, after maximizing the two finite comparison quantities. -/

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t q : ℕ}
  {G : Graph V} {F : Graph (Fin t)} {p p' : V → V} {W U e : Finset V} {x y : V}


theorem BL_upper (hr : 3 ≤ r) (ht : 2 ≤ t) (ug : IsUniform r G)
    (weak : WeakFree F G) (crit : LinkCriterion r t F) (sat : Saturated G U p)
    (nonempty : U.Nonempty) :
    ((BL r U G p).card:ℝ) ≤ level r (t-1)*(U.card:ℝ)^r := by
  obtain ⟨q,c,H,h⟩ := BL_quotient ug weak sat nonempty
  have bound := h.poly.trans (criterion_upper hr ht crit q H h.uniform h.free
    (proportions_simplex c nonempty))
  have pos : 0 < (U.card:ℝ) := by exact_mod_cast card_pos.mpr nonempty
  have fac : 0 < (r.factorial:ℝ) := by positivity
  rw [level,← div_le_iff₀ (by positivity),le_div_iff₀ fac,mul_comm]
  exact bound

theorem weak_upper [Fintype V] (hr : 3 ≤ r) (ht : 2 ≤ t) (ug : IsUniform r G)
    (onG : On G U) (weak : WeakFree F G) (crit : LinkCriterion r t F)
    (nonempty : U.Nonempty) :
    (G.card:ℝ) ≤ level r (t-1)*(U.card:ℝ)^r := by
  obtain ⟨p,adm,le,best⟩ := BL_max r U G (fun p => G.card ≤ (BL r U G p).card)
    ⟨id,fun _ h => h,by rw [BL_id ug onG]⟩
  rcases BL_improve ug adm (show U ⊆ U from Subset.rfl) with sat|⟨_,_,p',ok,imp,_⟩
  · exact (Nat.cast_le.mpr le).trans (BL_upper hr ht ug weak crit sat nonempty)
  exact (best p' ok imp (le.trans imp.1)).elim

end
end YanPengSparsePerfection.Turan
