import Conjectures.PostageDecodeRow
import Conjectures.PostageRemote

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


def close (e f : G.Edge) (ω : G.Ω) :=
  Meet (G.P.team e.1) (G.P.team f.1) ∧ G.value ω f = G.value ω e

theorem close_bound (e : G.Edge) (ω : G.Ω) :
    num (fun f => G.close e f ω) ≤ G.P.O := by
  refine le_trans ?_ (G.P.nearby e.1)
  apply num_inj Prod.fst (fun _ h => h.1)
  rintro ⟨u,x⟩ hx ⟨v,y⟩ hy huv
  change u = v at huv
  subst v
  exact Prod.ext rfl (G.row_unique ω u (hx.2.trans hy.2.symm))

variable [Fintype T]

/-- Averaging over the independent translations, any one edge sees at
most the nominal multiplicity plus the contribution of intersecting teams. -/
theorem collision (hh : 0 < h) (e : G.Edge) :
    (∑ ω, num (fun f => G.value ω f = G.value ω e)) ≤
      Fintype.card G.Ω * (G.P.K + G.P.O) := by
  rw [mul_add]
  refine le_trans ?_ (Nat.add_le_add (G.remote_bound hh e) (sum_max (G.close_bound e)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro ω _
  refine (num_mono ?_).trans (num_or _ _)
  intro f hf
  by_cases hc : Meet (G.P.team e.1) (G.P.team f.1)
  · exact .inr ⟨hc,hf⟩
  exact .inl ⟨hc,hf⟩

end
end Postage.Place.Stage
