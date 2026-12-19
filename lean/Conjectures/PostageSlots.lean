import Conjectures.PostageChoose
import Conjectures.PostageBoard

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


def Assigned (ω : G.Ω) (s : ℕ) (F : G.Edge → Fin (s^h)) :=
  ∀ i ∉ G.missing s ω, ∀ l, ∃ e, G.use ω i e ∧ F e = l

theorem slots (ω : G.Ω) (hs : 0 < s) : ∃ F, G.Assigned ω s F := by
  have hp : Nonempty (Fin (s^h)) := ⟨⟨0,pow_pos hs _⟩⟩
  have ha (i : Fin G.U) : ∃ f : G.Edge → Fin (s^h),
      i ∉ G.missing s ω → ∀ l, ∃ e, G.use ω i e ∧ f e = l := by
    by_cases hi : i ∈ G.missing s ω
    · exact ⟨fun _ => Classical.choice hp,fun hn => (hn hi).elim⟩
    have hc : Fintype.card (Fin (s^h)) ≤ Fintype.card {e // G.use ω i e} := by
      rw [Fintype.card_fin,← num_card]
      exact le_of_not_gt (fun h => hi (mem_hits.mpr h))
    obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hc
    let J := fun l => (j l).val
    have hinj : Function.Injective J := fun _ _ he => j.injective (Subtype.ext he)
    exact ⟨Function.invFun J,fun _ l => ⟨J l,(j l).property,Function.leftInverse_invFun hinj l⟩⟩
  choose f hf using ha
  refine ⟨fun e => f (G.place ω e) e,?_⟩
  intro i hi l
  obtain ⟨e,he,hl⟩ := hf i hi l
  exact ⟨e,he,by simpa only [he.2] using hl⟩

def incident (ω : G.Ω) (a : ℕ) (v : (T × Fin m) × X) (p : G.Edge × Fin h) :=
  G.Clean ω p.1 ∧ G.bucket ω p.1 = a ∧ G.vertex p.1 p.2 = v

theorem incident_unique (ω : G.Ω) (a : ℕ) (v : (T × Fin m) × X)
    (p q : G.Edge × Fin h) (hp : G.incident ω a v p) (hq : G.incident ω a v q) : p = q := by
  obtain ⟨e,i⟩ := p
  obtain ⟨f,j⟩ := q
  have hv : G.vertex e i = G.vertex f j := hp.2.2.trans hq.2.2.symm
  have he : e = f := hp.1.1 f (hq.2.1.trans hp.2.1.symm) ⟨i,j,congrArg Prod.fst hv⟩
  subst f
  exact Prod.ext rfl (G.vertex_inj e hv)

end
end Postage.Place.Stage
