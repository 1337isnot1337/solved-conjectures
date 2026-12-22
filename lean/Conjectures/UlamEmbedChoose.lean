import Conjectures.UlamEmbedBounds
import Conjectures.UlamEmbedAverage
import Conjectures.UlamEmbedGreedy

namespace Ulam.Embed
open Finset Function Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {N t L z W b : ℝ}
    {Q R : System V} {l : Finset V → Finset V} {T Y U : Finset V}

theorem Spread.choose (a : Spread R U N t z b) (s : Scale V N t L z W b)
    (hl : L = log (Fintype.card V)) (q : Pairs Q) (lab : Labels R l N)
    (small : (T.card:ℝ) ≤ N^336) (sub : Y ⊆ T)
    (B : V → Finset V)
    (rows : ∀ y ∈ Y, B y ⊆ T ∧ b*t/L ≤ (B y).card ∧ ((B y).card:ℝ) ≤ t ∧
      ∀ x ∈ B y, ({y,x} : Finset V) ∈ Q)
    (mass : b*t^2 ≤ ∑ y ∈ Y, ((B y).card:ℝ)) :
    Found Q R l (goal t L W b) := by
  obtain ⟨f,S,sy,ready,paid⟩ := a.weight s hl lab small B
    (fun y hy => ⟨(rows y hy).2.1,(rows y hy).2.2.1⟩) mass
  obtain ⟨P,g,h,c⟩ := assign s a.pairs lab small (sy.trans sub)
    (fun i hi => ⟨(rows i (sy hi)).1,(rows i (sy hi)).2.2⟩) ready
  exact (h.toPlacement.output q).mono (Subset.refl _) (Subset.refl _) (s.payment paid c)

end
end Ulam.Embed
