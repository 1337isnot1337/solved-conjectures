import Conjectures.EightCycleBoundaryComplete
import Conjectures.EightCycleBoundaryAntipodes
import Conjectures.EightCycleBoundarySide

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {x y z : A} {b c : B} {t D K E F : ℕ} {U : Finset A} {V Y : Finset B}

theorem realize (d : Degrees R t D) (d' : Degrees (flip R) t D) (priv : Private R t)
    (s : Sparse R t) (s' : Sparse (flip R) t) (m : Middles R t K) (m' : Middles (flip R) t K)
    (h : Hits R t E F) (h' : Hits (flip R) t E F) (ht : 100*(D+1) ≤ t)
    (he : 128*(1+128*D) ≤ E) (hf : 128*(E+1)*(F+1) ≤ t) :
    ∃ G : SimpleGraph (A ⊕ B), Bipartite G ∧ G.edgeFinset.card = (arcs R).card ∧
      ∀ H ≤ G, Ordinary H → H.edgeFinset.card ≤ limit K E F*t^64 := by
  refine ⟨graph R,bipartite R,(arcs_card (T:=R) le_rfl).symm,?_⟩
  intro H sub o
  have pt : 2 ≤ t := by omega
  rcases le_or_gt H.edgeFinset.card 1 with small|large
  · have p : 0 < t := by omega
    exact small.trans (Nat.succ_le_of_lt (by unfold limit; positivity))
  let T := extract H
  have g := closed_of_ordinary sub o large
  have incl := extract_sub sub
  have size := small_side d d' priv ht incl g
  rw [← arcs_card sub]
  rcases le_total (active (flip T)).card (active T).card with ord|ord
  · rw [min_eq_right ord] at size
    exact oriented d d' s s' m h pt he hf incl g ((view sub).coherent o) ord size
  rw [min_eq_left ord] at size
  rw [← arcs_dual]
  exact oriented d' d s' s m' h' pt he hf (dual_sub incl) g.dual
    ((view sub).dual.coherent o) ord size

end
end EightCycle.Boundary
