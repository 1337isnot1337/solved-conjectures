import Conjectures.ABSSInvariant
import Conjectures.ABSSOuterDefs

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

@[simp] theorem Board.start_live (G : Board V) (b : Bool) :
    G.initialState.live b = univ := by cases b <;> rfl

@[simp] theorem Board.start_part (G : Board V) (b : Bool) (t : V) :
    G.initialState.part b t = G.group t := by rw [State.part,G.start_live]; rfl

@[simp] theorem Board.start_line (G : Board V) (b : Bool) (x : V) :
    G.initialState.line b x = G.group (G.g x) := G.start_part _ _

theorem start_window {B d Q K : ℝ} (sh : Shape G B d Q) (k : 1 < K) :
    Window G.initialState B d Q 1 K 0 := by
  refine ⟨sh,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t
    simp
  · exact fun _ _ => ⟨Or.inr le_rfl,k.le⟩
  · intro t b
    simp
  · intro x _
    rw [add_zero,one_mul]
    exact sh.degree x
  · intro i _ t e
    simp only [one_mul,add_zero,State.foes,Board.start_part]
    exact sh.forb i t e
  · intro b x hx
    have sz := State.size_arcs sh hx
    change (∑ _ ∈ G.initialState.arcs b x, (1:ℝ)*1) ≤ _
    simpa using sz
  · intro b x _
    simp only [State.energy,Board.start_line]
    change _ ≤ ∑ _ ∈ G.group (G.g x), pot K 1
    simp [pot]
  · intro i _
    have eq (j : V) : G.initialState.correlation i j = ((G.group (G.g i)).card:ℝ) := by
      rw [State.correlation,G.start_line]
      change (∑ _ ∈ G.group (G.g i), (1:ℝ)*1) = _
      simp
    simp [State.excess,eq]

end
end ABSS
