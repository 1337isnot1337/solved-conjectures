import Conjectures.ABSSState

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

/-- Geometry before and throughout a round. d bounds the row degree,
Q bounds the number of incompatible labels in any interacting group. -/
structure Shape (G : Board V) (B d Q : ℝ) : Prop where
  q0 : 0 ≤ Q
  d0 : 0 ≤ d
  degree : ∀ x, ((univ.filter (G.R x)).card:ℝ) ≤ d
  forb : ∀ i A, G.linked (G.g i) A → (((G.group A).filter (G.L i)).card:ℝ) ≤ Q
  small : ∀ A, ((G.group A).card:ℝ) ≤ 2*B
  large : ∀ x, B ≤ ((G.group (G.g x)).card:ℝ)

def spanSize (d Q : ℝ) (b : Bool) := if b then d else Q

namespace State

variable (S : State G)

def cells := univ.filter S.allowed
def clash (a : Cell V) := S.cells.filter (G.edge a)
def cross (a : Cell V) (b : Bool) (x : V) :=
  (S.line b x).filter fun i => G.edge a (cell b x i)

@[simp] theorem mem_cells {a : Cell V} : a ∈ S.cells ↔ S.allowed a := by simp [cells]

@[simp] theorem mem_clash {a c : Cell V} :
    c ∈ S.clash a ↔ S.allowed c ∧ G.edge a c := by simp [clash]

theorem line_size {B d Q : ℝ} (sh : Shape G B d Q) (b : Bool) (x : V) :
    ((S.line b x).card:ℝ) ≤ 2*B := by
  apply le_trans _ (sh.small (G.g x))
  exact_mod_cast card_le_card fun i h => G.mem_group.mpr (S.mem_line.mp h).2

theorem cross_size {B d Q : ℝ} (sh : Shape G B d Q) {a : Cell V} (va : S.allowed a)
    (b : Bool) (x : V) :
    ((S.cross a b x).card:ℝ) ≤ spanSize d Q b := by
  cases b
  · by_cases e : G.R a.1 x
    · apply le_trans _ (sh.forb a.2 (G.g x)
        ⟨a.1,G.mem_group.mpr va.2.2,x,G.mem_group.mpr rfl,e⟩)
      have sub : S.cross a false x ⊆ (G.group (G.g x)).filter (G.L a.2) := by
        intro i h
        obtain ⟨hi,k⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨G.mem_group.mpr (S.mem_line.mp hi).2,k.2⟩
      exact_mod_cast card_le_card sub
    · have eq : S.cross a false x = ∅ :=
        eq_empty_of_forall_notMem fun _ h => e (mem_filter.mp h).2.1
      rw [eq,card_empty,Nat.cast_zero]
      exact sh.q0
  · apply le_trans _ (sh.degree a.1)
    have sub : S.cross a true x ⊆ univ.filter (G.R a.1) := fun i h =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
    exact_mod_cast card_le_card sub

end State

end
end ABSS
