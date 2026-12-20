import Conjectures.FourierProjectBasic

/-! A parity query at a frequency reads one bit of the dual input.
The depth is the largest number of queries along any branch. -/

namespace FourierDim.Depth
open Finset Project
noncomputable section

inductive Tree (G : Type) where
  | leaf (v : ℝ)
  | query (a : G) (branches : ZMod 2 → Tree G)

namespace Tree
variable {G H : Type}

def depth : Tree G → ℕ
  | leaf _ => 0
  | query _ branches => 1 + univ.sup fun i => (branches i).depth

def run [AddCommGroup G] [Module (ZMod 2) G] (x : Input G) : Tree G → ℝ
  | leaf v => v
  | query a branches => (branches (x a)).run x

theorem query_depth {a : G} {T : ZMod 2 → Tree G} {c : ℝ} (h : ∀ i, ((T i).depth:ℝ) ≤ c) :
    ((query a T).depth:ℝ) ≤ 1+c := by
  rw [depth,Nat.cast_add,Nat.cast_one]
  apply add_le_add_right
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup univ univ_nonempty (fun j => (T j).depth)
  rw [hi]
  exact h i

end Tree
end
end FourierDim.Depth
