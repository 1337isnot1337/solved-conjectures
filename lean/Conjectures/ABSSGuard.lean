import Conjectures.ABSSGroup

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)

theorem rows (z : V) : ∑ i, A.P z i ≤ 1 := by
  have h : ∑ i, A.P z i = if z ∈ S.X then (1:ℝ) else 0 := A.M.sum false z
  rw [h]
  split <;> simp

theorem block_risk {a : Cell V} (n : A.P a.1 a.2 ≠ 0) :
    risk A.P (G.block a) ≤ A.H+1 := by
  have v := A.M.supp _ _ n
  exact (A.M.risk_union _ _).trans (add_le_add (A.hz_le v)
    (A.M.risk_index (b:=true) (x:=a.2) v.2.1).le)

end Round

theorem Matrix.risk_sum {S : State G} {m : ℝ} {P : V → V → ℝ}
    (M : Matrix S m P) (E : Cell V → Prop) [DecidablePred E] :
    risk P E = ∑ a ∈ S.cells.filter E, uncurry P a := by
  rw [M.risk_eq]
  congr 2

namespace State

variable (S : State G)

def slice (b : Bool) (U : Finset V) := S.cells.filter fun a => side b a ∈ U

@[simp] theorem mem_slice {b : Bool} {U : Finset V} {a : Cell V} :
    a ∈ S.slice b U ↔ S.allowed a ∧ side b a ∈ U := by simp [slice]

theorem slice_risk {m : ℝ} {P : V → V → ℝ} (M : Matrix S m P) (b : Bool) (U : Finset V)
    (sub : U ⊆ S.live b) : risk P (fun a => a ∈ S.slice b U) ≤ (U.card:ℝ) := by
  rw [M.risk_sum]
  have eq : S.cells.filter (fun a => a ∈ S.slice b U) = S.slice b U := by
    ext
    simp only [mem_filter,mem_cells,mem_slice]
    tauto
  rw [eq,← sum_fiberwise_of_maps_to (g:=side b) (t:=U) (fun _ h => (S.mem_slice.mp h).2)]
  have one (x : V) (h : x ∈ U) :
      ∑ a ∈ (S.slice b U).filter (fun z => side b z = x), uncurry P a ≤ 1 := by
    have r := M.risk_index (b:=b) (x:=x) (sub h)
    unfold atIndex at r
    rw [M.risk_sum] at r
    exact (sum_le_sum_of_subset_of_nonneg (fun a k =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp k).1).1,(mem_filter.mp k).2⟩)
      fun _ _ _ => M.pos _ _).trans_eq r
  exact (sum_le_sum one).trans_eq (by simp)

end State
end
end ABSS
