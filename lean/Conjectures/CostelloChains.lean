import Conjectures.CostelloRich

namespace Costello
open Finset
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {a : I → ℤ}

open Filter
open scoped Topology

def stepDown (b c l : ℕ) := (l+1)*b/c - 1

/-- Alternate along chains of the ratio c/b. -/
def parity (b c l : ℕ) : Bool :=
  if _h : stepDown b c l < l then !(parity b c (stepDown b c l)) else false
termination_by l

theorem separates {b c l r : ℕ} (h : b < c) (he : (l+1)*b = (r+1)*c) :
    parity b c l ≠ parity b c r := by
  have hp : 0 < c := Nat.zero_lt_of_lt h
  have hs : stepDown b c l = r := by
    rw [stepDown,he,Nat.mul_div_cancel _ hp,Nat.add_sub_cancel]
  have hl : r < l := by
    have hh : (r+1)*c < (l+1)*c := he ▸ Nat.mul_lt_mul_of_pos_left h (by omega : 0 < l+1)
    have := Nat.lt_of_mul_lt_mul_right hh
    omega
  rw [parity,dite_eq_left (hs ▸ hl : stepDown b c l < l),hs]
  simp

theorem chain_limit (i j : I) {b c : ℕ} (h : b < c)
    (he : ∀ {n} (x : I → Fin n), x ∈ solutions a n →
      ((x i).val+1)*b = ((x j).val+1)*c) : Converges a := by
  refine ⟨0,tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)⟩
  classical
  let χ : Fin n → Bool := fun v => parity b c v.val
  have hh : monoSet a χ = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx',hm⟩ := mem_filter.mp hx
    exact separates h (he x hx') (hm i j)
  have hz : least a n = 0 :=
    Nat.eq_zero_of_le_zero ((least_le a χ).trans (by simp [score,hh]))
  simp [multiplicity,hz]

end
end Costello
