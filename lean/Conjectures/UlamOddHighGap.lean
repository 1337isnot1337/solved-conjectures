import Conjectures.UlamOddHighLayer
import Conjectures.UlamOddHighClasses

/-! An interior missing size needs more than d+1 extra positions. A final gap of one forces two extra positions per subset because d itself is unavailable. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] {d : ℕ} {X : Finset ℕ}
  {cl : Finset P → Finset P} {S T I J : Finset P} {x y : P}

private theorem interior {j : ℕ} (lo : 2 ≤ j) (hi : j+2 ≤ d) :
    d+1 < d.choose j := by
  induction j generalizing d with
  | zero => omega
  | succ j ih =>
    by_cases e : j = 1
    · subst j
      rw [Nat.choose_two_right]
      have h : 4 ≤ d := by omega
      have b := Nat.mul_le_mul_left d (show 3 ≤ d-1 by omega)
      omega
    cases d with
    | zero => omega
    | succ d =>
      rw [Nat.choose_succ_succ]
      have lower := ih (by omega) (by omega : j+2 ≤ d)
      have side := Nat.choose_pos (by omega : j.succ ≤ d)
      omega

theorem Basis.available (h : Basis d X cl S) (hd : 2 ≤ d) (size : Fintype.card P = 2*d+1)
    {j : ℕ} (small : j < d) : j ∈ X := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have prior : range j ⊆ X := fun k hk =>
      ih k (mem_range.mp hk) (lt_trans (mem_range.mp hk) small)
    by_cases z : j = 0
    · exact z ▸ h.zero
    by_cases o : j = 1
    · exact o ▸ h.one hd size
    by_contra missing
    by_cases endpt : j+1 = d
    · have bound := h.layer size (b:=2) small prior (by
        intro k hk le
        have n : k ≠ j := by rintro rfl; contradiction
        have g : k ≠ d := by rintro rfl; exact h.gap hk
        omega)
      rw [← endpt,Nat.choose_succ_self_right] at bound
      omega
    have bound := h.layer size (b:=1) small prior (by
      intro k hk le
      have n : k ≠ j := by rintro rfl; contradiction
      omega)
    exact (interior (d:=d) (j:=j) (by omega) (by omega)).not_ge (by simpa using bound)

end
end Ulam.Odd.High
