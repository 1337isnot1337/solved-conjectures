import Conjectures.CompoundTraceAssignRun

/-! Compute both flags from the input matrix and degree. The storage
charge includes the two initial label arrays and the matching tables.
The final tally reads the selected numerators from the matrix. -/

namespace CompoundTrace.AssignmentSolver
open Finset

def initializeCost (m : ℕ) := m * (2*(2*m+1)+3)

def cost (m d : ℕ) :=
  initializeCost m + (1+2*m*outerCost m d) + m*(6*d+1+1) + flagsCost m

variable {I : Type} [Fintype I] [LinearOrder I]

def decideFlags (Q : I → I → ℚ) (k : Degree I) : Flags :=
  let m := Fintype.card I
  let a := drive Q (initial I) (2*m)
  let t := flags k (fun i => (input Q (a.perm i) i).yes)
  let c := ∑ i, ((input Q (a.perm i) i).work + 1)
  {t with work := initializeCost m + a.work + c + t.work}

theorem decide_spec {Q : I → I → ℚ} (hq : ∀ i j, 0 ≤ Q i j) (k : Degree I) :
    let t := decideFlags Q k
    (t.constant = true ↔ k.val = 0) ∧
    (t.unsupported = true ↔ value Q (solve Q).e < k.val) ∧
    t.work ≤ cost (Fintype.card I) (digits Q) := by
  obtain ⟨he,hw⟩ := drive_solve hq
  dsimp only [decideFlags]
  rw [he,flags_eq hq]
  simp only [decide_eq_true_eq,input_eq hq,sum_const,card_univ,smul_eq_mul,
    iff_self,true_and,cost]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hw _) _) _

theorem decide_zero {Q : I → I → ℚ} (hq : ∀ i j, 0 ≤ Q i j) (k : Degree I) :
    (decideFlags Q k).unsupported = true ↔ rho (lift Q) k = 0 :=
  (decide_spec hq k).2.1.trans (zero_test hq k).symm

theorem cost_mono {m d x : ℕ} (hm : m ≤ x) (hd : d ≤ x) : cost m d ≤ cost x x := by
  unfold cost initializeCost outerCost setup roundCost labelCost scanCost pickCost testCost flagsCost
  dsimp only
  gcongr

end CompoundTrace.AssignmentSolver
