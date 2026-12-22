import Conjectures.CompoundTraceAssignFirst

/-! Two nested linear scans for the same ordered pair selected in search.
Membership uses indexed bits. Permutation lookup and index comparison
are single operations on indices of the matrix. -/

namespace CompoundTrace.AssignmentSolver
open Finset RandomTape.Binary RandomTape.Encoding

variable {I : Type} [LinearOrder I] [Fintype I]
  {Q : I → I → ℚ} {s : State I} {n : ℕ}

def test (Q : I → I → ℚ) (s : State I) (n : ℕ) (A : Finset I) (x j : I) : Test :=
  let y := s.e j
  let t := input Q y x
  let a := pair (word (n+1) (s.u x).toNat).bits (word (n+1) (-s.v y).toNat).bits
    t.yes (decide (y = x))
  ⟨!(decide (j ∈ A) && decide (j ∈ s.S)) && a.yes,t.work+a.work+2*(n+1)+7⟩

def testCost (d n : ℕ) := 6*d+1+(16*(n+1)+4)+2*(n+1)+7

theorem test_eq (hq : ∀ i j, 0 ≤ Q i j) (hb : Bounded s n) (A : Finset I) (x j : I) :
    test Q s n A x j =
      ⟨decide (j ∈ options Q s A x),testCost (digits Q) n⟩ := by
  dsimp only [test]
  rw [input_eq hq,pair_eq hb]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [options]

def row (Q : I → I → ℚ) (s : State I) (n : ℕ) (A : Finset I) (x : I) : Test :=
  let t := pick (test Q s n A x)
  ⟨decide (x ∈ A) && t.hit.isSome,t.work+3⟩

def rows (Q : I → I → ℚ) (s : State I) (A : Finset I) :=
  A.filter fun x => (options Q s A x).Nonempty

theorem column_eq (hq : ∀ i j, 0 ≤ Q i j) (hb : Bounded s n) (A : Finset I) (x : I) :
    (pick (test Q s n A x)).hit = least (options Q s A x) :=
  pick_eq (by intro j; simp [test_eq hq hb])

theorem row_eq (hq : ∀ i j, 0 ≤ Q i j) (hb : Bounded s n) (A : Finset I) :
    (pick (row Q s n A)).hit = least (rows Q s A) :=
  pick_eq (by intro i; simp [row,column_eq hq hb,least_some,rows])

def pickCost (m c : ℕ) := 1 + m*(c+1)

def scanCost (m d n : ℕ) :=
  let c := pickCost m (testCost d n)
  pickCost m (c+3) + c + 1

def scan (Q : I → I → ℚ) (s : State I) (n : ℕ) (A : Finset I) : Choice (I × I) :=
  let u := pick (row Q s n A)
  match u.hit with
  | none => ⟨none,u.work+1⟩
  | some x =>
    let v := pick (test Q s n A x)
    ⟨v.hit.map (fun j => (x,j)),u.work+v.work+1⟩

theorem scan_eq (hq : ∀ i j, 0 ≤ Q i j) (hb : Bounded s n) (A : Finset I) :
    (scan Q s n A).hit = (least (rows Q s A)).bind fun x =>
      (least (options Q s A x)).map (fun j => (x,j)) := by
  unfold scan
  simp only [row_eq hq hb]
  cases least (rows Q s A) <;> simp [column_eq hq hb]

theorem scan_work (hq : ∀ i j, 0 ≤ Q i j) (hb : Bounded s n) (A : Finset I) :
    (scan Q s n A).work ≤ scanCost (Fintype.card I) (digits Q) n := by
  let c := pickCost (Fintype.card I) (testCost (digits Q) n)
  have hc (x : I) : (pick (test Q s n A x)).work ≤ c :=
    pick_work (by intro j; rw [test_eq hq hb])
  have hr : (pick (row Q s n A)).work ≤ pickCost (Fintype.card I) (c+3) :=
    pick_work (fun x => Nat.add_le_add_right (hc x) 3)
  unfold scan
  change _ ≤ pickCost (Fintype.card I) (c+3) + c + 1
  dsimp only
  split
  · exact Nat.add_le_add_right (hr.trans (Nat.le_add_right _ _)) _
  · exact Nat.add_le_add_right (Nat.add_le_add hr (hc _)) _

end CompoundTrace.AssignmentSolver
