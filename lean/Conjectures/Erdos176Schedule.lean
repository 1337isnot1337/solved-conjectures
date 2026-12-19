import Conjectures.Erdos176Parameters

/-! Starting the grid at one and choosing a band for any positive step. -/
namespace E176.Level
open Finset
noncomputable section

def start (J : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => cutoff (J+i+1)

lemma start_pos (J i : ℕ) : 0 < start J i := by
  cases i <;> simp only [start,cutoff] <;> positivity

lemma start_mono (J : ℕ) : StrictMono (start J) := by
  apply strictMono_nat_of_lt_succ
  intro i
  cases i with
  | zero =>
    rw [start,start]
    exact (show 1 = cutoff 0 by simp [cutoff,power]).trans_lt
      (cutoff_strict (by omega))
  | succ i =>
    rw [start,start]
    exact cutoff_strict (by omega)

lemma divides {i j : ℕ} (J : ℕ) (h : i ≤ j) : start J i ∣ start J j := by
  cases i with
  | zero => rw [start]; exact one_dvd _
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      rw [start,start]
      exact cutoff_dvd (by omega)

variable {M J : ℕ}

def grid (hM : 16 ≤ M) (hJ : M ≤ J) (i : ℕ) : Grid (b M (J+i)) (dim (J+i)) where
  A := start J i
  H := start J (i-1)
  hb := (low_dim _).trans (length_low hM (hJ.trans (Nat.le_add_right J i))).2.1
  hd := low_dim _
  hdb := (length_low hM (hJ.trans (Nat.le_add_right J i))).2.1
  ha := start_pos ..
  hh := start_pos ..
  tiny := by
    cases i with
    | zero => exact Or.inl rfl
    | succ i =>
      rw [Nat.succ_sub_one,start]
      cases i with
      | zero => exact Or.inl rfl
      | succ i =>
        right
        rw [start]
        exact grid_gap hM (by omega : M ≤ J+(i+1))

def family (hM : 16 ≤ M) (hJ : M ≤ J) : Family where
  B i := b M (J+i)
  D i := dim (J+i)
  g i := grid hM hJ i
  capacity i := step_space hM (show M ≤ J+i by omega)
  nested i l h := divides J (show i+2 ≤ l-1 by omega)

variable (hM : 16 ≤ M) (hJ : M ≤ J)
include hM hJ

lemma band {d : ℕ} (hd : 0 < d) : ∃ i, (family hM hJ).Step i d := by
  have hex : ∃ k, d < start J (k+1) :=
    ⟨d,lt_of_lt_of_le (Nat.lt_succ_self d) ((start_mono J).id_le _)⟩
  refine ⟨Nat.find hex,?_,Nat.find_spec hex⟩
  change start J (Nat.find hex) ≤ d
  cases he : Nat.find hex with
  | zero => exact hd
  | succ i => exact not_lt.mp (Nat.find_min hex (show i < Nat.find hex by omega))

lemma extra (i : ℕ) :
    M * (family hM hJ).B i * ((family hM hJ).g (i+1)).A ≤
      ((family hM hJ).g (i+2)).A :=
  ample_gap hM (by omega : M ≤ J+i)

end
end E176.Level
