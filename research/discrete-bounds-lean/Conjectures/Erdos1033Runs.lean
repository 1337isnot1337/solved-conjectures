import Conjectures.Erdos1033Cut

/-!
# Filling a rectangular incidence matrix in cyclic order

A run in each row occupies the next K consecutive columns. Enumerating all
positions row by row gives the column estimate without a divisibility condition.
-/

namespace Erdos1033
open scoped Classical
open Finset

noncomputable section

variable {A X : ℕ}

/-- Column j belongs to the run of length K in row i. -/
def inRun (K : ℕ) (i : Fin A) (j : Fin X) : Prop :=
  ∃ h : Fin K, (h.val + K * i.val) % X = j.val

lemma run_entry {K : ℕ} (hx : K ≤ X) (i : Fin A) (j : Fin X) :
    (if inRun K i j then 1 else 0 : ℕ) =
      ∑ h : Fin K, if (h.val + K * i.val) % X = j.val then 1 else 0 := by
  by_cases H : inRun K i j
  · rw [ite_eq_left H]
    obtain ⟨h, hh⟩ := H
    rw [sum_eq_single_of_mem h (mem_univ _), ite_eq_left hh]
    intro b _ hb
    apply ite_eq_right
    intro he
    apply hb
    have hmod : b.val + K * i.val ≡ h.val + K * i.val [MOD X] := he.trans hh.symm
    exact Fin.ext ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) hmod).eq_of_lt_of_lt
      (b.isLt.trans_le hx) (h.isLt.trans_le hx))
  · rw [ite_eq_right H]
    symm
    exact sum_eq_zero fun h _ ↦ ite_eq_right fun e ↦ H ⟨h, e⟩

theorem run_row {K : ℕ} (hx : K ≤ X) (i : Fin A) :
    (∑ j : Fin X, if inRun K i j then 1 else 0 : ℕ) = K := by
  simp_rw [run_entry hx]
  rw [sum_comm]
  have one (h : Fin K) :
      (∑ j : Fin X, if (h.val + K * i.val) % X = j.val then 1 else 0 : ℕ) = 1 := by
    let a : Fin X := ⟨_, Nat.mod_lt (h.val + K * i.val) (lt_of_lt_of_le (Nat.zero_lt_of_lt h.isLt) hx)⟩
    rw [sum_eq_single_of_mem a (mem_univ _), ite_eq_left (show (h.val + K * i.val) % X = a.val from rfl)]
    exact fun b _ hb ↦ ite_eq_right fun e ↦ hb (Fin.ext e.symm)
  simp_rw [one]
  simp

lemma run_col_count {K : ℕ} (hx : K ≤ X) (j : Fin X) :
    (∑ i : Fin A, if inRun K i j then 1 else 0 : ℕ) =
      ∑ z ∈ range (A * K), if z % X = j.val then 1 else 0 := by
  simp_rw [run_entry hx]
  rw [← Fin.sum_univ_eq_sum_range (fun z ↦ if z % X = j.val then 1 else 0 : ℕ → ℕ),
      ← Fintype.sum_prod_type (fun p : Fin A × Fin K ↦ if (p.2.val + K * p.1.val) % X = j.val then 1 else 0 : Fin A × Fin K → ℕ)]
  apply Fintype.sum_equiv finProdFinEquiv
  intro i
  rw [finProdFinEquiv_apply_val]

lemma col_period (j : Fin X) (q : ℕ) :
    (∑ z ∈ range (X*q), if z % X = j.val then 1 else 0 : ℕ) = q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have one : (∑ z ∈ range X, if (X*q+z) % X = j.val then 1 else 0 : ℕ) = 1 := by
      rw [sum_eq_single_of_mem j.val (mem_range.mpr j.isLt)]
      · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt, ite_eq_left rfl]
      · intro b hb hne
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hb), ite_eq_right hne]
    rw [one]

/-- Each column contains either the quotient or one more. -/
theorem run_col {K : ℕ} (hx : K ≤ X) (j : Fin X) :
    A*K / X ≤ (∑ i : Fin A, if inRun K i j then 1 else 0 : ℕ) ∧
    (∑ i : Fin A, if inRun K i j then 1 else 0 : ℕ) ≤ A*K / X + 1 := by
  rw [run_col_count hx]
  have lo : X * (A*K / X) ≤ A*K := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hi : A*K ≤ X * (A*K / X + 1) := by
    have hm := Nat.mod_lt (A*K) (Nat.zero_lt_of_lt j.isLt)
    have he := Nat.mod_add_div (A*K) X
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have mono (s t : ℕ) (hle : s ≤ t) :
      (∑ z ∈ range s, if z % X = j.val then 1 else 0 : ℕ) ≤
      ∑ z ∈ range t, if z % X = j.val then 1 else 0 :=
    sum_le_sum_of_subset (range_mono hle)
  simpa only [col_period] using And.intro (mono _ _ lo) (mono _ _ hi)

end
end Erdos1033
