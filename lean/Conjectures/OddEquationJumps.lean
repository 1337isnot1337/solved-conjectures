import Conjectures.OddEquationResidue
import Mathlib.Tactic.Abel

/-! Profiles are specified by their signed jumps on the real unit interval. -/
namespace OddEquation
open Finset
noncomputable section

variable {I : Type} [Fintype I] {a M : ℤ} {n : ℕ}

def after (t : ℕ) (j : Fin n) : ℝ := if j.val < t then 0 else 1

def grid (n : ℕ) (z : ℝ) := ⌊z*n⌋₊

def eval (z w : I → ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  ∑ u, w u * after (grid n (z u)) j

def InUnit (z : I → ℝ) : Prop := ∀ u, 0 ≤ z u ∧ z u ≤ 1

theorem grid_bounds {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    ↑(grid n z) ≤ z*n ∧ z*n < (grid n z:ℝ) + 1 :=
  ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

theorem grid_le {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (n : ℕ) : grid n z ≤ n := by
  exact_mod_cast (grid_bounds hz n).1.trans (mul_le_of_le_one_left (by positivity) hz')

theorem after_count {t : ℕ} (ht : t ≤ n) :
    ∑ j : Fin n, after t j = (n:ℝ)-t := by
  unfold after
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < t then 0 else (1:ℝ))]
  have he : (∑ j ∈ range n, if j < t then (1:ℝ) else 0) = t := by
    have hf : (range n).filter (fun j => j < t) = range t := by
      ext i; simp only [mem_filter,mem_range]; omega
    rw [← sum_filter,hf]; simp
  calc
    _ = ∑ j ∈ range n, ((1:ℝ) - if j < t then 1 else 0) := by
      apply sum_congr rfl
      intro j _
      split <;> simp
    _ = _ := by rw [sum_sub_distrib,he]; simp

theorem prefix_series (p : Step a M) (t : ℕ) :
    (1-atom M)*(∑ j ∈ range t, atom (a*((j:ℤ)+1))) = p.edge 0 - p.edge t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,mul_add,ih,← p.change_edge, Nat.cast_succ]
    abel

theorem after_series (p : Step a M) {t : ℕ} (ht : t ≤ n) :
    (1-atom M)*series a (after (n:=n) t) = p.edge t - p.edge n := by
  have he : series a (after (n:=n) t) =
      (∑ j ∈ range n, atom (a*((j:ℤ)+1))) - ∑ j ∈ range t, atom (a*((j:ℤ)+1)) := by
    unfold series after
    rw [Fin.sum_univ_eq_sum_range (fun j => (if j < t then (0:ℝ) else 1) • atom (a*((j:ℤ)+1)))]
    have hf : (range n).filter (fun j => j < t) = range t := by
      ext i; simp only [mem_filter,mem_range]; omega
    rw [← hf,sum_filter,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp
  rw [he,mul_sub,prefix_series p,prefix_series p]
  abel

theorem eval_series (p : Step a M) {z w : I → ℝ} (hz : InUnit z) (hw : ∑ u, w u = 0)
    (n : ℕ) : (1-atom M)*series a (eval z w n) = ∑ u, w u • p.edge (grid n (z u)) := by
  have h : series a (eval z w n) =
      ∑ u, w u • series a (after (n:=n) (grid n (z u))) := by
    simp only [series,eval,sum_smul,mul_smul,smul_sum]
    exact sum_comm
  rw [h,mul_sum]
  simp_rw [mul_smul_comm,after_series p (grid_le (hz _).1 (hz _).2 _),smul_sub]
  rw [sum_sub_distrib,← sum_smul,hw,zero_smul,sub_zero]

end
end OddEquation
