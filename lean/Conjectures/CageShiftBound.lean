import Conjectures.CageShiftSum

namespace MooreGap.Cage.Shift
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d r j : ℕ} {x y : V} {D : Matrix V V ℝ}

def violations (G : SimpleGraph V) (r : ℕ) (D : Matrix V V ℝ) (j : ℕ) :=
  (shell G j).filter fun p => H G r D p ≠ 0

def bad (G : SimpleGraph V) (r : ℕ) (D : Matrix V V ℝ) (j : ℕ) :=
  (violations G r D j).image Prod.fst

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem viol_le (integ : ∀ x y, ∃ n : ℤ, D x y = n) (r j : ℕ) :
    ((violations G r D j).card:ℝ) ≤ absError G r D j := by
  calc
    _ = ∑ _p ∈ violations G r D j, (1:ℝ) := by simp
    _ ≤ ∑ p ∈ violations G r D j, |H G r D p| := by
      apply sum_le_sum
      intro p hp
      have ne := (mem_filter.mp hp).2
      obtain ⟨a,ha⟩ := integ (toward G r p.1 p.2) p.2
      obtain ⟨b,hb⟩ := integ p.1 (toward G r p.2 p.1)
      rw [H,ha,hb,← Int.cast_sub] at ne ⊢
      have nz : a - b ≠ 0 := by exact_mod_cast ne
      exact_mod_cast Int.one_le_abs nz
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => abs_nonneg _)

omit [DecidableEq V] in
theorem abs_bound (hg : Long G r) (reg : G.IsRegularOfDegree d) (le : j+1 ≤ r)
    {M : ℝ} (rows : ∀ x, ∑ y, |D x y| ≤ M) :
    absError G r D j ≤ 2 * (d:ℝ) * Fintype.card V * M := by
  calc
    _ ≤ ∑ p ∈ shell G j, (|D (toward G r p.1 p.2) p.2| + |D p.1 (toward G r p.2 p.1)|) :=
      sum_le_sum (fun _ _ => abs_sub _ _)
    _ ≤ 2 * (d:ℝ) * ∑ x, ∑ y, |D x y| :=
      estimate hg reg (fun x y => |D x y|) (fun _ _ => abs_nonneg _) _
        (fun _ h => ⟨j,le,h⟩)
    _ ≤ 2 * (d:ℝ) * ∑ _x : V, M := mul_le_mul_of_nonneg_left
      (sum_le_sum (fun x _ => rows x)) (by positivity)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc (2*(d:ℝ))]

theorem bad_rows (hg : Long G r) (reg : G.IsRegularOfDegree d)
    (comm : G.adjMatrix ℝ * D = D * G.adjMatrix ℝ) (integ : ∀ x y, ∃ n : ℤ, D x y = n)
    {M : ℝ} (rows : ∀ x, ∑ y, |D x y| ≤ M) (k : ℕ) (le : j+1+2*k ≤ r) :
    (↑(d-1:ℕ) : ℝ)^k * (bad G r D j).card ≤ 2 * (d:ℝ) * Fintype.card V * M := by
  have sub : (bad G r D j).card ≤ (violations G r D j).card := card_image_le
  exact (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr sub).trans (viol_le (G:=G) integ r j))
    (by positivity)).trans
    ((abs_iterate hg reg comm k le).trans (abs_bound hg reg (by omega : j+2*k+1 ≤ r) rows))

omit [DecidableRel G.Adj] in
theorem shift_eq (good : x ∉ bad G r D j) (seg : Segment G (j+1) x y) :
    D (toward G r x y) y = D x (toward G r y x) := by
  by_contra ne
  exact good (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_shell.mpr seg,sub_ne_zero.mpr ne⟩,rfl⟩)
end
end MooreGap.Cage.Shift
