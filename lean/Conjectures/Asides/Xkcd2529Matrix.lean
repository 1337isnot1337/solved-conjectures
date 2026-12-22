import Conjectures.Asides.Xkcd2529Terms

/-! # The row-vector formula, including both nilpotence rules -/

namespace MarbleWalk.Polynomial

variable {n N k i h : ℕ}

private theorem legal {w : Path} (hw : w ∈ stride i (transfer N h k)) : SAW (N*k+i) w := by
  rw [transfer_eq,stride_filter,stride_walks] at hw
  exact mem_walks.mp (List.mem_filter.mp hw).1

theorem advance_eq (le : N*k+i ≤ n) :
    advance n i ((transfer N h k).map (encode N k 0)) =
      (stride i (transfer N h k)).map (encode N k i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [advance, ih (by omega), List.flatMap_map,stride,step,List.map_flatMap]
    exact List.flatMap_congr fun _ hw => AD_encode (legal hw) le

theorem row_eq (hN : 0 < N) (le : N*k ≤ n) :
    row n N h k = (transfer N h k).map (encode N k 0) := by
  induction k with
  | zero =>
    rw [row,transfer,List.map_singleton]
    unfold encode initial
    simp [beads,marks,tip]
  | succ k ih =>
    rw [Nat.mul_succ] at le
    rw [row,ih (by omega),advance_eq le,List.map_map,transfer]
    have H {w} (hw : w ∈ stride N (transfer N h k)) : SAW (N*(k+1)) w := by
      rw [Nat.mul_succ]
      exact legal hw
    have e : (stride N (transfer N h k)).map (B ∘ encode N k N) =
        (stride N (transfer N h k)).map (encode N (k+1) 0) :=
      List.map_congr_left fun _ hw => B_encode hN (H hw)
    rw [e,List.filter_map]
    apply congrArg (List.map _)
    exact List.filter_congr fun _ hw => valid_encode hN (by omega) (H hw)
      (by rw [Nat.mul_succ]; exact le)

/-- Sum of the remaining coefficients after multiplying by the all-ones column. -/
def S (N k h : ℕ) := (row (N*k) N h k).length

theorem matrix_count (hN : 0 < N) (k h : ℕ) :
    S N k h = ((space (N*k)).filter fun w => maximum N k w ≤ h).card := by
  rw [S,row_eq hN le_rfl,List.length_map,← C_eq]
  rfl

theorem matrix_formula (hN : 0 < N) (k : ℕ) :
    mean N k = k - (↑(∑ h ∈ Finset.range k, S N k h) : ℝ) / S N k k := by
  have e (h) : S N k h = C N k h := (matrix_count hN _ _).trans (C_eq _ _ _).symm
  simp only [e,mean_formula]

theorem matrix_law (hN : 0 < N) (k m : ℕ) :
    probability N k (m+1) = (↑(S N k (m+1) - S N k m : ℕ) : ℝ) / S N k k := by
  have e (h) : S N k h = C N k h := (matrix_count hN _ _).trans (C_eq _ _ _).symm
  simp only [e,law_formula]

end MarbleWalk.Polynomial
