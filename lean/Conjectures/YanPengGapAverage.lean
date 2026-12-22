import Conjectures.YanPengGapSymmetric

/-! Averaging coordinates i and j in the complete hypergraph gains at
least the original value times their squared difference divided by 16. -/

namespace YanPengSparsePerfection.Gap
open Finset

variable {r q : ℕ} {x : Fin q → ℝ}

theorem average (hr : 2 ≤ r) (hq : 0 < q) (hx : x ∈ simplex (Fin q)) (i j : Fin q) :
    lagPoly r (complete r q) x + (x i - x j)^2 * lagPoly r (complete r q) x / 16 ≤
      dval r q := by
  have upper (z : Fin q → ℝ) (hz : z ∈ simplex (Fin q)) :
      lagPoly r (complete r q) z ≤ dval r q :=
    (lagPoly_le_lagrangian _ _ hz).trans_eq (lagrangian_complete hr hq)
  by_cases hij : i = j
  · simpa [hij] using upper x hx
  let U := ((univ : Finset (Fin q)).erase i).erase j
  have hi : i ∉ U := by simp [U]
  have hj : j ∉ U := by simp [U]
  have union : (univ : Finset (Fin q)) = insert i (insert j U) := by
    unfold U
    rw [insert_erase (mem_erase.mpr ⟨Ne.symm hij,mem_univ j⟩),insert_erase (mem_univ i)]
  let y (l : Fin q) := if l = i ∨ l = j then (x i + x j)/2 else x l
  have hyi : y i = (x i + x j)/2 := by simp [y]
  have hyj : y j = (x i + x j)/2 := by simp [y]
  have same (l : Fin q) (hl : l ∈ U) : y l = x l := by
    simp [y,ne_of_mem_of_not_mem hl hi,ne_of_mem_of_not_mem hl hj]
  have hy : y ∈ simplex (Fin q) := by
    refine ⟨fun l => ?_,?_⟩
    · unfold y
      split
      · exact div_nonneg (add_nonneg (hx.1 i) (hx.1 j)) (by norm_num)
      · exact hx.1 l
    · have h := hx.2
      rw [union,sum_insert (by simp [hij,hi]),sum_insert hj] at h ⊢
      rw [hyi,hyj,sum_congr rfl same]
      linarith only [h]
  refine le_trans ?_ (upper y hy)
  have gain : esym r univ x + (x i - x j)^2 * esym r univ x / 16 ≤ esym r univ y := by
    obtain ⟨m,hrm⟩ : ∃ m, r = m+2 := ⟨r-2,by omega⟩
    rw [hrm,union]
    have h := mul_le_mul_of_nonneg_left (coefficient hx m hij hi hj) (sq_nonneg (x i - x j))
    rw [esym_two m hij hi hj] at h
    rw [esym_two m hij hi hj,esym_two m hij hi hj,
      esym_congr (m+2) U same,esym_congr (m+1) U same,esym_congr m U same,hyi,hyj]
    linarith only [h]
  change (r.factorial:ℝ) * esym r univ x +
      (x i - x j)^2 * ((r.factorial:ℝ) * esym r univ x) / 16 ≤
      (r.factorial:ℝ) * esym r univ y
  linarith only [mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg (α:=ℝ) r.factorial)]

end YanPengSparsePerfection.Gap
