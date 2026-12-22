import Conjectures.MubayiMassTransfer

/-! When the internal weightings are fixed at an optimum, no two
blocks can differ in mass by a factor greater than eight. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

open Finset
variable {I : Type} [Fintype I] {B : I → Block} {z : ℝ} {x : I → ℝ}
  {w : ∀ i, (B i).V → ℝ}

theorem mass_compare (h : Valid B z x w)
    (upper : ∀ i, let p := Pol (B i).edges (w i)
                  let q := Pol (B i).link (w i)
                  (p ≤ g ∧ q ≤ 1/4) ∨ (p ≤ 1/27 ∧ q ≤ 1/3))
    (best : ∀ y, Valid B z y w → Objective B z y w ≤ Objective B z x w)
    (hz : 3/10 ≤ z) (small : ∀ i, x i ≤ 1/20) (i j : I) : x i ≤ 8*x j := by
  classical
  by_contra! gt
  have hi : 0 < x i := (mul_nonneg (by norm_num) (h.masses j)).trans_lt gt
  have ne : i ≠ j := by rintro rfl; linarith
  let y (k : I) := if k = i then 7*x i/8 else if k = j then x j+x i/8 else x k
  have revalue (f : I → ℝ → ℝ) :
      (∑ k, f k (y k)) - (∑ k, f k (x k)) =
      (f i (7*x i/8) + f j (x j+x i/8)) - (f i (x i) + f j (x j)) := by
    rw [← sum_sub_distrib]
    have off : ∀ k ∈ univ, k ∉ ({i,j} : Finset I) → f k (y k) - f k (x k) = 0 := by
      intro k _ hn
      simp only [mem_insert,mem_singleton,not_or] at hn
      simp [y,hn.1,hn.2]
    rw [← sum_subset (subset_univ {i,j}) off, sum_insert (by simpa using ne),sum_singleton]
    simp [y,ne.symm]
    ring
  have mass : ∑ k, y k = ∑ k, x k := by
    have eq := revalue (fun _ t => t)
    linarith only [eq]
  have valid : Valid B z y w := by
    refine ⟨h.apex,?_,by rw [mass]; exact h.total,h.weights⟩
    intro k
    unfold y
    split_ifs
    · positivity
    · have := h.masses j
      positivity
    exact h.masses k
  let f (k : I) := partValue z (Pol (B k).edges (w k)) (Pol (B k).link (w k))
  have up : Pol (B i).edges (w i) ≤ g ∧ Pol (B i).link (w i) ≤ 1/3 := by
    rcases upper i with ⟨hp,hq⟩ | ⟨hp,hq⟩
    · exact ⟨hp,hq.trans (by norm_num)⟩
    exact ⟨hp.trans (by norm_num [g]),hq⟩
  have gain : f i (x i) + f j (x j) < f i (7*x i/8) + f j (x j+x i/8) :=
    transfer_gain hz hi (h.masses j) (small i) gt.le up.1 up.2
      (Pol_nonneg _ _ (h.weights j).1) (Pol_nonneg _ _ (h.weights j).1)
  have contrary := best y valid
  rw [objective_parts,objective_parts,mass] at contrary
  have le : ∑ k, f k (y k) ≤ ∑ k, f k (x k) := (add_le_add_iff_left _).mp contrary
  linarith only [gain,revalue f,le]

end
end LiuMubayiNonjump.Canopy
