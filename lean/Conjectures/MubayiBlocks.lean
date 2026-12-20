import Conjectures.MubayiBlock

/-! Exact link and internal values for the three kinds of blocks. -/

namespace LiuMubayiNonjump.Canopy

open Finset

theorem tree_link (R : Rooted) (w : R.V → ℝ) (hw : w ∈ Simp R.V) :
    Pol (treeBlock R).link w = w R.top*(1-w R.top) := by
  change Pol ((univ.erase R.top).image (fun v => ({R.top,v} : Finset R.V))) w = _
  unfold Pol
  rw [sum_image]
  · have e : (∑ i ∈ univ.erase R.top, w i) = 1 - w R.top :=
      eq_sub_of_add_eq ((sum_erase_add _ w (mem_univ _)).trans hw.2)
    rw [← e, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [prod_insert (by simp [(mem_erase.mp hi).1.symm]), prod_singleton]
  · intro i hi j _ eq
    dsimp only at eq
    have mem : i ∈ ({R.top,j} : Finset R.V) := by rw [← eq]; simp
    simpa [(mem_erase.mp hi).1] using mem

private theorem triple_value (w : Fin 3 → ℝ) :
    Pol triple.edges w = w 0 * w 1 * w 2 ∧
    Pol triple.link w = w 0 * w 1 + w 0 * w 2 + w 1 * w 2 := by
  constructor
  · change Pol ({univ} : Finset (Finset (Fin 3))) w = _
    simp [Pol, Fin.prod_univ_succ]
    ring
  · change Pol ({{0,1}, {0,2}, {1,2}} : Finset (Finset (Fin 3))) w = _
    rw [Pol, sum_insert (by decide), sum_insert (by decide), sum_singleton,
      prod_insert (by decide), prod_insert (by decide), prod_insert (by decide)]
    simp
    ring

theorem triple_upper (w : triple.V → ℝ) (hw : w ∈ Simp triple.V) :
    Pol triple.edges w ≤ 1/27 ∧ Pol triple.link w ≤ 1/3 := by
  change Fin 3 → ℝ at w
  change w ∈ Simp (Fin 3) at hw
  rw [(triple_value w).1, (triple_value w).2]
  have m : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_succ, add_assoc] using hw.2
  constructor
  · have h := amgm_mix 0 _ _ _ le_rfl (by norm_num) (hw.1 0) (hw.1 1) (hw.1 2)
    rw [m] at h
    linarith
  · have h := congrArg (fun z : ℝ => z^2) m
    nlinarith only [h, sq_nonneg (w 0-w 1), sq_nonneg (w 0-w 2), sq_nonneg (w 1-w 2)]

theorem triple_equal :
    ∃ w ∈ Simp triple.V, Pol triple.edges w = 1/27 ∧ Pol triple.link w = 1/3 := by
  let w : Fin 3 → ℝ := fun _ => 1/3
  refine ⟨w, ?_, ?_⟩
  · change w ∈ Simp (Fin 3)
    norm_num [Simp, w]
  · rw [(triple_value w).1, (triple_value w).2]
    norm_num [w]

theorem single_zero (w : single.V → ℝ) : Pol single.edges w = 0 ∧ Pol single.link w = 0 := by
  simp [Pol, single]

end LiuMubayiNonjump.Canopy
