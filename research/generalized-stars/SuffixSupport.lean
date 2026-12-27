import SuffixFibers

/-! # Conditional support bounds for a uniform family of words

Inside one S-fiber, each distinct value at i contributes one to the
sum of reciprocals of the refined fiber sizes. Double counting then
bounds the mean log ratio of the two fiber sizes.
-/

namespace Stars
open Finset

variable {V A : Type*} [DecidableEq V] [DecidableEq A]

/-- Partition an S-fiber by the value at i. Each part contributes one. -/
private theorem inverse_count (R : Finset (V → A)) (S : Finset V) (i : V) (x : V → A) :
    (∑ y ∈ fiber R S x, (mass R (insert i S) y)⁻¹) =
      ((fiber R S x).image (fun y => y i)).card := by
  have eq : (∑ _ ∈ (fiber R S x).image (fun y => y i), (1 : ℝ)) =
      ∑ y ∈ fiber R S x, (mass R (insert i S) y)⁻¹ := by
    apply sum_image'
    intro y hy
    obtain ⟨hy, xy⟩ := mem_fiber.mp hy
    have part : (fiber R S x).filter (fun z => z i = y i) = fiber R (insert i S) y := by
      ext z
      rw [mem_filter, mem_fiber, mem_fiber]
      constructor
      · rintro ⟨⟨hz, xz⟩, hi⟩
        refine ⟨hz, fun j hj => ?_⟩
        rcases mem_insert.mp hj with rfl | hj
        · exact hi.symm
        · exact (xy.symm.trans xz) _ hj
      · rintro ⟨hz, yz⟩
        exact ⟨⟨hz, xy.trans (yz.mono (subset_insert _ _))⟩,
          (yz i (mem_insert_self i S)).symm⟩
    have same (z) (hz : z ∈ fiber R (insert i S) y) :
        (mass R (insert i S) z)⁻¹ = (mass R (insert i S) y)⁻¹ := by
      rw [mass_eq R (mem_fiber.mp hz).2]
    rw [part, sum_congr rfl same, sum_const, nsmul_eq_mul]
    exact (mul_inv_cancel₀ (mass_pos R (insert i S) hy).ne').symm
  simpa only [sum_const, nsmul_eq_mul, mul_one] using eq.symm

/-- Swap the order of agreeing pairs. Each term indexed by y occurs
once for every word in its S-fiber. -/
private theorem ratio_bound (R : Finset (V → A)) (S : Finset V) (i : V) (b : ℕ)
    (bound : ∀ x ∈ R, ((fiber R S x).image (fun y => y i)).card ≤ b) :
    (∑ y ∈ R, mass R S y / mass R (insert i S) y) ≤ (R.card : ℝ) * b := by
  have swap : (∑ x ∈ R, ∑ y ∈ fiber R S x, (mass R (insert i S) y)⁻¹) =
      ∑ y ∈ R, mass R S y / mass R (insert i S) y := by
    simp only [fiber, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    have flip (x : V → A) : Agree S x y ↔ Agree S y x := ⟨Agree.symm, Agree.symm⟩
    simp only [flip]
    rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rfl
  rw [← swap, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  rw [inverse_count]
  exact Nat.cast_le.mpr (bound x hx)

/-- A coordinate with at most b possible values in each conditioning
fiber increases entropy by at most log b. -/
theorem entropy_support (R : Finset (V → A)) (ne : R.Nonempty) (S : Finset V)
    (i : V) (b : ℕ) (bound : ∀ x ∈ R, ((fiber R S x).image (fun y => y i)).card ≤ b) :
    entropy R (insert i S) - entropy R S ≤ Real.log b := by
  have hr : (0 : ℝ) < R.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  have hb : (0 : ℝ) < b := by
    obtain ⟨x, hx⟩ := ne
    have h : (fiber R S x).Nonempty := ⟨x, mem_fiber.mpr ⟨hx, Agree.refl _ _⟩⟩
    exact Nat.cast_pos.mpr ((card_pos.mpr (h.image _)).trans_le (bound x hx))
  let ratio (x : V → A) := mass R S x / mass R (insert i S) x
  have scaled : (∑ x ∈ R, ratio x / (b : ℝ)) ≤ R.card := by
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ hb]
    exact ratio_bound R S i b bound
  have point (x) (hx : x ∈ R) :
      Real.log (mass R S x) - Real.log (mass R (insert i S) x) - Real.log b ≤
        ratio x / b - 1 := by
    have hs := mass_pos R S hx
    have ht := mass_pos R (insert i S) hx
    have hp : 0 < ratio x := div_pos hs ht
    rw [← Real.log_div hs.ne' ht.ne', ← Real.log_div hp.ne' hb.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hp hb)
  have logs := sum_le_sum point
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at logs
  unfold entropy
  rw [sub_sub_sub_cancel_left, ← sub_div, div_le_iff₀ hr]
  linarith

/-- A bound on the whole alphabet also bounds the entropy of each coordinate. -/
theorem entropy_single_le (R : Finset (V → A)) (ne : R.Nonempty) [Fintype A]
    (i : V) (n : ℕ) (size : Fintype.card A ≤ n) : entropy R {i} ≤ Real.log n := by
  have h := entropy_support R ne ∅ i n (fun _ _ => (card_le_univ _).trans size)
  simpa only [entropy_empty R ne, sub_zero, insert_empty_eq] using h

theorem entropy_single (R : Finset (V → A)) (ne : R.Nonempty) [Fintype A] (i : V) :
    entropy R {i} ≤ Real.log (Fintype.card A) :=
  entropy_single_le R ne i _ le_rfl

end Stars
