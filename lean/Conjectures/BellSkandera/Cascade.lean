import Conjectures.BellSkandera.Rounding

/-!
# Bell–Skandera: a cascade bound for shadows

`cascade_on` bounds the least shadow of `n` sets of size `p + 1` on `d = p + j + 1` vertices:
writing `U = C(d, p)`, `V = C(d, p + 1)`, `y = m / U` and `x = n / V` for the least shadow `m`,
it says `y - x ≤ 1 / (p + 1) + y / (j + 1)`. The proof is an induction on `d` along the
cascade construction (a family on `d - 1` vertices, or a cone over a family on `d - 1`
vertices).
-/

namespace BellSkandera

open Finset

/-- The binomial coefficients `C(p+j+2, p)`, `C(p+j+2, p+1)`, `C(p+j+2, p+2)` are proportional
to `(p+1)(p+2)`, `(j+2)(p+2)`, `(j+1)(j+2)`. -/
lemma choose_param (p j : ℕ) : ∃ t : ℝ, 0 ≤ t ∧
    ((p + j + 2).choose p : ℝ) = (p + 1) * (p + 2) * t ∧
    ((p + j + 2).choose (p + 1) : ℝ) = (j + 2) * (p + 2) * t ∧
    ((p + j + 2).choose (p + 1 + 1) : ℝ) = (j + 1) * (j + 2) * t := by
  have hR1 : (p + j + 2).choose (p + 1) * (p + 1) = (p + j + 2).choose p * (j + 2) := by
    rw [Nat.choose_succ_right_eq]; congr 1; omega
  have hR2 : (p + j + 2).choose (p + 1 + 1) * (p + 1 + 1) =
      (p + j + 2).choose (p + 1) * (j + 1) := by
    rw [Nat.choose_succ_right_eq]; congr 1; omega
  have r1 : ((p + j + 2).choose (p + 1) : ℝ) * (p + 1) = ((p + j + 2).choose p : ℝ) * (j + 2) := by
    exact_mod_cast hR1
  have r2 : ((p + j + 2).choose (p + 1 + 1) : ℝ) * (p + 2) =
      ((p + j + 2).choose (p + 1) : ℝ) * (j + 1) := by
    have r2' : ((p + j + 2).choose (p + 1 + 1) : ℝ) * ((p : ℝ) + 1 + 1) =
        ((p + j + 2).choose (p + 1) : ℝ) * (j + 1) := by exact_mod_cast hR2
    rw [← r2']; ring
  refine ⟨((p + j + 2).choose p : ℝ) / ((p + 1) * (p + 2)), by positivity, ?_, ?_, ?_⟩
  · field_simp
  · have hp : (p : ℝ) + 1 ≠ 0 := by positivity
    apply mul_right_cancel₀ hp
    rw [r1]; field_simp
  · have hp : (p : ℝ) + 2 ≠ 0 := by positivity
    have hp' : (p : ℝ) + 1 ≠ 0 := by positivity
    apply mul_right_cancel₀ hp
    rw [r2]
    apply mul_right_cancel₀ hp'
    rw [mul_assoc, mul_comm (j + 1 : ℝ), ← mul_assoc, r1]; field_simp

/-- **Cascade bound.** For `n ≤ C(d, p+1)` with `d = p + j + 1`, the least shadow `m` of `n`
sets of size `p + 1` inside `range d` satisfies
`(p+1) j C(d,p+1) m ≤ (j+1)(p+1) n C(d,p) + (j+1) C(d,p) C(d,p+1)`. -/
theorem cascade_on : ∀ d p j, p + j + 1 = d → ∀ n ≤ d.choose (p + 1),
    (p + 1) * j * d.choose (p + 1) * minShadowOn d (p + 1) n ≤
      (j + 1) * (p + 1) * n * d.choose p + (j + 1) * d.choose p * d.choose (p + 1) := by
  intro d
  induction d with
  | zero => intro p j h; omega
  | succ N ih =>
    intro p j hd n hn
    rcases j with _ | j
    · simp
    rcases p with _ | p
    · have h1 := minShadowOn_le_choose hn
      simp only [zero_add, Nat.choose_zero_right, Nat.choose_one_right] at h1 hn ⊢
      have : N + 1 = j + 2 := by omega
      rw [this] at h1 ⊢
      have := Nat.mul_le_mul_left ((j + 1) * (j + 2)) h1
      nlinarith
    have hN : N = p + j + 2 := by omega
    subst hN
    obtain ⟨t, ht, hUp, hVp, hW⟩ := choose_param p j
    have hP0 : (p + j + 2 + 1).choose (p + 1) =
        (p + j + 2).choose p + (p + j + 2).choose (p + 1) := Nat.choose_succ_succ _ _
    have hP1 : (p + j + 2 + 1).choose (p + 1 + 1) =
        (p + j + 2).choose (p + 1) + (p + j + 2).choose (p + 1 + 1) := Nat.choose_succ_succ _ _
    rw [hP1] at hn
    rw [hP0, hP1]
    by_cases hsmall : n ≤ (p + j + 2).choose (p + 1 + 1)
    · have hm := minShadowOn_le_of_le (Nat.le_succ (p + j + 2)) hsmall
      have hIH := ih (p + 1) j (by omega) n hsmall
      have hm2 := minShadowOn_le_choose hsmall
      set m := minShadowOn (p + j + 2 + 1) (p + 1 + 1) n
      set m2 := minShadowOn (p + j + 2) (p + 1 + 1) n
      have rm : (m : ℝ) ≤ m2 := by exact_mod_cast hm
      have rm2 : (m2 : ℝ) ≤ (p + j + 2).choose (p + 1) := by exact_mod_cast hm2
      have rIH : ((p + 1 + 1) * j * (p + j + 2).choose (p + 1 + 1) * m2 : ℕ) ≤
          (((j + 1) * (p + 1 + 1) * n * (p + j + 2).choose (p + 1) +
            (j + 1) * (p + j + 2).choose (p + 1) * (p + j + 2).choose (p + 1 + 1) : ℕ) : ℝ) := by
        exact_mod_cast hIH
      push_cast at rIH
      rw [hVp, hW] at rIH
      rw [hVp] at rm2
      rw [← Nat.cast_le (α := ℝ)]
      push_cast
      rw [hUp, hVp, hW]
      have hc : (0 : ℝ) < j + 1 := by positivity
      refine le_of_mul_le_mul_left ?_ hc
      have e1 := mul_le_mul_of_nonneg_left rm
        (by positivity : (0 : ℝ) ≤ (j + 1) * (p + 1 + 1) * (j + 1) *
          ((j + 2) * (p + 2) * t + (j + 1) * (j + 2) * t))
      have e2 := mul_le_mul_of_nonneg_left rm2
        (by positivity : (0 : ℝ) ≤ t * (j + 1) * (j + 2) * (p + 2) * (j + p + 3))
      have e3 := mul_le_mul_of_nonneg_left rIH (by positivity : (0 : ℝ) ≤ j + p + 3)
      linear_combination e1 + e2 + e3
    · obtain ⟨u, rfl⟩ : ∃ u, n = (p + j + 2).choose (p + 1 + 1) + u :=
        ⟨n - (p + j + 2).choose (p + 1 + 1), by omega⟩
      have hu : u ≤ (p + j + 2).choose (p + 1) := by omega
      have hc := minShadowOn_cone hu
      have hIH := ih p (j + 1) (by omega) u hu
      set m := minShadowOn (p + j + 2 + 1) (p + 1 + 1) ((p + j + 2).choose (p + 1 + 1) + u)
      set mp := minShadowOn (p + j + 2) (p + 1) u
      have rm : (m : ℝ) ≤ (p + j + 2).choose (p + 1) + mp := by exact_mod_cast hc
      have rIH : ((p + 1) * (j + 1) * (p + j + 2).choose (p + 1) * mp : ℕ) ≤
          (((j + 1 + 1) * (p + 1) * u * (p + j + 2).choose p +
            (j + 1 + 1) * (p + j + 2).choose p * (p + j + 2).choose (p + 1) : ℕ) : ℝ) := by
        exact_mod_cast hIH
      push_cast at rIH rm
      rw [hUp, hVp] at rIH
      rw [hVp] at rm
      rw [← Nat.cast_le (α := ℝ)]
      push_cast
      rw [hUp, hVp, hW]
      have hc : (0 : ℝ) < p + 1 := by positivity
      refine le_of_mul_le_mul_left ?_ hc
      have e1 := mul_le_mul_of_nonneg_left rm
        (by positivity : (0 : ℝ) ≤ (p + 1) * (p + 1 + 1) * (j + 1) *
          ((j + 2) * (p + 2) * t + (j + 1) * (j + 2) * t))
      have e3 := mul_le_mul_of_nonneg_left rIH (by positivity : (0 : ℝ) ≤ j + p + 3)
      have hS : (0 : ℝ) ≤ t * (j + 2) * (p + 1) * (p + 2) * (j + p + 3) *
          (j ^ 2 * t + 3 * j * t + 2 * t + u) := by positivity
      linear_combination e1 + e3 + hS

end BellSkandera
