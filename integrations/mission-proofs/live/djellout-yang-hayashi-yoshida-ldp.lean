import Definitions.Def_Prove2MeTwoGapVariance

open scoped Classical
open Filter Topology
open Prove2MeTwoGapVariance

private lemma test_norm (ρ t : ℝ) (hl : -1 < ρ) (hr : ρ < 1) (ht : 0 < t) :
    let A : ℝ := 1 + ρ
    let γ : ℝ := Real.sqrt (t / (2 * A))
    let a0 : ℝ := Real.sqrt (A / 2)
    let c0 : ℝ := Real.sqrt ((1 - ρ) / 2)
    let a2 : ℝ := γ * ρ
    let c2 : ℝ := γ * Real.sqrt (1 - ρ ^ 2)
    let v : Coords := ![(a0, c0), (0, 0), (a2, c2)]
    normSq v = 1 + t / (2 * (1 + ρ)) := by
  intro A γ a0 c0 a2 c2 v
  have hA : 0 < A := by dsimp [A]; linarith
  have h1 : 0 ≤ (1 - ρ) / 2 := by linarith
  have h2 : 0 ≤ A / 2 := by positivity
  have h3 : 0 ≤ t / (2 * A) := by positivity
  have h4 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have ha0 : a0 ^ 2 = A / 2 := Real.sq_sqrt h2
  have hc0 : c0 ^ 2 = (1 - ρ) / 2 := Real.sq_sqrt h1
  have hγ : γ ^ 2 = t / (2 * A) := Real.sq_sqrt h3
  have hq : (Real.sqrt (1 - ρ ^ 2)) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h4
  have ha2 : a2 ^ 2 = (t / (2 * A)) * ρ ^ 2 := by
    rw [show a2 = γ * ρ by rfl, mul_pow, hγ]
  have hc2 : c2 ^ 2 = (t / (2 * A)) * (1 - ρ ^ 2) := by
    rw [show c2 = γ * Real.sqrt (1 - ρ ^ 2) by rfl, mul_pow, hγ, hq]
  simp only [normSq, v, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num
  nlinarith [ha0, hc0, ha2, hc2, hγ, hA]


private lemma test_form (ρ b t : ℝ) (hl : -1 < ρ) (hr : ρ < 1)
    (hb : 0 < b) (ht : 0 < t) :
    let A : ℝ := 1 + ρ
    let γ : ℝ := Real.sqrt (t / (2 * A))
    let a0 : ℝ := Real.sqrt (A / 2)
    let c0 : ℝ := Real.sqrt ((1 - ρ) / 2)
    let a2 : ℝ := γ * ρ
    let c2 : ℝ := γ * Real.sqrt (1 - ρ ^ 2)
    let v : Coords := ![(a0, c0), (0, 0), (a2, c2)]
    form ρ b t v = ((1 + ρ) + t + ρ / (1 + ρ) * t ^ 2) / 2 := by
  intro A γ a0 c0 a2 c2 v
  have hA : 0 < A := by dsimp [A]; linarith
  have h1 : 0 ≤ (1 - ρ) / 2 := by linarith
  have h2 : 0 ≤ A / 2 := by positivity
  have h3 : 0 ≤ t / (2 * A) := by positivity
  have h4 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have ha0 : a0 ^ 2 = A / 2 := Real.sq_sqrt h2
  have hc0 : c0 ^ 2 = (1 - ρ) / 2 := Real.sq_sqrt h1
  have hγ : γ ^ 2 = t / (2 * A) := Real.sq_sqrt h3
  have hq : (Real.sqrt (1 - ρ ^ 2)) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h4
  -- explicit values of u,v components
  have hv0 : ρ * a0 + Real.sqrt (1 - ρ ^ 2) * c0 = a0 := by
    have hs : (Real.sqrt (1 - ρ ^ 2)) * c0 = (1 - ρ) * a0 := by
      -- sqrt(1-rho^2)*sqrt((1-rho)/2) = sqrt((1+rho)(1-rho)) * sqrt((1-rho)/2)
      -- = (1-rho) sqrt((1+rho)/2)
      have hsq : ((Real.sqrt (1 - ρ ^ 2)) * c0) ^ 2 = ((1 - ρ) * a0) ^ 2 := by
        rw [mul_pow, mul_pow, hq, hc0, ha0]
        field_simp [hA.ne']
        ring
      have hnn1 : 0 ≤ (Real.sqrt (1 - ρ ^ 2)) * c0 := by positivity
      have hnn2 : 0 ≤ (1 - ρ) * a0 := by positivity
      exact (sq_eq_sq₀ hnn1 hnn2).mp hsq
    nlinarith
  have hv2 : ρ * a2 + Real.sqrt (1 - ρ ^ 2) * c2 = γ := by
    dsimp [a2, c2]
    rw [show ρ * (γ * ρ) + Real.sqrt (1 - ρ ^ 2) * (γ * Real.sqrt (1 - ρ ^ 2))
        = γ * (ρ ^ 2 + (Real.sqrt (1 - ρ ^ 2)) ^ 2) by ring]
    rw [hq]
    ring
  -- evaluate form
  have hst : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
  have hmid : a0 * Real.sqrt t * γ = t / 2 := by
    have hsq : (a0 * Real.sqrt t * γ) ^ 2 = (t / 2) ^ 2 := by
      rw [mul_pow, mul_pow, ha0, hst, hγ]
      field_simp [hA.ne']
      try ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  unfold form
  simp [v, Matrix.cons_val_zero]
  rw [hv0, hv2]
  have ha2d : a2 = γ * ρ := rfl
  rw [ha2d]
  have hsq_t : Real.sqrt t * Real.sqrt t = t := by
    rw [← sq]; exact hst
  calc a0 * (a0 + Real.sqrt t * γ) + Real.sqrt t * (γ * ρ) * (Real.sqrt t * γ)
      = a0 ^ 2 + (a0 * Real.sqrt t * γ) + t * γ ^ 2 * ρ := by
        rw [show Real.sqrt t * (γ * ρ) * (Real.sqrt t * γ)
            = (Real.sqrt t * Real.sqrt t) * (γ * γ) * ρ by ring]
        rw [hsq_t, ← sq]
        ring
    _ = (1 + ρ + t + ρ / (1 + ρ) * t ^ 2) / 2 := by
        rw [ha0, hmid, hγ]
        dsimp [A] at hA ⊢
        field_simp [show (1 + ρ) ≠ 0 by linarith]
        try ring

private lemma normSq_smul (c : ℝ) (x : Coords) :
    normSq (fun i => (c * (x i).1, c * (x i).2)) = c ^ 2 * normSq x := by
  unfold normSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma form_smul (ρ b t c : ℝ) (x : Coords) :
    form ρ b t (fun i => (c * (x i).1, c * (x i).2)) = c ^ 2 * form ρ b t x := by
  unfold form
  ring

theorem solution (ρ b t : ℝ) (hl : -1 < ρ) (hr : ρ < 1)
    (hb : 0 < b) (ht : 0 < t) :
    ∃ x : Coords, normSq x = 1 ∧
      ((1+ρ) + t + ρ/(1+ρ)*t^2) / (1 + t/(2*(1+ρ))) ≤ 2 * form ρ b t x := by
  let A : ℝ := 1 + ρ
  let γ : ℝ := Real.sqrt (t / (2 * A))
  let a0 : ℝ := Real.sqrt (A / 2)
  let c0 : ℝ := Real.sqrt ((1 - ρ) / 2)
  let a2 : ℝ := γ * ρ
  let c2 : ℝ := γ * Real.sqrt (1 - ρ ^ 2)
  let v : Coords := ![(a0, c0), (0, 0), (a2, c2)]
  have hnormv : normSq v = 1 + t / (2 * (1 + ρ)) := by
    simpa [A, γ, a0, c0, a2, c2, v] using test_norm ρ t hl hr ht
  have hformv : form ρ b t v = ((1 + ρ) + t + ρ / (1 + ρ) * t ^ 2) / 2 := by
    simpa [A, γ, a0, c0, a2, c2, v] using test_form ρ b t hl hr hb ht
  let D : ℝ := 1 + t / (2 * (1 + ρ))
  have hApos : 0 < 1 + ρ := by linarith
  have hDpos : 0 < D := by dsimp [D]; positivity
  let c : ℝ := 1 / Real.sqrt D
  let x : Coords := fun i => (c * (v i).1, c * (v i).2)
  have hc2 : c ^ 2 = 1 / D := by
    dsimp [c]
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hDpos)]
  refine ⟨x, ?_, ?_⟩
  · have hxnorm : normSq x = c ^ 2 * normSq v := normSq_smul c v
    rw [hxnorm, hnormv, hc2]
    dsimp [D]
    field_simp [hDpos.ne']
  · have hfx : form ρ b t x = c ^ 2 * form ρ b t v := form_smul ρ b t c v
    have heq : 2 * form ρ b t x = ((1 + ρ) + t + ρ / (1 + ρ) * t ^ 2) /
        (1 + t / (2 * (1 + ρ))) := by
      rw [hfx, hc2, hformv]
      dsimp [D]
      field_simp [hDpos.ne']
      try ring
    rw [← heq]
