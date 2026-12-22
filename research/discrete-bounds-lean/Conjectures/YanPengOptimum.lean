import Conjectures.YanPengVariation

/-!
# The pair-link distance at a positive maximizer

For an arbitrary direction we divide the perturbed weights by their sum.
Homogeneity then puts a local maximum at zero in the unconstrained comparison.
The two derivative tests give the constant first links and the required
positive semidefinite matrix on the entire support.
-/

open Finset Filter Topology

namespace YanPengLinearPerfection

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} {G : Finset (Finset V)}
  {x : V → ℝ}

/-- A maximizer with positive mass at every point of the chosen vertex set. -/
structure PositiveOptimum (r : ℕ) (G : Finset (Finset V)) (x : V → ℝ) : Prop where
  mem : x ∈ simplex V
  pos : ∀ u, 0 < x u
  max : ∀ y ∈ simplex V, lagPoly r G y ≤ lagPoly r G x

omit [DecidableEq V] in
theorem variation_local_max (hG : IsUniform r G) (hx : PositiveOptimum r G x) (c : V → ℝ) :
    IsLocalMax (variation r G x c) 0 := by
  have h0 : variation r G x c 0 = 0 := by simp [variation]
  have hpos : ∀ᶠ z : ℝ in 𝓝 0, ∀ i, 0 < x i + z * c i := by
    rw [eventually_all]
    intro i
    have hc : Continuous (fun z : ℝ => x i + z * c i) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hx.pos i))
  have hs : ∀ᶠ z : ℝ in 𝓝 0, 0 < 1 + z * ∑ i, c i := by
    have hc : Continuous (fun z : ℝ => 1 + z * ∑ i, c i) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simp))
  change ∀ᶠ z in 𝓝 (0 : ℝ), variation r G x c z ≤ variation r G x c 0
  rw [h0]
  filter_upwards [hpos, hs] with z hz hs
  let s := 1 + z * ∑ i, c i
  let y := fun i => (x i + z * c i) / s
  have hy : y ∈ simplex V := by
    refine ⟨fun i => (div_pos (hz i) hs).le, ?_⟩
    dsimp only [y]
    rw [← sum_div, sum_add_distrib, ← mul_sum, hx.mem.2]
    exact div_self hs.ne'
  have hf : lagPoly r G y = lagPoly r G (fun i => x i + z * c i) / s ^ r := by
    unfold lagPoly
    rw [mul_div_assoc, sum_div]
    congr 1
    refine sum_congr rfl fun e he => ?_
    dsimp only [y]
    rw [prod_div_distrib, prod_const, hG e he]
  have hub := hx.max y hy
  rw [hf] at hub
  unfold variation
  exact sub_nonpos.mpr ((div_le_iff₀ (pow_pos hs r)).mp hub |>.trans_eq (mul_comm _ _))

theorem optimum_link (hr : 1 ≤ r) (hG : IsUniform r G) (hx : PositiveOptimum r G x) (u : V) :
    link r G u x = lagPoly r G x := by
  have he := (variation_local_max hG hx (delta u)).hasDerivAt_eq_zero
    (variation_derivative hr G x (delta u) 0)
  simp [firstVariation, delta, ite_mul] at he
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  exact mul_left_cancel₀ hr'.ne' (sub_eq_zero.mp he)

theorem optimum_psd (hr : 2 ≤ r) (hG : IsUniform r G) (hx : PositiveOptimum r G x) :
    IsPsd (fun u v => 1 - pairLink r G u v x) := by
  intro c
  have h2 := second_derivative_nonpos (variation_local_max hG hx c)
    (variation_derivative (by omega) G x c) (second_variation hr G x c)
  have hp : (0 : ℝ) < r * ((r - 1 : ℕ) : ℝ) := by
    exact mul_pos (by exact_mod_cast (by omega : 0 < r))
      (by exact_mod_cast (by omega : 0 < r - 1))
  have h := sub_nonpos.mp (nonpos_of_mul_nonpos_right h2 hp)
  have h1 := lagPoly_le_one hG hx.mem
  have hbound : bilin (fun u v => pairLink r G u v x) c c ≤ (∑ v, c v)^2 :=
    h.trans ((mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq (mul_one _))
  simp only [mul_sub, mul_one, sum_sub_distrib]
  apply sub_nonneg.mpr
  rw [← sum_mul_sum, ← sq]
  exact hbound

theorem optimum_missing_mass (hr : 2 ≤ r) (hG : IsUniform r G) (hx : PositiveOptimum r G x)
    (t : ℝ) (v : V) :
    ∑ u : V, (t * x u) * (1 - pairLink r G u v x) = t * (1 - lagPoly r G x) :=
  scaled_missing_mass_eq hr hG hx.mem (optimum_link (by omega) hG hx v)

theorem optimum_triangle (hr : 2 ≤ r) (hG : IsUniform r G) (hx : PositiveOptimum r G x)
    (u v w : V) :
    Real.sqrt (pairLink r G u w x) ≤
      Real.sqrt (pairLink r G u v x) + Real.sqrt (pairLink r G v w x) :=
  sqrt_pseudometric_triangle (fun i j => pairLink_symm r G i j x)
    (fun i => pairLink_self r G i x) (optimum_psd hr hG hx) u v w

end YanPengLinearPerfection
