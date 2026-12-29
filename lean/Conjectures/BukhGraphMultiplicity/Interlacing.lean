import Conjectures.BukhGraphMultiplicity.Rounding
import Conjectures.BukhGraphMultiplicity.Shift
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Interlacing polynomials and integral weights
-/

namespace BukhGraphMultiplicity

open Matrix Finset Polynomial

/-- The monic integer polynomials of degree `d - 1` with a root strictly between each two
consecutive roots of the minimal polynomial of `μ`, where `d` is the degree of `μ`. (There are
`d - 1` such gaps, so each contains exactly one root.) -/
def Interlacers (μ : ℝ) : Set ℤ[X] :=
  {g | g.Monic ∧ g.natDegree + 1 = deg μ ∧
    ∀ a b : ℝ, a < b → aeval a (minpoly ℚ μ) = 0 → aeval b (minpoly ℚ μ) = 0 →
      (∀ c, a < c → c < b → aeval c (minpoly ℚ μ) ≠ 0) → ∃ x, a < x ∧ x < b ∧ aeval x g = 0}

/-- The normalized derivative `f' / d` of the minimal polynomial `f`, as a real polynomial. -/
noncomputable def meanDeriv (μ : ℝ) : ℝ[X] :=
  (deg μ : ℝ)⁻¹ • derivative ((minpoly ℚ μ).map (algebraMap ℚ ℝ))

/-- Probability weights on the conjugates with integral moments. -/
def Weights {e : ℕ} (r : Fin (e + 1) → ℝ) : Set (Fin (e + 1) → ℝ) :=
  {w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ ∀ k ≤ e, ∃ z : ℤ, ∑ j, w j * r j ^ k = z}

variable {e : ℕ}

/-- The polynomial with values `w j * f'(r j)` at the points `r j`. -/
noncomputable def lag (r : Fin (e + 1) → ℝ) : (Fin (e + 1) → ℝ) →ₗ[ℝ] ℝ[X] :=
  ∑ j, (LinearMap.proj j).smulRight (∏ i ∈ univ.erase j, (X - C (r i)))

theorem lag_apply (r w : Fin (e + 1) → ℝ) :
    lag r w = ∑ j, w j • ∏ i ∈ univ.erase j, (X - C (r i)) := by
  simp [lag]

theorem lag_eval (r w : Fin (e + 1) → ℝ) (j) :
    (lag r w).eval (r j) = w j * ∏ i ∈ univ.erase j, (r j - r i) := by
  rw [lag_apply, eval_finsetSum, Finset.sum_eq_single_of_mem j (mem_univ j)]
  · simp [eval_prod]
  · intro l _ hl
    rw [eval_smul, eval_prod, Finset.prod_eq_zero (mem_erase.2 ⟨hl.symm, mem_univ j⟩) (by simp),
      smul_zero]

variable {μ : ℝ} {r : Fin (e + 1) → ℝ}

theorem Conj.prod_eq (h : Conj μ e r) :
    (minpoly ℤ μ).map (Int.castRingHom ℝ) = ∏ j, (X - C (r j)) := by
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _)
    (h.roots.monic.map _) (Finset.prod_dvd_of_coprime
      (fun i _ j _ hij => pairwise_coprime_X_sub_C h.mono.injective hij) fun j _ => ?_) ?_
  · rw [dvd_iff_isRoot, IsRoot, eval_map, ← algebraMap_int_eq, ← aeval_def]
    exact h.roots.root j
  · rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _, h.roots.monic.natDegree_map,
      h.roots.natDegree]
    simp

theorem TotallyRealInt.map_minpoly (h : TotallyRealInt μ) :
    (minpoly ℚ μ).map (algebraMap ℚ ℝ) = (minpoly ℤ μ).map (Int.castRingHom ℝ) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h.1, Polynomial.map_map]
  congr 1

theorem Conj.meanDeriv_eq (h : Conj μ e r) (hμ : TotallyRealInt μ) :
    meanDeriv μ = lag r fun _ => (deg μ : ℝ)⁻¹ := by
  rw [meanDeriv, hμ.map_minpoly, h.prod_eq, lag_apply, derivative_prod_finset, ← Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- Weights with integral moments give integral polynomials. -/
theorem Conj.exists_int (h : Conj μ e r) {w : Fin (e + 1) → ℝ} (hw : w ∈ Weights r) :
    ∃ g : ℤ[X], g.map (Int.castRingHom ℝ) = lag r w := by
  obtain ⟨-, -, hmom⟩ := hw
  choose! M hM using hmom
  set f := minpoly ℤ μ with hf
  refine ⟨∑ k ∈ range (e + 2), ∑ i ∈ range k, C (f.coeff k * M (k - 1 - i)) * X ^ i, ?_⟩
  have hq : ∀ j, ∏ i ∈ univ.erase j, (X - C (r i)) =
      ∑ k ∈ range (e + 2), ∑ i ∈ range k, C ((f.coeff k : ℝ) * r j ^ (k - 1 - i)) * X ^ i := by
    intro j
    refine mul_right_cancel₀ (X_sub_C_ne_zero (r j)) ?_
    rw [Finset.prod_erase_mul _ _ (mem_univ j), ← h.prod_eq]
    have h1 : ∀ k, (∑ i ∈ range k, C ((f.coeff k : ℝ) * r j ^ (k - 1 - i)) * X ^ i) *
        (X - C (r j)) = C (f.coeff k : ℝ) * X ^ k - C ((f.coeff k : ℝ) * r j ^ k) := fun k => by
      have h2 := geom_sum₂_mul (X : ℝ[X]) (C (r j)) k
      have h3 : ∑ i ∈ range k, C ((f.coeff k : ℝ) * r j ^ (k - 1 - i)) * X ^ i =
          C (f.coeff k : ℝ) * ∑ i ∈ range k, X ^ i * C (r j) ^ (k - 1 - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [C_mul, C_pow]; ring
      rw [h3, mul_assoc, h2, C_mul, C_pow]; ring
    rw [Finset.sum_mul]
    simp only [h1]
    rw [Finset.sum_sub_distrib]
    have h4 : ∑ k ∈ range (e + 2), C ((f.coeff k : ℝ) * r j ^ k) = 0 := by
      rw [← map_sum]
      have := h.roots.root j
      rw [aeval_eq_sum_range, h.roots.natDegree] at this
      simp only [zsmul_eq_mul] at this
      rw [this, C_0]
    rw [h4, sub_zero, as_sum_range_C_mul_X_pow (f.map (Int.castRingHom ℝ)),
      h.roots.monic.natDegree_map, h.roots.natDegree]
    simp [coeff_map]
  rw [lag_apply]
  simp only [hq, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hki := mem_range.1 hk
  have h5 := hM (k - 1 - i) (by omega)
  simp only [smul_eq_C_mul, ← mul_assoc, ← Finset.sum_mul, ← C_mul, ← map_sum]
  congr 2
  simp only [eq_intCast, Int.cast_mul]
  rw [← h5, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem Conj.exists_interlacer (h : Conj μ e r) {w : Fin (e + 1) → ℝ} (hw : w ∈ Weights r) :
    ∃ g ∈ Interlacers μ, g.map (Int.castRingHom ℝ) = lag r w := by
  obtain ⟨g, hg⟩ := h.exists_int hw
  have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have hqm : ∀ j, (∏ i ∈ univ.erase j, (X - C (r i))).Monic := fun j =>
    monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hqd : ∀ j, (∏ i ∈ univ.erase j, (X - C (r i))).natDegree = e := fun j => by
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
    simp
  have hle : (lag r w).natDegree ≤ e := by
    rw [lag_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    exact (natDegree_smul_le _ _).trans (hqd j).le
  have hco : (lag r w).coeff e = 1 := by
    rw [lag_apply, finsetSum_coeff, ← hw.2.1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hqm j).coeff_natDegree
    rw [hqd] at this
    rw [coeff_smul, this, smul_eq_mul, mul_one]
  have hmon : (lag r w).Monic := monic_of_natDegree_le_of_coeff_eq_one e hle hco
  have hdeg : (lag r w).natDegree = e :=
    le_antisymm hle (le_natDegree_of_ne_zero (by rw [hco]; exact one_ne_zero))
  have hgm : g.Monic := by
    rw [← hg] at hmon; exact monic_of_injective hinj hmon
  have hgd : g.natDegree = e := by rw [← hgm.natDegree_map (Int.castRingHom ℝ), hg, hdeg]
  have hev : ∀ x : ℝ, aeval x g = (lag r w).eval x := fun x => by
    rw [← hg, eval_map, aeval_def, algebraMap_int_eq]
  -- no weight vanishes
  have hpos : ∀ j, 0 < w j := fun j => by
    refine lt_of_le_of_ne (hw.1 j) fun h0 => ?_
    have h1 : aeval (r j) (g.map (Int.castRingHom ℚ)) = 0 := by
      have : aeval (r j) (g.map (Int.castRingHom ℚ)) = aeval (r j) g := by
        rw [aeval_def, eval₂_map, aeval_def]
        congr 1
      rw [this, hev, lag_eval, ← h0, zero_mul]
    have h2 : minpoly ℚ (r j) = minpoly ℚ μ :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible h.integral)
        ((h.iff _).2 ⟨j, rfl⟩) (minpoly.monic h.integral)).symm
    have h3 := natDegree_le_of_dvd (minpoly.dvd ℚ _ h1) (hgm.map _).ne_zero
    rw [h2, hgm.natDegree_map, hgd] at h3
    have := h.deg_eq
    unfold deg at this
    omega
  refine ⟨g, ⟨hgm, by rw [hgd, h.deg_eq], fun a b hab ha hb hcons => ?_⟩, hg⟩
  obtain ⟨j, rfl⟩ := (h.iff _).1 ha
  obtain ⟨l, rfl⟩ := (h.iff _).1 hb
  have hjl : j ≠ l := fun h' => by rw [h'] at hab; exact lt_irrefl _ hab
  have hneg : (lag r w).eval (r j) * (lag r w).eval (r l) < 0 := by
    rw [lag_eval, lag_eval, ← Finset.mul_prod_erase (univ.erase j) _ (mem_erase.2 ⟨hjl.symm, mem_univ l⟩),
      ← Finset.mul_prod_erase (univ.erase l) _ (mem_erase.2 ⟨hjl, mem_univ j⟩),
      Finset.erase_right_comm (a := l) (b := j)]
    have h1 : 0 < (∏ i ∈ (univ.erase j).erase l, (r j - r i)) *
        ∏ i ∈ (univ.erase j).erase l, (r l - r i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_pos fun i hi => ?_
      have hil : i ≠ l := (mem_erase.1 hi).1
      have hij : i ≠ j := (mem_erase.1 (mem_erase.1 hi).2).1
      rcases lt_or_gt_of_ne (h.mono.injective.ne hij) with h2 | h2
      · exact mul_pos (by linarith) (by linarith)
      · rcases lt_or_gt_of_ne (h.mono.injective.ne hil) with h3 | h3
        · exact absurd ((h.iff _).2 ⟨i, rfl⟩) (hcons _ h2 h3)
        · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have h2 : 0 < w j * w l * (r l - r j) ^ 2 := by
      have := hpos j; have := hpos l; have := sub_pos.2 hab
      positivity
    nlinarith [mul_pos h2 h1]
  have hcont : Continuous fun x => (lag r w).eval x := (lag r w).continuous
  have hne : (lag r w).eval (r j) ≠ 0 ∧ (lag r w).eval (r l) ≠ 0 :=
    ⟨fun h' => by rw [h', zero_mul] at hneg; exact lt_irrefl _ hneg,
      fun h' => by rw [h', mul_zero] at hneg; exact lt_irrefl _ hneg⟩
  have hz : (0 : ℝ) ∈ Set.uIcc ((lag r w).eval (r j)) ((lag r w).eval (r l)) := by
    rw [Set.mem_uIcc]
    rcases mul_neg_iff.1 hneg with h1 | h1
    · right; exact ⟨h1.2.le, h1.1.le⟩
    · left; exact ⟨h1.1.le, h1.2.le⟩
  obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc hcont.continuousOn hz
  rw [Set.uIcc_of_le hab.le] at hx
  have hx0' : (lag r w).eval x = 0 := hx0
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_, by rw [hev, hx0']⟩
  · rintro rfl; exact hne.1 hx0'
  · rintro rfl; exact hne.2 hx0'

/-- The hypothesis on the interlacing polynomials, in terms of weights. -/
theorem Conj.not_mem_hull (h : Conj μ e r) (hμ : TotallyRealInt μ)
    (hI : meanDeriv μ ∉ convexHull ℝ ((fun g : ℤ[X] => g.map (Int.castRingHom ℝ)) '' Interlacers μ)) :
    (fun _ => (deg μ : ℝ)⁻¹) ∉ convexHull ℝ (Weights r) := by
  refine fun hcon => hI ?_
  rw [h.meanDeriv_eq hμ]
  have h1 := Set.mem_image_of_mem (lag r) hcon
  rw [(lag r).isLinear.image_convexHull] at h1
  refine convexHull_mono ?_ h1
  rintro _ ⟨w, hw, rfl⟩
  exact h.exists_interlacer hw

theorem weights_finite (hr : Function.Injective r) : (Weights r).Finite := by
  have hinj : Function.Injective fun w : Fin (e + 1) → ℝ => w ᵥ* vandermonde r :=
    vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 (det_vandermonde_ne_zero_iff.2 hr)))
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ k : Fin (e + 1), ∑ j, |r j ^ (k : ℕ)| ≤ B := by
    refine ⟨∑ k : Fin (e + 1), ⌈∑ j, |r j ^ (k : ℕ)|⌉₊, fun k => (Nat.le_ceil _).trans ?_⟩
    exact_mod_cast Finset.single_le_sum
      (f := fun k : Fin (e + 1) => ⌈∑ j, |r j ^ (k : ℕ)|⌉₊) (fun _ _ => Nat.zero_le _) (mem_univ k)
  refine Set.Finite.of_finite_image ?_ hinj.injOn
  refine (Set.Finite.pi' (t := fun _ : Fin (e + 1) =>
    (Int.cast : ℤ → ℝ) '' Set.Icc (-(B : ℤ)) B) fun _ => (Set.finite_Icc _ _).image _).subset ?_
  rintro _ ⟨w, ⟨h0, h1, h2⟩, rfl⟩ k
  obtain ⟨z, hz⟩ := h2 k (by omega)
  have hw1 : ∀ j, w j ≤ 1 := fun j => by
    rw [← h1]; exact Finset.single_le_sum (fun i _ => h0 i) (mem_univ j)
  have h3 : |(z : ℝ)| ≤ B := by
    rw [← hz]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans (hB k))
    rw [abs_mul, abs_of_nonneg (h0 j)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw1 j)
  refine ⟨z, ?_, ?_⟩
  · have h4 := abs_le.1 h3
    exact ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩
  · rw [← hz]; rfl

end BukhGraphMultiplicity
