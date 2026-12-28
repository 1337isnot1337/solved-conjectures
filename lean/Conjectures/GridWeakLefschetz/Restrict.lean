import Conjectures.GridWeakLefschetz.Upper
import Conjectures.GridWeakLefschetz.Numerics
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Restriction to the quadric

In this file the quadric is `z₀ z₃ = z₁ z₂`, with the affine parametrization `(1, x, y, x y)`.
-/

namespace GridWeakLefschetz

open Polynomial Module
open scoped Polynomial.Bivariate

universe u

variable {K : Type u} [Field K]

/-- The point of the quadric with affine coordinates `x, y`. -/
def pt (x y : K) : Fin 4 → K := ![1, x, y, x * y]

/-- The points of an affine grid. -/
def gridPt {a b : ℕ} (x : Fin a → K) (y : Fin b → K) (ij : Fin a × Fin b) : Fin 4 → K :=
  pt (x ij.1) (y ij.2)

/-- Restriction of polynomials to the quadric. -/
noncomputable def rho : MvPolynomial (Fin 4) K →ₐ[K] K[X][Y] :=
  MvPolynomial.aeval ![1, Y, C X, Y * C X]

/-- The equation of the quadric. -/
noncomputable def quad (K : Type u) [Field K] : MvPolynomial (Fin 4) K :=
  MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2

theorem quad_isHomogeneous : (quad K).IsHomogeneous 2 :=
  ((MvPolynomial.isHomogeneous_X K 0).mul (MvPolynomial.isHomogeneous_X K 3)).sub
    ((MvPolynomial.isHomogeneous_X K 1).mul (MvPolynomial.isHomogeneous_X K 2))

theorem quad_ne_zero : quad K ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (![1, 0, 0, 1] : Fin 4 → K)) h
  simp [quad] at this

theorem rho_quad : rho (quad K) = 0 := by
  simp [rho, quad]

theorem rho_monomial (m : Fin 4 →₀ ℕ) (c : K) :
    rho (MvPolynomial.monomial m c) =
      Polynomial.monomial (m 1 + m 3) (Polynomial.monomial (m 2 + m 3) c) := by
  rw [rho, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]
  simp only [← C_mul_X_pow_eq_monomial, C_mul, C_pow]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, one_mul,
    mul_pow, pow_add]
  rw [show algebraMap K K[X][Y] c = C (C c) from rfl]
  ring

theorem rho_mem_box {j : ℕ} {F : MvPolynomial (Fin 4) K} (h : F.IsHomogeneous j) :
    rho F ∈ box K (j + 1) (j + 1) := by
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hd := h.degree_eq_sum_deg_support hm
  have hd' : j = m 0 + m 1 + m 2 + m 3 := by
    rw [hd, show ∑ i ∈ m.support, m i = m.degree from rfl, Finsupp.degree_eq_sum,
      Fin.sum_univ_four]
  rw [rho_monomial]
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · rw [coeff_monomial]
    split_ifs
    · rw [mem_degreeLT]
      exact (degree_monomial_le _ _).trans_lt (Nat.cast_lt.2 (by omega))
    · exact Submodule.zero_mem _
  · rw [coeff_monomial, ite_eq_right (by omega)]

theorem quad_dvd_of_rho_eq_zero [CharZero K] {j : ℕ} {F : MvPolynomial (Fin 4) K}
    (h : F.IsHomogeneous j) (h0 : rho F = 0) : quad K ∣ F := by
  -- first show that `F` vanishes at `(z₀², z₀ z₁, z₀ z₂, z₁ z₂)`
  set v : Fin 4 → MvPolynomial (Fin 4) K := ![MvPolynomial.X 0 ^ 2,
    MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 2,
    MvPolynomial.X 1 * MvPolynomial.X 2] with hv
  have h1 : MvPolynomial.aeval v F = 0 := by
    have h2 : MvPolynomial.X 0 * MvPolynomial.aeval v F = 0 := by
      have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
      refine MvPolynomial.funext fun c => ?_
      rw [map_mul, MvPolynomial.eval_X, map_zero]
      by_cases hc : c 0 = 0
      · rw [hc, zero_mul]
      · refine mul_eq_zero_of_right _ ?_
        have e1 : MvPolynomial.eval c (MvPolynomial.aeval v F) =
            MvPolynomial.aeval (fun i => c 0 ^ 2 * pt (c 1 / c 0) (c 2 / c 0) i) F := by
          rw [← MvPolynomial.coe_aeval_eq_eval]
          change MvPolynomial.aeval c (MvPolynomial.aeval v F) = _
          rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
          congr 2
          funext i
          fin_cases i <;> simp [hv, pt] <;> field_simp
        have e2 : MvPolynomial.aeval (pt (c 1 / c 0) (c 2 / c 0)) F =
            aevalAeval (c 2 / c 0) (c 1 / c 0) (rho F) := by
          rw [rho, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
          congr 2
          funext i
          fin_cases i <;> simp [pt]
        rw [e1, aeval_mul_of_isHomogeneous h, e2, h0, map_zero, mul_zero]
    exact (mul_eq_zero.1 h2).resolve_left (MvPolynomial.X_ne_zero 0)
  -- modulo the quadric this value is `z₀ ^ j F`
  have h3 : quad K ∣ MvPolynomial.X 0 ^ j * F := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    set I := Ideal.span {quad K}
    have hq : Ideal.Quotient.mk I (MvPolynomial.X 0 * MvPolynomial.X 3) =
        Ideal.Quotient.mk I (MvPolynomial.X 1 * MvPolynomial.X 2) := by
      rw [Ideal.Quotient.eq]
      exact Ideal.subset_span rfl
    have e1 : MvPolynomial.X 0 ^ j * F =
        MvPolynomial.aeval (fun i => MvPolynomial.X 0 * MvPolynomial.X i) F := by
      rw [aeval_mul_of_isHomogeneous h, MvPolynomial.aeval_X_left_apply]
    have e2 : Ideal.Quotient.mkₐ K I (MvPolynomial.X 0 ^ j * F) =
        Ideal.Quotient.mkₐ K I (MvPolynomial.aeval v F) := by
      rw [e1, ← AlgHom.comp_apply, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
        MvPolynomial.comp_aeval]
      congr 2
      funext i
      fin_cases i
      · simp [hv, sq]
      · simp [hv]
      · simp [hv]
      · simpa [hv] using hq
    rw [h1, map_zero] at e2
    exact e2
  obtain ⟨H, hH⟩ := h3
  clear h1
  have key : ∀ (n : ℕ) (H : MvPolynomial (Fin 4) K), MvPolynomial.X 0 ^ n * F = quad K * H →
      quad K ∣ F := by
    intro n
    induction n with
    | zero => intro H hH; exact ⟨H, by rwa [pow_zero, one_mul] at hH⟩
    | succ n ih =>
      intro H hH
      have hp : Prime (MvPolynomial.X 0 : MvPolynomial (Fin 4) K) := MvPolynomial.X_prime
      have h4 : (MvPolynomial.X 0 : MvPolynomial (Fin 4) K) ∣ quad K * H :=
        ⟨MvPolynomial.X 0 ^ n * F, by rw [← hH]; ring⟩
      have h5 : ¬ (MvPolynomial.X 0 : MvPolynomial (Fin 4) K) ∣ quad K := by
        rintro ⟨u, hu⟩
        have := congrArg (MvPolynomial.eval (![0, 1, 1, 0] : Fin 4 → K)) hu
        simp [quad] at this
      obtain ⟨H', rfl⟩ := (hp.dvd_or_dvd h4).resolve_left h5
      refine ih H' (mul_left_cancel₀ (MvPolynomial.X_ne_zero (R := K) (0 : Fin 4)) ?_)
      rw [← mul_assoc, ← pow_succ', hH]
      ring
  exact key j H ‹_›

theorem homogeneousComponent_mul {σ : Type*} {Q f : MvPolynomial σ K} {m : ℕ}
    (hQ : Q.IsHomogeneous m) (n : ℕ) :
    MvPolynomial.homogeneousComponent (m + n) (Q * f) =
      Q * MvPolynomial.homogeneousComponent n f := by
  classical
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
  rw [Finset.mul_sum, map_sum]
  have : ∀ i ∈ Finset.range (f.totalDegree + 1), MvPolynomial.homogeneousComponent (m + n)
      (Q * MvPolynomial.homogeneousComponent i f) =
      if i = n then Q * MvPolynomial.homogeneousComponent n f else 0 := by
    intro i _
    rw [MvPolynomial.homogeneousComponent_of_mem
      (hQ.mul (MvPolynomial.homogeneousComponent_isHomogeneous i f))]
    by_cases hi : i = n
    · subst hi; simp
    · rw [ite_eq_right hi, ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.homogeneousComponent_eq_zero, mul_zero]
    rw [Finset.mem_range] at h
    omega

theorem exists_quotient [CharZero K] {j : ℕ} {F : MvPolynomial (Fin 4) K}
    (h : F.IsHomogeneous (2 + j)) (h0 : rho F = 0) :
    ∃ H : MvPolynomial (Fin 4) K, H.IsHomogeneous j ∧ F = quad K * H := by
  obtain ⟨H, hH⟩ := quad_dvd_of_rho_eq_zero h h0
  refine ⟨MvPolynomial.homogeneousComponent j H,
    MvPolynomial.homogeneousComponent_isHomogeneous j H, ?_⟩
  rw [← homogeneousComponent_mul quad_isHomogeneous, ← hH,
    MvPolynomial.homogeneousComponent_eq_self h]

theorem vanishAt_rho [CharZero K] {j d : ℕ} {F : MvPolynomial (Fin 4) K} (x0 y0 : K)
    (h : F.IsHomogeneous j) (h0 : (der (pt x0 y0))^[d] F = 0) :
    VanishAt x0 y0 (j + 1 - d) (rho F) := by
  have := pow_dvd_aeval (A := K[X][Y]) (pt x0 y0) h h0 Y
    ![0, C X, 1, C (C x0) + C X * C (C y0) + C X * Y]
  convert this using 1
  rw [VanishAt, rho, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr! 3
  funext i
  have e : ∀ c : K, algebraMap K K[X][Y] c = C (C c) := fun _ => rfl
  fin_cases i
  · simp [pt]
  · simp only [pt, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, germ_Y, e]
    ring
  · simp [pt, germ_CX, e]
  · simp only [pt, Fin.reduceFinMk, Matrix.cons_val, map_mul, germ_CX, germ_Y, e]
    ring

/-- The equation of the quadric along a line. -/
theorem shift_quad (p : Fin 4 → K) :
    shift p (quad K) = C (quad K) + C (MvPolynomial.X 0 * MvPolynomial.C (p 3) +
      MvPolynomial.C (p 0) * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.C (p 2) -
      MvPolynomial.C (p 1) * MvPolynomial.X 2) * X +
      C (MvPolynomial.C (p 0 * p 3 - p 1 * p 2)) * X ^ 2 := by
  simp only [quad, map_sub, map_mul, shift_X, C_add]
  ring

theorem degree_shift_quad_pt (x0 y0 : K) : (shift (pt x0 y0) (quad K)).degree = 1 := by
  have h : (MvPolynomial.X 0 : MvPolynomial (Fin 4) K) * MvPolynomial.C (pt x0 y0 3) +
      MvPolynomial.C (pt x0 y0 0) * MvPolynomial.X 3 -
      MvPolynomial.X 1 * MvPolynomial.C (pt x0 y0 2) -
      MvPolynomial.C (pt x0 y0 1) * MvPolynomial.X 2 ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval (![0, 0, 0, 1] : Fin 4 → K)) h
    simp [pt] at this
  rw [shift_quad, show pt x0 y0 0 * pt x0 y0 3 - pt x0 y0 1 * pt x0 y0 2 = 0 by simp [pt],
    MvPolynomial.C_0, C_0, zero_mul, add_zero, add_comm]
  exact degree_linear h

theorem iterate_der_quotient [CharZero K] {d : ℕ} (x0 y0 : K) {H : MvPolynomial (Fin 4) K} :
    (der (pt x0 y0))^[d + 1] (quad K * H) = 0 ↔ (der (pt x0 y0))^[d] H = 0 := by
  rw [iterate_der_eq_zero_iff_degree, iterate_der_eq_zero_iff_degree, map_mul, degree_mul,
    degree_shift_quad_pt]
  by_cases h : shift (pt x0 y0) H = 0
  · simp [h]
  · rw [degree_eq_natDegree h]
    norm_cast
    omega

section

variable [CharZero K] {a b : ℕ} {x : Fin a → K} {y : Fin b → K}

theorem rank_fat_step (d j : ℕ) :
    Module.rank K (fat (gridPt x y) (d + 1) (2 + j)) ≤
      Module.rank K (multSpace x y (fun _ => 2 + j - d) (2 + j + 1) (2 + j + 1)) +
      Module.rank K (fat (gridPt x y) d j) := by
  refine rank_le_add rho.toLinearMap (LinearMap.mulLeft K (quad K)) ?_ ?_
  · intro F hF
    rw [mem_fat] at hF
    refine ⟨rho_mem_box hF.1, fun i k => ?_⟩
    have := vanishAt_rho (x i) (y k) hF.1 (hF.2 (i, k))
    rwa [Nat.add_sub_add_right] at this
  · intro F hF h0
    rw [mem_fat] at hF
    obtain ⟨H, hH, rfl⟩ := exists_quotient hF.1 h0
    exact ⟨H, mem_fat.2 ⟨hH, fun i => (iterate_der_quotient _ _).1 (hF.2 i)⟩, rfl⟩

/-- The bound (4): restrict to the quadric and divide by its equation, `k` times. -/
theorem rank_fat_le (ha : 0 < a) (hx : Function.Injective x) (hy : Function.Injective y)
    (k d j : ℕ) :
    Module.rank K (fat (gridPt x y) (d + k) (j + 2 * k)) ≤
      (((j + 3).choose 3 + ∑ m ∈ Finset.range k,
        boxBound a b (j + 2 * k + 1 - (d + k) - m) (j + 2 * k + 1 - 2 * m) : ℕ) : Cardinal) := by
  induction k with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, add_comm j 3, ← finrank_homogeneousSubmodule (K := K) 3 j]
    refine le_of_le_of_eq ?_ (finrank_eq_rank K _).symm
    exact Submodule.rank_mono inf_le_left
  | succ k ih =>
    have e : (j + 3).choose 3 + ∑ m ∈ Finset.range (k + 1),
        boxBound a b (j + 2 * (k + 1) + 1 - (d + (k + 1)) - m) (j + 2 * (k + 1) + 1 - 2 * m) =
        boxBound a b (2 + (j + 2 * k) - (d + k)) (2 + (j + 2 * k) + 1) +
        ((j + 3).choose 3 + ∑ m ∈ Finset.range k,
          boxBound a b (j + 2 * k + 1 - (d + k) - m) (j + 2 * k + 1 - 2 * m)) := by
      rw [Finset.sum_range_succ', ← add_assoc, add_comm]
      congr 2
      · omega
      · omega
      · refine Finset.sum_congr rfl fun m _ => ?_
        congr 1 <;> omega
    rw [e, show d + (k + 1) = d + k + 1 by ring, show j + 2 * (k + 1) = 2 + (j + 2 * k) by ring,
      Nat.cast_add]
    exact (rank_fat_step (d + k) (j + 2 * k)).trans
      (add_le_add (rank_multSpace_le ha hx hy _ _ _) ih)

/-- The vertex used for the projection. -/
def apex (K : Type u) [Field K] : Fin 4 → K := ![0, 1, -1, 0]

theorem swap_rho {F : MvPolynomial (Fin 4) K} (h : der (apex K) F = 0) :
    Bivariate.swap (rho F) = rho F := by
  rw [der_eq_zero_iff] at h
  have h1 := congrArg (eval₂ (rho (K := K)).toRingHom (C X - Y)) h
  rw [eval₂_C] at h1
  refine Eq.trans ?_ h1
  have : ((Bivariate.swap (R := K)).toAlgHom.comp rho).toRingHom =
      (eval₂RingHom (rho (K := K)).toRingHom (C X - Y)).comp (shift (apex K)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
    · simp
    · fin_cases i <;> simp [shift_X, apex, rho, Bivariate.swap_apply]
      ring
  exact congrArg (fun G => G F) this

theorem eq_zero_of_cone {j : ℕ} {F : MvPolynomial (Fin 4) K} (hF : F.IsHomogeneous j)
    (h : der (apex K) F = 0) (h0 : rho F = 0) : F = 0 := by
  obtain ⟨H, rfl⟩ := quad_dvd_of_rho_eq_zero hF h0
  rw [der_eq_zero_iff, map_mul] at h
  by_contra hne
  have h1 : (shift (apex K) (quad K)).coeff 2 = 1 := by
    rw [shift_quad]
    simp [apex]
  have h2 : (2 : ℕ) ≤ (shift (apex K) (quad K)).natDegree :=
    le_natDegree_of_ne_zero (by rw [h1]; exact one_ne_zero)
  have h3 : shift (apex K) (quad K) * shift (apex K) H ≠ 0 := by
    rw [h]; exact C_ne_zero.2 hne
  have h4 := congrArg natDegree h
  rw [natDegree_mul (left_ne_zero_of_mul h3) (right_ne_zero_of_mul h3), natDegree_C] at h4
  omega

/-- The upper bound for the cokernels. -/
theorem finrank_cone_le (ha : 0 < a) (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j) (d j : ℕ) :
    finrank K (cone (gridPt x y) (apex K) d j) ≤ symBound a b (j + 1 - d) (j + 1) := by
  have h : Module.rank K (cone (gridPt x y) (apex K) d j) ≤
      Module.rank K (symSpace x y (fun _ => j + 1 - d) (j + 1)) +
      Module.rank K (⊥ : Submodule K K[X][Y]) := by
    refine rank_le_add rho.toLinearMap (0 : K[X][Y] →ₗ[K] _) ?_ ?_
    · intro F hF
      rw [mem_cone, mem_fat] at hF
      rw [mem_symSpace]
      exact ⟨⟨rho_mem_box hF.1.1, fun i k => vanishAt_rho (x i) (y k) hF.1.1 (hF.1.2 (i, k))⟩,
        swap_rho hF.2⟩
    · intro F hF h0
      rw [mem_cone, mem_fat] at hF
      exact ⟨0, Submodule.zero_mem _, (eq_zero_of_cone hF.1.1 hF.2 h0).symm⟩
  rw [rank_bot, add_zero] at h
  have h1 := h.trans (rank_symSpace_le ha hx hy hxy _ _)
  rw [← finrank_eq_rank] at h1
  exact_mod_cast h1

end

end GridWeakLefschetz
