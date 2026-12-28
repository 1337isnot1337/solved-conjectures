import Conjectures.GridWeakLefschetz.Restrict
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Lower bounds for the cokernels

Forms that are constant in the direction of the vertex are forms in three variables. The projected
grid consists of the intersections of `a` lines with `b` other lines, and products of the equations
of these lines vanish on it.
-/

namespace GridWeakLefschetz

open MvPolynomial Module

universe u

variable {K : Type u} [Field K]

/-- Pull back forms in three variables along the projection from the vertex. -/
noncomputable def pullback : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 4) K :=
  aeval ![X 0, X 1 + X 2, X 3]

theorem pullback_injective : Function.Injective (pullback (K := K)) := by
  have : (aeval ![X 0, X 1, 0, X 2] : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 3) K).comp
      pullback = AlgHom.id K _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [pullback]
  exact Function.LeftInverse.injective (g := (aeval ![X 0, X 1, 0, X 2] :
    MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 3) K)) fun f => DFunLike.congr_fun this f

theorem pullback_isHomogeneous {f : MvPolynomial (Fin 3) K} {n : ℕ} (h : f.IsHomogeneous n) :
    (pullback f).IsHomogeneous n := by
  have := h.aeval (![X 0, X 1 + X 2, X 3] : Fin 3 → MvPolynomial (Fin 4) K) (n := 1) fun i => by
    fin_cases i
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).add (isHomogeneous_X _ _)
    · exact isHomogeneous_X _ _
  rwa [one_mul] at this

theorem shift_apex_pullback (f : MvPolynomial (Fin 3) K) :
    shift (apex K) (pullback f) = Polynomial.C (pullback f) := by
  have : ((shift (apex K)).comp pullback).toRingHom =
      Polynomial.C.comp (pullback (K := K)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
    · simp
    · fin_cases i <;> simp [pullback, shift_X, apex]
      ring
  exact congrArg (fun G => G f) this

/-- The equation of the image of the line with parameter `x`. -/
noncomputable def lineForm (x : K) : MvPolynomial (Fin 3) K := X 2 - C x * X 1 + C (x ^ 2) * X 0

theorem lineForm_isHomogeneous (x : K) : (lineForm x).IsHomogeneous 1 :=
  ((isHomogeneous_X _ _).sub (isHomogeneous_C_mul_X _ _)).add (isHomogeneous_C_mul_X _ _)

theorem eval_lineForm (x : K) (c : Fin 3 → K) :
    eval c (lineForm x) = c 2 - x * c 1 + x ^ 2 * c 0 := by simp [lineForm]

theorem lineForm_ne_zero (x : K) : lineForm x ≠ 0 := by
  intro h
  have := congrArg (eval (![0, 0, 1] : Fin 3 → K)) h
  rw [eval_lineForm] at this
  simp at this

theorem lineForm_prime (x : K) : Prime (lineForm x) := by
  refine (irreducible_of_totalDegree_eq_one
    ((lineForm_isHomogeneous x).totalDegree (lineForm_ne_zero x)) fun c hc => ?_).prime
  have h := hc (Finsupp.single 2 1)
  have : (lineForm x).coeff (Finsupp.single 2 1) = 1 := by
    have h1 : (Finsupp.single 1 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := fun h => by
      simpa using DFunLike.congr_fun h 1
    have h0 : (Finsupp.single 0 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := fun h => by
      simpa using DFunLike.congr_fun h 0
    rw [lineForm, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
      Finsupp.sub_apply, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X, coeff_X,
      ite_eq_left rfl, ite_eq_right h1, ite_eq_right h0]
    simp
  rw [this] at h
  exact isUnit_of_dvd_one h

theorem not_lineForm_dvd {x y : K} (h : x ≠ y) : ¬ lineForm x ∣ lineForm y := by
  rintro ⟨f, hf⟩
  have := congrArg (eval (![1, 2 * x, x ^ 2] : Fin 3 → K)) hf
  rw [map_mul, eval_lineForm, eval_lineForm] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
  have h2 : (x - y) ^ 2 = 0 := by linear_combination this
  exact h (sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h2))

theorem natDegree_shift_le {σ : Type*} [Fintype σ] [CharZero K] (p : σ → K)
    {f : MvPolynomial σ K} {n : ℕ} (h : f.IsHomogeneous n) : (shift p f).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  refine (iterate_der_eq_zero_iff p f (n + 1)).1 ?_ k hk
  have h1 := der_iterate_isHomogeneous p h n
  rw [Nat.sub_self] at h1
  rw [Function.iterate_succ_apply',
    totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 h1),
    ← algebraMap_eq, Derivation.map_algebraMap]

theorem natDegree_shift_pullback_lineForm (x y : K) (t : K) (ht : t = x ∨ t = y) :
    (shift (pt x y) (pullback (lineForm t))).natDegree = 0 := by
  have h1 : shift (pt x y) (pullback (lineForm t)) = Polynomial.C (pullback (lineForm t)) +
      Polynomial.C (C ((x - t) * (y - t))) * Polynomial.X := by
    simp only [lineForm, pullback, map_add, map_sub, map_mul, map_pow, aeval_X, algHom_C,
      algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, shift_X,
      pt, map_one, show algebraMap K (Polynomial (MvPolynomial (Fin 4) K)) t =
        Polynomial.C (C t) from rfl]
    ring
  have h2 : (x - t) * (y - t) = 0 := by rcases ht with rfl | rfl <;> simp
  rw [h1, h2, C_0, Polynomial.C_0, zero_mul, add_zero, Polynomial.natDegree_C]

/-- A form that vanishes to order `β` at all the points of the projected grid. -/
def Vanishes [CharZero K] {a b : ℕ} (x : Fin a → K) (y : Fin b → K) (β n : ℕ)
    (f : MvPolynomial (Fin 3) K) : Prop :=
  ∀ i j, (shift (pt (x i) (y j)) (pullback f)).natDegree + β ≤ n

theorem natDegree_shift_prod_le [CharZero K] {a : ℕ} (x : Fin a → K) (p : Fin 4 → K) (i : Fin a)
    (h : (shift p (pullback (lineForm (x i)))).natDegree = 0) :
    (shift p (pullback (∏ k, lineForm (x k)))).natDegree + 1 ≤ a := by
  rw [map_prod, map_prod]
  have h1 := Polynomial.natDegree_prod_le Finset.univ
    fun k => shift p (pullback (lineForm (x k)))
  have h2 : ∑ k, (shift p (pullback (lineForm (x k)))).natDegree < ∑ _k : Fin a, 1 :=
    Finset.sum_lt_sum
      (fun k _ => natDegree_shift_le p (pullback_isHomogeneous (lineForm_isHomogeneous _)))
      ⟨i, Finset.mem_univ i, by rw [h]; exact one_pos⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
  omega

theorem prod_isHomogeneous {a : ℕ} (x : Fin a → K) :
    (∏ k, lineForm (x k)).IsHomogeneous a := by
  have := IsHomogeneous.prod Finset.univ (fun k => lineForm (x k)) (fun _ => 1)
    fun k _ => lineForm_isHomogeneous _
  simpa using this

theorem prod_ne_zero {a : ℕ} (x : Fin a → K) : ∏ k, lineForm (x k) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => lineForm_ne_zero _

theorem prod_dvd_of_dvd_pow_mul {a b : ℕ} {x : Fin a → K} {y : Fin b → K}
    (hxy : ∀ i j, x i ≠ y j) (n : ℕ) {f : MvPolynomial (Fin 3) K}
    (h : ∏ k, lineForm (x k) ∣ (∏ k, lineForm (y k)) ^ n * f) : ∏ k, lineForm (x k) ∣ f := by
  have hr : IsRelPrime (∏ k, lineForm (x k)) ((∏ k, lineForm (y k)) ^ n) := by
    refine IsRelPrime.pow_right ?_
    rw [IsRelPrime.prod_left_iff]
    intro i _
    rw [IsRelPrime.prod_right_iff]
    intro j _
    exact (lineForm_prime _).irreducible.isRelPrime_iff_not_dvd.2 (not_lineForm_dvd (hxy i j))
  exact hr.dvd_of_dvd_mul_left h

theorem quotient_isHomogeneous {F f : MvPolynomial (Fin 3) K} {a n : ℕ} (hF : F.IsHomogeneous a)
    (h : (F * f).IsHomogeneous (a + n)) (h0 : F ≠ 0) : f.IsHomogeneous n := by
  have h1 := homogeneousComponent_mul (f := f) hF n
  rw [homogeneousComponent_eq_self h] at h1
  rw [mul_left_cancel₀ h0 h1]
  exact homogeneousComponent_isHomogeneous _ _

theorem symBound_rec {a : ℕ} (ha : 0 < a) (b β N : ℕ) :
    symBound a b (β + 1) (a + N) =
      ∑ c ∈ Finset.range a, (a + N - b * (β + 1) - c) + symBound a b β N := by
  rw [symBound, Finset.sum_range_add, symBound]
  congr 1
  · refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mem_range] at hc
    rw [Nat.div_eq_of_lt hc, Nat.sub_zero, Nat.sub_right_comm]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Nat.add_div_left _ ha, Nat.add_sub_add_right, Nat.add_sub_add_left]

theorem sum_range_sub_add_choose (M a : ℕ) :
    ∑ c ∈ Finset.range a, (M - c) + (M - a + 1).choose 2 = (M + 1).choose 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ← ih]
    rcases Nat.eq_zero_or_pos (M - a) with h | h
    · rw [show M - (a + 1) = 0 by omega, h]; simp
    · obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      rw [show M - (a + 1) = u by omega, hu, Nat.succ_eq_add_one,
        Nat.choose_succ_succ' (u + 1) 1, Nat.choose_one_right, show 1 + 1 = 2 from rfl]
      omega

section

variable [CharZero K] {a b : ℕ} {x : Fin a → K} {y : Fin b → K}

omit [CharZero K] in
theorem finrank_map_mulLeft {F : MvPolynomial (Fin 3) K} (hF : F ≠ 0)
    (S : Submodule K (MvPolynomial (Fin 3) K)) :
    finrank K (S.map (LinearMap.mulLeft K F)) = finrank K S :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (mul_right_injective₀ hF) S)).symm

/-- The powers of the complete intersection give many forms that vanish on the projected grid. -/
theorem exists_vanishing (ha : 0 < a) (hxy : ∀ i j, x i ≠ y j)
    (β n : ℕ) (hn : a * β ≤ n) :
    ∃ J ≤ homogeneousSubmodule (Fin 3) K n, symBound a b β (n + 1) ≤ finrank K J ∧
      ∀ f ∈ J, Vanishes x y β n f := by
  induction β generalizing n with
  | zero =>
    refine ⟨_, le_rfl, ?_, fun f hf i j => natDegree_shift_le _ (pullback_isHomogeneous hf)⟩
    rw [finrank_homogeneousSubmodule 2 n, symBound]
    simp only [Nat.zero_sub, mul_zero, Nat.sub_zero]
    rw [sum_range_sub_eq_choose, show n + 1 + 1 = 2 + n by ring]
  | succ β ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ n by nlinarith)
    obtain ⟨J, hJ, hrank, hv⟩ := ih n (by nlinarith)
    have hFh := prod_isHomogeneous x
    have hF0 := prod_ne_zero x
    have hG0 : (∏ k, lineForm (y k)) ^ (β + 1) ≠ 0 := pow_ne_zero _ (prod_ne_zero y)
    have hGh := (prod_isHomogeneous y).pow (β + 1)
    set F := ∏ k, lineForm (x k) with hF
    set G := (∏ k, lineForm (y k)) ^ (β + 1) with hG
    have hJ1 : J.map (LinearMap.mulLeft K F) ≤ homogeneousSubmodule (Fin 3) K (a + n) := by
      rintro _ ⟨f, hf, rfl⟩
      exact hFh.mul (hJ hf)
    have hv1 : ∀ f ∈ J.map (LinearMap.mulLeft K F), Vanishes x y (β + 1) (a + n) f := by
      rintro _ ⟨f, hf, rfl⟩ i j
      have h1 := natDegree_shift_prod_le x (pt (x i) (y j)) i
        (natDegree_shift_pullback_lineForm _ _ _ (Or.inl rfl))
      have h2 := hv f hf i j
      rw [← hF] at h1
      rw [LinearMap.mulLeft_apply, map_mul, map_mul]
      have h3 := Polynomial.natDegree_mul_le (p := shift (pt (x i) (y j)) (pullback F))
        (q := shift (pt (x i) (y j)) (pullback f))
      omega
    rw [show a + n + 1 = a + (n + 1) by ring, symBound_rec ha]
    have hc := sum_range_sub_add_choose (a + (n + 1) - b * (β + 1)) a
    by_cases hb : a + n < b * (β + 1)
    · refine ⟨_, hJ1, ?_, hv1⟩
      rw [finrank_map_mulLeft hF0]
      rw [show a + (n + 1) - b * (β + 1) = 0 by omega] at hc ⊢
      simp at hc ⊢
      exact hrank
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (not_lt.1 hb)
      set J2 := (homogeneousSubmodule (Fin 3) K k).map (LinearMap.mulLeft K G) with hJ2
      have hJ2' : J2 ≤ homogeneousSubmodule (Fin 3) K (a + n) := by
        rintro _ ⟨f, hf, rfl⟩
        rw [hk]
        exact hGh.mul hf
      have : FiniteDimensional K (J.map (LinearMap.mulLeft K F)) :=
        Submodule.finiteDimensional_of_le hJ1
      have : FiniteDimensional K J2 := Submodule.finiteDimensional_of_le hJ2'
      refine ⟨J.map (LinearMap.mulLeft K F) ⊔ J2, sup_le hJ1 hJ2', ?_, ?_⟩
      · have h1 := Submodule.finrank_sup_add_finrank_inf_eq (J.map (LinearMap.mulLeft K F)) J2
        rw [finrank_map_mulLeft hF0, finrank_map_mulLeft hG0,
          finrank_homogeneousSubmodule 2 k] at h1
        have h2 : finrank K (J.map (LinearMap.mulLeft K F) ⊓ J2 : Submodule K _) ≤
            (k + 1 - a + 1).choose 2 := by
          have h3 : ∀ f ∈ J.map (LinearMap.mulLeft K F) ⊓ J2,
              ∃ u, f = F * (G * u) ∧ (F * u).IsHomogeneous k := by
            rintro _ ⟨⟨f, hf, rfl⟩, ⟨g, hg, hgf⟩⟩
            obtain ⟨u, rfl⟩ := prod_dvd_of_dvd_pow_mul hxy (β + 1) (f := g)
              ⟨f, hgf⟩
            exact ⟨u, by rw [← hgf, LinearMap.mulLeft_apply]; ring, hg⟩
          by_cases hak : a ≤ k
          · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hak
            have h4 : J.map (LinearMap.mulLeft K F) ⊓ J2 ≤
                (homogeneousSubmodule (Fin 3) K k').map (LinearMap.mulLeft K (F * G)) := by
              intro f hf
              obtain ⟨u, rfl, hu⟩ := h3 f hf
              exact ⟨u, quotient_isHomogeneous hFh hu hF0, mul_assoc _ _ _⟩
            refine (Submodule.finrank_mono h4).trans ?_
            rw [finrank_map_mulLeft (mul_ne_zero hF0 hG0), finrank_homogeneousSubmodule 2 k',
              show a + k' + 1 - a + 1 = 2 + k' by omega]
          · have h4 : J.map (LinearMap.mulLeft K F) ⊓ J2 = ⊥ := by
              rw [eq_bot_iff]
              intro f hf
              obtain ⟨u, rfl, hu⟩ := h3 f hf
              have hu0 : u = 0 := by
                by_contra h0
                have h5 := hu.totalDegree (mul_ne_zero hF0 h0)
                rw [totalDegree_mul_of_isDomain hF0 h0, hFh.totalDegree hF0] at h5
                omega
              rw [hu0, mul_zero, mul_zero]
              exact Submodule.zero_mem _
            rw [h4, finrank_bot]
            exact Nat.zero_le _
        rw [show a + (n + 1) - b * (β + 1) = k + 1 by omega] at hc ⊢
        rw [show 2 + k = k + 1 + 1 by ring] at h1
        omega
      · intro f hf
        obtain ⟨f1, h1, f2, h2, rfl⟩ := Submodule.mem_sup.1 hf
        have hv2 : Vanishes x y (β + 1) (a + n) f2 := by
          obtain ⟨g, hg, rfl⟩ := h2
          intro i j
          have h1 := natDegree_shift_prod_le y (pt (x i) (y j)) j
            (natDegree_shift_pullback_lineForm _ _ _ (Or.inr rfl))
          have h2 := natDegree_shift_le (pt (x i) (y j)) (pullback_isHomogeneous hg)
          rw [LinearMap.mulLeft_apply, map_mul, map_mul]
          have h3 := Polynomial.natDegree_mul_le (p := shift (pt (x i) (y j)) (pullback G))
            (q := shift (pt (x i) (y j)) (pullback g))
          have h4 : (shift (pt (x i) (y j)) (pullback G)).natDegree ≤ (β + 1) *
              (shift (pt (x i) (y j)) (pullback (∏ k, lineForm (y k)))).natDegree := by
            rw [hG, map_pow, map_pow]
            exact Polynomial.natDegree_pow_le
          have h5 := Nat.mul_le_mul_left (β + 1) h1
          rw [hk]
          nlinarith
        intro i j
        have e1 := hv1 f1 h1 i j
        have e2 := hv2 i j
        rw [map_add, map_add]
        have := Polynomial.natDegree_add_le (shift (pt (x i) (y j)) (pullback f1))
          (shift (pt (x i) (y j)) (pullback f2))
        omega

/-- The lower bound for the cokernels. -/
theorem symBound_le_finrank_cone (ha : 0 < a)
    (hxy : ∀ i j, x i ≠ y j) (d β n : ℕ) (hn : a * β ≤ n) (hd : n + 1 = d + β) :
    symBound a b β (n + 1) ≤ finrank K (cone (gridPt x y) (apex K) d n) := by
  obtain ⟨J, hJ, h1, h2⟩ := exists_vanishing (b := b) (y := y) ha hxy β n hn
  refine h1.trans ?_
  rw [(LinearEquiv.finrank_eq (Submodule.equivMapOfInjective pullback.toLinearMap
    pullback_injective J))]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨f, hf, rfl⟩
  rw [mem_cone, mem_fat]
  refine ⟨⟨pullback_isHomogeneous (hJ hf), fun ij => ?_⟩,
    (der_eq_zero_iff _ _).2 (shift_apex_pullback f)⟩
  rw [iterate_der_eq_zero_iff]
  intro k hk
  have := h2 f hf ij.1 ij.2
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by
    change (shift (pt (x ij.1) (y ij.2)) (pullback f)).natDegree < k
    omega)

end

end GridWeakLefschetz
