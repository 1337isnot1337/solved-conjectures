import Conjectures.CantorMahlerKoksma.Defs

/-!
# Elementary facts about heights

Comparison of the naive height with the Mahler measure (which gives the Gelfond inequality for
products), finiteness and counting of integer polynomials of bounded degree and height, size bounds
for values, and the primitive minimal polynomial of a real root.
-/

namespace CantorMahlerKoksma

open Polynomial Set

noncomputable section

theorem abs_coeff_le_height (P : ℤ[X]) (i : ℕ) : |(P.coeff i : ℝ)| ≤ height P := by
  by_cases h : i ∈ P.support
  · have : (P.coeff i).natAbs ≤ height P := Finset.le_sup (f := fun i => (P.coeff i).natAbs) h
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast this
  · rw [notMem_support_iff.1 h]; simp

theorem height_le {P : ℤ[X]} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, |(P.coeff i : ℝ)| ≤ B) :
    (height P : ℝ) ≤ B := by
  rcases P.support.eq_empty_or_nonempty with h0 | h0
  · simpa [height, h0] using hB
  · obtain ⟨i, -, hi⟩ := P.support.exists_mem_eq_sup h0 fun i => (P.coeff i).natAbs
    rw [height, hi]
    have := h i
    rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this

theorem one_le_height {P : ℤ[X]} (h : P ≠ 0) : (1 : ℝ) ≤ height P := by
  have h1 := abs_coeff_le_height P P.natDegree
  have h2 : (1 : ℝ) ≤ |(P.coeff P.natDegree : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 h)
  exact h2.trans h1

@[simp] theorem height_neg (P : ℤ[X]) : height (-P) = height P := by simp [height]

/-- The Mahler measure of an integer polynomial. -/
def mm (P : ℤ[X]) : ℝ := (P.map (Int.castRingHom ℂ)).mahlerMeasure

theorem natDegree_mapC (P : ℤ[X]) : (P.map (Int.castRingHom ℂ)).natDegree = P.natDegree :=
  natDegree_map_eq_of_injective (RingHom.injective_int _) P

theorem supNorm_mapC (P : ℤ[X]) : (P.map (Int.castRingHom ℂ)).supNorm = height P := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := (P.map (Int.castRingHom ℂ)).exists_eq_supNorm
    rw [hi, coeff_map]
    simpa using abs_coeff_le_height P i
  · refine height_le (supNorm_nonneg _) fun i => ?_
    have := (P.map (Int.castRingHom ℂ)).le_supNorm i
    rw [coeff_map] at this
    simpa using this

theorem mm_mul (P Q : ℤ[X]) : mm (P * Q) = mm P * mm Q := by
  rw [mm, Polynomial.map_mul, mahlerMeasure_mul]; rfl

theorem one_le_mm {P : ℤ[X]} (h : P ≠ 0) : 1 ≤ mm P :=
  one_le_mahlerMeasure_of_ne_zero h

theorem mm_le (P : ℤ[X]) : mm P ≤ (P.natDegree + 1) * height P := by
  have h := mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm (P.map (Int.castRingHom ℂ))
  rw [supNorm_mapC, natDegree_mapC] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [(Nat.cast_nonneg P.natDegree : (0 : ℝ) ≤ P.natDegree)]

theorem height_le_mm (P : ℤ[X]) : (height P : ℝ) ≤ 2 ^ P.natDegree * mm P := by
  have h := supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure (P.map (Int.castRingHom ℂ))
  rw [supNorm_mapC, natDegree_mapC] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (mahlerMeasure_nonneg _))
  exact_mod_cast Nat.choose_le_two_pow _ _

/-- The coefficient vector of a polynomial of degree at most `n`. -/
def boxMap (n : ℕ) (P : ℤ[X]) : Fin (n + 1) → ℤ := fun i => P.coeff i

theorem boxMap_injOn (n : ℕ) : InjOn (boxMap n) {P : ℤ[X] | P.natDegree ≤ n} := by
  intro P hP Q hQ h
  ext i
  by_cases hi : i ≤ n
  · exact congrFun h ⟨i, by omega⟩
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP (by omega)),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ (by omega))]

/-- The integer polynomials of degree at most `n` and height at most `B`. -/
def box (n B : ℕ) : Set ℤ[X] := {P | P.natDegree ≤ n ∧ height P ≤ B}

theorem boxMap_mapsTo (n B : ℕ) : MapsTo (boxMap n) (box n B)
    (Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc (-(B : ℤ)) B) := by
  intro P hP
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc, ← abs_le]
  have h1 := (abs_coeff_le_height P i).trans (Nat.cast_le.2 hP.2)
  exact_mod_cast h1

theorem box_finite (n B : ℕ) : (box n B).Finite :=
  Set.Finite.of_injOn (boxMap_mapsTo n B) ((boxMap_injOn n).mono fun _ h => h.1)
    (Finset.finite_toSet _)

theorem box_ncard (n B : ℕ) : (box n B).ncard ≤ (2 * B + 1) ^ (n + 1) := by
  have h := Set.ncard_le_ncard_of_injOn _ (boxMap_mapsTo n B)
    ((boxMap_injOn n).mono fun _ h => h.1) (Finset.finite_toSet _)
  refine h.trans ?_
  rw [Set.ncard_coe_finset, Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  apply Nat.pow_le_pow_left
  omega

theorem finite_of_height_le {S : Set ℤ[X]} {n : ℕ} {B : ℝ}
    (h : ∀ P ∈ S, P.natDegree ≤ n ∧ (height P : ℝ) ≤ B) : S.Finite :=
  (box_finite n ⌊B⌋₊).subset fun P hP => ⟨(h P hP).1, Nat.le_floor (h P hP).2⟩

/-- Size of a complex value of an integer polynomial. -/
theorem norm_aeval_le (P : ℤ[X]) {m : ℕ} (hm : P.natDegree ≤ m) {z : ℂ} {R : ℝ} (hR : 1 ≤ R)
    (hz : ‖z‖ ≤ R) : ‖aeval z P‖ ≤ (m + 1) * R ^ m * height P := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hm)]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i ∈ Finset.range (m + 1), ‖P.coeff i • z ^ i‖ ≤ R ^ m * height P := by
    intro i hi
    rw [zsmul_eq_mul, norm_mul, norm_pow, mul_comm]
    have h1 : ‖((P.coeff i : ℤ) : ℂ)‖ ≤ height P := by simpa using abs_coeff_le_height P i
    have h2 : ‖z‖ ^ i ≤ R ^ m := (pow_le_pow_left₀ (norm_nonneg _) hz i).trans
      (pow_le_pow_right₀ hR (by simpa [Nat.lt_succ_iff] using hi))
    gcongr
  refine (Finset.sum_le_sum this).trans ?_
  simp [mul_assoc]

/-- A Lipschitz bound for an integer polynomial on a bounded interval. -/
theorem abs_aeval_sub_le (P : ℤ[X]) {m : ℕ} (hm : P.natDegree ≤ m) {x y R : ℝ} (hR : 1 ≤ R)
    (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |aeval x P - aeval y P| ≤ (m + 1) * (m * R ^ m) * height P * |x - y| := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hm), aeval_eq_sum_range' (Nat.lt_succ_of_le hm),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ Finset.range (m + 1), |P.coeff i • x ^ i - P.coeff i • y ^ i| ≤
      (m * R ^ m) * height P * |x - y| := by
    intro i hi
    have hi' : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
    rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_sub, abs_mul]
    have h1 := abs_coeff_le_height P i
    have h2 : |x ^ i - y ^ i| ≤ |x - y| * (m * R ^ m) := by
      refine (abs_pow_sub_pow_le x y i).trans ?_
      rw [mul_assoc]
      have h3 : max |x| |y| ^ (i - 1) ≤ R ^ m :=
        (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le hx hy) _).trans
          (pow_le_pow_right₀ hR (by omega))
      have h4 : (i : ℝ) ≤ m := by exact_mod_cast hi'
      gcongr
    calc _ ≤ (height P : ℝ) * (|x - y| * (m * R ^ m)) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum this).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

/-! ### The primitive minimal polynomial -/

theorem irreducible_mapQ {F : ℤ[X]} (hF : Irreducible F) (hd : F.natDegree ≠ 0) :
    Irreducible (F.map (Int.castRingHom ℚ)) :=
  (hF.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map.1 hF

theorem aeval_mapQ (F : ℤ[X]) (α : ℝ) : aeval α (F.map (Int.castRingHom ℚ)) = aeval α F := by
  rw [aeval_def, aeval_def, eval₂_map]
  congr 1

theorem intMinpoly_spec {α : ℝ} (hα : IsAlgebraic ℚ α) :
    (intMinpoly α).IsPrimitive ∧ Irreducible (intMinpoly α) ∧
      (intMinpoly α).natDegree = algDegree α ∧ aeval α (intMinpoly α) = 0 := by
  obtain ⟨d, hdm, hd⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ α)
  set N := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α) with hN
  have hd0 : (algebraMap ℤ ℚ d) ≠ 0 := by
    simpa using nonZeroDivisors.ne_zero hdm
  have hirr := minpoly.irreducible hα.isIntegral
  have hcast : (algebraMap ℤ ℚ) = Int.castRingHom ℚ := RingHom.ext_int _ _
  have hN' : N.map (Int.castRingHom ℚ) = C (algebraMap ℤ ℚ d) * minpoly ℚ α := by
    rw [← hcast, hd, ← algebraMap_smul ℚ d, smul_eq_C_mul]
  have hN0 : N ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hN'
    exact mul_ne_zero (C_ne_zero.2 hd0) hirr.ne_zero hN'.symm
  have hprim : N.primPart.IsPrimitive := N.isPrimitive_primPart
  have hcont : N = C N.content * N.primPart := N.eq_C_content_mul_primPart
  have hc0 : (N.content : ℚ) ≠ 0 := by
    exact_mod_cast (mt content_eq_zero_iff.1 hN0)
  have hassoc : Associated (N.primPart.map (Int.castRingHom ℚ)) (minpoly ℚ α) := by
    have h1 : C (N.content : ℚ) * N.primPart.map (Int.castRingHom ℚ) =
        C (algebraMap ℤ ℚ d) * minpoly ℚ α := by
      rw [← hN']
      conv_rhs => rw [hcont]
      simp
    have a1 := (associated_unit_mul_left (N.primPart.map (Int.castRingHom ℚ)) _
      (isUnit_C.2 hc0.isUnit))
    have a2 := (associated_unit_mul_left (minpoly ℚ α) _ (isUnit_C.2 hd0.isUnit))
    rw [h1] at a1
    exact a1.symm.trans a2
  refine ⟨hprim, ?_, ?_, ?_⟩
  · refine hprim.irreducible_iff_irreducible_map_fraction_map (K := ℚ) |>.2 ?_
    rw [hcast]
    exact hassoc.symm.irreducible hirr
  · have := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hassoc)
    rwa [natDegree_map_eq_of_injective (RingHom.injective_int _)] at this
  · rw [← aeval_mapQ]
    obtain ⟨u, hu⟩ := hassoc.symm
    show aeval α (N.primPart.map (Int.castRingHom ℚ)) = 0
    rw [← hu, map_mul, minpoly.aeval, zero_mul]

theorem algDegree_pos {α : ℝ} (hα : IsAlgebraic ℚ α) : 0 < algDegree α :=
  minpoly.natDegree_pos hα.isIntegral

/-- Two irreducible integer polynomials of positive degree with a common real root agree up to
sign. -/
theorem eq_or_neg_of_root {F G : ℤ[X]} (hF : Irreducible F) (hG : Irreducible G)
    (hFd : F.natDegree ≠ 0) (hGd : G.natDegree ≠ 0) {α : ℝ} (h1 : aeval α F = 0)
    (h2 : aeval α G = 0) : G = F ∨ G = -F := by
  have a1 := minpoly.eq_of_irreducible (irreducible_mapQ hF hFd) (by rwa [aeval_mapQ])
  have a2 := minpoly.eq_of_irreducible (irreducible_mapQ hG hGd) (by rwa [aeval_mapQ])
  have has : Associated (F.map (Int.castRingHom ℚ)) (G.map (Int.castRingHom ℚ)) := by
    have hu : ∀ {P : ℚ[X]}, Irreducible P → Associated P (P * C P.leadingCoeff⁻¹) := fun h =>
      (associated_mul_unit_right _ _ (isUnit_C.2 (inv_ne_zero (leadingCoeff_ne_zero.2 h.ne_zero)).isUnit))
    exact (hu (irreducible_mapQ hF hFd)).trans
      (by rw [a1, ← a2]; exact (hu (irreducible_mapQ hG hGd)).symm)
  have hd : F ∣ G := ((hF.isPrimitive hFd).dvd_iff_fraction_map_dvd_fraction_map ℚ).2 has.dvd
  obtain ⟨u, hu⟩ := hF.associated_of_dvd hG hd
  obtain ⟨r, hr, hru⟩ := isUnit_iff.1 u.isUnit
  rcases Int.isUnit_iff.1 hr with rfl | rfl
  · left; rw [← hu, ← hru]; simp
  · right; rw [← hu, ← hru]; simp

theorem of_root {F : ℤ[X]} (hF : Irreducible F) (hd : F.natDegree ≠ 0) {α : ℝ}
    (h : aeval α F = 0) :
    IsAlgebraic ℚ α ∧ algDegree α = F.natDegree ∧ algHeight α = height F := by
  have halg : IsAlgebraic ℚ α := ⟨_, (irreducible_mapQ hF hd).ne_zero, by rwa [aeval_mapQ]⟩
  obtain ⟨-, h1, h2, h3⟩ := intMinpoly_spec halg
  have h4 := eq_or_neg_of_root hF h1 hd (by rw [h2]; exact (algDegree_pos halg).ne') h h3
  refine ⟨halg, ?_, ?_⟩
  · rw [← h2]; rcases h4 with h4 | h4 <;> simp [h4]
  · rw [algHeight]; rcases h4 with h4 | h4 <;> simp [h4]

/-- Finitely many real algebraic numbers have bounded degree and height. -/
theorem finite_algebraic {S : Set ℝ} {n : ℕ} {B : ℝ}
    (h : ∀ α ∈ S, IsAlgebraic ℚ α ∧ algDegree α ≤ n ∧ (algHeight α : ℝ) ≤ B) : S.Finite := by
  have hf : (intMinpoly '' S).Finite := by
    refine finite_of_height_le (n := n) (B := B) ?_
    rintro _ ⟨α, hα, rfl⟩
    obtain ⟨h1, h2, h3⟩ := h α hα
    exact ⟨(intMinpoly_spec h1).2.2.1.trans_le h2, h3⟩
  refine (hf.biUnion fun P _ => (P.rootSet_finite ℝ)).subset fun α hα => ?_
  obtain ⟨h1, -, -⟩ := h α hα
  refine mem_biUnion (mem_image_of_mem _ hα) ?_
  exact mem_rootSet.2 ⟨(intMinpoly_spec h1).2.1.ne_zero, (intMinpoly_spec h1).2.2.2⟩

end

end CantorMahlerKoksma
