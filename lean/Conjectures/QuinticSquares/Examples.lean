import Conjectures.QuinticSquares.Characters
import Conjectures.QuinticSquares.ModTwo
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

/-!
# The polynomials in the written checks

The Eisenstein family `X (X² - 4a²) (X² - 16a²) - 2`, and the minimal polynomial `g` of
`2 cos (2π / 11)` together with `2⁵ g(X / 2)`.
-/

namespace QuinticSquares

open Polynomial NumberField Module

/-- A quintic with five sign changes on the real line has only real roots. -/
theorem im_eq_zero_of_signs {f : ℤ[X]} (hf : f ≠ 0) (hdeg : f.natDegree = 5) (x : Fin 6 → ℝ)
    (hx : StrictMono x)
    (hs : ∀ i : Fin 5, aeval (x i.castSucc) f * aeval (x i.succ) f < 0) {z : ℂ}
    (hz : aeval z f = 0) : z.im = 0 := by
  have hc : Continuous fun t : ℝ ↦ aeval t f := f.continuous_aeval
  have h1 : ∀ i : Fin 5, ∃ r ∈ Set.Ioo (x i.castSucc) (x i.succ), aeval r f = 0 := by
    intro i
    have hle : x i.castSucc ≤ x i.succ := (hx i.castSucc_lt_succ).le
    rcases mul_neg_iff.1 (hs i) with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact intermediate_value_Ioo' hle hc.continuousOn ⟨h', h⟩
    · exact intermediate_value_Ioo hle hc.continuousOn ⟨h, h'⟩
  choose r hr hr0 using h1
  have hmono : StrictMono r := by
    intro i j hij
    have h2 : i.succ ≤ j.castSucc := by
      rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact hij
    exact (hr i).2.trans_le ((hx.monotone h2).trans (hr j).1.le)
  have hF : f.map (algebraMap ℤ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).2 hf
  let S : Finset ℂ := Finset.univ.image fun i ↦ ((r i : ℝ) : ℂ)
  have hS : S.card = 5 := by
    have h2 : Function.Injective fun i ↦ ((r i : ℝ) : ℂ) :=
      Complex.ofReal_injective.comp hmono.injective
    rw [Finset.card_image_of_injective _ h2]; simp
  have hsub : S ⊆ (f.map (algebraMap ℤ ℂ)).roots.toFinset := by
    intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    rw [Multiset.mem_toFinset, mem_roots hF, IsRoot, eval_map_algebraMap]
    have h3 := aeval_algebraMap_apply ℂ (r i) f
    rw [hr0, map_zero] at h3
    exact h3
  have hcard : (f.map (algebraMap ℤ ℂ)).roots.toFinset.card ≤ S.card := by
    rw [hS, ← hdeg]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
  have hmem : z ∈ S := by
    rw [Finset.eq_of_subset_of_card_le hsub hcard, Multiset.mem_toFinset, mem_roots hF, IsRoot,
      eval_map_algebraMap]
    exact hz
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hmem
  exact Complex.ofReal_im _

/-- A monic quintic that reduces to `X⁵` modulo two has even discriminant. -/
theorem two_dvd_discr_of_map {f : ℤ[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (h : f.map (Int.castRingHom (ZMod 2)) = X ^ 5) : (2 : ℤ) ∣ f.discr := by
  rw [two_dvd_discr_iff hf hdeg, h]
  intro hs
  have h1 := hs X ⟨X ^ 3, by ring⟩
  exact not_isUnit_X h1

section Family

/-- The family `X (X² - 4a²) (X² - 16a²) - 2`. -/
noncomputable def family (a : ℤ) : ℤ[X] :=
  X * (X ^ 2 - C (4 * a ^ 2)) * (X ^ 2 - C (16 * a ^ 2)) - C 2

theorem family_eq (a : ℤ) :
    family a = X ^ 5 - C (20 * a ^ 2) * X ^ 3 + C (64 * a ^ 4) * X - C 2 := by
  rw [family]; simp only [C_mul, C_pow, map_ofNat]; ring

theorem family_natDegree (a : ℤ) : (family a).natDegree = 5 := by
  rw [family_eq]; compute_degree!

theorem family_monic (a : ℤ) : (family a).Monic := by
  rw [family_eq]; monicity!

theorem family_coeff (a : ℤ) (n : ℕ) : (family a).coeff n =
    (if n = 5 then 1 else 0) - 20 * a ^ 2 * (if n = 3 then 1 else 0) +
      64 * a ^ 4 * (if n = 1 then 1 else 0) - if n = 0 then 2 else 0 := by
  rw [family_eq]
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
    eq_comm (a := 1) (b := n)]

theorem family_irreducible (a : ℤ) : Irreducible (family a) := by
  refine IsEisensteinAt.irreducible (𝓟 := Ideal.span {(2 : ℤ)}) ⟨?_, fun {n} hn ↦ ?_, ?_⟩
    ((Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two) (family_monic a).isPrimitive
    (by rw [family_natDegree]; norm_num)
  · rw [(family_monic a).leadingCoeff, Ideal.mem_span_singleton]; norm_num
  · rw [family_natDegree] at hn
    rw [Ideal.mem_span_singleton, family_coeff]
    interval_cases n
    · exact ⟨-1, by norm_num⟩
    · exact ⟨32 * a ^ 4, by norm_num; ring⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨-10 * a ^ 2, by norm_num; ring⟩
    · exact ⟨0, by norm_num⟩
  · rw [family_coeff, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; norm_num

theorem family_even_discr (a : ℤ) : (2 : ℤ) ∣ (family a).discr := by
  refine two_dvd_discr_of_map (family_monic a) (by rw [family_natDegree]; norm_num) ?_
  have h : ∀ z : ℤ, (2 : ℤ) ∣ z → Int.castRingHom (ZMod 2) z = 0 := fun z hz ↦
    (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).2 hz
  rw [family_eq]
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    map_X, map_C]
  rw [h _ ⟨10 * a ^ 2, by ring⟩, h _ ⟨32 * a ^ 4, by ring⟩, h 2 ⟨1, by ring⟩]
  simp

/-- The values at the odd multiples `-5a, -3a, -a, a, 3a, 5a` alternate in sign. -/
theorem family_real {a : ℤ} (ha : 1 ≤ a) {z : ℂ} (hz : aeval z (family a) = 0) : z.im = 0 := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h5 : (1 : ℝ) ≤ (a : ℝ) ^ 5 := one_le_pow₀ ha'
  have hev : ∀ j : ℝ, aeval (j * (a : ℝ)) (family a) =
      j * (j ^ 2 - 4) * (j ^ 2 - 16) * (a : ℝ) ^ 5 - 2 := by
    intro j
    simp only [family, map_sub, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq,
      Int.coe_castRingHom]
    push_cast
    ring
  refine im_eq_zero_of_signs (family_monic a).ne_zero (family_natDegree a)
    (fun i ↦ (2 * (i : ℝ) - 5) * a) (fun i j hij ↦ ?_) (fun i ↦ ?_) hz
  · have h1 : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
    have : 2 * ((i : ℕ) : ℝ) - 5 < 2 * ((j : ℕ) : ℝ) - 5 := by linarith
    exact mul_lt_mul_of_pos_right this (by linarith)
  · simp only [hev]
    fin_cases i <;> norm_num <;> nlinarith

end Family

section Cosine

/-- The minimal polynomial of `2 cos (2π / 11)`. -/
noncomputable def cosPoly : ℤ[X] := X ^ 5 + X ^ 4 - 4 * X ^ 3 - 3 * X ^ 2 + 3 * X + 1

/-- The polynomial `2⁵ g(X / 2)` of `4 cos (2π / 11)`. -/
noncomputable def cosPolyTwo : ℤ[X] :=
  X ^ 5 + 2 * X ^ 4 - 16 * X ^ 3 - 24 * X ^ 2 + 48 * X + 32

theorem cosPoly_natDegree : cosPoly.natDegree = 5 := by
  rw [cosPoly]; compute_degree!

theorem cosPoly_monic : cosPoly.Monic := by
  rw [cosPoly]; monicity!

theorem cosPolyTwo_natDegree : cosPolyTwo.natDegree = 5 := by
  rw [cosPolyTwo]; compute_degree!

theorem cosPolyTwo_monic : cosPolyTwo.Monic := by
  rw [cosPolyTwo]; monicity!

/-- The identity behind the cyclotomic derivation of `g`. -/
theorem cosPoly_sum (z : ℂ) (hz : z ≠ 0) :
    z ^ 5 * aeval (z + z⁻¹) cosPoly = ∑ i ∈ Finset.range 11, z ^ i := by
  simp only [cosPoly, map_add, map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat,
    Finset.sum_range_succ, Finset.sum_range_zero]
  field_simp
  ring

/-- The five numbers `2 cos (2πk / 11)` are roots of `g`. -/
theorem cosPoly_root {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 5) :
    aeval (2 * Real.cos (2 * Real.pi * k / 11)) cosPoly = 0 := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k / (11 : ℕ)))
  have hp : IsPrimitiveRoot z 11 := by
    have hc : Nat.Coprime k 11 := by interval_cases k <;> decide
    have := Complex.isPrimitiveRoot_exp_of_coprime k 11 (by norm_num) hc
    exact this
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hinv : z⁻¹ = Complex.exp (-(2 * Real.pi * Complex.I * (k / (11 : ℕ)))) :=
    (Complex.exp_neg _).symm
  have h1 : z + z⁻¹ = ((2 * Real.cos (2 * Real.pi * k / 11) : ℝ) : ℂ) := by
    have h3 : z = Complex.exp (2 * Real.pi * k / 11 * Complex.I) := by
      simp only [z]; congr 1; push_cast; ring
    rw [hinv]
    push_cast
    rw [Complex.two_cos, h3]
    congr 2
    ring
  have h2 := cosPoly_sum z hz0
  rw [hp.geom_sum_eq_zero (by norm_num), h1] at h2
  have h3 := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero 5 hz0)
  have h4 := aeval_algebraMap_apply ℂ (2 * Real.cos (2 * Real.pi * k / 11)) cosPoly
  rw [show (algebraMap ℝ ℂ) (2 * Real.cos (2 * Real.pi * k / 11)) =
    ((2 * Real.cos (2 * Real.pi * k / 11) : ℝ) : ℂ) from rfl, h3] at h4
  exact (map_eq_zero (algebraMap ℝ ℂ)).1 h4.symm

theorem cosPoly_map : cosPoly.map (Int.castRingHom (ZMod 2)) = X ^ 5 + X ^ 4 + X ^ 2 + X + 1 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    rw [← map_ofNat C 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
  simp only [cosPoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, map_X, Polynomial.map_one, Polynomial.map_ofNat]
  linear_combination (-2 * X ^ 3 - 2 * X ^ 2 + X) * h2

theorem cosPoly_map_irreducible : Irreducible (cosPoly.map (Int.castRingHom (ZMod 2))) := by
  have hm := cosPoly_monic.map (Int.castRingHom (ZMod 2))
  have hdeg : (cosPoly.map (Int.castRingHom (ZMod 2))).natDegree = 5 := by
    rw [cosPoly_monic.natDegree_map, cosPoly_natDegree]
  rw [hm.irreducible_iff_lt_natDegree_lt (fun h ↦ by rw [h] at hdeg; simp at hdeg), hdeg]
  intro q hq hqd hdvd
  rw [cosPoly_map] at hdvd
  have hroot : ∀ c : ZMod 2, q.eval c ≠ 0 := by
    intro c hc
    have h1 := (dvd_iff_isRoot.2 hc).trans hdvd
    rw [dvd_iff_isRoot, IsRoot] at h1
    simp only [eval_add, eval_pow, eval_X, eval_one] at h1
    clear hc
    revert h1; revert c; decide
  simp only [Finset.mem_Ioc] at hqd
  obtain hd | hd : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  · have h1 := hq.as_sum
    rw [hd] at h1
    simp only [Finset.sum_range_one, pow_one, pow_zero, mul_one] at h1
    apply hroot (-q.coeff 0)
    rw [h1]; simp [CharTwo.add_self_eq_zero]
  · have h1 := hq.as_sum
    rw [hd] at h1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_one, pow_zero, mul_one,
      zero_add] at h1
    have h2 : q.coeff 0 = 1 ∧ q.coeff 1 = 1 := by
      have h3 := hroot 0
      have h4 := hroot 1
      rw [h1] at h3 h4
      simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C] at h3 h4
      generalize q.coeff 0 = b at *
      generalize q.coeff 1 = c at *
      clear h1
      revert h3 h4; revert b c; decide
    rw [h2.1, h2.2, map_one, one_mul] at h1
    have h3 : q ∣ 1 := by
      have h2 : (2 : (ZMod 2)[X]) = 0 := by
        rw [← map_ofNat C 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
      have h4 : (1 : (ZMod 2)[X]) = (X ^ 5 + X ^ 4 + X ^ 2 + X + 1) - q * (X ^ 3 - X) := by
        rw [h1]
        linear_combination (-(X ^ 2 + X)) * h2
      rw [h4]
      exact dvd_sub hdvd (dvd_mul_right _ _)
    rw [hq.eq_one_of_isUnit (isUnit_of_dvd_one h3)] at hd
    simp at hd

theorem cosPoly_irreducible : Irreducible cosPoly :=
  Polynomial.Monic.irreducible_of_irreducible_map _ _ cosPoly_monic cosPoly_map_irreducible

/-- The discriminant of `g` is odd. -/
theorem cosPoly_odd_discr : ¬ (2 : ℤ) ∣ cosPoly.discr := by
  rw [two_dvd_discr_iff cosPoly_monic (by rw [cosPoly_natDegree]; norm_num), not_not]
  exact cosPoly_map_irreducible.squarefree

/-- Scaling the roots of a monic polynomial by `r` scales its discriminant by `r ^ (n (n - 1))`. -/
theorem discr_scaleRoots {f : ℤ[X]} (hf : f.Monic) (hd : 0 < f.natDegree) (r : ℤ) :
    (f.scaleRoots r).discr = r ^ (f.natDegree * (f.natDegree - 1)) * f.discr := by
  have hm : (f.scaleRoots r).Monic := (monic_scaleRoots_iff r).2 hf
  have hder : derivative (f.scaleRoots r) = (derivative f).scaleRoots r := by
    ext i
    rw [coeff_derivative, coeff_scaleRoots, coeff_scaleRoots, coeff_derivative,
      natDegree_derivative, Nat.sub_sub, Nat.add_comm 1 i]
    ring
  have h1 := resultant_deriv (natDegree_pos_iff_degree_pos.1 hd)
  have h2 := resultant_deriv (f := f.scaleRoots r)
    (natDegree_pos_iff_degree_pos.1 (by rwa [natDegree_scaleRoots]))
  have h3 := resultant_scaleRoots f (derivative f) r
  rw [natDegree_scaleRoots, natDegree_scaleRoots, natDegree_derivative, h1] at h3
  rw [natDegree_scaleRoots, hder, h3, hf.leadingCoeff, hm.leadingCoeff] at h2
  have h0 : ((-1 : ℤ) ^ (f.natDegree * (f.natDegree - 1) / 2)) ≠ 0 := by positivity
  apply mul_left_cancel₀ h0
  linear_combination -h2

theorem cosPolyTwo_eq_scaleRoots : cosPolyTwo = cosPoly.scaleRoots 2 := by
  ext i
  rw [coeff_scaleRoots, cosPoly_natDegree, cosPoly, cosPolyTwo]
  simp only [← map_ofNat C, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
    coeff_one]
  rcases lt_or_ge i 6 with hi | hi
  · interval_cases i <;> norm_num
  · have h : ∀ j : ℕ, j < 6 → i ≠ j := fun j hj ↦ by omega
    simp [h 0, h 2, h 3, h 4, h 5, (h 1 (by norm_num)).symm]

/-- The discriminant of `2⁵ g(X / 2)` is `2²⁰` times that of `g`. -/
theorem cosPolyTwo_discr : cosPolyTwo.discr = 2 ^ 20 * cosPoly.discr := by
  rw [cosPolyTwo_eq_scaleRoots, discr_scaleRoots cosPoly_monic
    (by rw [cosPoly_natDegree]; norm_num),
    cosPoly_natDegree]

theorem cosPolyTwo_irreducible : Irreducible cosPolyTwo := by
  rw [cosPolyTwo_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
  have h1 := (cosPoly_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1
    cosPoly_irreducible
  let _ : Invertible (1 / 2 : ℚ) := invertibleOfNonzero (by norm_num)
  let e := algEquivCMulXAddC (1 / 2 : ℚ) 0
  have h2 : Irreducible (e (cosPoly.map (algebraMap ℤ ℚ))) :=
    (MulEquiv.irreducible_iff e).2 h1
  have hu : IsUnit (C (32 : ℚ)) := isUnit_C.2 (isUnit_iff_ne_zero.2 (by norm_num))
  have h3 : cosPolyTwo.map (algebraMap ℤ ℚ) = C 32 * e (cosPoly.map (algebraMap ℤ ℚ)) := by
    have h4 : e X = C (1 / 2 : ℚ) * X := by simp [e, algEquivCMulXAddC]
    simp only [cosPoly, cosPolyTwo, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, map_X, Polynomial.map_one, Polynomial.map_ofNat, map_add, map_sub,
      map_mul, map_pow, map_one, map_ofNat, h4]
    have h5 : C (1 / 2 : ℚ) * 2 = 1 := by rw [← map_ofNat C 2, ← C_mul]; norm_num
    generalize C (1 / 2 : ℚ) = t at h5
    have h6 : (32 : ℚ[X]) * t ^ 5 = 1 := by linear_combination (16 * t ^ 4 + 8 * t ^ 3 +
      4 * t ^ 2 + 2 * t + 1) * h5
    have h7 : (16 : ℚ[X]) * t ^ 4 = 1 := by linear_combination (8 * t ^ 3 +
      4 * t ^ 2 + 2 * t + 1) * h5
    have h8 : (8 : ℚ[X]) * t ^ 3 = 1 := by linear_combination (4 * t ^ 2 + 2 * t + 1) * h5
    have h9 : (4 : ℚ[X]) * t ^ 2 = 1 := by linear_combination (2 * t + 1) * h5
    linear_combination (-X ^ 5) * h6 - 2 * X ^ 4 * h7 + 16 * X ^ 3 * h8 + 24 * X ^ 2 * h9 -
      48 * X * h5
  rw [h3]
  exact (irreducible_isUnit_mul hu).2 h2

/-- A number field generated by a root of `g` has odd discriminant. -/
theorem odd_discr_field {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K)
    (hθ : aeval θ cosPoly = 0) (hrank : finrank ℚ K = 5) : Odd (NumberField.discr K) := by
  have hint : IsIntegral ℚ (θ : K) := Algebra.IsIntegral.isIntegral _
  have hθ' : aeval (θ : K) cosPoly = 0 := by
    have h := aeval_algebraMap_apply K θ cosPoly
    rw [hθ, map_zero] at h; exact h
  have hmin : minpoly ℚ (θ : K) = cosPoly.map (algebraMap ℤ ℚ) := by
    refine (minpoly.eq_of_irreducible_of_monic
      ((cosPoly_monic.irreducible_iff_irreducible_map_fraction_map).1 cosPoly_irreducible)
      ?_ (cosPoly_monic.map _)).symm
    rw [aeval_map_algebraMap]; exact hθ'
  have hdeg : (minpoly ℚ (θ : K)).natDegree = 5 := by
    rw [hmin, cosPoly_monic.natDegree_map, cosPoly_natDegree]
  have hadj : Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
    have h1 := (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (θ : K)).2
      (by rw [hdeg, hrank])
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, h1]
    rfl
  let pb := PowerBasis.ofAdjoinEqTop' hint hadj
  have hgen : pb.gen = θ := PowerBasis.ofAdjoinEqTop'_gen hint hadj
  let v : Fin pb.dim → 𝓞 K := fun i ↦ θ ^ (i : ℕ)
  let b : Basis (Fin pb.dim) ℤ (𝓞 K) := (RingOfIntegers.basis K).reindex
    (Fintype.equivOfCardEq (by
      rw [← finrank_eq_card_basis (RingOfIntegers.basis K), RingOfIntegers.rank,
        ← finrank_eq_card_basis pb.basis]))
  let P : Matrix (Fin pb.dim) (Fin pb.dim) ℤ := Matrix.of fun i j ↦ b.repr (v i) j
  have h1 : Algebra.discr ℤ v = P.det ^ 2 * NumberField.discr K := by
    rw [← NumberField.discr_eq_discr K b, ← Algebra.discr_of_matrix_mulVec]
    congr 1
    ext i : 1
    rw [← b.sum_repr (v i)]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, P, Matrix.of_apply, Algebra.smul_def]
  have h2 : ((Algebra.discr ℤ v : ℤ) : ℚ) = Algebra.discr ℚ pb.basis := by
    rw [Algebra.discr_def, Algebra.discr_def, ← eq_intCast (Int.castRingHom ℚ), RingHom.map_det]
    congr 1
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
      Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.traceForm_apply, eq_intCast,
      Algebra.coe_trace_int, pb.basis_eq_pow, pb.basis_eq_pow, hgen]
    simp [v]
  have h3 := Algebra.discr_powerBasis_eq_norm ℚ pb
  have h4 : aeval pb.gen (derivative (minpoly ℚ pb.gen)) =
      ((aeval θ (derivative cosPoly) : 𝓞 K) : K) := by
    rw [hgen, hmin, derivative_map, aeval_map_algebraMap]
    exact aeval_algebraMap_apply K θ (derivative cosPoly)
  set γ : 𝓞 K := aeval θ (derivative cosPoly)
  have hγ : γ = 5 * θ ^ 4 + 4 * θ ^ 3 - 12 * θ ^ 2 - 6 * θ + 3 := by
    simp only [γ, cosPoly, derivative_mul, derivative_X_pow,
      derivative_X, derivative_one, derivative_ofNat, map_add, map_sub, map_mul, map_pow, aeval_X,
      map_one, map_ofNat, map_natCast, map_zero]
    push_cast
    ring
  have hnorm : Algebra.discr ℚ pb.basis =
      (-1) ^ (finrank ℚ K * (finrank ℚ K - 1) / 2) * ((Algebra.norm ℤ γ : ℤ) : ℚ) := by
    rw [h3, h4, ← Algebra.coe_norm_int]
  have hint' : P.det ^ 2 * NumberField.discr K =
      (-1) ^ (finrank ℚ K * (finrank ℚ K - 1) / 2) * Algebra.norm ℤ γ := by
    rw [← h1]; rw [← h2] at hnorm; exact_mod_cast hnorm
  have hγ0 : γ ≠ 0 := by
    intro h
    refine Algebra.discr_not_zero_of_basis ℚ pb.basis ?_
    rw [hnorm, h]; simp
  have hodd : Odd (Algebra.norm ℤ γ) := by
    have h5 : θ ^ 5 + θ ^ 4 - 4 * θ ^ 3 - 3 * θ ^ 2 + 3 * θ + 1 = 0 := by
      simpa only [cosPoly, map_add, map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat]
        using hθ
    obtain ⟨w, hw⟩ : ∃ w, (θ + 1) * w = 1 :=
      ⟨θ ^ 4 - 4 * θ ^ 2 + θ + 2, by linear_combination h5⟩
    have h6 := odd_absNorm (A := Ideal.span {γ})
      (β := -((2 * θ ^ 4 - 9 * θ ^ 2 - 5 * θ + 1) * w ^ 4))
      (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hγ0) (Ideal.mem_span_singleton'.2
        ⟨w ^ 4, by
          have h7 : (θ + 1) ^ 4 * w ^ 4 = 1 := by rw [← mul_pow, hw, one_pow]
          rw [hγ]; linear_combination h7⟩)
    rwa [Ideal.absNorm_span_singleton, Int.natAbs_odd] at h6
  have h5 : Odd (P.det ^ 2 * NumberField.discr K) := by
    rw [hint']; exact (Odd.pow (by decide)).mul hodd
  exact (Int.odd_mul.1 h5).2

/-- The second polynomial is `2⁵ g(X / 2)`. -/
theorem cosPolyTwo_eval (x : ℝ) : aeval x cosPolyTwo = 2 ^ 5 * aeval (x / 2) cosPoly := by
  simp only [cosPoly, cosPolyTwo, map_add, map_sub, map_mul, map_pow, aeval_X, map_one,
    map_ofNat]
  ring

theorem cosPolyTwo_real {z : ℂ} (hz : aeval z cosPolyTwo = 0) : z.im = 0 := by
  refine im_eq_zero_of_signs cosPolyTwo_monic.ne_zero cosPolyTwo_natDegree
    ![-4, -3, -2, 0, 2, 4] ?_ ?_ hz
  · rw [Fin.strictMono_iff_lt_succ]
    intro i; fin_cases i <;> norm_num [Fin.succ, Fin.castSucc]
  · intro i
    simp only [cosPolyTwo, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    fin_cases i <;> norm_num [Fin.succ, Fin.castSucc]

end Cosine

end QuinticSquares
