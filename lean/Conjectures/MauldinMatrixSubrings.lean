import Conjectures.MauldinMatrixSubrings.Examples
import Conjectures.MauldinMatrixSubrings.GapTheorem
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Hausdorff dimensions of rings of real two-by-two matrices

Problem 4.6 in R. D. Mauldin, *Some problems and ideas of Erdős in analysis and geometry*, asks
which dimensions above one occur for Borel subrings of the real two-by-two matrices. The dimensions
of these rings are exactly the numbers in `[0,1]` together with `2`, `3` and `4`. The same holds for
analytic subrings, and with or without an identity requirement.

One published theorem is assumed, as the hypothesis `ODSTheorem`: Theorem 1.5 of T. Orponen,
N. de Saxcé and P. Shmerkin, *On the Fourier decay of multiplicative convolutions*,
arXiv 2309.03068v2. It enters only through the gap theorem for coordinatewise rings, `gap_theorem`.
Everything else is proved here, including Frostman's lemma for analytic sets, the Edgar–Miller
theorems, the Erdős–Volkmann theorem and the formula for the dimension of a product with a line.
The rings of every listed dimension are constructed without the hypothesis
(`exists_subring_of_mem_spec`), and the hypothesis is not needed for the dimensions above two
(`borel_spectrum_above_two`).

`matDim A` is the Hausdorff dimension of `A` for the Euclidean metric on the four entries. By
`matDim_eq` it can be computed after any injective linear map to a normed space.
-/

namespace MauldinMatrixSubrings

open Set MeasureTheory
open scoped ENNReal

/-- **The gap theorem.** An analytic subring of `ℝ^m`, with coordinatewise operations and not
necessarily with an identity, has dimension zero or at least one. -/
theorem gap_theorem (hODS : ODSTheorem) {m : ℕ} (B : NonUnitalSubring (Fin m → ℝ))
    (hB : AnalyticSet (B : Set (Fin m → ℝ))) (hpos : 0 < dimH (B : Set (Fin m → ℝ))) :
    1 ≤ dimH (B : Set (Fin m → ℝ)) :=
  gap_of_multDecay (multDecay_of_ods hODS) m B hB hpos

/-- The dimension of an analytic matrix ring lies in `[0,1] ∪ {2,3,4}`. -/
theorem matDim_mem (hODS : ODSTheorem) (A : NonUnitalSubring Mat) (hA : AnalyticSet (A : Set Mat)) :
    matDim (A : Set Mat) ∈ ENNReal.ofReal '' Icc 0 1 ∪ {2, 3, 4} :=
  matDim_mem_spec (fun B hB hpos => gap_theorem hODS B hB hpos) A hA

/-- **Mauldin's problem.** The Hausdorff dimensions of Borel subrings of the real two-by-two
matrices, an identity not being required, are exactly `[0,1] ∪ {2,3,4}`. -/
theorem borel_spectrum (hODS : ODSTheorem) :
    {t : ℝ≥0∞ | ∃ A : NonUnitalSubring Mat, MeasurableSet (A : Set Mat) ∧ matDim (A : Set Mat) = t} =
      ENNReal.ofReal '' Icc 0 1 ∪ {2, 3, 4} := by
  ext t
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact matDim_mem hODS A hA.analyticSet
  · intro ht
    obtain ⟨A, hA, h⟩ := exists_subring_of_mem_spec ht
    exact ⟨A.toNonUnitalSubring, hA, h⟩

/-- The Borel spectrum for subrings that contain the identity matrix. -/
theorem borel_spectrum_unital (hODS : ODSTheorem) :
    {t : ℝ≥0∞ | ∃ A : Subring Mat, MeasurableSet (A : Set Mat) ∧ matDim (A : Set Mat) = t} =
      ENNReal.ofReal '' Icc 0 1 ∪ {2, 3, 4} := by
  ext t
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact matDim_mem hODS A.toNonUnitalSubring hA.analyticSet
  · intro ht
    exact exists_subring_of_mem_spec ht

/-- The spectrum for analytic subrings, an identity not being required. -/
theorem analytic_spectrum (hODS : ODSTheorem) :
    {t : ℝ≥0∞ | ∃ A : NonUnitalSubring Mat, AnalyticSet (A : Set Mat) ∧ matDim (A : Set Mat) = t} =
      ENNReal.ofReal '' Icc 0 1 ∪ {2, 3, 4} := by
  ext t
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact matDim_mem hODS A hA
  · intro ht
    obtain ⟨A, hA, h⟩ := exists_subring_of_mem_spec ht
    exact ⟨A.toNonUnitalSubring, MeasurableSet.analyticSet hA, h⟩

/-- The spectrum for analytic subrings that contain the identity matrix. -/
theorem analytic_spectrum_unital (hODS : ODSTheorem) :
    {t : ℝ≥0∞ | ∃ A : Subring Mat, AnalyticSet (A : Set Mat) ∧ matDim (A : Set Mat) = t} =
      ENNReal.ofReal '' Icc 0 1 ∪ {2, 3, 4} := by
  ext t
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact matDim_mem hODS A.toNonUnitalSubring hA
  · intro ht
    obtain ⟨A, hA, h⟩ := exists_subring_of_mem_spec ht
    exact ⟨A, hA.analyticSet, h⟩

/-! ### Dimensions above two, without any hypothesis -/

section aboveTwo

open Set MeasureTheory
open scoped ENNReal

/-- An analytic coordinatewise ring in the plane with an identity and dimension above one is the
whole plane. The gap theorem is not needed. -/
theorem eq_univ_of_one_lt_dimH {D : NonUnitalSubring (Fin 2 → ℝ)}
    (hD : AnalyticSet (D : Set (Fin 2 → ℝ))) (h1 : (1 : Fin 2 → ℝ) ∈ D)
    (hgt : 1 < dimH (D : Set (Fin 2 → ℝ))) : (D : Set (Fin 2 → ℝ)) = univ := by
  have hp : ∀ i, (proj D i : Set ℝ) = univ := fun i => by
    by_contra hne
    exact (dimH_le_one_of_proper hD i hne).not_gt hgt
  have hs : ∀ i t, ∃ x ∈ D, x i = t := fun i t => mem_proj.1 (by
    rw [← SetLike.mem_coe, hp i]; trivial)
  by_cases hU : ∃ y, y ≠ 0 ∧ ![0, y] ∈ D
  · obtain ⟨y, hy, hyD⟩ := hU
    have h2 : ∀ t, ![0, t] ∈ D := by
      intro t
      obtain ⟨x, hx, hxt⟩ := hs 1 (t / y)
      convert mul_mem hx hyD using 1
      ext i; fin_cases i <;> simp [hxt, hy]
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨z, hz, hzx⟩ := hs 0 (x 0)
    rw [SetLike.mem_coe]
    convert add_mem hz (h2 (x 1 - z 1)) using 1
    ext i; fin_cases i <;> simp [hzx]
  · exfalso
    push Not at hU
    have huniq : ∀ x ∈ D, ∀ y ∈ D, x 0 = y 0 → x 1 = y 1 := by
      intro x hx y hy hxy
      by_contra hne
      refine hU (x 1 - y 1) (sub_ne_zero.2 hne) ?_
      convert sub_mem hx hy using 1
      ext i; fin_cases i <;> simp [hxy]
    choose g hgD hg using hs 0
    let f : ℝ →+* ℝ :=
      { toFun := fun t => g t 1
        map_one' := huniq _ (hgD 1) _ h1 (by simp [hg])
        map_mul' := fun s t => huniq _ (hgD _) _ (mul_mem (hgD s) (hgD t)) (by simp [hg])
        map_zero' := huniq _ (hgD 0) _ (zero_mem D) (by simp [hg])
        map_add' := fun s t => huniq _ (hgD _) _ (add_mem (hgD s) (hgD t)) (by simp [hg]) }
    have hf : f = RingHom.id ℝ := Subsingleton.elim _ _
    have hdiag : ∀ x ∈ D, x 1 = x 0 := fun x hx => by
      rw [huniq x hx (g (x 0)) (hgD _) (hg _).symm]
      exact congrArg (fun F : ℝ →+* ℝ => F (x 0)) hf
    let L : ℝ →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi fun _ => LinearMap.id
    refine hgt.not_ge ?_
    calc _ ≤ dimH (L '' univ) := dimH_mono fun x hx => ⟨x 0, trivial, by
            ext i; fin_cases i
            · rfl
            · exact (hdiag x hx).symm⟩
      _ ≤ _ := dimH_image_linear_le L _
      _ = 1 := Real.dimH_univ

/-- Upper triangular rings of dimension above two are the whole upper triangular algebra. -/
theorem triangular_of_two_lt (A : NonUnitalSubring Mat) (hA : AnalyticSet (A : Set Mat))
    (h1 : (1 : Mat) ∈ A) (htri : ∀ a ∈ A, a 1 0 = 0) (h2 : 2 < matDim (A : Set Mat)) :
    matDim (A : Set Mat) = 3 := by
  have hD : AnalyticSet (diagRing A htri : Set (Fin 2 → ℝ)) :=
    hA.image_of_continuous (by fun_prop)
  have h1D : (1 : Fin 2 → ℝ) ∈ diagRing A htri := ⟨1, h1, by ext; simp⟩
  set T : Set (Fin 3 → ℝ) := triL ⁻¹' A with hT
  have hAT : (A : Set Mat) = triL '' T := by
    refine (image_preimage_eq_of_subset fun a ha => ⟨![a 0 1, a 0 0, a 1 1], ?_⟩).symm
    ext i j; fin_cases i <;> fin_cases j <;> simp [triL, htri a ha]
  have hdim : matDim (A : Set Mat) = dimH T := by rw [hAT]; exact matDim_image _ triL_injective _
  have hTD : T ⊆ cyl (diagRing A htri : Set (Fin 2 → ℝ)) := fun x hx => ⟨triL x, hx, by
    ext i; fin_cases i <;> simp [triL, Fin.tail]⟩
  have hDgt : 1 < dimH (diagRing A htri : Set (Fin 2 → ℝ)) := by
    by_contra hle
    rw [not_lt] at hle
    refine h2.not_ge ?_
    calc _ = dimH T := hdim
      _ ≤ _ := (dimH_mono hTD).trans (dimH_cyl_le _)
      _ ≤ 1 + 1 := by gcongr
      _ = 2 := one_add_one_eq_two
  have hfull := eq_univ_of_one_lt_dimH hD h1D hDgt
  have hsurj : ∀ p q : ℝ, ∃ a ∈ A, a 0 0 = p ∧ a 1 1 = q := fun p q => by
    have : ![p, q] ∈ (diagRing A htri : Set (Fin 2 → ℝ)) := by rw [hfull]; trivial
    obtain ⟨a, ha, hpq⟩ := this
    exact ⟨a, ha, congrFun hpq 0, congrFun hpq 1⟩
  by_cases hU : ∃ u : ℝ, u ≠ 0 ∧ !![0, u; 0, 0] ∈ A
  · obtain ⟨u, hu, huA⟩ := hU
    have hall : ∀ v, !![0, v; 0, 0] ∈ A := fun v => by
      obtain ⟨a, ha, ha0, -⟩ := hsurj (v / u) 0
      convert mul_mem ha huA using 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, htri a ha, ha0, hu]
    have hTu : T = univ := eq_univ_of_forall fun x => by
      obtain ⟨a, ha, ha0, ha1⟩ := hsurj (x 1) (x 2)
      rw [hT, mem_preimage, SetLike.mem_coe]
      convert add_mem ha (hall (x 0 - a 0 1)) using 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [triL, ha0, ha1, htri a ha]
    rw [hdim, hTu, Real.dimH_univ_pi_fin]; rfl
  · exfalso
    push Not at hU
    obtain ⟨a, ha, ha0, ha1⟩ := hsurj 1 0
    have hκ : ∀ b ∈ A, b 0 1 = a 0 1 * (b 0 0 - b 1 1) := by
      intro b hb
      by_contra hne
      refine hU _ (sub_ne_zero.2 hne) ?_
      convert sub_mem (mul_mem ha hb) (mul_mem hb ha) using 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, htri a ha, htri b hb, ha0, ha1]
      ring
    let L : (Fin 2 → ℝ) →ₗ[ℝ] Mat :=
      { toFun := fun x => !![x 0, a 0 1 * (x 0 - x 1); 0, x 1]
        map_add' := fun x y => by
          ext i j; fin_cases i <;> fin_cases j <;> simp; ring
        map_smul' := fun r x => by
          ext i j; fin_cases i <;> fin_cases j <;> simp; ring }
    have hL : Function.Injective L := fun x y h => by
      ext i; fin_cases i
      · simpa [L] using congrFun (congrFun h 0) 0
      · simpa [L] using congrFun (congrFun h 1) 1
    have hsub : (A : Set Mat) ⊆ L '' univ := fun b hb => ⟨fun i => b i i, trivial, by
      ext i j; fin_cases i <;> fin_cases j <;> simp [L, htri b hb, hκ b hb]⟩
    refine h2.not_ge ?_
    calc matDim (A : Set Mat) ≤ matDim (L '' univ) := by
          rw [matDim_entries, matDim_entries]; exact dimH_mono (image_mono hsub)
      _ = 2 := by rw [matDim_image L hL, Real.dimH_univ_pi_fin]; rfl

/-- Rings of dimension above two with a common real eigenvector have dimension three. -/
theorem commonLine_of_two_lt (A : NonUnitalSubring Mat) (hA : AnalyticSet (A : Set Mat))
    (h1 : (1 : Mat) ∈ A) {x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) (h : CommonEigen (A : Set Mat) x y)
    (h2 : 2 < matDim (A : Set Mat)) : matDim (A : Set Mat) = 3 := by
  have hN : x ^ 2 + y ^ 2 ≠ 0 := by rcases hxy with h | h <;> positivity
  set P : Mat := !![x, -y; y, x] with hP
  set Q : Mat := (x ^ 2 + y ^ 2)⁻¹ • !![x, y; -y, x] with hQ
  have hPQ : P * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hP, hQ, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  have hQP : Q * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hP, hQ, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  let Φ : Mat ≃ₗ[ℝ] Mat :=
    { toFun := fun b => P * b * Q
      invFun := fun b => Q * b * P
      map_add' := fun a b => by rw [mul_add, add_mul]
      map_smul' := fun r a => by simp
      left_inv := fun a => by
        change Q * (P * a * Q) * P = a
        rw [show Q * (P * a * Q) * P = (Q * P) * a * (Q * P) by simp only [mul_assoc], hQP]; simp
      right_inv := fun a => by
        change P * (Q * a * P) * Q = a
        rw [show P * (Q * a * P) * Q = (P * Q) * a * (P * Q) by simp only [mul_assoc], hPQ]; simp }
  let φ : Mat →ₙ+* Mat :=
    { toFun := Φ
      map_mul' := fun a b => by
        change P * (a * b) * Q = P * a * Q * (P * b * Q)
        rw [show P * a * Q * (P * b * Q) = P * a * (Q * P) * b * Q by simp only [mul_assoc], hQP]
        simp only [mul_assoc, one_mul]
      map_zero' := map_zero Φ
      map_add' := map_add Φ }
  have hcoe : (A.comap φ : Set Mat) = Φ ⁻¹' A := rfl
  have hdim : matDim (A.comap φ : Set Mat) = matDim (A : Set Mat) := by
    rw [hcoe, ← matDim_image_mat Φ, image_preimage_eq _ Φ.surjective]
  have hΦ : Continuous Φ := by change Continuous fun b => P * b * Q; fun_prop
  rw [← hdim] at h2 ⊢
  refine triangular_of_two_lt _ (hcoe ▸ hA.preimage hΦ) ?_ (fun b hb => ?_) h2
  · change P * 1 * Q ∈ A
    rwa [mul_one, hPQ]
  · have hb' : P * b * Q ∈ A := hb
    have e : b = Q * (P * b * Q) * P := (Φ.left_inv b).symm
    set a := P * b * Q
    have := h a hb'
    rw [e]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [hP, hQ]
    linear_combination (-(x ^ 2 + y ^ 2)⁻¹) * this

/-- **No hypothesis is used.** An analytic matrix ring of dimension above two has dimension three or
four. -/
theorem matDim_eq_three_or_four (A : NonUnitalSubring Mat) (hA : AnalyticSet (A : Set Mat))
    (h2 : 2 < matDim (A : Set Mat)) : matDim (A : Set Mat) = 3 ∨ matDim (A : Set Mat) = 4 := by
  have key : ∀ {t : ℝ≥0∞}, 2 < t → t ∈ spec → t = 3 ∨ t = 4 := by
    rintro t ht (⟨s, ⟨-, hs⟩, rfl⟩ | rfl | h)
    · have h3 : ENNReal.ofReal s ≤ 1 := ENNReal.ofReal_le_one.2 hs
      exact absurd (ht.trans_le h3) (by norm_num)
    · exact absurd ht (lt_irrefl _)
    · exact h
  rw [← matDim_adj] at h2 ⊢
  have hA' := analyticSet_adj hA
  rcases trichotomy (adj A) (one_mem_adj A) with ⟨x, y, hxy, h⟩ | h | ⟨J, hJ, h⟩
  · exact Or.inl (commonLine_of_two_lt _ hA' (one_mem_adj A) hxy h h2)
  · exact key h2 (fullCase _ hA' h)
  · exact key h2 (complexCase _ hA' hJ h)

/-- **Mauldin's problem above two, with no hypothesis.** The dimensions above two of Borel subrings
of the real two-by-two matrices are exactly `3` and `4`. -/
theorem borel_spectrum_above_two :
    {t : ℝ≥0∞ | 2 < t ∧ ∃ A : NonUnitalSubring Mat, MeasurableSet (A : Set Mat) ∧
      matDim (A : Set Mat) = t} = {3, 4} := by
  ext t
  constructor
  · rintro ⟨ht, A, hA, rfl⟩
    exact matDim_eq_three_or_four A hA.analyticSet ht
  · intro ht
    obtain ⟨A, hA, h⟩ := exists_subring_of_mem_spec (t := t) (Or.inr (Or.inr ht))
    refine ⟨?_, A.toNonUnitalSubring, hA, h⟩
    rcases ht with rfl | rfl <;> norm_num

/-- Problem 4.6 as posed: the dimensions above one are exactly `2`, `3` and `4`. -/
theorem mauldin_problem_4_6 (hODS : ODSTheorem) (α : ℝ≥0∞) (hα : 1 < α) :
    (∃ A : NonUnitalSubring Mat, MeasurableSet (A : Set Mat) ∧ matDim (A : Set Mat) = α) ↔
      α = 2 ∨ α = 3 ∨ α = 4 := by
  refine (Set.ext_iff.1 (borel_spectrum hODS) α).trans ⟨?_, Or.inr⟩
  rintro (⟨s, ⟨-, hs⟩, rfl⟩ | h)
  · exact absurd (ENNReal.ofReal_le_one.2 hs) hα.not_ge
  · exact h

end aboveTwo

/-! ### The kernels in `ODSTheorem` exist -/

section kernel

open Set MeasureTheory

/-- There is a kernel with the properties in `IsKernel`. -/
theorem exists_isKernel : ∃ P : ℝ → ℝ, IsKernel P := by
  set f : ℝ → ℝ := fun x => Real.smoothTransition (2 - 2 * x ^ 2) with hf
  have hs : ∀ n : ℕ∞, ContDiff ℝ n f := fun n =>
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hc : Continuous f := (hs 0).continuous
  have h0 : ∀ x, 0 ≤ f x := fun x => Real.smoothTransition.nonneg _
  have hsupp : ∀ x, 1 < |x| → f x = 0 := fun x hx => by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have := one_lt_sq_iff_one_lt_abs x |>.2 hx
    linarith
  have hone : ∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2), f x = 1 := fun x hx => by
    refine Real.smoothTransition.one_of_one_le ?_
    nlinarith [hx.1, hx.2]
  have hcs : HasCompactSupport f := HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1))
    fun x hx => hsupp x (by rw [mem_Icc, ← abs_le] at hx; exact not_le.1 hx)
  have hpos : 0 < ∫ x, f x := by
    refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs h0 (x := 0) ?_
    rw [hone 0 (by norm_num)]; exact one_ne_zero
  have hc0 := inv_pos.2 hpos
  refine ⟨fun x => (∫ x, f x)⁻¹ * f x, ?_, fun x => mul_nonneg hc0.le (h0 x), fun x => ?_, ?_,
    ⟨(∫ x, f x)⁻¹, hc0, fun x hx => ?_⟩, fun x hx => ?_, ?_⟩
  · exact contDiff_const.mul (hs ⊤)
  · simp [hf]
  · intro x hx y hy hxy
    refine mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone ?_) hc0.le
    have : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
    linarith
  · simp [hone x hx]
  · simp [hsupp x hx]
  · rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

end kernel

end MauldinMatrixSubrings
