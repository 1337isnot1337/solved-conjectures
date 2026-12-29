import Conjectures.BukhGraphMultiplicity.Defs
import Conjectures.BukhGraphMultiplicity.Companion
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Sort

/-!
# Conjugate eigenvalues have equal multiplicity
-/

namespace BukhGraphMultiplicity

open Matrix Polynomial

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The eigenspace dimension of a real symmetric matrix is the multiplicity as a root of the
characteristic polynomial. -/
theorem mult_eq_rootMultiplicity {A : Matrix n n ℝ} (hA : A.IsSymm) (μ : ℝ) :
    mult A μ = A.charpoly.rootMultiplicity μ := by
  have hkey : ∀ x : n → ℝ, (toLin' A - μ • 1) ((toLin' A - μ • 1) x) = 0 →
      (toLin' A - μ • 1) x = 0 := fun x hx => by
    have hB : ∀ y, (toLin' A - μ • 1) y = (A - μ • 1) *ᵥ y := fun y => by
      simp [sub_mulVec, smul_mulVec]
    have hs : (A - μ • (1 : Matrix n n ℝ)).IsSymm := by
      unfold Matrix.IsSymm
      rw [transpose_sub, transpose_smul, transpose_one, hA.eq]
    rw [hB, hB] at hx
    rw [hB]
    refine dotProduct_self_eq_zero.1 ?_
    rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, hx, zero_dotProduct]
  have hpow : ∀ (k : ℕ) (x : n → ℝ), ((toLin' A - μ • 1) ^ k) x = 0 → (toLin' A - μ • 1) x = 0 := by
    intro k
    induction k with
    | zero => intro x hx; have : x = 0 := by simpa using hx
              rw [this, map_zero]
    | succ k ih =>
      intro x hx
      rw [pow_succ] at hx
      exact hkey x (ih _ hx)
  have h1 : Module.End.maxGenEigenspace (toLin' A) μ = Module.End.eigenspace (toLin' A) μ := by
    refine le_antisymm (fun x hx => ?_) (Module.End.genEigenspace_le_maximal _ μ 1)
    obtain ⟨k, hk⟩ := Module.End.mem_maxGenEigenspace _ _ _ |>.1 hx
    rw [Module.End.mem_eigenspace_iff]
    have := hpow k x hk
    simpa [sub_eq_zero] using this
  rw [mult, ← h1, LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin']

/-- The integer minimal polynomial of a totally real algebraic integer has as many distinct real
roots as its degree. -/
theorem TotallyRealInt.exists_realRoots {μ : ℝ} (h : TotallyRealInt μ) :
    ∃ (e : ℕ) (r : Fin (e + 1) → ℝ), deg μ = e + 1 ∧ StrictMono r ∧
      RealRoots (minpoly ℤ μ) e r ∧ (∀ z : ℝ, aeval z (minpoly ℤ μ) = 0 ↔ ∃ j, r j = z) ∧
      ∃ j, r j = μ := by
  obtain ⟨hint, hreal⟩ := h
  set f := minpoly ℤ μ
  have hf : minpoly ℚ μ = f.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hmon : f.Monic := minpoly.monic hint
  have hintQ : IsIntegral ℚ μ := hint.tower_top
  have hdeg : deg μ = f.natDegree := by rw [deg, hf, hmon.natDegree_map]
  have hsep : (minpoly ℚ μ).Separable := (minpoly.irreducible hintQ).separable
  have hpos : 0 < deg μ := minpoly.natDegree_pos hintQ
  have hroot : ∀ z : ℂ, z ∈ (minpoly ℚ μ).rootSet ℂ ↔ aeval z (minpoly ℚ μ) = 0 := fun z =>
    (mem_rootSet_of_ne (minpoly.ne_zero hintQ))
  have hre : ∀ z : ℂ, aeval z (minpoly ℚ μ) = 0 → ((z.re : ℝ) : ℂ) = z := fun z hz =>
    Complex.ext rfl (by simp [hreal z hz])
  let R : Finset ℝ := ((minpoly ℚ μ).rootSet ℂ).toFinset.image Complex.re
  have hR : R.card = deg μ := by
    rw [Finset.card_image_of_injOn, Set.toFinset_card]
    · exact card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
    · intro a ha b hb hab
      rw [Finset.mem_coe, Set.mem_toFinset, hroot] at ha hb
      rw [← hre a ha, ← hre b hb]; exact congrArg _ hab
  have hcast : ∀ z : ℝ, aeval z f = 0 ↔ aeval (z : ℂ) (minpoly ℚ μ) = 0 := fun z => by
    rw [hf, aeval_map_algebraMap]
    have : aeval (z : ℂ) f = ((aeval z f : ℝ) : ℂ) := aeval_algebraMap_apply ℂ z f
    rw [this]; exact Complex.ofReal_eq_zero.symm
  have hmem : ∀ z : ℝ, z ∈ R ↔ aeval z f = 0 := fun z => by
    rw [hcast, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [Set.mem_toFinset, hroot] at hw
      rwa [hre w hw]
    · exact fun hz => ⟨z, by rwa [Set.mem_toFinset, hroot], rfl⟩
  obtain ⟨e, he⟩ : ∃ e, deg μ = e + 1 := ⟨deg μ - 1, by omega⟩
  let r := R.orderEmbOfFin (hR.trans he)
  have hr : ∀ z : ℝ, aeval z f = 0 ↔ ∃ j, r j = z := fun z => by
    rw [← hmem, ← Finset.mem_coe, ← Finset.range_orderEmbOfFin R (hR.trans he)]; rfl
  exact ⟨e, r, he, r.strictMono, ⟨hmon, hdeg ▸ he, r.injective, fun j => (hr _).2 ⟨j, rfl⟩⟩, hr,
    (hr μ).1 (minpoly.aeval ℤ μ)⟩

/-- If a real root `z` of the irreducible polynomial `g` has multiplicity at least `k` as a root of
the rational polynomial `χ`, then `g ^ k` divides `χ`. -/
theorem pow_dvd_of_rootMultiplicity {g : ℚ[X]} (hg : Irreducible g) {z : ℝ} (hz : aeval z g = 0)
    (k : ℕ) : ∀ χ : ℚ[X], χ ≠ 0 → k ≤ (χ.map (algebraMap ℚ ℝ)).rootMultiplicity z → g ^ k ∣ χ := by
  have hinj := (algebraMap ℚ ℝ).injective
  have hg1 : (g.map (algebraMap ℚ ℝ)).rootMultiplicity z ≤ 1 :=
    rootMultiplicity_le_one_of_separable hg.separable.map z
  induction k with
  | zero => intro χ _ _; simp
  | succ k ih =>
    intro χ hχ h
    have hχ' : χ.map (algebraMap ℚ ℝ) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hχ
    have h0 : 0 < (χ.map (algebraMap ℚ ℝ)).rootMultiplicity z := lt_of_lt_of_le k.succ_pos h
    have hzχ : aeval z χ = 0 := by
      have := (rootMultiplicity_pos hχ').1 h0
      rwa [IsRoot.def, eval_map_algebraMap] at this
    obtain ⟨q, rfl⟩ : g ∣ χ := by
      have h1 := minpoly.dvd ℚ z hz
      have h2 := (hg.dvd_iff.1 h1).resolve_left (minpoly.not_isUnit ℚ z)
      exact h2.dvd.trans (minpoly.dvd ℚ z hzχ)
    have hq : q ≠ 0 := right_ne_zero_of_mul hχ
    rw [Polynomial.map_mul] at h hχ'
    rw [rootMultiplicity_mul hχ'] at h
    rw [pow_succ']
    exact mul_dvd_mul_left g (ih q hq (by omega))


/-- The rational characteristic polynomial of an integer matrix. -/
theorem charpoly_cast (H : Matrix n n ℤ) :
    (H.map (Int.cast : ℤ → ℝ)).charpoly = ((H.map (Int.cast : ℤ → ℚ)).charpoly).map
      (algebraMap ℚ ℝ) := by
  rw [← Matrix.charpoly_map]
  congr 1

theorem isSymm_cast {n : Type*} {H : Matrix n n ℤ} (hH : H.IsSymm) : (H.map (Int.cast : ℤ → ℝ)).IsSymm :=
  hH.map _

theorem minpoly_pow_dvd {H : Matrix n n ℤ} (hH : H.IsSymm) {μ : ℝ} (hμ : IsIntegral ℚ μ) :
    minpoly ℚ μ ^ mult (H.map (Int.cast : ℤ → ℝ)) μ ∣ (H.map (Int.cast : ℤ → ℚ)).charpoly := by
  refine pow_dvd_of_rootMultiplicity (minpoly.irreducible hμ) (minpoly.aeval ℚ μ) _ _
    (Matrix.charpoly_monic _).ne_zero ?_
  rw [mult_eq_rootMultiplicity (isSymm_cast hH), charpoly_cast]

/-- In a symmetric integer matrix every conjugate occurs at least as often. -/
theorem mult_le_mult_conj {H : Matrix n n ℤ} (hH : H.IsSymm) {μ z : ℝ} (hμ : IsIntegral ℚ μ)
    (hz : aeval z (minpoly ℚ μ) = 0) :
    mult (H.map (Int.cast : ℤ → ℝ)) μ ≤ mult (H.map (Int.cast : ℤ → ℝ)) z := by
  rw [mult_eq_rootMultiplicity (isSymm_cast hH) z,
    le_rootMultiplicity_iff (Matrix.charpoly_monic _).ne_zero, charpoly_cast]
  have h := Polynomial.map_dvd (algebraMap ℚ ℝ) (minpoly_pow_dvd hH hμ)
  rw [Polynomial.map_pow] at h
  refine (pow_dvd_pow_of_dvd ?_ _).trans h
  rw [dvd_iff_isRoot, IsRoot.def, eval_map_algebraMap, hz]

/-- In a symmetric integer matrix all real conjugates have the same multiplicity. -/
theorem mult_conj {H : Matrix n n ℤ} (hH : H.IsSymm) {μ z : ℝ} (hμ : IsIntegral ℚ μ)
    (hz : aeval z (minpoly ℚ μ) = 0) :
    mult (H.map (Int.cast : ℤ → ℝ)) z = mult (H.map (Int.cast : ℤ → ℝ)) μ := by
  have hzi : IsIntegral ℚ z := ⟨minpoly ℚ μ, minpoly.monic hμ, by rwa [← aeval_def]⟩
  have h1 : minpoly ℚ z = minpoly ℚ μ :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hμ) hz (minpoly.monic hμ)).symm
  exact le_antisymm (mult_le_mult_conj hH hzi (by rw [h1]; exact minpoly.aeval ℚ μ))
    (mult_le_mult_conj hH hμ hz)

/-- The degree bound for multiplicities in symmetric integer matrices. -/
theorem deg_mul_mult_le {H : Matrix n n ℤ} (hH : H.IsSymm) {μ : ℝ} (hμ : IsIntegral ℚ μ) :
    deg μ * mult (H.map (Int.cast : ℤ → ℝ)) μ ≤ Fintype.card n := by
  have h := natDegree_le_of_dvd (minpoly_pow_dvd hH hμ) (Matrix.charpoly_monic _).ne_zero
  rw [natDegree_pow, Matrix.charpoly_natDegree_eq_dim] at h
  rw [mul_comm]; exact h

/-- If the degree bound is attained, all eigenvalues are conjugates. -/
theorem aeval_eq_zero_of_deg_mul_mult_eq {H : Matrix n n ℤ} (hH : H.IsSymm) {μ : ℝ}
    (hμ : IsIntegral ℚ μ) (h : deg μ * mult (H.map (Int.cast : ℤ → ℝ)) μ = Fintype.card n)
    {z : ℝ} (hz : 0 < mult (H.map (Int.cast : ℤ → ℝ)) z) : aeval z (minpoly ℚ μ) = 0 := by
  have h1 : minpoly ℚ μ ^ mult (H.map (Int.cast : ℤ → ℝ)) μ =
      (H.map (Int.cast : ℤ → ℚ)).charpoly := by
    refine (eq_of_monic_of_dvd_of_natDegree_le ((minpoly.monic hμ).pow _) (Matrix.charpoly_monic _)
      (minpoly_pow_dvd hH hμ) ?_).symm
    rw [natDegree_pow, Matrix.charpoly_natDegree_eq_dim, mul_comm]; exact h.ge
  rw [mult_eq_rootMultiplicity (isSymm_cast hH), charpoly_cast, ← h1,
    rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).2
      (pow_ne_zero _ (minpoly.ne_zero hμ))), IsRoot.def, eval_map_algebraMap, map_pow] at hz
  exact eq_zero_of_pow_eq_zero hz

open Classical in
theorem graphMult_eq_int {V : Type*} [Fintype V] (G : SimpleGraph V) (μ : ℝ) :
    graphMult G μ = mult ((G.adjMatrix ℤ).map (Int.cast : ℤ → ℝ)) μ := by
  unfold graphMult
  congr 1
  ext i j; simp [SimpleGraph.adjMatrix_apply]

/-- The upper bound `E_s(n, μ) ≤ n / d`. -/
theorem deg_mul_Es_le {μ : ℝ} (hμ : IsIntegral ℚ μ) (n : ℕ) : deg μ * Es n μ ≤ n := by
  classical
  obtain ⟨G, hG⟩ := exists_graph_Es n μ
  rw [← hG, graphMult_eq_int]
  refine (deg_mul_mult_le (G.isSymm_adjMatrix (α := ℤ)) hμ).trans ?_
  simp

end BukhGraphMultiplicity
