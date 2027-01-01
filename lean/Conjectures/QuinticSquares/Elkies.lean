import Conjectures.QuinticSquares.Switch
import Conjectures.QuinticSquares.Theta
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.NhdsWithin

/-!
# Elkies' characterization of `ℤⁿ` in even rank

A positive definite unimodular lattice of rank `2m`, all of whose characteristic vectors have
squared length at least `2m`, has an orthonormal basis.
-/

namespace QuinticSquares

open Matrix Module
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

section Orthonormal

variable {M : Type*} [AddCommGroup M] {F : M →ₗ[ℤ] M →ₗ[ℤ] ℤ}

/-- Two vectors of squared length one are equal, opposite or orthogonal. -/
theorem IsUnimodularLattice.unit_trichotomy (hF : IsUnimodularLattice F) {u v : M}
    (hu : F u u = 1) (hv : F v v = 1) : F u v = 0 ∨ u = v ∨ u = -v := by
  have h1 : F (u - v) (u - v) = 2 - 2 * F u v := by
    simp only [map_sub, LinearMap.sub_apply, hu, hv, hF.symm v u]; ring
  have h2 : F (u + v) (u + v) = 2 + 2 * F u v := by
    simp only [map_add, LinearMap.add_apply, hu, hv, hF.symm v u]; ring
  by_cases e1 : u - v = 0
  · exact Or.inr (Or.inl (sub_eq_zero.1 e1))
  by_cases e2 : u + v = 0
  · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left e2))
  have p1 := hF.pos _ e1
  have p2 := hF.pos _ e2
  left; omega

/-- Among `2n` vectors of squared length one there are `n` pairwise orthogonal ones. -/
theorem IsUnimodularLattice.exists_orthonormal (hF : IsUnimodularLattice F) {T : Finset M}
    (hT : ∀ u ∈ T, F u u = 1) {n : ℕ} (hn : 2 * n ≤ T.card) :
    ∃ e : Fin n → M, ∀ i j, F (e i) (e j) = if i = j then 1 else 0 := by
  classical
  let Q : Finset M → Prop := fun R ↦ ∀ u ∈ R, ∀ v ∈ R, u ≠ v → F u v = 0
  let P := T.powerset.filter Q
  obtain ⟨R, hR, hmax⟩ := Finset.exists_max_image P Finset.card ⟨∅, by simp [P, Q]⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hR
  have hcov : T ⊆ R ∪ R.image Neg.neg := by
    intro u hu
    by_contra hcon
    rw [Finset.mem_union, not_or] at hcon
    have hort : ∀ v ∈ R, F u v = 0 := by
      intro v hv
      rcases hF.unit_trichotomy (hT u hu) (hT v (hR.1 hv)) with h | h | h
      · exact h
      · exact absurd (h ▸ hv) hcon.1
      · exact absurd (Finset.mem_image.2 ⟨v, hv, h.symm⟩) hcon.2
    have := hmax (insert u R) (by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hu hR.1, fun a ha b hb hab ↦ ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · rcases Finset.mem_insert.1 hb with rfl | hb
        · exact absurd rfl hab
        · exact hort b hb
      · rcases Finset.mem_insert.1 hb with h | hb
        · rw [h, hF.symm]; exact hort a ha
        · exact hR.2 a ha b hb hab)
    rw [Finset.card_insert_of_notMem hcon.1] at this
    omega
  have hcard : n ≤ R.card := by
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 : (R.image Neg.neg).card ≤ R.card := Finset.card_image_le
    omega
  let e : Fin n ↪ R := (Fin.castLEEmb hcard).trans R.equivFin.symm.toEmbedding
  refine ⟨fun i ↦ (e i : M), fun i j ↦ ?_⟩
  split_ifs with h
  · subst h; exact hT _ (hR.1 (e i).2)
  · exact hR.2 _ (e i).2 _ (e j).2 fun h' ↦ h (e.injective (Subtype.ext h'))

/-- An orthonormal family of full length is a basis. -/
theorem orthonormal_basis {n : ℕ} (b : Basis (Fin n) ℤ M) {e : Fin n → M}
    (he : ∀ i j, F (e i) (e j) = if i = j then 1 else 0) :
    ∃ b' : Basis (Fin n) ℤ M, ∀ i, b' i = e i := by
  have h1 : (b.toMatrix e)ᵀ * (Matrix.of fun i j ↦ F (b i) (b j)) * b.toMatrix e = 1 := by
    ext i j
    rw [Matrix.one_apply, ← he i j, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Basis.toMatrix_apply]
    conv_rhs => rw [← b.sum_repr (e i), ← b.sum_repr (e j)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have h2 : IsUnit (b.det e) := by
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans this)
  obtain ⟨li, sp⟩ := (b.is_basis_iff_det).2 h2
  exact ⟨Basis.mk li sp.ge, fun i ↦ by simp⟩

end Orthonormal

section Gram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Type*} [AddCommGroup M]
  {F : M →ₗ[ℤ] M →ₗ[ℤ] ℤ} (b : Basis ι ℤ M)

/-- The Gram matrix of a basis. -/
noncomputable def gram (F : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) (b : Basis ι ℤ M) : Matrix ι ι ℤ :=
  Matrix.of fun i j ↦ F (b i) (b j)

variable {b}

theorem gram_mulVec_dot (u v : ι → ℤ) :
    (gram F b *ᵥ u) ⬝ᵥ v = F (∑ i, v i • b i) (∑ i, u i • b i) := by
  simp only [gram, dotProduct, mulVec, Matrix.of_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

theorem gram_surj (hF : IsUnimodularLattice F) (m : ι → ℤ) : ∃ u, gram F b *ᵥ u = m := by
  obtain ⟨v, hv⟩ := hF.unimodular (b.constr ℤ m)
  refine ⟨fun i ↦ b.repr v i, ?_⟩
  ext i
  have h1 := gram_mulVec_dot (F := F) (b := b) (fun i ↦ b.repr v i) (Pi.single i 1)
  rw [dotProduct_single, mul_one, b.sum_repr] at h1
  rw [h1, hF.symm, hv]
  simp [Pi.single_apply]

theorem exists_gramData (hF : IsUnimodularLattice F) : ∃ S, GramData (gram F b) S := by
  have hpos : ((gram F b).map (Int.cast : ℤ → ℝ)).PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j
      simp [gram, hF.symm (b i) (b j)]
    · have hcl : IsClosed {x : ι → ℝ |
          0 ≤ star x ⬝ᵥ (((gram F b).map (Int.cast : ℤ → ℝ)) *ᵥ x)} := by
        refine isClosed_le continuous_const ?_
        simp only [star_trivial]
        exact Continuous.dotProduct continuous_id
          (Continuous.matrix_mulVec continuous_const continuous_id)
      have hd : DenseRange (Pi.map fun _ : ι ↦ ((↑) : ℚ → ℝ)) :=
        DenseRange.piMap fun _ ↦ Rat.denseRange_cast
      refine hd.induction_on (p := fun x ↦ 0 ≤ star x ⬝ᵥ
        (((gram F b).map (Int.cast : ℤ → ℝ)) *ᵥ x)) x hcl fun q ↦ ?_
      -- clear denominators
      let N : ℕ := ∏ i, (q i).den
      have hN : 0 < N := Finset.prod_pos fun i _ ↦ (q i).den_pos
      have hz : ∀ i, ∃ z : ℤ, (z : ℝ) = N * (q i : ℝ) := by
        intro i
        obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i ↦ (q i).den) (Finset.mem_univ i)
        refine ⟨k * (q i).num, ?_⟩
        have h1 : (N : ℝ) = (q i).den * k := by exact_mod_cast hk
        have h2 : ((q i).den : ℝ) * (q i : ℝ) = (q i).num := by exact_mod_cast (q i).den_mul_eq_num
        rw [h1]; push_cast; linear_combination (-(k : ℝ)) * h2
      choose z hz using hz
      have h3 : (0 : ℝ) ≤ ((gram F b *ᵥ z) ⬝ᵥ z : ℤ) := by
        rw [gram_mulVec_dot]
        by_cases h0 : ∑ i, z i • b i = 0
        · simp [h0]
        · exact_mod_cast (hF.pos _ h0).le
      have h4 : (((gram F b *ᵥ z) ⬝ᵥ z : ℤ) : ℝ) = (N : ℝ) ^ 2 *
          (star (Pi.map (fun _ : ι ↦ ((↑) : ℚ → ℝ)) q) ⬝ᵥ
          (((gram F b).map (Int.cast : ℤ → ℝ)) *ᵥ (Pi.map (fun _ : ι ↦ ((↑) : ℚ → ℝ)) q))) := by
        simp only [dotProduct, mulVec, star_trivial, Pi.map_apply, Matrix.map_apply]
        push_cast
        simp only [hz, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      rw [h4] at h3
      exact nonneg_of_mul_nonneg_right h3 (by positivity)
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hpos.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hS
  refine ⟨S, hS.symm, ?_, gram_surj hF⟩
  obtain ⟨V, hV⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1
    (fun m ↦ gram_surj (b := b) hF m)
  have hu : IsUnit (gram F b).det := by
    have := congrArg Matrix.det hV
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  have h1 : S.det * S.det = ((gram F b).det : ℝ) := by
    have := congrArg Matrix.det hS
    rw [Matrix.det_mul, Matrix.det_transpose] at this
    rw [← this]
    exact ((Int.castRingHom ℝ).map_det (gram F b)).symm
  have h2 : |S.det| * |S.det| = 1 := by
    rw [← abs_mul, h1]
    rcases Int.isUnit_iff.1 hu with h | h <;> simp [h]
  nlinarith [abs_nonneg S.det]

theorem exists_isCharacteristic (hF : IsUnimodularLattice F) (b : Basis ι ℤ M) :
    ∃ w, IsCharacteristic F w := by
  obtain ⟨w, hw⟩ := hF.unimodular (b.constr ℤ fun i ↦ F (b i) (b i))
  refine ⟨w, fun x ↦ ?_⟩
  have hx : x ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; rw [hw]; simp
  | zero => simp
  | add x y _ _ hx hy =>
    have : F w (x + y) - F (x + y) (x + y) =
        (F w x - F x x) + (F w y - F y y) - 2 * F x y := by
      simp only [map_add, LinearMap.add_apply, hF.symm y x]; ring
    rw [this]
    exact dvd_sub (dvd_add hx hy) (dvd_mul_right _ _)
  | smul a x _ hx =>
    have : F w (a • x) - F (a • x) (a • x) = a * (F w x - F x x) + F x x * (a - a * a) := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    rw [this]
    refine dvd_add (Dvd.dvd.mul_left hx _) (Dvd.dvd.mul_left ?_ _)
    have := Int.even_mul_pred_self a
    rw [show a - a * a = -(a * (a - 1)) by ring, dvd_neg]
    exact this.two_dvd

end Gram

/-- The number of vectors of squared length one, counted by a series. -/
theorem GramData.finite_unit {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℤ}
    {S : Matrix ι ι ℝ} (h : GramData G S) : {u : ι → ℤ | qz G u = 1}.Finite := by
  have h1 := (h.admissible_theta.summable 1 one_pos).tendsto_cofinite_zero
  have h2 := h1.eventually (gt_mem_nhds (Real.exp_pos (-1)))
  refine (Filter.eventually_cofinite.1 h2).subset fun u hu ↦ ?_
  have hu' : qz G u = 1 := hu
  simp [hu']

theorem tsum_unit {ι : Type*} (p : (ι → ℤ) → Prop) [DecidablePred p] (hp : {u | p u}.Finite) :
    (∑' u : ι → ℤ, if p u then (1 : ℂ) else 0) = hp.toFinset.card := by
  rw [tsum_eq_sum (s := hp.toFinset) fun u hu ↦ by simpa using hu]
  rw [Finset.sum_congr rfl fun u hu ↦ ite_eq_left (by simpa using hu)]
  simp

section Standard

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem gramData_one : GramData (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℝ) where
  root := by ext i j; simp [Matrix.one_apply, apply_ite]
  det := by simp
  surj m := ⟨m, one_mulVec m⟩

theorem qz_one (u : ι → ℤ) : qz 1 u = ∑ i, u i ^ 2 := by
  simp [qz, dotProduct, pow_two]

theorem isCharVec_one : IsCharVec (1 : Matrix ι ι ℤ) fun _ ↦ 1 := by
  intro u
  rw [qz_one, one_mulVec, dotProduct, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ ?_
  have := (Int.even_mul_pred_self (u i)).two_dvd
  rw [show u i * 1 - u i ^ 2 = -(u i * (u i - 1)) by ring, dvd_neg]
  exact this

theorem min_one (k : ι → ℤ) : (Fintype.card ι : ℤ) ≤ qz 1 ((fun _ ↦ 1) + 2 • k) := by
  rw [qz_one]
  have : ∀ i : ι, (1 : ℤ) ≤ ((fun _ ↦ 1) + 2 • k : ι → ℤ) i ^ 2 := by
    intro i
    simp only [Pi.add_apply, nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
    have : 1 + 2 * k i ≠ 0 := by omega
    have := sq_pos_of_ne_zero this
    omega
  calc (Fintype.card ι : ℤ) = ∑ _i : ι, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ this i

theorem card_unit_one (hp : {u : ι → ℤ | qz 1 u = 1}.Finite) :
    2 * Fintype.card ι ≤ hp.toFinset.card := by
  let f : ι × ℤˣ → ι → ℤ := fun p ↦ Pi.single p.1 (p.2 : ℤ)
  have hf : Function.Injective f := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    have h1 := congrFun h i
    simp only [f, Pi.single_eq_same] at h1
    by_cases hij : i = j
    · subst hij
      rw [Pi.single_eq_same] at h1
      rw [Units.ext h1]
    · rw [Pi.single_eq_of_ne hij] at h1
      exact absurd h1 s.ne_zero
  have : (Finset.univ.image f).card = 2 * Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_prod, mul_comm]
    congr 1
  rw [← this]
  refine Finset.card_le_card fun u hu ↦ ?_
  obtain ⟨⟨i, s⟩, _, rfl⟩ := Finset.mem_image.1 hu
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, qz_one, Finset.sum_eq_single i]
  · simp only [f, Pi.single_eq_same]
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  · intro j _ hj; simp [f, Pi.single_eq_of_ne hj]
  · simp

end Standard

/-- **Elkies' theorem in even rank.**  A positive definite unimodular lattice of rank `2m` has
an orthonormal basis, or it has a characteristic vector whose squared length is less than `2m` and
congruent to `2m` modulo eight. -/
theorem elkies {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {F : M →ₗ[ℤ] M →ₗ[ℤ] ℤ} (hF : IsUnimodularLattice F) {m : ℕ} (hm : finrank ℤ M = 2 * m) :
    (∃ b : Basis (Fin (2 * m)) ℤ M, ∀ i j, F (b i) (b j) = if i = j then 1 else 0) ∨
      ∃ w, IsCharacteristic F w ∧ F w w < 2 * m ∧ (8 : ℤ) ∣ F w w - 2 * m := by
  let b : Basis (Fin (2 * m)) ℤ M := (finBasisOfFinrankEq ℤ M hm)
  obtain ⟨S, hS⟩ := exists_gramData (b := b) hF
  obtain ⟨w, hw⟩ := exists_isCharacteristic hF b
  let c : Fin (2 * m) → ℤ := fun i ↦ b.repr w i
  have hcw : ∀ k : Fin (2 * m) → ℤ, ∑ i, (c + 2 • k) i • b i = w + (2 : ℤ) • ∑ i, k i • b i := by
    intro k
    have : w = ∑ i, c i • b i := (b.sum_repr w).symm
    conv_rhs => rw [this]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, ← add_smul]; simp
  have hc : IsCharVec (gram F b) c := by
    intro u
    rw [gram_mulVec_dot, qz, gram_mulVec_dot, b.sum_repr]
    exact hw _
  have hcard : Fintype.card (Fin (2 * m)) = 2 * m := Fintype.card_fin _
  by_cases hmin : ∀ k, (2 * m : ℤ) ≤ qz (gram F b) (c + 2 • k)
  · left
    have g1 : GramData (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ) 1 := gramData_one
    have h1 := tsum_indicator_eq hS g1 fun τ hτ ↦ theta_eq_theta hS g1 hcard hc
      isCharVec_one hmin (fun k ↦ by simpa using min_one k) hτ
    rw [tsum_unit _ hS.finite_unit, tsum_unit _ g1.finite_unit] at h1
    have h2 : hS.finite_unit.toFinset.card = g1.finite_unit.toFinset.card := by
      exact_mod_cast h1
    have h3 := card_unit_one g1.finite_unit
    rw [← h2, hcard] at h3
    let T : Finset M := hS.finite_unit.toFinset.map b.equivFun.symm.toEquiv.toEmbedding
    obtain ⟨e, he⟩ := hF.exists_orthonormal (T := T) (fun x hx ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hx
      have h4 : qz (gram F b) u = 1 := by simpa using hu
      rw [qz, gram_mulVec_dot] at h4
      simpa [Basis.equivFun_symm_apply] using h4) (n := 2 * m) (by rwa [Finset.card_map])
    obtain ⟨b', hb'⟩ := orthonormal_basis b he
    exact ⟨b', fun i j ↦ by rw [hb', hb', he]⟩
  · right
    push Not at hmin
    obtain ⟨k, hk⟩ := hmin
    have h1 := hS.norm_congr hcard hc k
    rw [qz, gram_mulVec_dot, hcw] at hk h1
    refine ⟨_, fun x ↦ ?_, hk, h1⟩
    have := hw x
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      add_sub_right_comm]
    exact dvd_add this (dvd_mul_right _ _)

/-- The case of rank ten: the exceptional characteristic vector has squared length two. -/
theorem dichotomy_ten (M : Type*) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (F : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) (hM : finrank ℤ M = 10) (hF : IsUnimodularLattice F) :
    (∃ b : Basis (Fin 10) ℤ M, ∀ i j, F (b i) (b j) = if i = j then 1 else 0) ∨
      ∃ w, IsCharacteristic F w ∧ F w w = 2 := by
  rcases elkies hF (m := 5) hM with h | ⟨w, h1, h2, h3⟩
  · exact Or.inl h
  · refine Or.inr ⟨w, h1, ?_⟩
    have : 0 ≤ F w w := by
      by_cases h0 : w = 0
      · simp [h0]
      · exact (hF.pos w h0).le
    push_cast at h2 h3
    omega

end QuinticSquares
