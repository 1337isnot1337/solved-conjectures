import Conjectures.PachSelectionConstant.Gurvits
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Forster's theorem and balanced weights

`exists_position` is the theorem of Forster (a case of Barthe's theorem) that is used in Section 2
of the written proof: vectors in general position have a linear image whose normalized vectors form
a tight frame.  It is proved by minimizing `det (∑ e^(y a) x a (x a)ᵀ)` on the hyperplane
`∑ y a = 0`.  `exists_weights` combines it with inequality (2) and expresses the result with
positive weights instead of a linear map.
-/

namespace PachSelectionConstant

open Matrix Finset
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] {D : ℕ}

theorem vecMulVec_eq_col_row (x : Fin D → ℝ) (c : ℝ) :
    c • vecMulVec x x = replicateCol Unit (c • x) * replicateRow Unit x := by
  ext a b
  simp [vecMulVec_apply, mul_apply, mul_assoc]

theorem det_add_rankOne {P : Matrix (Fin D) (Fin D) ℝ} (hP : P.PosDef) (c : ℝ) (x : Fin D → ℝ) :
    (P + c • vecMulVec x x).det = P.det * (1 + c * (x ⬝ᵥ (P⁻¹ *ᵥ x))) := by
  rw [vecMulVec_eq_col_row, det_add_replicateCol_mul_replicateRow (ι := Unit) hP.det_pos.ne'.isUnit,
    det_unique (n := Unit)]
  congr 1
  rw [Matrix.add_apply, one_apply_eq, Matrix.mul_assoc]
  congr 1
  simp only [mul_apply, replicateRow_apply, replicateCol_apply, dotProduct, mulVec, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem posSemidef_rankOne {c : ℝ} (hc : 0 ≤ c) (x : Fin D → ℝ) :
    (c • vecMulVec x x).PosSemidef := by
  have := posSemidef_vecMulVec_self_star x
  rw [star_trivial] at this
  exact this.smul hc

theorem det_mono_sum {α : Type*} (s : Finset α) {P : Matrix (Fin D) (Fin D) ℝ} (hP : P.PosDef)
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (x : α → Fin D → ℝ) :
    (P + ∑ a ∈ s, w a • vecMulVec (x a) (x a)).PosDef ∧
      P.det ≤ (P + ∑ a ∈ s, w a • vecMulVec (x a) (x a)).det := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hP
  | insert a s ha ih =>
    have e : P + ∑ b ∈ insert a s, w b • vecMulVec (x b) (x b) =
        (P + ∑ b ∈ s, w b • vecMulVec (x b) (x b)) + w a • vecMulVec (x a) (x a) := by
      rw [Finset.sum_insert ha]; abel
    rw [e]
    refine ⟨ih.1.add_posSemidef (posSemidef_rankOne (hw a) _), ih.2.trans ?_⟩
    rw [det_add_rankOne ih.1]
    refine le_mul_of_one_le_right ih.1.det_pos.le ?_
    have := ih.1.inv.posSemidef.dotProduct_mulVec_nonneg (x a)
    rw [star_trivial] at this
    have := mul_nonneg (hw a) this
    linarith

/-- The matrix `∑ e^(y a) x a (x a)ᵀ`. -/
noncomputable def frame (x : ι → Fin D → ℝ) (y : ι → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  ∑ a, Real.exp (y a) • vecMulVec (x a) (x a)

theorem frame_bound (x : ι → Fin D → ℝ) (y : ι → ℝ) (f : Fin D → ι) (hf : Function.Injective f)
    (hd : (Matrix.of fun j => x (f j)).det ≠ 0) :
    (frame x y).PosDef ∧
      Real.exp (∑ j, y (f j)) * (Matrix.of fun j => x (f j)).det ^ 2 ≤ (frame x y).det := by
  classical
  set B : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun j => x (f j) with hB
  set E : Matrix (Fin D) (Fin D) ℝ := diagonal fun j => Real.exp (y (f j)) with hE
  have hBu : IsUnit B := (isUnit_iff_isUnit_det _).2 hd.isUnit
  have hP : (Bᵀ * E * B).PosDef := by
    have hEp : E.PosDef := PosDef.diagonal fun j => Real.exp_pos _
    have := hEp.conjTranspose_mul_mul_same (B := B) (mulVec_injective_of_isUnit hBu)
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have e1 : Bᵀ * E * B = ∑ j, Real.exp (y (f j)) • vecMulVec (x (f j)) (x (f j)) := by
    ext a b
    rw [mul_apply]
    simp only [hE, mul_diagonal, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul, hB, transpose_apply, of_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : frame x y = Bᵀ * E * B +
      ∑ a ∈ univ \ univ.image f, Real.exp (y a) • vecMulVec (x a) (x a) := by
    rw [e1, frame, ← Finset.sum_sdiff (Finset.subset_univ (univ.image f)),
      Finset.sum_image fun a _ b _ h => hf h, add_comm]
  have h := det_mono_sum (univ \ univ.image f) hP (fun a => Real.exp (y a))
    (fun a => (Real.exp_pos _).le) x
  rw [← e2] at h
  refine ⟨h.1, le_trans (le_of_eq ?_) h.2⟩
  rw [det_mul, det_mul, det_transpose, hE, det_diagonal, Real.exp_sum]
  ring

/-- If the entries of `y` sum to zero and all `D`-element sums are at most `C`, then `y` is
bounded above. -/
theorem le_of_sums_le {y : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) (hcard : D < Fintype.card ι)
    (h0 : ∑ a, y a = 0) (h : ∀ s : Finset ι, s.card = D → ∑ a ∈ s, y a ≤ C) (x : ι) :
    y x ≤ D * C := by
  classical
  obtain ⟨s0, hxs0, hs0⟩ := Finset.exists_superset_card_eq (s := {x}) (n := D) (by simpa) hcard.le
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image
    ((univ : Finset ι).powersetCard D |>.filter fun s => x ∈ s) (fun s => ∑ a ∈ s, y a)
    ⟨s0, by simpa [hs0] using hxs0⟩
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hs hmax
  obtain ⟨hsD, hxs⟩ := hs
  have hne : (sᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl]; omega
  obtain ⟨z, hz, hzmax⟩ := Finset.exists_max_image sᶜ y hne
  have hzs : z ∉ s := Finset.mem_compl.1 hz
  have h1 := h s hsD
  have h2 : ∑ a ∈ s, y a + ∑ a ∈ sᶜ, y a = 0 := by rw [Finset.sum_add_sum_compl, h0]
  have h3 : ∑ a ∈ sᶜ, y a ≤ (sᶜ).card * y z := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hzmax
  have h4 : -C ≤ y z := by
    by_contra hc
    push Not at hc
    have h5 : (1 : ℝ) ≤ (sᶜ).card := by exact_mod_cast hne.card_pos
    nlinarith
  have h6 : ∀ w ∈ s.erase x, -C ≤ y w := by
    intro w hw
    obtain ⟨hwx, hws⟩ := Finset.mem_erase.1 hw
    refine h4.trans ?_
    have hz' : z ∉ s.erase w := fun h => hzs (Finset.mem_of_mem_erase h)
    have := hmax (insert z (s.erase w)) ⟨by
      rw [Finset.card_insert_of_notMem hz', Finset.card_erase_of_mem hws]; omega,
      Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hwx.symm, hxs⟩)⟩
    rw [Finset.sum_insert hz', ← Finset.add_sum_erase _ _ hws] at this
    linarith
  have h7 : ((D : ℝ) - 1) * (-C) ≤ ∑ a ∈ s.erase x, y a := by
    have := Finset.card_nsmul_le_sum _ _ _ h6
    rw [Finset.card_erase_of_mem hxs, hsD, nsmul_eq_mul, Nat.cast_sub hD] at this
    simpa using this
  rw [← Finset.add_sum_erase _ _ hxs] at h1
  linarith

theorem continuous_frame_det (x : ι → Fin D → ℝ) : Continuous fun y => (frame x y).det := by
  unfold frame
  fun_prop

/-- The minimum of `det (frame x y)` on the hyperplane `∑ y a = 0` is attained. -/
theorem exists_min_frame (x : ι → Fin D → ℝ) (hD : 1 ≤ D) (hcard : D < Fintype.card ι)
    (hgp : ∀ f : Fin D → ι, Function.Injective f → (Matrix.of fun j => x (f j)).det ≠ 0) :
    ∃ y0 : ι → ℝ, ∑ a, y0 a = 0 ∧
      ∀ y : ι → ℝ, ∑ a, y a = 0 → (frame x y0).det ≤ (frame x y).det := by
  classical
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ f : Fin D → ι, Function.Injective f →
      δ ≤ (Matrix.of fun j => x (f j)).det ^ 2 := by
    have hfin : ((univ : Finset (Fin D → ι)).filter Function.Injective).Nonempty := by
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin D) (β := ι)
        (by simpa using hcard.le)
      exact ⟨e, by simpa using e.injective⟩
    obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image _
      (fun f : Fin D → ι => (Matrix.of fun j => x (f j)).det ^ 2) hfin
    refine ⟨_, by
      have := hgp f (mem_filter.1 hf).2
      positivity, fun g hg => hmin g ?_⟩
    exact mem_filter.2 ⟨mem_univ _, hg⟩
  set g0 := (frame x 0).det with hg0
  set C := max (Real.log (g0 / δ)) 0 with hCdef
  have hC : 0 ≤ C := le_max_right _ _
  have hN : (0 : ℝ) ≤ Fintype.card ι := by positivity
  have hDC : 0 ≤ (D : ℝ) * C := by positivity
  set R : ℝ := (Fintype.card ι) * (D * C) + D * C with hR
  have hbound : ∀ y : ι → ℝ, ∑ a, y a = 0 → (frame x y).det ≤ g0 →
      y ∈ Set.Icc (fun _ => -R) (fun _ => R) := by
    intro y hy hle
    have h1 : ∀ s : Finset ι, s.card = D → ∑ a ∈ s, y a ≤ C := by
      intro s hs
      let e : Fin D ≃ s := (s.equivFinOfCardEq hs).symm
      have hinj : Function.Injective fun j => (e j : ι) :=
        Subtype.val_injective.comp e.injective
      have h2 := (frame_bound x y _ hinj (hgp _ hinj)).2.trans hle
      have h3 : ∑ j, y (e j) = ∑ a ∈ s, y a := by
        rw [Equiv.sum_comp e fun a : s => y a, Finset.sum_coe_sort s y]
      rw [h3] at h2
      have h4 : Real.exp (∑ a ∈ s, y a) ≤ g0 / δ := by
        rw [le_div_iff₀ hδ0]
        exact (mul_le_mul_of_nonneg_left (hδ _ hinj) (Real.exp_pos _).le).trans h2
      refine le_trans ?_ (le_max_left _ _)
      rw [← Real.log_exp (∑ a ∈ s, y a)]
      exact Real.log_le_log (Real.exp_pos _) h4
    have h5 := le_of_sums_le hC hD hcard hy h1
    have h6 : ∀ a, -R ≤ y a := by
      intro a
      have h7 : ∑ b ∈ univ.erase a, y b ≤ Fintype.card ι * (D * C) := by
        refine (Finset.sum_le_card_nsmul _ _ _ fun b _ => h5 b).trans ?_
        rw [nsmul_eq_mul]
        gcongr
        exact Finset.card_le_univ _
      rw [← Finset.add_sum_erase _ _ (mem_univ a)] at hy
      linarith
    exact ⟨h6, fun a => (h5 a).trans (by rw [hR]; nlinarith)⟩
  have hK : IsCompact (Set.Icc (fun _ : ι => -R) (fun _ => R) ∩ {y | ∑ a, y a = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨y0, ⟨-, hy0⟩, hmin⟩ := hK.exists_isMinOn
    ⟨0, hbound 0 (by simp) le_rfl, by simp⟩ (continuous_frame_det x).continuousOn
  refine ⟨y0, hy0, fun y hy => ?_⟩
  rcases le_or_gt (frame x y).det g0 with h | h
  · exact hmin ⟨hbound y hy h, hy⟩
  · exact (hmin ⟨hbound 0 (by simp) le_rfl, by simp⟩).trans h.le

theorem frame_add_const (x : ι → Fin D → ℝ) (y : ι → ℝ) (c : ℝ) :
    (frame x fun a => y a + c).det = Real.exp (D * c) * (frame x y).det := by
  have : frame x (fun a => y a + c) = Real.exp c • frame x y := by
    simp only [frame, Finset.smul_sum, smul_smul, Real.exp_add, mul_comm]
  rw [this, det_smul, Fintype.card_fin, ← Real.exp_nat_mul]

/-- The stationarity condition: all leverage scores of the optimal frame are equal. -/
theorem exists_position (x : ι → Fin D → ℝ) (hD : 1 ≤ D) (hcard : D < Fintype.card ι)
    (hgp : ∀ f : Fin D → ι, Function.Injective f → (Matrix.of fun j => x (f j)).det ≠ 0) :
    ∃ y : ι → ℝ, (frame x y).PosDef ∧
      ∀ a, Real.exp (y a) * (x a ⬝ᵥ ((frame x y)⁻¹ *ᵥ x a)) = D / Fintype.card ι := by
  classical
  obtain ⟨y0, hy0, hmin⟩ := exists_min_frame x hD hcard hgp
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin D) (β := ι)
    (by simpa using hcard.le)
  have hP := (frame_bound x y0 e e.injective (hgp e e.injective)).1
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  refine ⟨y0, hP, fun a => ?_⟩
  set b : ℝ := D / Fintype.card ι with hb
  set l := Real.exp (y0 a) * (x a ⬝ᵥ ((frame x y0)⁻¹ *ᵥ x a)) with hl
  let φ : ℝ → ℝ := fun s => (1 + l * (Real.exp s - 1)) * Real.exp (-(b * s))
  have h1 : ∀ s, φ 0 ≤ φ s := by
    intro s
    have h2 := hmin (fun c => (y0 + Pi.single a s : ι → ℝ) c + -(s / Fintype.card ι)) (by
      rw [Finset.sum_add_distrib]
      simp only [Pi.add_apply, Finset.sum_add_distrib, hy0, Finset.sum_pi_single', mem_univ,
        ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
      simp)
    rw [frame_add_const] at h2
    have h3 : frame x (y0 + Pi.single a s) =
        frame x y0 + (Real.exp (y0 a) * (Real.exp s - 1)) • vecMulVec (x a) (x a) := by
      rw [frame, frame, ← Finset.add_sum_erase _ _ (mem_univ a),
        ← Finset.add_sum_erase _ (fun a => Real.exp (y0 a) • vecMulVec (x a) (x a)) (mem_univ a)]
      have h4 : ∀ c ∈ univ.erase a,
          Real.exp ((y0 + Pi.single a s : ι → ℝ) c) • vecMulVec (x c) (x c) =
          Real.exp (y0 c) • vecMulVec (x c) (x c) := by
        intro c hc
        rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hc), add_zero]
      rw [Finset.sum_congr rfl h4, Pi.add_apply, Pi.single_eq_same, Real.exp_add, mul_sub, sub_smul,
        mul_one]
      abel
    rw [h3, det_add_rankOne hP] at h2
    have h5 : (D : ℝ) * -(s / Fintype.card ι) = -(b * s) := by rw [hb]; ring
    rw [h5] at h2
    have h6 : (frame x y0).det * 1 ≤ (frame x y0).det * φ s := by
      rw [mul_one]
      refine h2.trans (le_of_eq ?_)
      simp only [φ, hl]
      ring
    have h7 := le_of_mul_le_mul_left h6 hP.det_pos
    simpa [φ] using h7
  have h8 : HasDerivAt φ (l - b) 0 := by
    have h9 : HasDerivAt (fun s : ℝ => 1 + l * (Real.exp s - 1)) (l * Real.exp 0) 0 :=
      (((Real.hasDerivAt_exp 0).sub_const 1).const_mul l).const_add 1
    have h10 : HasDerivAt (fun s : ℝ => Real.exp (-(b * s))) (Real.exp (-(b * 0)) * -(b * 1)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul b).neg).exp
    refine (h9.mul h10).congr_deriv ?_
    simp
    ring
  have := IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall h1) h8
  linarith

/-- Positive weights that put `D` families of `n` vectors into balanced position: every transversal
has determinant at most `1` in absolute value, and the mean of the squared determinants is at least
`e^(-D)`. -/
theorem exists_weights {n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n) (x : Fin D → Fin n → Fin D → ℝ)
    (hgp : ∀ f : Fin D → Fin D × Fin n, Function.Injective f →
      (Matrix.of fun j => x (f j).1 (f j).2).det ≠ 0) :
    ∃ τ : Fin D → Fin n → ℝ, (∀ i k, 0 < τ i k) ∧
      (∀ g : Fin D → Fin n, |(Matrix.of fun i => τ i (g i) • x i (g i)).det| ≤ 1) ∧
      Real.exp (-D) * (n : ℝ) ^ D ≤
        ∑ g : Fin D → Fin n, (Matrix.of fun i => τ i (g i) • x i (g i)).det ^ 2 := by
  classical
  have hn0 : (0 : ℝ) < n := by positivity
  have hD0 : (0 : ℝ) < D := by positivity
  obtain ⟨y, hP, hy⟩ := exists_position (fun q : Fin D × Fin n => x q.1 q.2) (by omega)
    (by simp; nlinarith) hgp
  set M := frame (fun q : Fin D × Fin n => x q.1 q.2) y with hM
  obtain ⟨T, hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hP.inv.posSemidef.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hT
  have hTM : T * (M * Tᵀ) = 1 := by
    refine mul_eq_one_comm.1 ?_
    rw [Matrix.mul_assoc, ← hT]
    exact mul_nonsing_inv _ hP.det_pos.ne'.isUnit
  have hdetT : 0 < |T.det| := by
    rw [abs_pos]
    intro h0
    have := congrArg det hTM
    rw [det_mul, h0, zero_mul, det_one] at this
    exact zero_ne_one this
  let r : Fin D → Fin n → ℝ := fun i k => √(n * Real.exp (y (i, k)))
  have hr : ∀ i k, 0 < r i k := fun i k => Real.sqrt_pos.2 (by positivity)
  have hr2 : ∀ i k, r i k * r i k = n * Real.exp (y (i, k)) := fun i k =>
    Real.mul_self_sqrt (by positivity)
  let u : Fin D → Fin n → Fin D → ℝ := fun i k => r i k • (T *ᵥ x i k)
  have hunit : ∀ i k, u i k ⬝ᵥ u i k = 1 := by
    intro i k
    have h1 := hy (i, k)
    simp only [Fintype.card_prod, Fintype.card_fin] at h1
    rw [hT, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h1
    simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, hr2, mul_assoc, h1]
    push_cast
    field_simp
  have hsum : ∑ i, ∑ k, vecMulVec (u i k) (u i k) = (n : ℝ) • (1 : Matrix (Fin D) (Fin D) ℝ) := by
    have h1 : ∀ i k, vecMulVec (u i k) (u i k) =
        (n : ℝ) • (T * (Real.exp (y (i, k)) • vecMulVec (x i k) (x i k)) * Tᵀ) := by
      intro i k
      simp only [u]
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, vecMul_transpose,
        smul_vecMulVec, vecMulVec_smul, smul_smul, smul_smul, hr2]
    simp_rw [h1, ← Finset.smul_sum]
    congr 1
    rw [← hTM, hM, frame, Fintype.sum_prod_type]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  let c : ℝ := |T.det| ^ (1 / D : ℝ)
  have hc : c ^ D = |T.det| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hD0.ne',
      Real.rpow_one]
  have hdet : ∀ g : Fin D → Fin n, (Matrix.of fun i => (c * r i (g i)) • x i (g i)).det ^ 2 =
      (Matrix.of fun i => u i (g i)).det ^ 2 := by
    intro g
    have e1 : (Matrix.of fun i => (c * r i (g i)) • x i (g i)) =
        diagonal (fun i => c * r i (g i)) * Matrix.of fun i => x i (g i) := by
      ext a b; simp [diagonal_mul]
    have e2 : (Matrix.of fun i => u i (g i)) =
        diagonal (fun i => r i (g i)) * (Matrix.of (fun i => x i (g i)) * Tᵀ) := by
      ext a b
      rw [diagonal_mul, mul_apply]
      simp only [of_apply, u, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, transpose_apply]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e1, e2, det_mul, det_mul, det_mul, det_diagonal, det_diagonal, det_transpose,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hc]
    simp only [mul_pow, sq_abs]
    ring
  refine ⟨fun i k => c * r i k, fun i k => ?_, fun g => ?_, ?_⟩
  · exact mul_pos (Real.rpow_pos_of_pos hdetT _) (hr i k)
  · rw [← sq_le_one_iff_abs_le_one, hdet]
    exact sq_det_le_one _ fun i => hunit i (g i)
  · simp_rw [hdet]
    exact sum_sq_det_ge hD (by omega) u hunit hsum

end PachSelectionConstant
