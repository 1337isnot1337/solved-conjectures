import Conjectures.QuinticSquares.Cone
import Conjectures.QuinticSquares.RealPlaces
import Conjectures.QuinticSquares.IdealSeries

/-!
# Boundedness of `L`-series near `s = 1`

The Dirichlet series of a function `ψ` on ideals is unfolded to an integral over a fundamental
cone of a sum over lattices.  When the main terms of the lattice sums cancel the series is
bounded for `1 < s ≤ 2`.
-/

namespace QuinticSquares

open MeasureTheory Set NumberField NumberField.InfinitePlace NumberField.Units Module Matrix
  nonZeroDivisors

set_option linter.unusedSectionVars false

open scoped Classical

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

/-- Representatives of the ideal classes together with integral bases. -/
structure Reps (K : Type*) [Field K] [NumberField K] where
  b : ClassGroup (𝓞 K) → (Ideal (𝓞 K))⁰
  class_eq : ∀ C, ClassGroup.mk0 (b C) = C⁻¹
  basis : ∀ C, Basis (InfinitePlace K) ℤ (b C : Ideal (𝓞 K))

theorem exists_reps (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] :
    Nonempty (Reps K) := by
  choose b hb using fun C : ClassGroup (𝓞 K) ↦ ClassGroup.mk0_surjective C⁻¹
  exact ⟨⟨b, hb, fun C ↦ (exists_basis K (nonZeroDivisors.ne_zero (b C).2)).some⟩⟩

namespace Reps

variable (R : Reps K)

/-- The element of the representative ideal with given coordinates. -/
noncomputable def comb (C : ClassGroup (𝓞 K)) (k : InfinitePlace K → ℤ) : 𝓞 K :=
  ((∑ i, k i • R.basis C i : (R.b C : Ideal (𝓞 K))) : 𝓞 K)

theorem comb_mem (C : ClassGroup (𝓞 K)) (k : InfinitePlace K → ℤ) :
    R.comb C k ∈ (R.b C : Ideal (𝓞 K)) := Subtype.mem _

theorem comb_repr {C : ClassGroup (𝓞 K)} {x : 𝓞 K} (hx : x ∈ (R.b C : Ideal (𝓞 K))) :
    R.comb C ((R.basis C).repr ⟨x, hx⟩) = x := by
  rw [comb, (R.basis C).sum_repr]

theorem comb_injective (C : ClassGroup (𝓞 K)) : Function.Injective (R.comb C) := by
  intro k l h
  have h1 := Subtype.ext h
  have h2 := congrArg (R.basis C).equivFun h1
  rw [← Basis.equivFun_symm_apply, ← Basis.equivFun_symm_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply] at h2
  exact h2

theorem comb_zero (C : ClassGroup (𝓞 K)) : R.comb C 0 = 0 := by simp [comb]

theorem comb_add (C : ClassGroup (𝓞 K)) (k l : InfinitePlace K → ℤ) :
    R.comb C (k + 4 • l) = R.comb C k + 4 * R.comb C l := by
  simp only [comb, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib, smul_assoc,
    ← Finset.smul_sum]
  push_cast
  rw [nsmul_eq_mul]; push_cast; rfl

theorem exists_gen (I : (Ideal (𝓞 K))⁰) : ∃ x : 𝓞 K, x ≠ 0 ∧
    Ideal.span {x} = (I : Ideal (𝓞 K)) * R.b (ClassGroup.mk0 I) := by
  have h1 : ClassGroup.mk0 (I * R.b (ClassGroup.mk0 I)) = 1 := by
    rw [map_mul, R.class_eq, mul_inv_cancel]
  obtain ⟨x, hx⟩ := ((ClassGroup.mk0_eq_one_iff (I * R.b (ClassGroup.mk0 I)).2).1 h1).principal
  refine ⟨x, ?_, hx.symm⟩
  rintro rfl
  have h2 := nonZeroDivisors.ne_zero (I * R.b (ClassGroup.mk0 I)).2
  apply h2
  rw [hx]; simp

/-- A generator of `I 𝔟` where `𝔟` represents the class inverse to that of `I`. -/
noncomputable def gen (I : (Ideal (𝓞 K))⁰) : 𝓞 K := (R.exists_gen I).choose

theorem gen_ne_zero (I : (Ideal (𝓞 K))⁰) : R.gen I ≠ 0 := (R.exists_gen I).choose_spec.1

theorem span_gen (I : (Ideal (𝓞 K))⁰) :
    Ideal.span {R.gen I} = (I : Ideal (𝓞 K)) * R.b (ClassGroup.mk0 I) :=
  (R.exists_gen I).choose_spec.2

theorem span_unit_gen (I : (Ideal (𝓞 K))⁰) (u : (𝓞 K)ˣ) :
    Ideal.span {(u : 𝓞 K) * R.gen I} = (I : Ideal (𝓞 K)) * R.b (ClassGroup.mk0 I) := by
  rw [← R.span_gen, Ideal.span_singleton_mul_left_unit u.isUnit]

theorem unit_gen_mem (I : (Ideal (𝓞 K))⁰) (u : (𝓞 K)ˣ) :
    (u : 𝓞 K) * R.gen I ∈ (R.b (ClassGroup.mk0 I) : Ideal (𝓞 K)) := by
  have h := R.span_unit_gen I u
  rw [← Ideal.span_singleton_le_iff_mem, h]
  exact Ideal.dvd_iff_le.1 (dvd_mul_left _ _)

/-- Pairs of an ideal and a unit correspond to nonzero elements of the representatives. -/
noncomputable def param (p : (Ideal (𝓞 K))⁰ × (𝓞 K)ˣ) :
    ClassGroup (𝓞 K) × (InfinitePlace K → ℤ) :=
  (ClassGroup.mk0 p.1, (R.basis _).repr ⟨_, R.unit_gen_mem p.1 p.2⟩)

theorem comb_param (p : (Ideal (𝓞 K))⁰ × (𝓞 K)ˣ) :
    R.comb (R.param p).1 (R.param p).2 = p.2 * R.gen p.1 := R.comb_repr _

theorem param_injective : Function.Injective R.param := by
  rintro ⟨I, u⟩ ⟨I', u'⟩ h
  have h1 : ClassGroup.mk0 I = ClassGroup.mk0 I' := congrArg Prod.fst h
  have h2 : (u : 𝓞 K) * R.gen I = u' * R.gen I' := by
    have h3 := R.comb_param (I, u)
    rw [h, R.comb_param] at h3
    exact h3.symm
  have h4 := R.span_unit_gen I u
  rw [h2, R.span_unit_gen, ← h1] at h4
  have h5 : I' = I := Subtype.ext (mul_right_cancel₀
    (nonZeroDivisors.ne_zero (R.b (ClassGroup.mk0 I)).2) h4)
  subst h5
  have h6 : u = u' := Units.ext (mul_right_cancel₀ (R.gen_ne_zero _) h2)
  rw [h6]

theorem mem_range_param {C : ClassGroup (𝓞 K)} {k : InfinitePlace K → ℤ} (hk : k ≠ 0) :
    (C, k) ∈ Set.range R.param := by
  have hx0 : R.comb C k ≠ 0 := fun h ↦ hk (R.comb_injective C (h.trans (R.comb_zero C).symm))
  have h1 : (R.b C : Ideal (𝓞 K)) ∣ Ideal.span {R.comb C k} :=
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (R.comb_mem C k))
  obtain ⟨I, hI⟩ := h1
  have hs : Ideal.span {R.comb C k} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hx0
  have hI0 : I ≠ 0 := by rintro rfl; exact hs (by rw [hI, mul_zero])
  let I' : (Ideal (𝓞 K))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩
  have hC : ClassGroup.mk0 I' = C := by
    have h2 : ClassGroup.mk0 (R.b C * I') = 1 := by
      rw [ClassGroup.mk0_eq_one_iff]
      exact ⟨⟨R.comb C k, hI.symm⟩⟩
    rw [map_mul, R.class_eq, inv_mul_eq_one] at h2
    exact h2.symm
  have h3 : Ideal.span {R.gen I'} = Ideal.span {R.comb C k} := by
    rw [R.span_gen, hC, hI, mul_comm]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 h3
  refine ⟨(I', u), ?_⟩
  have h4 : (R.param (I', u)).1 = C := hC
  have h5 := R.comb_param (I', u)
  rw [h4, mul_comm, hu] at h5
  exact Prod.ext h4 (R.comb_injective C h5)

/-- The factor normalizing the covolume of a representative. -/
noncomputable def rad (C : ClassGroup (𝓞 K)) : ℝ :=
  nrm (R.b C) ^ (-(1 / (Fintype.card (InfinitePlace K) : ℝ)))

theorem rad_pos (C : ClassGroup (𝓞 K)) : 0 < R.rad C :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_nrm _)) _

theorem rad_pow (C : ClassGroup (𝓞 K)) :
    R.rad C ^ Fintype.card (InfinitePlace K) = (nrm (R.b C))⁻¹ := by
  have h0 : (Fintype.card (InfinitePlace K) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [rad, ← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans (one_le_nrm _)),
    ← Real.rpow_neg_one]
  congr 1; field_simp

/-- The matrix of a normalized lattice. -/
noncomputable def mat (C : ClassGroup (𝓞 K)) : Matrix (InfinitePlace K) (InfinitePlace K) ℝ :=
  R.rad C • conj K fun i ↦ (R.basis C i : 𝓞 K)

theorem abs_det_mat (C : ClassGroup (𝓞 K)) : |(R.mat C).det| = |(conj K (om K)).det| := by
  have h0 : nrm (R.b C) ≠ 0 := (zero_lt_one.trans_le (one_le_nrm _)).ne'
  rw [mat, det_smul, R.rad_pow, abs_mul, det_conj_ideal, abs_inv, ← mul_assoc]
  rw [show ((Ideal.absNorm (R.b C : Ideal (𝓞 K)) : ℕ) : ℝ) = nrm (R.b C) from rfl,
    abs_of_nonneg (zero_le_one.trans (one_le_nrm _)), inv_mul_cancel₀ h0, one_mul]

theorem mat_mulVec (C : ClassGroup (𝓞 K)) (k : InfinitePlace K → ℤ) :
    R.mat C *ᵥ toR k = R.rad C • sv (R.comb C k : K) := by
  rw [mat, smul_mulVec]
  congr 1
  ext w
  simp only [mulVec, dotProduct, conj, Matrix.of_apply, toR, sv, comb]
  have h1 : ((∑ i, k i • R.basis C i : (R.b C : Ideal (𝓞 K))) : 𝓞 K) =
      ∑ i, k i • (R.basis C i : 𝓞 K) := by push_cast; rfl
  rw [h1]
  change _ = ((sig w).comp (algebraMap (𝓞 K) K)) _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zsmul_eq_mul, map_mul, map_intCast, mul_comm]; rfl

/-- The term of the unfolded sum at a lattice point. -/
noncomputable def trm (J : Finset (InfinitePlace K)) (ρ : ClassGroup (𝓞 K) → 𝓞 K → ℝ)
    (y : InfinitePlace K → ℝ) (p : ClassGroup (𝓞 K) × (InfinitePlace K → ℤ)) : ℝ :=
  ρ p.1 (R.comb p.1 p.2) * ker J (y * (R.mat p.1 *ᵥ toR p.2))

/-- The unfolded sum over lattices. -/
noncomputable def latSum (J : Finset (InfinitePlace K)) (ρ : ClassGroup (𝓞 K) → 𝓞 K → ℝ)
    (y : InfinitePlace K → ℝ) : ℝ := ∑ C, ∑' k, R.trm J ρ y (C, k)

theorem finite_trm (J : Finset (InfinitePlace K)) (ρ : ClassGroup (𝓞 K) → 𝓞 K → ℝ)
    {y : InfinitePlace K → ℝ} (hy : y ∈ orthant _) :
    (Function.support (R.trm J ρ y)).Finite := by
  have h1 : ∀ C, (Function.support fun k : InfinitePlace K → ℤ ↦
      ker J (y * (R.mat C *ᵥ toR k))).Finite := fun C ↦
    finite_support (ker_isBump J) (by
      rw [← abs_pos, R.abs_det_mat, abs_pos]; exact det_conj_om K) fun i ↦ (hy i).ne'
  refine (Set.Finite.biUnion (Set.finite_univ (α := ClassGroup (𝓞 K)))
    fun C _ ↦ (h1 C).image (Prod.mk C)).subset ?_
  rintro ⟨C, k⟩ h
  rw [Set.mem_iUnion₂]
  exact ⟨C, trivial, k, right_ne_zero_of_mul h, rfl⟩

theorem latSum_eq (J : Finset (InfinitePlace K)) (ρ : ClassGroup (𝓞 K) → 𝓞 K → ℝ)
    {y : InfinitePlace K → ℝ} (hy : y ∈ orthant _) :
    R.latSum J ρ y = ∑' p : (Ideal (𝓞 K))⁰ × (𝓞 K)ˣ, R.trm J ρ y (R.param p) := by
  have hs : Summable (R.trm J ρ y) := summable_of_hasFiniteSupport (R.finite_trm J ρ hy)
  rw [R.param_injective.tsum_eq, hs.tsum_prod, tsum_fintype, latSum]
  rintro ⟨C, k⟩ h
  refine R.mem_range_param fun hk ↦ h ?_
  subst hk
  have hne : Nonempty (InfinitePlace K) := inferInstance
  have : toR (0 : InfinitePlace K → ℤ) = 0 := by ext; simp [toR]
  rw [trm]
  simp only
  rw [this, mulVec_zero, mul_zero, ker]
  have h0 : (∏ i, if i ∈ J then bump ((0 : InfinitePlace K → ℝ) i) else
      |bump ((0 : InfinitePlace K → ℝ) i)|) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ hne.some) (by simp [bump])
  rw [h0, mul_zero]

/-- The scaling vector attached to an ideal. -/
noncomputable def vec (I : (Ideal (𝓞 K))⁰) : InfinitePlace K → ℝ :=
  fun w ↦ R.rad (ClassGroup.mk0 I) * w (R.gen I : K)

theorem vec_pos (I : (Ideal (𝓞 K))⁰) : R.vec I ∈ orthant _ := fun w ↦
  mul_pos (R.rad_pos _) (InfinitePlace.pos_iff.2 (by simpa using R.gen_ne_zero I))

theorem prod_vec (I : (Ideal (𝓞 K))⁰) : ∏ w, R.vec I w = nrm I := by
  have h0 : nrm (R.b (ClassGroup.mk0 I)) ≠ 0 := (zero_lt_one.trans_le (one_le_nrm _)).ne'
  simp only [vec]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, R.rad_pow, prod_place]
  have h1 := congrArg Ideal.absNorm (R.span_gen I)
  rw [Ideal.absNorm_span_singleton, map_mul] at h1
  have h2 : ((|Algebra.norm ℚ (R.gen I : K)| : ℚ) : ℝ) =
      ((Algebra.norm ℤ (R.gen I)).natAbs : ℝ) := by
    rw [← Algebra.coe_norm_int, Nat.cast_natAbs]; push_cast; rfl
  rw [h2, h1]
  push_cast
  change (nrm (R.b (ClassGroup.mk0 I)))⁻¹ * (nrm I * nrm (R.b (ClassGroup.mk0 I))) = nrm I
  field_simp

end Reps

theorem prod_uabs_mul (u : (𝓞 K)ˣ) (y : InfinitePlace K → ℝ) :
    ∏ w, (uabs u * y) w = ∏ w, y w := by
  simp only [Pi.mul_apply]
  rw [Finset.prod_mul_distrib, prod_uabs, one_mul]

/-- Splitting a sum over `ℤⁿ` into residue classes modulo four. -/
theorem tsum_split {ι : Type*} [Fintype ι] {f : (ι → ℤ) → ℝ} (hf : Summable f) :
    ∑' k, f k = ∑ r : ι → Fin 4, ∑' l : ι → ℤ, f ((fun i ↦ ((r i : ℕ) : ℤ)) + 4 • l) := by
  let e : (ι → Fin 4) × (ι → ℤ) ≃ (ι → ℤ) :=
    ((Equiv.prodComm _ _).trans
      (Equiv.arrowProdEquivProdArrow ι (fun _ ↦ ℤ) fun _ ↦ Fin 4).symm).trans
      (Equiv.piCongrRight fun _ ↦ (Int.divModEquiv 4).symm)
  have he : ∀ r l, e (r, l) = (fun i ↦ ((r i : ℕ) : ℤ)) + 4 • l := by
    intro r l
    ext i
    change l i * 4 + ((r i : ℕ) : ℤ) = ((r i : ℕ) : ℤ) + 4 • l i
    rw [nsmul_eq_mul]; push_cast; ring
  have h1 := (e.summable_iff.2 hf).tsum_prod
  rw [← e.tsum_eq]
  refine h1.trans ?_
  rw [tsum_fintype]
  exact Finset.sum_congr rfl fun r _ ↦ tsum_congr fun l ↦ congrArg f (he r l)

/-- Functions on ideals given on each class by a sign and a residue modulo four. -/
structure IsHecke (R : Reps K) (ψ : (Ideal (𝓞 K))⁰ → ℝ) (J : Finset (InfinitePlace K))
    (ρ : ClassGroup (𝓞 K) → 𝓞 K → ℝ) : Prop where
  abs_le : ∀ I, |ψ I| ≤ 1
  abs_res : ∀ C x, |ρ C x| ≤ 1
  period : ∀ C, ∀ x ∈ (R.b C : Ideal (𝓞 K)), ∀ y ∈ (R.b C : Ideal (𝓞 K)),
    ρ C (x + 4 * y) = ρ C x
  eq : ∀ (I : (Ideal (𝓞 K))⁰) (x : 𝓞 K), x ≠ 0 →
    Ideal.span {x} = (I : Ideal (𝓞 K)) * R.b (ClassGroup.mk0 I) →
    ψ I = ρ (ClassGroup.mk0 I) x * sgn J (sv (x : K))

namespace IsHecke

variable {R : Reps K} {ψ : (Ideal (𝓞 K))⁰ → ℝ} {J : Finset (InfinitePlace K)}
  {ρ : ClassGroup (𝓞 K) → 𝓞 K → ℝ} (H : IsHecke R ψ J ρ)
include H

theorem trm_param (I : (Ideal (𝓞 K))⁰) (u : (𝓞 K)ˣ) {y : InfinitePlace K → ℝ}
    (hy : y ∈ orthant _) :
    R.trm J ρ y (R.param (I, u)) = ψ I * ker ∅ (R.vec I * (uabs u * y)) := by
  have hx : (u : 𝓞 K) * R.gen I ≠ 0 := mul_ne_zero u.ne_zero (R.gen_ne_zero I)
  have h1 := H.eq I _ hx (R.span_unit_gen I u)
  have h2 := R.comb_param (I, u)
  have hC : (R.param (I, u)).1 = ClassGroup.mk0 I := rfl
  rw [Reps.trm, R.mat_mulVec, h2, hC, ker_eq_sgn_mul J hy, h1, mul_assoc]
  simp only
  have h3 : sgn J (R.rad (ClassGroup.mk0 I) • sv (((u : 𝓞 K) * R.gen I : 𝓞 K) : K)) =
      sgn J (sv (((u : 𝓞 K) * R.gen I : 𝓞 K) : K)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul]
    simp only [mul_pos_iff_of_pos_left (R.rad_pos _)]
  rw [h3, ← ker_abs]
  congr 3
  ext w
  have h4 := R.rad_pos (ClassGroup.mk0 I)
  simp only [Pi.abs_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, sv, abs_sig,
    abs_of_pos (hy w), abs_of_pos h4, Reps.vec, uabs]
  push_cast
  rw [map_mul]
  ring

/-- **The integral representation.** -/
theorem integral_eq {s : ℝ} (hs : 1 < s) :
    (torsionOrder K * (mellin (InfinitePlace K) s).toReal) * idealL ψ s =
      ∫ y in cone K, (∏ w, y w) ^ (s - 1) * R.latSum J ρ y := by
  have hcU : Countable (𝓞 K)ˣ := by
    have := countable_integers K
    exact Units.val_injective.countable
  have hcI : Countable (Ideal (𝓞 K))⁰ := by
    have h1 : Countable (ClassGroup (𝓞 K) × (InfinitePlace K → ℤ)) := inferInstance
    exact (R.param_injective.comp (Prod.mk_left_injective (1 : (𝓞 K)ˣ))).countable
  have hKc : Continuous (ker (∅ : Finset (InfinitePlace K))) := (ker_isBump ∅).continuous
  have hprod : Continuous fun y : InfinitePlace K → ℝ ↦ (∏ w, y w) ^ (s - 1) :=
    (continuous_finsetProd _ fun w _ ↦ continuous_apply w).rpow_const
      fun _ ↦ Or.inr (by linarith)
  let g : (Ideal (𝓞 K))⁰ → (InfinitePlace K → ℝ) → ENNReal := fun I y ↦
    ENNReal.ofReal ((∏ w, y w) ^ (s - 1) * ker ∅ (R.vec I * y))
  have hg : ∀ I, Measurable (g I) := fun I ↦
    (hprod.mul (hKc.comp (continuous_const_mul _))).measurable.ennreal_ofReal
  have hunf : ∀ I, ∑' u : (𝓞 K)ˣ, ∫⁻ y in cone K, g I (uabs u * y) =
      torsionOrder K * (ENNReal.ofReal (nrm I ^ (-s)) * mellin (InfinitePlace K) s) := by
    intro I
    rw [unfold _ (hg I), mellin_scale (R.vec_pos I), R.prod_vec]
  have hmell : mellin (InfinitePlace K) s ≠ ⊤ :=
    ((mellin_le_one hs.le).trans_lt ENNReal.one_lt_top).ne
  let F : (Ideal (𝓞 K))⁰ × (𝓞 K)ˣ → (InfinitePlace K → ℝ) → ℝ := fun p y ↦
    (∏ w, y w) ^ (s - 1) * (ψ p.1 * ker ∅ (R.vec p.1 * (uabs p.2 * y)))
  have hFc : ∀ p, Continuous (F p) := fun p ↦ hprod.mul (continuous_const.mul
    (hKc.comp (continuous_const.mul (continuous_const.mul continuous_id))))
  have hFe : ∀ p, ∀ y ∈ cone K, ‖F p y‖ₑ ≤ g p.1 (uabs p.2 * y) := by
    intro p y hy
    have h1 : 0 ≤ (∏ w, y w) ^ (s - 1) :=
      Real.rpow_nonneg (Finset.prod_nonneg fun w _ ↦ (hy.1 w).le) _
    have h2 := ker_nonneg (R.vec p.1 * (uabs p.2 * y))
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [F]
    rw [prod_uabs_mul, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h2 (H.abs_le p.1)) h1
  have hsum : ∑' p, ∫⁻ y in cone K, ‖F p y‖ₑ ≠ ⊤ := by
    have h1 : ∑' p : (Ideal (𝓞 K))⁰ × (𝓞 K)ˣ, ∫⁻ y in cone K, ‖F p y‖ₑ ≤
        ∑' I : (Ideal (𝓞 K))⁰, torsionOrder K *
          (ENNReal.ofReal (nrm I ^ (-s)) * mellin (InfinitePlace K) s) := by
      refine (ENNReal.tsum_le_tsum fun p ↦
        setLIntegral_mono' (measurableSet_cone K) (hFe p)).trans ?_
      rw [ENNReal.tsum_prod']
      exact (tsum_congr hunf).le
    refine (h1.trans_lt ?_).ne
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.mul_lt_top ?_ hmell.lt_top)
    exact ((summable_nrm K hs).tsum_ofReal_lt_top)
  have hInt : Summable fun p ↦ ∫ y in cone K, F p y := by
    refine Summable.of_norm_bounded (ENNReal.summable_toReal hsum) fun p ↦ ?_
    have h1 := ne_top_of_le_ne_top hsum (ENNReal.le_tsum p)
    refine (norm_integral_le_lintegral_norm _).trans (le_of_eq ?_)
    simp_rw [ofReal_norm]
  have hswap := integral_tsum (μ := volume.restrict (cone K)) (f := F)
    (fun p ↦ (hFc p).aestronglyMeasurable) hsum
  have hright : ∫ y in cone K, (∏ w, y w) ^ (s - 1) * R.latSum J ρ y =
      ∫ y in cone K, ∑' p, F p y := by
    refine setIntegral_congr_fun (measurableSet_cone K) fun y hy ↦ ?_
    rw [R.latSum_eq J ρ hy.1, ← tsum_mul_left]
    exact tsum_congr fun p ↦ by rw [H.trm_param p.1 p.2 hy.1]
  rw [hright, hswap, hInt.tsum_prod, idealL, ← tsum_mul_left]
  refine tsum_congr fun I ↦ ?_
  have h1 : ∀ u : (𝓞 K)ˣ, ∫ y in cone K, F (I, u) y =
      ψ I * (∫⁻ y in cone K, g I (uabs u * y)).toReal := by
    intro u
    rw [← integral_toReal]
    · rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_cone K) fun y hy ↦ ?_
      have h2 : 0 ≤ (∏ w, y w) ^ (s - 1) :=
        Real.rpow_nonneg (Finset.prod_nonneg fun w _ ↦ (hy.1 w).le) _
      simp only [F, g]
      rw [prod_uabs_mul, ENNReal.toReal_ofReal (mul_nonneg h2 (ker_nonneg _))]
      ring
    · exact ((hg I).comp (measurable_const_mul _)).aemeasurable
    · exact Filter.Eventually.of_forall fun y ↦ ENNReal.ofReal_lt_top
  simp_rw [h1]
  rw [tsum_mul_left, ← ENNReal.tsum_toReal_eq, hunf, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal
      (Real.rpow_nonneg (zero_le_one.trans (one_le_nrm _)) _)]
  · ring
  · intro u
    have h2 : ∑' u : (𝓞 K)ˣ, ∫⁻ y in cone K, g I (uabs u * y) ≠ ⊤ := by
      rw [hunf]
      exact (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmell.lt_top)).ne
    exact ne_top_of_le_ne_top h2
      (ENNReal.le_tsum (f := fun u ↦ ∫⁻ y in cone K, g I (uabs u * y)) u)

/-- Cancellation of the main terms of the lattice sums. -/
theorem latSum_bound (hv : J.Nonempty ∨ ∑ C, ∑ r : InfinitePlace K → Fin 4,
      ρ C (R.comb C fun i ↦ ((r i : ℕ) : ℤ)) = 0) :
    ∃ C₀, 0 ≤ C₀ ∧ ∀ y ∈ cone K, ∏ w, y w ≤ 1 → ∀ T, 0 < T →
      T ^ Fintype.card (InfinitePlace K) = ∏ w, y w →
      |R.latSum J ρ y| ≤ C₀ * (T / T ^ Fintype.card (InfinitePlace K)) := by
  obtain ⟨c, B, hc, hB, hcB⟩ := cone_bounds K
  set D := |(conj K (om K)).det| with hD
  have hD0 : 0 < D := abs_pos.2 (det_conj_om K)
  have hdet : ∀ C, |((4 : ℝ) • R.mat C).det| = 4 ^ Fintype.card (InfinitePlace K) * D := by
    intro C
    rw [det_smul, abs_mul, R.abs_det_mat, abs_of_pos (by positivity)]
  have hdet0 : ∀ C, ((4 : ℝ) • R.mat C).det ≠ 0 := by
    intro C
    rw [← abs_pos, hdet]; positivity
  choose Q hQ using fun C ↦ riemann_sum (ker_isBump J) (hdet0 C) hc hB.le
  refine ⟨∑ C, ∑ _r : InfinitePlace K → Fin 4, |Q C|, by positivity,
    fun y hy hy1 T hT hTy ↦ ?_⟩
  have hT1 : T ≤ 1 := by
    by_contra hcon
    have := one_lt_pow₀ (not_le.1 hcon) (Fintype.card_ne_zero (α := InfinitePlace K))
    linarith
  have hyb : ∀ w, c * T ≤ |y w| ∧ |y w| ≤ B * T := fun w ↦ by
    rw [abs_of_pos (hy.1 w)]; exact hcB y hy T hT hTy w
  let m : ℝ := (4 ^ Fintype.card (InfinitePlace K) * D * ∏ w, |y w|)⁻¹ * ∫ x, ker J x
  let av : (InfinitePlace K → Fin 4) → InfinitePlace K → ℝ := fun r i ↦ ((r i : ℕ) : ℝ) / 4
  have hav : ∀ r, ‖av r‖ ≤ 1 := by
    intro r
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
    have h1 : ((r i : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 (r i).2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [av]; linarith
  let S : ClassGroup (𝓞 K) → (InfinitePlace K → Fin 4) → ℝ := fun C r ↦
    ∑' l : InfinitePlace K → ℤ, ker J (y * (((4 : ℝ) • R.mat C) *ᵥ (av r + toR l)))
  have hS : ∀ C r, |S C r - m| ≤ |Q C| * (T / T ^ Fintype.card (InfinitePlace K)) := by
    intro C r
    have h1 := hQ C T hT hT1 y hyb (av r) (hav r)
    rw [hdet] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hsplit : R.latSum J ρ y = ∑ C, ∑ r : InfinitePlace K → Fin 4,
      ρ C (R.comb C fun i ↦ ((r i : ℕ) : ℤ)) * S C r := by
    rw [Reps.latSum]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    have hs : Summable fun k ↦ R.trm J ρ y (C, k) :=
      (summable_of_hasFiniteSupport (R.finite_trm J ρ hy.1)).comp_injective
        (Prod.mk_right_injective C)
    rw [tsum_split hs]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    rw [Reps.trm]
    simp only
    rw [R.comb_add, H.period C _ (R.comb_mem C _) _ (R.comb_mem C _), smul_mulVec,
      ← mulVec_smul]
    have h3 : toR ((fun i ↦ ((r i : ℕ) : ℤ)) + 4 • l) = (4 : ℝ) • (av r + toR l) := by
      ext i
      change ((((r i : ℕ) : ℤ) + 4 • l i : ℤ) : ℝ) = 4 * (((r i : ℕ) : ℝ) / 4 + (l i : ℝ))
      rw [nsmul_eq_mul]
      push_cast
      ring
    rw [h3]
  have hmain : ∑ C, ∑ r : InfinitePlace K → Fin 4,
      ρ C (R.comb C fun i ↦ ((r i : ℕ) : ℤ)) * m = 0 := by
    rcases hv with hv | hv
    · simp only [m, integral_ker_eq_zero hv, mul_zero, Finset.sum_const_zero]
    · simp_rw [← Finset.sum_mul]
      rw [hv, zero_mul]
  have h2 : R.latSum J ρ y = ∑ C, ∑ r : InfinitePlace K → Fin 4,
      ρ C (R.comb C fun i ↦ ((r i : ℕ) : ℤ)) * (S C r - m) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hmain, sub_zero, hsplit]
  rw [h2, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun C _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (H.abs_res _ _)).trans (hS C r)

/-- The lattice sum vanishes outside the unit part of the cone. -/
theorem latSum_eq_zero {y : InfinitePlace K → ℝ} (hy : y ∈ orthant _) (h1 : 1 < ∏ w, y w) :
    R.latSum J ρ y = 0 := by
  rw [R.latSum_eq J ρ hy]
  have : ∀ p : (Ideal (𝓞 K))⁰ × (𝓞 K)ˣ, R.trm J ρ y (R.param p) = 0 := by
    rintro ⟨I, u⟩
    rw [H.trm_param I u hy]
    have h2 : ∃ w, 1 < (R.vec I * (uabs u * y)) w := by
      by_contra hcon
      push Not at hcon
      have h3 : ∏ w, (R.vec I * (uabs u * y)) w ≤ 1 := Finset.prod_le_one₀
        (fun w _ ↦ (mul_pos (R.vec_pos I w) (uabs_mul_mem hy u w)).le) fun w _ ↦ hcon w
      have h4 : ∏ w, (R.vec I * (uabs u * y)) w = nrm I * ∏ w, y w := by
        rw [← prod_uabs_mul u y, ← R.prod_vec, ← Finset.prod_mul_distrib]; rfl
      rw [h4] at h3
      have := one_le_nrm I
      nlinarith
    obtain ⟨w, hw⟩ := h2
    rw [ker_eq_zero_of_le (i := w) (hw.le.trans (le_abs_self _)), mul_zero]
  simp [this]

/-- **Boundedness near `s = 1`.** -/
theorem bounded (hv : J.Nonempty ∨ ∑ C, ∑ r : InfinitePlace K → Fin 4,
      ρ C (R.comb C fun i ↦ ((r i : ℕ) : ℤ)) = 0) :
    ∃ B, ∀ s, 1 < s → s ≤ 2 → |idealL ψ s| ≤ B := by
  obtain ⟨C₀, hC₀, hbd⟩ := H.latSum_bound hv
  obtain ⟨B, hB0, hB⟩ := cone_bounded K
  set n := Fintype.card (InfinitePlace K) with hn
  have hn0 : n ≠ 0 := Fintype.card_ne_zero
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  let P : Set (InfinitePlace K → ℝ) := Set.pi univ fun _ ↦ Ioc 0 B
  have hP : MeasurableSet P := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  let maj : (InfinitePlace K → ℝ) → ℝ := fun y ↦ (∏ w, y w) ^ ((1 / n : ℝ) - 1)
  have hmaj : IntegrableOn maj P := integrableOn_majorant (by positivity)
  have hmaj0 : ∀ y ∈ orthant (InfinitePlace K), 0 ≤ maj y := fun y hy ↦
    Real.rpow_nonneg (Finset.prod_nonneg fun w _ ↦ (hy w).le) _
  set Q := ∫ y in P, maj y with hQ
  have hG := ENNReal.toReal_pos (mellin_two_pos (ι := InfinitePlace K)).ne'
    ((mellin_le_one one_lt_two.le).trans_lt ENNReal.one_lt_top).ne
  have ht : (0 : ℝ) < torsionOrder K := by exact_mod_cast torsionOrder_pos K
  refine ⟨(C₀ * Q) / (torsionOrder K * (mellin (InfinitePlace K) 2).toReal),
    fun s hs hs2 ↦ ?_⟩
  have hGs : (mellin (InfinitePlace K) 2).toReal ≤ (mellin (InfinitePlace K) s).toReal :=
    ENNReal.toReal_mono ((mellin_le_one hs.le).trans_lt ENNReal.one_lt_top).ne (mellin_ge hs2)
  have h1 := H.integral_eq hs
  have hpt : ∀ y ∈ cone K, ‖(∏ w, y w) ^ (s - 1) * R.latSum J ρ y‖ ≤
      P.indicator (fun y ↦ C₀ * maj y) y := by
    intro y hy
    have hp : 0 < ∏ w, y w := Finset.prod_pos fun w _ ↦ hy.1 w
    rcases le_or_gt (∏ w, y w) 1 with h | h
    · have hyP : y ∈ P := fun w _ ↦ ⟨hy.1 w, hB y hy h w⟩
      rw [indicator_of_mem hyP, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
      let T : ℝ := (∏ w, y w) ^ (1 / n : ℝ)
      have hT : 0 < T := Real.rpow_pos_of_pos hp _
      have hTn : T ^ n = ∏ w, y w := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, one_div_mul_cancel hnR.ne', Real.rpow_one]
      have h2 := hbd y hy h T hT hTn
      have h3 : T / T ^ n = maj y := by
        rw [hTn]; simp only [T, maj]; rw [Real.rpow_sub hp, Real.rpow_one]
      rw [h3] at h2
      have h4 : (∏ w, y w) ^ (s - 1) ≤ 1 := Real.rpow_le_one hp.le h (by linarith)
      exact (mul_le_of_le_one_left (norm_nonneg _) h4).trans h2
    · rw [H.latSum_eq_zero hy.1 h, mul_zero, norm_zero]
      refine indicator_nonneg (fun z hz ↦ ?_) y
      exact mul_nonneg hC₀ (hmaj0 z fun w ↦ (hz w trivial).1)
  have hint : Integrable (P.indicator fun y ↦ C₀ * maj y) :=
    (integrable_indicator_iff hP).2 (hmaj.const_mul C₀)
  have h2 : ‖∫ y in cone K, (∏ w, y w) ^ (s - 1) * R.latSum J ρ y‖ ≤ C₀ * Q := by
    refine (norm_integral_le_of_norm_le hint.integrableOn
      ((ae_restrict_iff' (measurableSet_cone K)).2 (Filter.Eventually.of_forall hpt))).trans ?_
    refine (setIntegral_le_integral hint (Filter.Eventually.of_forall fun y ↦ ?_)).trans ?_
    · exact indicator_nonneg (fun z hz ↦
        mul_nonneg hC₀ (hmaj0 z fun w ↦ (hz w trivial).1)) y
    · rw [integral_indicator hP, integral_const_mul]
  rw [← h1, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)] at h2
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ h2
  gcongr

end IsHecke

end QuinticSquares
