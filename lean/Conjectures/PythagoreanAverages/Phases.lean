import Conjectures.PythagoreanAverages.Spectral
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Pythagorean averages: pretentious phases

The distance of Granville and Soundararajan, pretentious multiplicative functions, the
equivalence relation `∑ |ξ(p) - γ(p)|² / p < ∞` on phases and the measurability statements
used in the spectral decomposition.
-/

noncomputable section

namespace PythagoreanAverages

open Finset MeasureTheory
open scoped ComplexConjugate

/-- The archimedean twist `χ(n) n^{it}` of a Dirichlet character. -/
def twist {k : ℕ} (χ : DirichletCharacter ℂ k) (t : ℝ) (n : ℕ) : ℂ :=
  χ (n : ZMod k) * (n : ℂ) ^ ((t : ℂ) * Complex.I)

/-- One term of the squared distance `∑ (1 - Re (f(p) conj (g(p)))) / p`. -/
def distTerm (f g : ℕ → ℂ) (p : Nat.Primes) : ℝ := (1 - (f p * conj (g p)).re) / (p : ℝ)

/-- A function with values in the closed unit disc is **pretentious** if it is at finite
distance from `χ(n) n^{it}` for some Dirichlet character `χ` and some real `t`. -/
def Pretentious (f : ℕ → ℂ) : Prop :=
  ∃ (k : ℕ) (_ : NeZero k) (χ : DirichletCharacter ℂ k) (t : ℝ),
    Summable (distTerm f (twist χ t))

theorem norm_natCast_cpow_I {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ ((t : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hn]; simp

theorem norm_twist_le {k : ℕ} (χ : DirichletCharacter ℂ k) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖twist χ t n‖ ≤ 1 := by
  rw [twist, norm_mul, norm_natCast_cpow_I hn, mul_one]
  exact DirichletCharacter.norm_le_one χ _

theorem norm_twist_cases {k : ℕ} (χ : DirichletCharacter ℂ k) (t : ℝ) {n : ℕ}
    (hn : 0 < n) : twist χ t n = 0 ∨ ‖twist χ t n‖ = 1 := by
  by_cases h : IsUnit (n : ZMod k)
  · right
    rw [twist, norm_mul, norm_natCast_cpow_I hn, mul_one]
    obtain ⟨u, hu⟩ := h
    rw [← hu, DirichletCharacter.unit_norm_eq_one]
  · left; rw [twist, MulChar.map_nonunit χ h, zero_mul]

theorem distTerm_nonneg {f g : ℕ → ℂ} {p : Nat.Primes} (hf : ‖f p‖ ≤ 1) (hg : ‖g p‖ ≤ 1) :
    0 ≤ distTerm f g p := by
  refine div_nonneg (sub_nonneg.mpr ?_) (Nat.cast_nonneg _)
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, RCLike.norm_conj]
  exact (mul_le_mul hf hg (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- The values of a phase at positive integers. -/
def phaseFun (ξ : Phase) (n : ℕ) : ℂ := (ξ (pr n) : ℂ)

theorem norm_phaseFun (ξ : Phase) (n : ℕ) : ‖phaseFun ξ n‖ = 1 := norm_phase _ _

/-- The set of pretentious phases. -/
def pretSet : Set Phase := {ξ | Pretentious (phaseFun ξ)}

theorem summable_iff_bound {a : Nat.Primes → ℝ} (ha : ∀ p, 0 ≤ a p) :
    Summable a ↔ ∃ C : ℕ, ∀ s : Finset Nat.Primes, ∑ p ∈ s, a p ≤ C := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := exists_nat_ge (∑' p, a p)
    exact ⟨C, fun s => (h.sum_le_tsum s fun p _ => ha p).trans hC⟩
  · rintro ⟨C, hC⟩; exact summable_of_sum_le ha hC

theorem continuous_eval (g : PosRat) : Continuous fun ξ : Phase => (ξ g : ℂ) :=
  (OAI.EuclideanFiveColor.CommutingSpectral.evaluation (G := PosRat) g).continuous

theorem measurableSet_pretSet : MeasurableSet pretSet := by
  have h1 : pretSet = ⋃ (k : {k : ℕ // k ≠ 0}) (χ : DirichletCharacter ℂ k.1) (T : ℕ) (C : ℕ),
      Prod.fst '' {x : Phase × Set.Icc (-(T : ℝ)) T | ∀ s : Finset Nat.Primes,
        ∑ p ∈ s, distTerm (phaseFun x.1) (twist χ x.2) p ≤ C} := by
    ext ξ
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk, χ, t, h⟩
      obtain ⟨C, hC⟩ := (summable_iff_bound fun p => distTerm_nonneg (norm_phaseFun ξ p).le
        (norm_twist_le χ t p.2.pos)).mp h
      obtain ⟨T, hT⟩ := exists_nat_ge |t|
      exact ⟨⟨k, hk.out⟩, χ, T, C, ⟨ξ, ⟨t, abs_le.mp hT⟩⟩, hC, rfl⟩
    · rintro ⟨⟨k, hk⟩, χ, T, C, ⟨ξ', t⟩, hC, rfl⟩
      exact ⟨k, ⟨hk⟩, χ, t, (summable_iff_bound fun p => distTerm_nonneg (norm_phaseFun _ p).le
        (norm_twist_le χ t p.2.pos)).mpr ⟨C, hC⟩⟩
  rw [h1]
  have hfin : ∀ k : {k : ℕ // k ≠ 0}, Countable (DirichletCharacter ℂ k.1) := fun k => by
    have : NeZero k.1 := ⟨k.2⟩
    infer_instance
  refine MeasurableSet.iUnion fun k => ?_
  have := hfin k
  refine MeasurableSet.iUnion fun χ => MeasurableSet.iUnion fun T => MeasurableSet.iUnion fun C => ?_
  refine IsClosed.measurableSet (isClosedMap_fst_of_compactSpace _ ?_)
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun s => isClosed_le ?_ continuous_const
  refine continuous_finsetSum _ fun p _ => ?_
  unfold distTerm phaseFun twist
  refine Continuous.div_const (continuous_const.sub (Complex.continuous_re.comp ?_)) _
  refine ((continuous_eval _).comp continuous_fst).mul (Complex.continuous_conj.comp ?_)
  refine continuous_const.mul ?_
  have hp : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  refine Continuous.const_cpow ?_ (Or.inl hp)
  fun_prop

/-- One term of the squared distance of two phases. -/
def sqTerm (ξ γ : Phase) (p : ℕ) : ℝ := ‖(ξ (pr p) : ℂ) - γ (pr p)‖ ^ 2 / p

theorem sqTerm_nonneg (ξ γ : Phase) (p : ℕ) : 0 ≤ sqTerm ξ γ p := by
  unfold sqTerm; positivity

/-- The equivalence relation `∑ |ξ(p) - γ(p)|² / p < ∞`. -/
def Equi (ξ γ : Phase) : Prop := Summable fun p : Nat.Primes => sqTerm ξ γ p

theorem Equi.refl (ξ : Phase) : Equi ξ ξ := by
  unfold Equi sqTerm; simp [summable_zero]

theorem Equi.symm {ξ γ : Phase} (h : Equi ξ γ) : Equi γ ξ := by
  unfold Equi sqTerm at *; simpa only [norm_sub_rev] using h

theorem norm_sub_sq_le (a b c : ℂ) : ‖a - c‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖b - c‖ ^ 2 := by
  have h := norm_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  have h2 : ‖a - c‖ ^ 2 ≤ (‖a - b‖ + ‖b - c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a - b‖ - ‖b - c‖)]

theorem Equi.trans {ξ γ ζ : Phase} (h : Equi ξ γ) (k : Equi γ ζ) : Equi ξ ζ := by
  refine Summable.of_nonneg_of_le (fun p => sqTerm_nonneg _ _ _) (fun p => ?_)
    ((h.mul_left 2).add (k.mul_left 2))
  unfold sqTerm
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (norm_sub_sq_le _ _ _) (Nat.cast_nonneg _)

theorem measurable_sqTerm (p : ℕ) : Measurable fun x : Phase × Phase => sqTerm x.1 x.2 p :=
  ((((measurable_eval _).comp measurable_fst).sub
    ((measurable_eval _).comp measurable_snd)).norm.pow_const 2).div_const _

theorem measurableSet_equi : MeasurableSet {x : Phase × Phase | Equi x.1 x.2} := by
  have h : {x : Phase × Phase | Equi x.1 x.2} = ⋃ C : ℕ, ⋂ s : Finset Nat.Primes,
      {x | ∑ p ∈ s, sqTerm x.1 x.2 p ≤ C} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    exact summable_iff_bound fun p => sqTerm_nonneg _ _ _
  rw [h]
  exact MeasurableSet.iUnion fun C => MeasurableSet.iInter fun s =>
    measurableSet_le (Finset.measurable_sum _ fun p _ => measurable_sqTerm p) measurable_const

/-- The equivalence class of a phase. -/
def phaseClass (γ : Phase) : Set Phase := {ξ | Equi ξ γ}

theorem measurableSet_phaseClass (γ : Phase) : MeasurableSet (phaseClass γ) := by
  have h : Measurable fun ξ : Phase => (ξ, γ) := measurable_id.prodMk measurable_const
  exact h measurableSet_equi

theorem one_sub_re_le {a b w : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hw : w = 0 ∨ ‖w‖ = 1) :
    1 - (a * conj w).re ≤ ‖a - b‖ ^ 2 + 2 * (1 - (b * conj w).re) := by
  rcases hw with rfl | hw
  · simp; nlinarith [sq_nonneg ‖a - b‖]
  have key : ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 → ‖u - v‖ ^ 2 = 2 * (1 - (u * conj v).re) := by
    intro u v hu hv
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm, hu, hv]
    ring
  have h1 := key a w ha hw
  have h2 := key b w hb hw
  have h3 := norm_sub_sq_le a b w
  linarith

/-- Pretentiousness depends only on the class of a phase. -/
theorem pretSet_of_equi {ξ γ : Phase} (h : Equi ξ γ) (hγ : γ ∈ pretSet) : ξ ∈ pretSet := by
  obtain ⟨k, hk, χ, t, hs⟩ := hγ
  refine ⟨k, hk, χ, t, Summable.of_nonneg_of_le (fun p => distTerm_nonneg (norm_phaseFun ξ p).le
    (norm_twist_le χ t p.2.pos)) (fun p => ?_) (h.add (hs.mul_left 2))⟩
  unfold distTerm sqTerm
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (one_sub_re_le (norm_phaseFun ξ p) (norm_phaseFun γ p)
    (norm_twist_cases χ t p.2.pos)) (Nat.cast_nonneg _)

theorem equi_of_eq_off_finite {ξ γ : Phase} (M : ℕ)
    (h : ∀ p : ℕ, p.Prime → M < p → ξ (pr p) = γ (pr p)) : Equi ξ γ := by
  refine summable_of_ne_finset_zero (s := ((Nat.primesLE M).attach.image fun p =>
    (⟨p.1, (Nat.mem_primesLE.mp p.2).2⟩ : Nat.Primes))) fun p hp => ?_
  have : M < p := by
    by_contra hle
    refine hp (mem_image.mpr ⟨⟨p, Nat.mem_primesLE.mpr ⟨by omega, p.2⟩⟩, mem_attach _ _, ?_⟩)
    rfl
  simp [sqTerm, h p p.2 this]

/-- The angle between two phases at a prime. -/
def ang (ξ γ : Phase) (p : ℕ) : ℝ := Complex.arg ((ξ / γ) (pr p) : ℂ)

theorem exp_ang (ξ γ : Phase) (p : ℕ) :
    Complex.exp (ang ξ γ p * Complex.I) = ((ξ / γ) (pr p) : ℂ) := by
  have h := Complex.norm_mul_exp_arg_mul_I ((ξ / γ) (pr p) : ℂ)
  rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at h

theorem phase_div (ξ γ : Phase) (g : PosRat) : ((ξ / γ) g : ℂ) = ξ g * conj (γ g : ℂ) := by
  have h : (ξ / γ) g = ξ g / γ g := rfl
  rw [h, Circle.coe_div, div_eq_mul_inv, ← Circle.coe_inv, Circle.coe_inv_eq_conj]

theorem phase_mul (ξ γ : Phase) (g : PosRat) : ((ξ * γ) g : ℂ) = ξ g * γ g := by
  have h : (ξ * γ) g = ξ g * γ g := rfl
  rw [h, Circle.coe_mul]

theorem phase_mul_conj (γ : Phase) (g : PosRat) : (γ g : ℂ) * conj (γ g : ℂ) = 1 := by
  rw [Complex.mul_conj', norm_phase]; simp

theorem norm_div_sub_one (ξ γ : Phase) (g : PosRat) :
    ‖((ξ / γ) g : ℂ) - 1‖ = ‖(ξ g : ℂ) - γ g‖ := by
  have h : ((ξ / γ) g : ℂ) - 1 = (ξ g - γ g) * conj (γ g : ℂ) := by
    rw [phase_div, sub_mul, phase_mul_conj]
  rw [h, norm_mul, RCLike.norm_conj, norm_phase, mul_one]

theorem abs_ang_le (ξ γ : Phase) (p : ℕ) : |ang ξ γ p| ≤ 4 := by
  have h := Complex.abs_arg_le_pi ((ξ / γ) (pr p) : ℂ)
  exact h.trans (Real.pi_le_four)

theorem ang_sq_le (ξ γ : Phase) (p : ℕ) :
    ang ξ γ p ^ 2 ≤ 4 * ‖(ξ (pr p) : ℂ) - γ (pr p)‖ ^ 2 := by
  have h1 := Complex.abs_arg_le_pi ((ξ / γ) (pr p) : ℂ)
  change |ang ξ γ p| ≤ Real.pi at h1
  rw [← norm_div_sub_one, ← exp_ang]
  set u := ang ξ γ p
  have h2 : ‖Complex.exp (u * Complex.I) - 1‖ = 2 * |Real.sin (u / 2)| := by
    have := Complex.norm_exp_I_mul_ofReal_sub_one u
    rw [mul_comm] at this
    rw [this, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  have h3 : 2 / Real.pi * |u / 2| ≤ |Real.sin (u / 2)| :=
    Real.mul_abs_le_abs_sin (by rw [abs_div, abs_two]; linarith)
  rw [h2]
  have h4 : |u / 2| = |u| / 2 := by rw [abs_div, abs_two]
  have h5 : |u| / 4 ≤ |Real.sin (u / 2)| := by
    refine le_trans ?_ h3
    rw [h4]
    have h6 : 1 / 2 ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
    nlinarith [abs_nonneg u]
  rw [← sq_abs u]
  nlinarith [abs_nonneg u]

end PythagoreanAverages

end
