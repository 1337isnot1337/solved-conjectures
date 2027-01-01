import Conjectures.PythagoreanAverages.Hypothesis
import Mathlib.Probability.Independence.InfinitePi

/-!
# Pythagorean averages: a Bernoulli shift with infinitely many prime maps

For the two-sided Bernoulli shift `S` over a probability space and the action with
`T_p = S ^ ⌊log log p⌋`, the centered indicator of a one-coordinate event satisfies condition (C).
Its images under primes with distinct exponents are orthogonal, the exponents are unbounded, and
the set of all its prime images is not precompact.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter MeasureTheory
open scoped InnerProductSpace ENNReal ComplexConjugate

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The two-sided shift on `Ω^ℤ`. -/
def bernoulliShift (Ω : Type*) : Equiv.Perm (ℤ → Ω) where
  toFun x n := x (n + 1)
  invFun x n := x (n - 1)
  left_inv x := by funext n; simp
  right_inv x := by funext n; simp

omit [MeasurableSpace Ω] in
theorem bernoulliShift_zpow (z : ℤ) (x : ℤ → Ω) (n : ℤ) :
    (bernoulliShift Ω ^ z) x n = x (n + z) := by
  induction z generalizing x n with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
    change x (n + k + 1) = _
    rw [add_assoc]
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    change x (n + -k - 1) = _
    congr 1; ring

theorem measurable_bernoulliShift_symm : Measurable (bernoulliShift Ω).symm :=
  Measurable.of_eval fun n => measurable_pi_apply (n - 1)

variable (P : Measure Ω) [IsProbabilityMeasure P]

/-- The product measure on `Ω^ℤ`. -/
abbrev bernoulliMeasure : Measure (ℤ → Ω) := Measure.infinitePi fun _ => P

theorem preserves_bernoulliShift :
    MeasurePreserving (bernoulliShift Ω) (bernoulliMeasure P) (bernoulliMeasure P) :=
  ⟨Measurable.of_eval fun n => measurable_pi_apply (n + 1),
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => P) (add_left_injective (1 : ℤ))⟩

/-- The centered indicator of the event `x 0 ∈ B`. -/
def centeredCoord (B : Set Ω) (x : ℤ → Ω) : ℂ := B.indicator (fun _ => (1 : ℂ)) (x 0) - P.real B

variable {P} {B : Set Ω}

theorem memLp_centered (hB : MeasurableSet B) (p : ℝ≥0∞) :
    MemLp (fun ω => B.indicator (fun _ => (1 : ℂ)) ω - P.real B) p P :=
  ((memLp_const 1).indicator hB.nullMeasurableSet).sub (memLp_const _)

theorem memLp_centeredCoord (hB : MeasurableSet B) (p : ℝ≥0∞) :
    MemLp (centeredCoord P B) p (bernoulliMeasure P) :=
  (memLp_centered hB p).comp_measurePreserving (measurePreserving_eval_infinitePi _ 0)

theorem integral_centered (hB : MeasurableSet B) :
    ∫ ω, (B.indicator (fun _ => (1 : ℂ)) ω - P.real B) ∂P = 0 := by
  rw [integral_sub ((integrable_const _).indicator hB) (integrable_const _),
    integral_indicator hB, setIntegral_const, integral_const]
  simp

/-- **Distinct powers of the shift give orthogonal images** of the centered indicator. -/
theorem integral_shift_mul_eq_zero (hB : MeasurableSet B) {a b : ℤ} (hab : a ≠ b) :
    ∫ x, centeredCoord P B ((bernoulliShift Ω ^ a) x) *
      conj (centeredCoord P B ((bernoulliShift Ω ^ b) x)) ∂(bernoulliMeasure P) = 0 := by
  set g : Ω → ℂ := fun ω => B.indicator (fun _ => (1 : ℂ)) ω - P.real B
  have hg : AEStronglyMeasurable g P := (memLp_centered hB 2).aestronglyMeasurable
  have hg' : AEStronglyMeasurable (fun ω => conj (g ω)) P :=
    Complex.continuous_conj.comp_aestronglyMeasurable hg
  have h1 : ∀ x, centeredCoord P B ((bernoulliShift Ω ^ a) x) *
      conj (centeredCoord P B ((bernoulliShift Ω ^ b) x)) =
      (fun y : Ω × Ω => g y.1 * conj (g y.2)) (x a, x b) := fun x => by
    simp only [centeredCoord, bernoulliShift_zpow, zero_add]; rfl
  have h2 := Measure.infinitePi_map_eval_prod (P := fun _ : ℤ => P) hab
  simp only [h1]
  have h3 := integral_map (μ := bernoulliMeasure P) (φ := fun x : ℤ → Ω => (x a, x b))
    (f := fun y : Ω × Ω => g y.1 * conj (g y.2)) (by fun_prop)
    (by rw [h2]; exact (hg.comp_fst).mul hg'.comp_snd)
  rw [← h3, h2, integral_prod_mul g fun ω => conj (g ω), integral_centered hB, zero_mul]

variable (P) in
/-- The action by `T_p = S ^ ⌊log log p⌋` for the Bernoulli shift `S`. -/
def bernoulliAction : MultAction (bernoulliMeasure P) :=
  MultAction.loglogAction (bernoulliShift Ω) (preserves_bernoulliShift P)
    measurable_bernoulliShift_symm

theorem bernoulliAction_prime {p : ℕ} (hp : p.Prime) :
    (bernoulliAction P).T p.toPNat' = bernoulliShift Ω ^ ⌊Real.log (Real.log p)⌋ :=
  MultAction.powerAction_prime _ (preserves_bernoulliShift P) measurable_bernoulliShift_symm _ hp

/-- The centered indicator satisfies condition (C). -/
theorem conditionC_bernoulli (hB : MeasurableSet B) :
    (bernoulliAction P).ConditionC (centeredCoord P B) :=
  MultAction.conditionC_loglog _ (bernoulliShift Ω) (fun _ hp => bernoulliAction_prime hp)
    (memLp_centeredCoord hB 2)

/-- The exponents `⌊log log p⌋` are unbounded. -/
theorem infinite_loglog :
    (Set.range fun p : Nat.Primes => ⌊Real.log (Real.log (p : ℕ))⌋).Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (Real.exp (Real.exp (b + 1)))
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes n
  have h1 : Real.exp (Real.exp (b + 1)) ≤ p := hn.trans (by exact_mod_cast hnp)
  have h2 : Real.exp (b + 1) ≤ Real.log p := (Real.le_log_iff_exp_le (by exact_mod_cast hp.pos)).mpr h1
  have h3 : (b + 1 : ℝ) ≤ Real.log (Real.log p) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h2)).mpr h2
  have h4 : b + 1 ≤ ⌊Real.log (Real.log p)⌋ := Int.le_floor.mpr (by exact_mod_cast h3)
  have h5 := hb ⟨⟨p, hp⟩, rfl⟩
  dsimp only at h5
  omega

theorem centeredCoord_ne_zero (hB : MeasurableSet B) (h0 : P B ≠ 0) (h1 : P B ≠ 1) :
    (memLp_centeredCoord (P := P) hB 2).toLp _ ≠ 0 := by
  intro h
  have h2 : centeredCoord P B =ᵐ[bernoulliMeasure P] 0 :=
    (MemLp.coeFn_toLp _).symm.trans ((Lp.ext_iff.mp h).trans (Lp.coeFn_zero _ _ _))
  have h3 : ∫ x, (Function.eval 0 ⁻¹' B).indicator (fun _ => (1 : ℂ)) x *
      centeredCoord P B x ∂(bernoulliMeasure P) = 0 :=
    integral_eq_zero_of_ae (h2.mono fun x hx => by simp [hx])
  have hB' : MeasurableSet (Function.eval 0 ⁻¹' B : Set (ℤ → Ω)) := measurable_pi_apply 0 hB
  have h4 : ∀ x : ℤ → Ω, (Function.eval 0 ⁻¹' B).indicator (fun _ => (1 : ℂ)) x *
      centeredCoord P B x = (Function.eval 0 ⁻¹' B).indicator (fun _ => 1 - (P.real B : ℂ)) x := by
    intro x
    by_cases hx : x 0 ∈ B
    · have hx' : x ∈ (Function.eval 0 ⁻¹' B : Set (ℤ → Ω)) := hx
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx', one_mul, centeredCoord,
        Set.indicator_of_mem hx]
    · have hx' : x ∉ (Function.eval 0 ⁻¹' B : Set (ℤ → Ω)) := hx
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx', zero_mul]
  simp only [h4] at h3
  rw [integral_indicator hB', setIntegral_const,
    (measurePreserving_eval_infinitePi (fun _ : ℤ => P) 0).measureReal_preimage
      hB.nullMeasurableSet, smul_eq_zero] at h3
  rcases h3 with h3 | h3
  · exact h0 ((measureReal_eq_zero_iff).mp h3)
  · have h5 : P.real B = 1 := by exact_mod_cast (sub_eq_zero.mp h3).symm
    exact h1 (by rw [← ENNReal.ofReal_toReal (measure_ne_top P B)]; change ENNReal.ofReal (P.real B) = 1; rw [h5, ENNReal.ofReal_one])

/-- **Condition (C) does not require precompactness.**  For the action with
`T_p = S ^ ⌊log log p⌋` by the Bernoulli shift, the set of the prime images of the centered
indicator of a one-coordinate event of probability strictly between `0` and `1` is not
precompact. -/
theorem not_totallyBounded_bernoulli (hB : MeasurableSet B) (h0 : P B ≠ 0) (h1 : P B ≠ 1) :
    ¬ TotallyBounded (Set.range fun p : Nat.Primes =>
      ((memLp_centeredCoord (P := P) hB 2).comp_measurePreserving
        ((bernoulliAction P).preserves (p : ℕ).toPNat')).toLp _) := by
  intro htb
  set f := (memLp_centeredCoord (P := P) hB 2).toLp _ with hf
  have hf0 : 0 < ‖f‖ := norm_pos_iff.mpr (centeredCoord_ne_zero hB h0 h1)
  let v : Nat.Primes → Lp ℂ 2 (bernoulliMeasure P) := fun p =>
    ((memLp_centeredCoord (P := P) hB 2).comp_measurePreserving
      ((bernoulliAction P).preserves (p : ℕ).toPNat')).toLp _
  have hv : ∀ p, ‖v p‖ = ‖f‖ := fun p => by
    rw [hf, Lp.norm_toLp, Lp.norm_toLp,
      eLpNorm_comp_measurePreserving (memLp_centeredCoord hB 2).aestronglyMeasurable
        ((bernoulliAction P).preserves (p : ℕ).toPNat')]
  have horth : ∀ p p' : Nat.Primes, ⌊Real.log (Real.log (p : ℕ))⌋ ≠ ⌊Real.log (Real.log (p' : ℕ))⌋ →
      ⟪v p', v p⟫_ℂ = 0 := by
    intro p p' hne
    rw [L2.inner_def, ← integral_shift_mul_eq_zero (P := P) hB hne]
    refine integral_congr_ae ?_
    filter_upwards [((memLp_centeredCoord (P := P) hB 2).comp_measurePreserving
        ((bernoulliAction P).preserves (p : ℕ).toPNat')).coeFn_toLp,
      ((memLp_centeredCoord (P := P) hB 2).comp_measurePreserving
        ((bernoulliAction P).preserves (p' : ℕ).toPNat')).coeFn_toLp] with x h2 h3
    change ⟪v p' x, v p x⟫_ℂ = _
    rw [h2, h3, Function.comp, Function.comp, bernoulliAction_prime p.2,
      bernoulliAction_prime p'.2, RCLike.inner_apply]
  have hdist : ∀ p p' : Nat.Primes, ⌊Real.log (Real.log (p : ℕ))⌋ ≠ ⌊Real.log (Real.log (p' : ℕ))⌋ →
      ‖f‖ ≤ dist (v p') (v p) := by
    intro p p' hne
    rw [dist_eq_norm]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [@norm_sub_sq ℂ, horth p p' hne, hv, hv]
    simp
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp htb (‖f‖ / 2) (by positivity)
  have h2 : ∀ p : Nat.Primes, ∃ y ∈ t, dist (v p) y < ‖f‖ / 2 := fun p => by
    obtain ⟨y, hy, hpy⟩ := Set.mem_iUnion₂.mp (hcov ⟨p, rfl⟩)
    exact ⟨y, hy, hpy⟩
  choose y hyt hy using h2
  classical
  refine infinite_loglog (Set.Finite.subset (ht.image fun w => if h : ∃ p, y p = w then
    ⌊Real.log (Real.log ((h.choose : Nat.Primes) : ℕ))⌋ else 0) ?_)
  rintro _ ⟨p, rfl⟩
  have hp : ∃ p', y p' = y p := ⟨p, rfl⟩
  refine ⟨y p, hyt p, ?_⟩
  beta_reduce
  rw [dite_eq_left hp]
  by_contra hne
  have h3 := hdist _ _ hne
  have h4 := hy hp.choose
  rw [hp.choose_spec] at h4
  have h5 := dist_triangle_right (v p) (v hp.choose) (y p)
  linarith [hy p]

end PythagoreanAverages

end
