import Conjectures.PythagoreanAverages.LocalPhase
import Conjectures.PythagoreanAverages.Concentration

/-!
# Pythagorean averages: a single class of nonpretentious phases

Decay of the averages when the spectral measure of the first function is carried by the class of
one nonpretentious phase.  The translate by a ratio depends, after a twist and up to a small
mean square error, only on the valuations at finitely many primes.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter MeasureTheory Topology
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The twisted translate `conj γ(g) T_g f`. -/
def twistOp (U : Rep H) (γ : Phase) (f : H) (g : PosRat) : H := conj (γ g : ℂ) • U.op g f

theorem norm_twistOp_sub_sq {U : Rep H} {f : H} {ν : Measure Phase} (hν : IsSpec U f ν) (γ : Phase)
    (g k : PosRat) : ‖twistOp U γ f g - twistOp U γ f k‖ ^ 2 =
      ∫ ξ, ‖((ξ / γ) g : ℂ) - (ξ / γ) k‖ ^ 2 ∂ν := by
  have h := hν.norm_sum_sq (univ : Finset Bool)
    (fun b => if b then conj (γ g : ℂ) else -conj (γ k : ℂ)) fun b => if b then g else k
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, neg_smul, neg_mul,
    ← sub_eq_add_neg] at h
  rw [twistOp, twistOp, h]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [phase_div]
  rw [mul_comm (ξ g : ℂ), mul_comm (ξ k : ℂ)]

/-- A twisted translate close on average to all those of a finite family. -/
theorem exists_sample {U : Rep H} {f : H} {ν : Measure Phase} (hν : IsSpec U f ν) (γ : Phase)
    {T : Finset (ℕ × ℕ)} (hT : T.Nonempty) (g : ℕ × ℕ → PosRat) {A : Set Phase}
    (hA : MeasurableSet A) {w : ℝ} (hw0 : 0 ≤ w)
    (hw : ∀ ξ ∈ A, ∃ z : ℂ, ∑ x ∈ T, ‖((ξ / γ) (g x) : ℂ) - z‖ ^ 2 ≤ w) :
    ∃ d : PosRat, ∑ x ∈ T, ‖twistOp U γ f (g x) - twistOp U γ f d‖ ^ 2 ≤
      4 * w * ν.real Set.univ + 4 * T.card * ν.real Aᶜ := by
  have := hν.finite
  have hm : ∀ a : PosRat, Measurable fun ξ : Phase => ((ξ / γ) a : ℂ) := fun a => by
    simp only [phase_div]; exact (measurable_eval a).mul_const _
  have hle2 : ∀ (ξ : Phase) (a b : PosRat), ‖((ξ / γ) a : ℂ) - (ξ / γ) b‖ ^ 2 ≤ 4 := by
    intro ξ a b
    have h1 : ‖((ξ / γ) a : ℂ) - (ξ / γ) b‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_phase, norm_phase]; norm_num
    calc _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = 4 := by norm_num
  have hint : ∀ a b : PosRat, Integrable (fun ξ : Phase => ‖((ξ / γ) a : ℂ) - (ξ / γ) b‖ ^ 2) ν :=
    fun a b => Integrable.of_bound (((hm a).sub (hm b)).norm.pow_const 2).aestronglyMeasurable 4
      (.of_forall fun ξ => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle2 ξ a b)
  have hc : 0 < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  have h1 : ∑ y ∈ T, ∑ x ∈ T, ‖twistOp U γ f (g x) - twistOp U γ f (g y)‖ ^ 2 ≤
      ∑ _y ∈ T, (4 * w * ν.real Set.univ + 4 * T.card * ν.real Aᶜ) := by
    simp only [norm_twistOp_sub_sq hν]
    simp only [← integral_finsetSum T fun x _ => hint (g x) _]
    rw [← integral_finsetSum T fun y _ => integrable_finsetSum T fun x _ => hint (g x) (g y),
      sum_const, nsmul_eq_mul]
    have h2 : ∀ ξ : Phase, ∑ y ∈ T, ∑ x ∈ T, ‖((ξ / γ) (g x) : ℂ) - (ξ / γ) (g y)‖ ^ 2 ≤
        4 * T.card * w + Aᶜ.indicator (fun _ => 4 * (T.card : ℝ) ^ 2) ξ := by
      intro ξ
      by_cases hξ : ξ ∈ A
      · rw [Set.indicator_of_notMem (by simpa using hξ), add_zero]
        obtain ⟨z, hz⟩ := hw ξ hξ
        have h3 : ∀ y ∈ T, ∑ x ∈ T, ‖((ξ / γ) (g x) : ℂ) - (ξ / γ) (g y)‖ ^ 2 ≤
            2 * w + 2 * T.card * ‖((ξ / γ) (g y) : ℂ) - z‖ ^ 2 := by
          intro y _
          refine (sum_le_sum fun x _ => norm_sub_sq_le _ z _).trans ?_
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, norm_sub_rev z]
          linarith
        refine (sum_le_sum h3).trans ?_
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
        nlinarith
      · rw [Set.indicator_of_mem (by simpa using hξ)]
        refine (sum_le_sum fun y _ => sum_le_sum fun x _ => hle2 ξ _ _).trans ?_
        simp only [sum_const, nsmul_eq_mul]
        nlinarith [mul_nonneg hc.le hw0]
    refine (integral_mono (integrable_finsetSum T fun y _ =>
      integrable_finsetSum T fun x _ => hint (g x) (g y))
      ((integrable_const _).add ((integrable_const _).indicator hA.compl)) h2).trans (le_of_eq ?_)
    rw [integral_add' (integrable_const _) ((integrable_const _).indicator hA.compl),
      integral_indicator hA.compl, integral_const, integral_const, smul_eq_mul, smul_eq_mul]
    simp only [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    ring
  obtain ⟨y, _, hy⟩ := exists_le_of_sum_le hT h1
  exact ⟨g y, hy⟩

/-- The phases at small distance from `γ` at all primes above `M`. -/
def nearSet (γ : Phase) (η : ℝ) (M : ℕ) : Set Phase :=
  {ξ | ∀ X, ∑ p ∈ primesIn M X, sqTerm ξ γ p ≤ η}

theorem measurable_sum_sqTerm (γ : Phase) (T : Finset ℕ) :
    Measurable fun ξ : Phase => ∑ p ∈ T, sqTerm ξ γ p := by
  refine Finset.measurable_sum _ fun p _ => ?_
  unfold sqTerm
  exact (((measurable_eval _).sub measurable_const).norm.pow_const 2).div_const _

theorem measurableSet_nearSet (γ : Phase) (η : ℝ) (M : ℕ) : MeasurableSet (nearSet γ η M) := by
  have h : nearSet γ η M = ⋂ X, {ξ | ∑ p ∈ primesIn M X, sqTerm ξ γ p ≤ η} := by
    ext ξ; simp only [nearSet, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h]
  exact MeasurableSet.iInter fun X =>
    measurableSet_le (measurable_sum_sqTerm γ _) measurable_const

theorem primesIn_subset {M M' X : ℕ} (h : M ≤ M') : primesIn M' X ⊆ primesIn M X := fun p hp => by
  rw [mem_primesIn] at hp ⊢; exact ⟨hp.1, by omega, hp.2.2⟩

theorem nearSet_mono (γ : Phase) (η : ℝ) : Monotone (nearSet γ η) := fun _ _ h _ hξ X =>
  (sum_le_sum_of_subset_of_nonneg (primesIn_subset h) fun _ _ _ => sqTerm_nonneg _ _ _).trans (hξ X)

theorem phaseClass_subset (γ : Phase) {η : ℝ} (hη : 0 < η) :
    phaseClass γ ⊆ ⋃ M, nearSet γ η M := by
  classical
  intro ξ hξ
  have h : Summable fun p : Nat.Primes => sqTerm ξ γ p := hξ
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp h η hη
  refine Set.mem_iUnion.mpr ⟨s.sup fun p => (p : ℕ), fun X => ?_⟩
  set t : Finset Nat.Primes := (primesIn (s.sup fun p => (p : ℕ)) X).subtype Nat.Prime
  have ht : Disjoint t s := disjoint_left.mpr fun p hp hps => by
    have h1 := (mem_primesIn.mp (mem_subtype.mp hp)).2.1
    have h2 : (p : ℕ) ≤ s.sup fun p => (p : ℕ) :=
      le_sup (f := fun p : Nat.Primes => (p : ℕ)) hps
    omega
  have h1 := hs t ht
  rw [Real.norm_of_nonneg (sum_nonneg fun p _ => sqTerm_nonneg _ _ _)] at h1
  refine le_trans (le_of_eq ?_) h1.le
  exact (sum_subtype_of_mem (fun p => sqTerm ξ γ p) fun p hp => (mem_primesIn.mp hp).1).symm

theorem tendsto_nearSet {ν : Measure Phase} [IsFiniteMeasure ν] {γ : Phase}
    (h : ν (phaseClass γ)ᶜ = 0) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun M => ν.real (nearSet γ η M)ᶜ) atTop (𝓝 0) := by
  have h1 := tendsto_measure_iInter_atTop (μ := ν) (s := fun M => (nearSet γ η M)ᶜ)
    (fun M => (measurableSet_nearSet γ η M).compl.nullMeasurableSet)
    (fun _ _ h => Set.compl_subset_compl.mpr (nearSet_mono γ η h)) ⟨0, measure_ne_top _ _⟩
  rw [← Set.compl_iUnion, measure_mono_null
    (Set.compl_subset_compl.mpr (phaseClass_subset γ hη)) h] at h1
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1

/-- The part of the first ratio composed of the primes above `M`. -/
def bigPart (q : Fin 3 → Quad) (M N : ℕ) (x : ℕ × ℕ) : PosRat :=
  ratPart ((q 0).val x.1 x.2) ((q 2).val x.1 x.2) (primesIn M (2 * N ^ 2))

/-- **Twisted translates by the large part of a ratio are nearly constant**, in mean square. -/
theorem exists_common_translate {U : Rep H} {f : H} {ν : Measure Phase} (hν : IsSpec U f ν)
    {γ : Phase} (hγ : ν (phaseClass γ)ᶜ = 0) {q : Fin 3 → Quad} (hq : Function.Injective q)
    {c : ℕ} (hc : ∀ j, (q j).slope ≤ c) (hc2 : c ≤ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ᶠ N : ℕ in atTop, ∃ d : PosRat,
      ∑ x ∈ tri c N, ‖twistOp U γ f (bigPart q M N x) - twistOp U γ f d‖ ^ 2 ≤
        ε * (N : ℝ) ^ 2 := by
  have := hν.finite
  set V := ν.real Set.univ with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set K : ℝ := 384 + 5120 * 60 ^ 2 with hK
  set δ := ε / (16 * (V + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδV : 12 * δ * V ≤ 3 / 4 * ε := by
    have : 16 * (V + 1) * δ = ε := by rw [hδ]; field_simp
    nlinarith
  have hη : 0 < δ / K := by positivity
  obtain ⟨M, hM1, hM2⟩ := ((tendsto_nearSet hγ hη).eventually_le_const
    (show (0 : ℝ) < ε / 16 by positivity)).and
      (eventually_ge_atTop (max 7 ⌈52 / δ⌉₊)) |>.exists
  refine ⟨M, ?_⟩
  have hM7 : 7 ≤ M := (le_max_left _ _).trans hM2
  have hMδ : 52 / δ ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hM2)
  have hθ : (0 : ℝ) < 1 / 10 := by norm_num
  filter_upwards [(tendsto_scale hθ).eventually_ge_atTop (max M ⌈384 / δ⌉₊), large_factors_le hθ,
    eventually_ge_atTop 6] with N hY hlarge hN
  set Y := scale (1 / 10) N with hYdef
  have hMY : M ≤ Y := (le_max_left _ _).trans hY
  have hYδ : 384 / δ ≤ Y := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hY)
  have hY10 : Y ^ 10 ≤ N := scale_pow_le 10 (by norm_num) (by omega)
  have hY1 : 1 ≤ Y := by omega
  have hY2 : Y ^ 2 ≤ N := (Nat.pow_le_pow_right hY1 (by norm_num)).trans hY10
  have hY5 : (Y : ℝ) ^ 4 * Y ≤ N := by
    have : Y ^ 4 * Y ≤ N := (Nat.pow_le_pow_right (n := Y) hY1 (show 5 ≤ 10 by norm_num)).trans hY10
    exact_mod_cast this
  have hYN : Y ≤ 2 * N ^ 2 := by
    have := Nat.le_self_pow (show 2 ≠ 0 by norm_num) Y
    nlinarith
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨d, hd⟩ := exists_sample hν γ (card_pos.mp (tri_nonempty hc2 hN)) (bigPart q M N)
    (measurableSet_nearSet γ (δ / K) M) (w := 3 * δ * (N : ℝ) ^ 2) (by positivity) fun ξ hξ => by
      obtain ⟨z, hz⟩ := phase_concentration hq hc 0 aexp_eq hM7 hMY hYN hY2 (l := 60) (by norm_num)
        (fun a ha haN => (hlarge a _ ha haN).trans (by norm_num)) ξ γ
      refine ⟨z, hz.trans ?_⟩
      have h1 : 52 * (N : ℝ) ^ 2 / M ≤ δ * (N : ℝ) ^ 2 := by
        rw [div_le_iff₀ hMpos]
        rw [div_le_iff₀ hδ0] at hMδ
        nlinarith [sq_nonneg (N : ℝ)]
      have h2 : 384 * (Y : ℝ) ^ 4 * N ≤ δ * (N : ℝ) ^ 2 := by
        rw [div_le_iff₀ hδ0] at hYδ
        have h3 : 384 * (Y : ℝ) ^ 4 ≤ δ * N := by
          calc 384 * (Y : ℝ) ^ 4 ≤ (Y * δ) * (Y : ℝ) ^ 4 := by gcongr
            _ = δ * ((Y : ℝ) ^ 4 * Y) := by ring
            _ ≤ _ := by gcongr
        nlinarith
      have h3 : K * (N : ℝ) ^ 2 * ∑ p ∈ primesIn M (2 * N ^ 2), sqTerm ξ γ p ≤
          δ * (N : ℝ) ^ 2 := by
        calc _ ≤ K * (N : ℝ) ^ 2 * (δ / K) := by gcongr; exact hξ _
          _ = _ := by field_simp
      linarith
  refine ⟨d, hd.trans ?_⟩
  have hcard : ((tri c N).card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have := card_le_card (tri_subset_box c N)
    rw [card_box] at this; exact_mod_cast this
  have h4 : 4 * ((tri c N).card : ℝ) * ν.real (nearSet γ (δ / K) M)ᶜ ≤
      4 * (N : ℝ) ^ 2 * (ε / 16) := by gcongr
  have h5 : 4 * (3 * δ * (N : ℝ) ^ 2) * V = (12 * δ * V) * (N : ℝ) ^ 2 := by ring
  rw [h5]
  have := mul_le_mul_of_nonneg_right hδV (sq_nonneg (N : ℝ))
  linarith

end PythagoreanAverages

end
