import Conjectures.PythagoreanAverages.CharModel
import Conjectures.PythagoreanAverages.SingleClass

/-!
# Pythagorean averages: phases that agree outside a sparse set of primes

If almost every phase in the spectral measure of a vector agrees with a fixed phase outside a set
of primes of finite reciprocal sum, then the twisted translates of the vector by the large part of
a ratio are close to the vector, in mean square.  Scalar averages converge for the residue classes
of the valuations at the small primes.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter MeasureTheory Topology
open scoped InnerProductSpace ComplexConjugate

open scoped Classical in
/-- `1 / p` if the phases differ at `p`, and `0` otherwise. -/
def diffTerm (ξ γ : Phase) (p : ℕ) : ℝ := (if (ξ (pr p) : ℂ) = γ (pr p) then 0 else 1) / (p : ℝ)

theorem diffTerm_nonneg (ξ γ : Phase) (p : ℕ) : 0 ≤ diffTerm ξ γ p := by
  unfold diffTerm; split_ifs <;> positivity

/-- The phases agree outside a set of primes of finite reciprocal sum. -/
def Same (ξ γ : Phase) : Prop := Summable fun p : Nat.Primes => diffTerm ξ γ p

theorem NearChar.same {ξ γ : Phase} {k : ℕ} {χ : DirichletCharacter ℂ k} (h : NearChar ξ χ)
    (h' : NearChar γ χ) : Same ξ γ := by
  refine Summable.of_nonneg_of_le (fun p => diffTerm_nonneg _ _ _) (fun p => ?_) (h.add h')
  have hp : (0 : ℝ) ≤ 1 / (p : ℕ) := by positivity
  unfold diffTerm phaseFun
  by_cases h1 : (ξ (pr p) : ℂ) = γ (pr p)
  · rw [ite_eq_left h1, zero_div]; split_ifs <;> positivity
  by_cases h2 : (ξ (pr p) : ℂ) = χ ((p : ℕ) : ZMod k)
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right fun h3 => h1 (h2.trans h3.symm)]; simp
  · rw [ite_eq_right h1, ite_eq_right h2]
    refine le_add_of_nonneg_right ?_
    split_ifs <;> positivity

theorem NearChar.mul_small {γ : Phase} {k : ℕ} {χ : DirichletCharacter ℂ k} (h : NearChar γ χ)
    (M : ℕ) (ω : Nat.primesLE M → Circle) : NearChar (γ * smallPhase M ω) χ := by
  refine Summable.of_norm_bounded_eventually h ?_
  have hfin : {p : Nat.Primes | (p : ℕ) ≤ M}.Finite :=
    Set.Finite.of_finite_image ((Set.finite_Iic M).subset (by rintro _ ⟨p, hp, rfl⟩; exact hp))
      Nat.Primes.coe_nat_injective.injOn
  filter_upwards [hfin.compl_mem_cofinite] with p hp
  have h1 : phaseFun (γ * smallPhase M ω) p = phaseFun γ p := by
    have h2 : (γ * smallPhase M ω) (pr p) = γ (pr p) * smallPhase M ω (pr p) := rfl
    unfold phaseFun
    rw [h2, smallPhase_large M ω p.2 (not_le.mp hp), mul_one]
  rw [h1, Real.norm_of_nonneg (by split_ifs <;> positivity)]

theorem measurableSet_nearChar {k : ℕ} (χ : DirichletCharacter ℂ k) :
    MeasurableSet {ξ : Phase | NearChar ξ χ} := by
  classical
  have h : {ξ : Phase | NearChar ξ χ} = ⋃ C : ℕ, ⋂ s : Finset Nat.Primes, {ξ : Phase |
      ∑ p ∈ s, (if phaseFun ξ p = χ ((p : ℕ) : ZMod k) then 0 else 1) / ((p : ℕ) : ℝ) ≤ C} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    exact summable_iff_bound fun p => by split_ifs <;> positivity
  rw [h]
  refine MeasurableSet.iUnion fun C => MeasurableSet.iInter fun s => ?_
  refine measurableSet_le (Finset.measurable_sum _ fun p _ => ?_) measurable_const
  exact (Measurable.ite (measurableSet_eq_fun (measurable_eval _) measurable_const)
    measurable_const measurable_const).div_const _

/-- The phases with small difference from `γ` at the primes above `M`. -/
def closeSet (γ : Phase) (η : ℝ) (M : ℕ) : Set Phase :=
  {ξ | ∀ X, ∑ p ∈ primesIn M X, diffTerm ξ γ p ≤ η}

theorem measurableSet_closeSet (γ : Phase) (η : ℝ) (M : ℕ) : MeasurableSet (closeSet γ η M) := by
  classical
  have h : closeSet γ η M = ⋂ X, {ξ | ∑ p ∈ primesIn M X, diffTerm ξ γ p ≤ η} := by
    ext ξ; simp only [closeSet, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h]
  refine MeasurableSet.iInter fun X =>
    measurableSet_le (Finset.measurable_sum _ fun p _ => ?_) measurable_const
  unfold diffTerm
  exact (Measurable.ite (measurableSet_eq_fun (measurable_eval _) measurable_const)
    measurable_const measurable_const).div_const _

theorem tendsto_closeSet {ν : Measure Phase} [IsFiniteMeasure ν] {γ : Phase}
    (h : ∀ᵐ ξ ∂ν, Same ξ γ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun M => ν.real (closeSet γ η M)ᶜ) atTop (𝓝 0) := by
  have hmono : Monotone (closeSet γ η) := fun _ _ h _ hξ X =>
    (sum_le_sum_of_subset_of_nonneg (primesIn_subset h)
      fun _ _ _ => diffTerm_nonneg _ _ _).trans (hξ X)
  have h1 := tendsto_measure_iInter_atTop (μ := ν) (s := fun M => (closeSet γ η M)ᶜ)
    (fun M => (measurableSet_closeSet γ η M).compl.nullMeasurableSet)
    (fun _ _ h => Set.compl_subset_compl.mpr (hmono h)) ⟨0, measure_ne_top _ _⟩
  have h2 : ν (⋃ M, closeSet γ η M)ᶜ = 0 := by
    refine measure_mono_null (fun ξ hξ => ?_) (ae_iff.mp h)
    refine fun hs => hξ ?_
    obtain ⟨M, hM⟩ := exists_tail_le (diffTerm_nonneg ξ γ) hs hη
    exact Set.mem_iUnion.mpr ⟨M, hM M le_rfl⟩
  rw [← Set.compl_iUnion, h2] at h1
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1

/-- The twist by the large part of a ratio is trivial unless a prime where the phases differ
divides one of the forms. -/
theorem div_bigPart_eq_one {q : Fin 3 → Quad} {c : ℕ} (hc : ∀ j, (q j).slope ≤ c) {M N : ℕ}
    {ξ γ : Phase} {E : Finset ℕ} (hE : ∀ p ∈ primesIn M (2 * N ^ 2),
      (ξ (pr p) : ℂ) ≠ γ (pr p) → p ∈ E) {x : ℕ × ℕ} (hx : x ∈ tri c N) (h : ¬ SparseBad q E x) :
    (ξ / γ) (bigPart q M N x) = 1 := by
  have hx' := mem_tri.mp hx
  have hpos := fun i => (q i).val_pos (hc i) hx'.2 hx'.1.2.1
  rw [bigPart, ratPart, map_prod]
  refine prod_eq_one fun p hp => ?_
  rw [map_zpow]
  by_cases h1 : (ξ (pr p) : ℂ) = γ (pr p)
  · have h2 : (ξ / γ) (pr p) = 1 := by
      change ξ (pr p) / γ (pr p) = 1
      rw [Circle.ext h1, div_self']
    rw [h2, one_zpow]
  · have h3 : ∀ i, ((q i).val x.1 x.2).factorization p = 0 := fun i =>
      Nat.factorization_eq_zero_of_not_dvd fun hd =>
        h ⟨(p, i), mem_product.mpr ⟨hE p hp h1, mem_univ _⟩, hd⟩
    rw [h3, h3]; simp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Twisted translates by the large part of a ratio are close to the vector**, in mean square,
if almost all phases of its spectral measure agree with `γ` outside a sparse set of primes. -/
theorem exists_twist_close {U : Rep H} {f : H} {ν : Measure Phase} (hν : IsSpec U f ν)
    {γ : Phase} (hγ : ∀ᵐ ξ ∂ν, Same ξ γ) {q : Fin 3 → Quad} {c : ℕ}
    (hc : ∀ j, (q j).slope ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ N : ℕ, ∑ x ∈ tri c N, ‖twistOp U γ f (bigPart q M N x) - f‖ ^ 2 ≤
      ε * (N : ℝ) ^ 2 := by
  classical
  have := hν.finite
  set V := ν.real Set.univ with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set η := ε / (2 * (960 * (V + 1))) with hη
  have hη0 : 0 < η := by positivity
  have hηV : 960 * η * V ≤ ε / 2 := by
    have : 960 * (V + 1) * η = ε / 2 := by rw [hη]; field_simp
    nlinarith
  obtain ⟨M, hM⟩ := ((tendsto_closeSet hγ hη0).eventually_le_const
    (show (0 : ℝ) < ε / 8 by positivity)).exists
  refine ⟨M, fun N => ?_⟩
  have hf : twistOp U γ f 1 = f := by rw [twistOp, op_one, map_one]; simp
  have e1 : ∀ x ∈ tri c N, ‖twistOp U γ f (bigPart q M N x) - f‖ ^ 2 =
      ∫ ξ, ‖((ξ / γ) (bigPart q M N x) : ℂ) - 1‖ ^ 2 ∂ν := fun x _ => by
    have := norm_twistOp_sub_sq hν γ (bigPart q M N x) 1
    rw [hf] at this
    rw [this]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    beta_reduce
    rw [map_one (ξ / γ), Circle.coe_one]
  have hm : ∀ a : PosRat, Measurable fun ξ : Phase => ((ξ / γ) a : ℂ) := fun a => by
    simp only [phase_div]; exact (measurable_eval a).mul_const _
  have hle : ∀ (ξ : Phase) (a : PosRat), ‖((ξ / γ) a : ℂ) - 1‖ ^ 2 ≤ 4 := by
    intro ξ a
    have h1 : ‖((ξ / γ) a : ℂ) - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_phase, norm_one]; norm_num
    calc _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = 4 := by norm_num
  have hint : ∀ a : PosRat, Integrable (fun ξ : Phase => ‖((ξ / γ) a : ℂ) - 1‖ ^ 2) ν := fun a =>
    Integrable.of_bound (((hm a).sub measurable_const).norm.pow_const 2).aestronglyMeasurable 4
      (.of_forall fun ξ => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle ξ a)
  rw [sum_congr rfl e1, ← integral_finsetSum _ fun x _ => hint _]
  set S := closeSet γ η M with hS
  have hSm : MeasurableSet S := measurableSet_closeSet γ η M
  have h2 : ∀ ξ : Phase, ∑ x ∈ tri c N, ‖((ξ / γ) (bigPart q M N x) : ℂ) - 1‖ ^ 2 ≤
      960 * η * (N : ℝ) ^ 2 + Sᶜ.indicator (fun _ => 4 * (N : ℝ) ^ 2) ξ := by
    intro ξ
    by_cases hξ : ξ ∈ S
    · rw [Set.indicator_of_notMem (by simpa using hξ), add_zero]
      set E := (primesIn M (2 * N ^ 2)).filter fun p => (ξ (pr p) : ℂ) ≠ γ (pr p)
      have h3 : ∀ x ∈ tri c N, ‖((ξ / γ) (bigPart q M N x) : ℂ) - 1‖ ^ 2 ≤
          4 * if SparseBad q E x then 1 else 0 := by
        intro x hx
        split_ifs with h
        · rw [mul_one]; exact hle ξ _
        · rw [div_bigPart_eq_one hc (fun p hp hne => mem_filter.mpr ⟨hp, hne⟩) hx h]; simp
      refine (sum_le_sum h3).trans ?_
      rw [← mul_sum, sum_boole]
      have h4 := cnt_sparse_le q hc (E := E) (fun p hp => (mem_primesIn.mp (mem_filter.mp hp).1).1) N
      have h5 : ∑ p ∈ E, 1 / (p : ℝ) ≤ η := by
        refine le_trans (le_of_eq ?_) (hξ (2 * N ^ 2))
        rw [sum_filter]
        refine sum_congr rfl fun p _ => ?_
        unfold diffTerm
        by_cases h : (ξ (pr p) : ℂ) = γ (pr p)
        · rw [ite_eq_right (not_not.mpr h), ite_eq_left h, zero_div]
        · rw [ite_eq_left h, ite_eq_right h]
      have h6 : 240 * (N : ℝ) ^ 2 * ∑ p ∈ E, 1 / (p : ℝ) ≤ 240 * (N : ℝ) ^ 2 * η := by gcongr
      unfold cnt at h4
      linarith
    · rw [Set.indicator_of_mem (by simpa using hξ)]
      refine (sum_le_sum fun x _ => hle ξ _).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have h3 := card_tri_le c N
      have h4 : 0 ≤ 960 * η * (N : ℝ) ^ 2 := by positivity
      linarith
  refine (integral_mono (integrable_finsetSum _ fun x _ => hint _)
    ((integrable_const _).add ((integrable_const _).indicator hSm.compl)) h2).trans ?_
  rw [integral_add' (integrable_const _) ((integrable_const _).indicator hSm.compl),
    integral_indicator hSm.compl, integral_const, integral_const, smul_eq_mul, smul_eq_mul]
  simp only [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  change V * (960 * η * (N : ℝ) ^ 2) + ν.real Sᶜ * (4 * (N : ℝ) ^ 2) ≤ ε * (N : ℝ) ^ 2
  have h3 := mul_le_mul_of_nonneg_right hM (show 0 ≤ 4 * (N : ℝ) ^ 2 by positivity)
  have h4 := mul_le_mul_of_nonneg_right hηV (sq_nonneg (N : ℝ))
  linarith

/-- Scalar averages on a residue class of the valuations at small primes converge, if the first
phase is near a character and the second is either not pretentious or near a character. -/
theorem scalar_converge_residue (hFKM : FKMTheorem) {q : Fin 3 → Quad}
    (hq : Function.Injective q) {c : ℕ} (hc : ∀ j, (q j).slope ≤ c) (h1 : q 1 ≠ .add) {γ : Phase}
    {k : ℕ} [NeZero k] {χ : DirichletCharacter ℂ k} (hγ : NearChar γ χ) {ψ : Phase}
    (hψ : ψ ∉ pretSet ∨ ∃ (l : ℕ) (_ : NeZero l) (χ' : DirichletCharacter ℂ l), NearChar ψ χ')
    {M L : ℕ} [NeZero L] (t : Nat.primesLE M → ZMod L) :
    ∃ w : ℂ, Tendsto (fun N : ℕ => ((N : ℂ) ^ 2)⁻¹ * ∑ x ∈ tri c N,
      (if valRes q M L x = t then (1 : ℂ) else 0) * ((γ (ratA q x) : ℂ) * ψ (ratB q x)))
      atTop (𝓝 w) := by
  have key : ∀ j : Nat.primesLE M → ZMod L, ∃ w : ℂ, Tendsto (fun N : ℕ => ((N : ℂ) ^ 2)⁻¹ *
      ∑ x ∈ tri c N, ((γ * smallPhase M fun p => ZMod.toCircle (j p)) (ratA q x) : ℂ) *
        ψ (ratB q x)) atTop (𝓝 w) := by
    intro j
    rcases hψ with hψ | ⟨l, hl, χ', hψ⟩
    · refine ⟨0, (scalar_decay hFKM (hq.comp (Equiv.swap 0 1).injective) (fun j => hc _) h1 hψ
        (γ * smallPhase M fun p => ZMod.toCircle (j p))).congr fun N => ?_⟩
      congr 1
      exact sum_congr rfl fun x _ => mul_comm _ _
    · exact scalar_converge hc (hγ.mul_small M _) hψ
  choose w hw using key
  refine ⟨_, (tendsto_finsetSum (univ : Finset (Nat.primesLE M → ZMod L)) fun j _ =>
    (hw j).const_mul
      ((L : ℂ)⁻¹ ^ (Nat.primesLE M).card * ∏ p, (ZMod.toCircle (-(j p * t p)) : ℂ))).congr
    fun N => ?_⟩
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [indicator_expand hc hx t, sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [phase_mul]; ring

end PythagoreanAverages

end
