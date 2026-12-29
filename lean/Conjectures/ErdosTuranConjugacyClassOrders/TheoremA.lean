import Conjectures.ErdosTuranConjugacyClassOrders.Asymp

/-!
# Theorem A

The order of a uniform conjugacy class of `S_n` is close in total variation to the integer with
independent prime exponents `V_p`, where `P(V_p < r) = D(t p^r)`.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory

namespace ErdosTuranConjugacyClassOrders

/-- Independent exponents `V_p` with `P(V_p < r) = D(t p^r)` for every prime `p` and `r ≥ 1`. -/
structure IsExponentModel (t : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V : Nat.Primes → Ω → ℕ) : Prop where
  measurable : ∀ p, Measurable (V p)
  indep : iIndepFun V P
  law : ∀ (p : Nat.Primes) (r : ℕ), 1 ≤ r → P.real {ω | V p ω < r} = eulerD (t * (p : ℕ) ^ r)

/-- The integer `M_* = ∏ p ^ V_p`. The product is a finite one almost surely. -/
noncomputable def modelOrder {Ω : Type*} (V : Nat.Primes → Ω → ℕ) (ω : Ω) : ℕ :=
  ∏ᶠ p : Nat.Primes, (p : ℕ) ^ V p ω

/-- An exponent model exists for every `t > 0`. -/
theorem exists_exponentModel {t : ℝ} (ht : 0 < t) :
    ∃ P : Measure (Nat.Primes → ℕ), IsProbabilityMeasure P ∧
      IsExponentModel t P fun p ω => ω p := by
  have hprob : ∀ p : Nat.Primes, IsProbabilityMeasure (lawV t p) := fun p => isProb_lawV ht p.2
  refine ⟨Measure.infinitePi fun p : Nat.Primes => lawV t p, inferInstance,
    fun p => measurable_pi_apply p, ?_, fun p r hr => ?_⟩
  · exact iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  · rw [← lawV_lt ht p.2 hr, ← Measure.infinitePi_map_eval (fun p : Nat.Primes => lawV t p) p,
      map_measureReal_apply (measurable_pi_apply p) .of_discrete]
    rfl

section
variable {t : ℝ} (ht : 0 < t) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {V : Nat.Primes → Ω → ℕ} (hV : IsExponentModel t P V)
include ht hV

omit ht in
lemma ne_zero_prob (p : Nat.Primes) : P.real {ω | V p ω ≠ 0} = 1 - eulerD (t * (p : ℕ)) := by
  have := hV.indep.isProbabilityMeasure
  have h := hV.law p 1 le_rfl
  rw [pow_one] at h
  have hm : MeasurableSet {ω | V p ω < 1} := (hV.measurable p) (measurableSet_Iio (a := 1))
  rw [← h, ← probReal_compl_eq_one_sub hm]
  congr 1; ext ω; simp

omit ht in
lemma ne_zero_le (p : Nat.Primes) (h1 : 1 ≤ t * (p : ℕ)) :
    P.real {ω | V p ω ≠ 0} ≤ 3 * exp (-(t * (p : ℕ))) := by
  rw [ne_zero_prob hV]
  have h2 := (one_sub_eulerD_near h1).2
  have h3 : exp (-(t * (p : ℕ))) ≤ 1 := (exp_lt_one' (by linarith)).le
  nlinarith [exp_pos (-(t * (p : ℕ)))]

/-- Almost surely only finitely many exponents are nonzero. -/
theorem ae_finite_exponents : ∀ᵐ ω ∂P, {p | V p ω ≠ 0}.Finite := by
  have := hV.indep.isProbabilityMeasure
  refine ae_finite_setOfPred_mem (s := fun p : Nat.Primes => {ω | V p ω ≠ 0}) ?_
  have h1 : ∀ p : Nat.Primes, P {ω | V p ω ≠ 0} ≤
      ENNReal.ofReal ((exp 1 + 3) * exp (-(t * (p : ℕ)))) := by
    intro p
    rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | V p ω ≠ 0})]
    refine ENNReal.ofReal_le_ofReal ?_
    change P.real _ ≤ _
    rcases le_total 1 (t * (p : ℕ)) with h | h
    · refine (ne_zero_le hV p h).trans ?_
      gcongr; linarith [exp_pos 1]
    · refine measureReal_le_one.trans ?_
      have h2 : 1 ≤ exp 1 * exp (-(t * (p : ℕ))) := by
        rw [← exp_add]; exact one_le_exp (by linarith)
      nlinarith [exp_pos (-(t * (p : ℕ)))]
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun p : Nat.Primes => (p : ℕ)) Subtype.val_injective
    fun k : ℕ => ENNReal.ofReal ((exp 1 + 3) * exp (-(t * k))))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) ((summable_exp_nat ht).mul_left _)]
  exact ENNReal.ofReal_ne_top

/-- Primes above `R` rarely occur. -/
lemma big_primes_le {R : ℝ} (hR : 1 ≤ t * R) :
    P.real {ω | ∃ p : Nat.Primes, R < (p : ℕ) ∧ V p ω ≠ 0} ≤
      3 * ∑' k : ℕ, Set.indicator {k : ℕ | R < (k : ℝ)} (fun k => exp (-(t * k))) k := by
  have := hV.indep.isProbabilityMeasure
  set g : ℕ → ℝ := Set.indicator {k : ℕ | R < (k : ℝ)} fun k => exp (-(t * k)) with hg
  have hg0 : ∀ k, 0 ≤ g k := fun k => Set.indicator_nonneg (fun _ _ => (exp_pos _).le) k
  have hgs : Summable g := summable_indicator ht _
  have e : {ω | ∃ p : Nat.Primes, R < (p : ℕ) ∧ V p ω ≠ 0} =
      ⋃ p : Nat.Primes, {ω | R < (p : ℕ) ∧ V p ω ≠ 0} := by ext; simp
  rw [e, ← tsum_mul_left]
  refine ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun k => mul_nonneg (by norm_num) (hg0 k)) ?_
  refine (measure_iUnion_le _).trans ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by norm_num) (hg0 k)) (hgs.mul_left _)]
  refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) (ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun p : Nat.Primes => (p : ℕ)) Subtype.val_injective
    fun k : ℕ => ENNReal.ofReal (3 * g k))
  by_cases hp : R < ((p : ℕ) : ℝ)
  · rw [hg, Set.indicator_of_mem (show (p : ℕ) ∈ {k : ℕ | R < (k : ℝ)} from hp)]
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (ne_zero_le hV p ?_))
    · exact measureReal_mono fun ω h => h.2
    · exact hR.trans (by gcongr)
  · simp [hp]

/-- The full model against its restriction to the primes up to `R`. -/
lemma model_vs_pi {R : ℝ} (hR : 1 ≤ t * R) (E : Set ℕ) :
    |P.real {ω | modelOrder V ω ∈ E} -
      (Measure.pi fun p : primesR R => lawV t p).real {f | ordOf R f ∈ E}| ≤
      3 * ∑' k : ℕ, Set.indicator {k : ℕ | R < (k : ℝ)} (fun k => exp (-(t * k))) k := by
  have hPr := hV.indep.isProbabilityMeasure
  let e : primesR R → Nat.Primes := fun p => ⟨p, prime_of_mem p⟩
  have he : Function.Injective e := fun p q h => Subtype.ext (congrArg (fun x : Nat.Primes =>
    (x : ℕ)) h)
  have hmap := iIndepFun.map_fun_eq_pi_map (fun p : primesR R => (hV.measurable (e p)).aemeasurable)
    (hV.indep.precomp he)
  have hl : ∀ p : primesR R, P.map (V (e p)) = lawV t p := fun p => by
    have : IsProbabilityMeasure (P.map (V (e p))) :=
      (Measure.isProbabilityMeasure_map_iff (hV.measurable _).aemeasurable).2 inferInstance
    refine eq_lawV ht (prime_of_mem p) fun r hr => ?_
    rw [map_measureReal_apply (hV.measurable _) .of_discrete]
    exact hV.law (e p) r hr
  have h1 : (Measure.pi fun p : primesR R => lawV t p).real {f | ordOf R f ∈ E} =
      P.real {ω | ordOf R (fun p => V (e p) ω) ∈ E} := by
    simp_rw [← hl]
    rw [← hmap, map_measureReal_apply (measurable_pi_iff.2 fun p => hV.measurable _)
      (Set.to_countable _).measurableSet]
    rfl
  rw [h1]
  set B : Set Ω := {ω | ∃ p : Nat.Primes, R < (p : ℕ) ∧ V p ω ≠ 0} with hB
  have hBle := big_primes_le ht hV hR
  have heq : ∀ ω, ω ∉ B → modelOrder V ω = ordOf R fun p => V (e p) ω := by
    intro ω hω
    simp only [hB, Set.mem_ofPred_eq, not_exists, not_and, not_not] at hω
    unfold modelOrder ordOf
    rw [finprod_eq_prod_of_mulSupport_subset (s := Finset.univ.image e)]
    · rw [Finset.prod_image fun p _ q _ h => he h]
    · intro p hp
      rw [Function.mem_mulSupport] at hp
      have h2 : ((p : ℕ) : ℝ) ≤ R := by
        by_contra h
        push Not at h
        exact hp (by rw [hω p h, pow_zero])
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨⟨p, mem_primesR.2 ⟨h2, p.2⟩⟩, rfl⟩
  have s1 : {ω | modelOrder V ω ∈ E} ⊆ {ω | ordOf R (fun p => V (e p) ω) ∈ E} ∪ B := fun ω h => by
    by_cases hb : ω ∈ B
    · exact Or.inr hb
    · left; rw [Set.mem_ofPred_eq, ← heq ω hb]; exact h
  have s2 : {ω | ordOf R (fun p => V (e p) ω) ∈ E} ⊆ {ω | modelOrder V ω ∈ E} ∪ B := fun ω h => by
    by_cases hb : ω ∈ B
    · exact Or.inr hb
    · left; rw [Set.mem_ofPred_eq, heq ω hb]; exact h
  have h5 := (measureReal_mono (μ := P) s1).trans (measureReal_union_le _ _)
  have h6 := (measureReal_mono (μ := P) s2).trans (measureReal_union_le _ _)
  rw [abs_le]; constructor <;> linarith

end

lemma orderProb_nonneg (n : ℕ) (E : Set ℕ) : 0 ≤ orderProb n E := by unfold orderProb; positivity

lemma orderProb_le_one (n : ℕ) (E : Set ℕ) : orderProb n E ≤ 1 := by
  unfold orderProb
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  have : Finite (ConjClasses (Equiv.Perm (Fin n))) := Quotient.finite _
  exact_mod_cast Finite.card_subtype_le _

/-- The order against the finite product, for large `n`. -/
theorem order_pi_eventually : ∀ᶠ n : ℕ in atTop, ∀ E : Set ℕ,
    |orderProb n E - (Measure.pi fun p : primesR (cutR n) => lawV (scale n) p).real
      {f | ordOf (cutR n) f ∈ E}| ≤ (3 + 12240 * condC) * (log (log n) / log n) := by
  filter_upwards [cut_eventually] with n h E
  obtain ⟨hn, hL, hLL, hA, hRA, h1, h2, h3, h4⟩ := h
  have hR : 0 ≤ cutR n := by have := scale_pos hn; unfold cutR; positivity
  refine (order_vs_pi hn (by linarith) hR hRA E).trans ?_
  have hc : (0 : ℝ) < condC := by unfold condC; norm_num
  have h5 : 1 / log (n : ℝ) ≤ log (log n) / log n := by gcongr
  have h6 := mul_le_mul_of_nonneg_left h4 hc.le
  rw [mul_add]
  calc _ ≤ 1 / log (n : ℝ) + (condC * (12240 * log (log n) / log n) + 1 / log n) + 1 / log n := by
        gcongr
    _ = 3 * (1 / log (n : ℝ)) + 12240 * condC * (log (log n) / log n) := by ring
    _ ≤ 3 * (log (log n) / log n) + 12240 * condC * (log (log n) / log n) := by gcongr
    _ = _ := by ring

/-- **Theorem A.** There is an absolute constant `C` such that for every `n ≥ 3`, with
`t = π / √(6n)` and independent exponents `V_p` with `P(V_p < r) = D(t p^r)`, only finitely many
`V_p` are nonzero almost surely, and every event for the order of a uniform conjugacy class of `S_n`
has the probability of the same event for `∏ p ^ V_p` up to `C log log n / log n`. -/
theorem order_total_variation : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (V : Nat.Primes → Ω → ℕ),
      IsExponentModel (scale n) P V →
        (∀ᵐ ω ∂P, {p | V p ω ≠ 0}.Finite) ∧
        ∀ E : Set ℕ, |orderProb n E - P.real {ω | modelOrder V ω ∈ E}| ≤
          C * (log (log n) / log n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (order_pi_eventually.and cut_eventually)
  have hg : ∀ n : ℕ, 3 ≤ n → 0 < log (log (n : ℝ)) / log n := fun n hn => by
    have := one_lt_log hn
    have := log_pos this
    positivity
  obtain ⟨C, hC, h⟩ := rate_all (F := fun n => if N ≤ n then 0 else 1) hg (K := 0)
    (eventually_atTop.2 ⟨N, fun n hn => by simp [hn]⟩) fun n _ => by split_ifs <;> norm_num
  refine ⟨C + (6 + 12240 * condC), by unfold condC; positivity, fun n hn Ω _ P V hV => ?_⟩
  have hn0 : 0 < n := by omega
  have ht := scale_pos hn0
  refine ⟨ae_finite_exponents ht hV, fun E => ?_⟩
  have hPr := hV.indep.isProbabilityMeasure
  have hgn := hg n hn
  rw [add_mul]
  by_cases hNn : N ≤ n
  · obtain ⟨h1, -, hL, hLL, hA, -, -, -, h3, -⟩ := hN n hNn
    have hR : 1 ≤ scale n * cutR n := by
      unfold cutR; rw [mul_div_cancel₀ _ ht.ne']; linarith
    have hR0 : 0 ≤ cutR n := by unfold cutR; positivity
    have h5 := model_vs_pi ht hV hR E
    have h6 : ∑' k : ℕ, Set.indicator {k : ℕ | cutR n < (k : ℝ)}
        (fun k => exp (-(scale n * k))) k ≤ log (log n) / log n := by
      refine (big_tail_le ht hR0).trans (le_trans ?_ (h3.trans (by gcongr)))
      unfold excep
      have := eulerD_nonneg (z := scale n * cutA n) (mul_pos ht (by linarith))
      have : 0 ≤ cutA n * eulerD (scale n * cutA n) := mul_nonneg (by linarith) this
      linarith
    have h7 := h1 E
    have h8 := abs_sub_le (orderProb n E) ((Measure.pi fun p : primesR (cutR n) =>
      lawV (scale n) p).real {f | ordOf (cutR n) f ∈ E}) (P.real {ω | modelOrder V ω ∈ E})
    rw [abs_sub_comm] at h5
    nlinarith [mul_pos hC hgn]
  · have h1 := h n hn
    simp only [hNn, ite_false] at h1
    have h2 : |orderProb n E - P.real {ω | modelOrder V ω ∈ E}| ≤ 1 := by
      have a1 := orderProb_nonneg n E
      have a2 := orderProb_le_one n E
      have a3 : 0 ≤ P.real {ω | modelOrder V ω ∈ E} := measureReal_nonneg
      have a4 : P.real {ω | modelOrder V ω ∈ E} ≤ 1 := measureReal_le_one
      rw [abs_le]; constructor <;> linarith
    have : 0 ≤ (6 + 12240 * condC) * (log (log (n : ℝ)) / log n) := by unfold condC; positivity
    linarith

/-- The exponents of `∏ p ^ V_p` are the `V_p`, when only finitely many are positive. -/
lemma factorization_modelOrder {Ω : Type*} {V : Nat.Primes → Ω → ℕ} {ω : Ω}
    (h : {p | V p ω ≠ 0}.Finite) (q : Nat.Primes) :
    (modelOrder V ω).factorization q = V q ω := by
  have hsub : Function.mulSupport (fun p : Nat.Primes => (p : ℕ) ^ V p ω) ⊆ h.toFinset := by
    intro p hp
    rw [Set.Finite.coe_toFinset]
    intro h0
    exact hp (by simp [h0])
  have hterm : ∀ p : Nat.Primes, ((p : ℕ) ^ V p ω).factorization q = if p = q then V q ω else 0 := by
    intro p
    rw [p.2.factorization_pow]
    split_ifs with hp
    · rw [hp, Finsupp.single_eq_same]
    · exact Finsupp.single_eq_of_ne' fun h' => hp (Subtype.ext h')
  rw [modelOrder, finprod_eq_prod_of_mulSupport_subset _ hsub,
    Nat.factorization_prod fun p _ => pow_ne_zero _ p.2.ne_zero, Finset.sum_apply']
  rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_ite_eq']
  split_ifs with hq
  · rfl
  · by_contra h'
    exact hq (h.mem_toFinset.2 (Ne.symm h'))

/-- **Theorem A for the exponent vector.** The vector of all prime exponents of the order of a
uniform conjugacy class is within `C log log n / log n` in total variation of the independent
exponents. -/
theorem exponents_total_variation : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n → ∀ {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (V : Nat.Primes → Ω → ℕ), IsExponentModel (scale n) P V →
      ∀ E : Set (Nat.Primes → ℕ),
        |orderProb n {m | (fun p : Nat.Primes => m.factorization p) ∈ E} -
          P.real {ω | (fun p => V p ω) ∈ E}| ≤ C * (log (log n) / log n) := by
  obtain ⟨C, hC, h⟩ := order_total_variation
  refine ⟨C, hC, fun n hn Ω _ P V hV E => ?_⟩
  obtain ⟨h1, h2⟩ := h n hn P V hV
  have h3 := h2 {m | (fun p : Nat.Primes => m.factorization p) ∈ E}
  have h4 : P.real {ω | modelOrder V ω ∈ {m | (fun p : Nat.Primes => m.factorization p) ∈ E}} =
      P.real {ω | (fun p => V p ω) ∈ E} := by
    refine measureReal_congr ?_
    filter_upwards [h1] with ω hω
    have e : (fun p : Nat.Primes => (modelOrder V ω).factorization p) = fun p => V p ω :=
      funext fun q => factorization_modelOrder hω q
    exact congrArg (· ∈ E) e
  rwa [h4] at h3

end ErdosTuranConjugacyClassOrders
