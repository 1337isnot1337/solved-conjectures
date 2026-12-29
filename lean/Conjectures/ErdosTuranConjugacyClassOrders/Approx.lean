import Conjectures.ErdosTuranConjugacyClassOrders.Exponents
import Conjectures.ErdosTuranConjugacyClassOrders.Uniform
import Conjectures.ErdosTuranConjugacyClassOrders.ProductTV

/-!
# The order of a random class against independent exponents

The comparison for arbitrary cutoffs `a` and `R`. All error terms are explicit.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory

namespace ErdosTuranConjugacyClassOrders

/-- The primes up to `R`. -/
noncomputable def primesR (R : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊R⌋₊).filter Nat.Prime

/-- All observed sizes. -/
noncomputable def obsA (a R : ℝ) : Finset ℕ := (primesR R).biUnion (Ap a R)

/-- The probability weight of the exceptional events. -/
noncomputable def excep (t a R : ℝ) : ℝ :=
  a * eulerD (t * a) + ∑' k : ℕ, Set.indicator {k : ℕ | R < (k : ℝ)} (fun k => k * exp (-(t * k))) k

section
variable {t a R : ℝ} (ht : 0 < t) (ha : 0 < a)
include ht

lemma summable_mul_exp : Summable fun k : ℕ => (k : ℝ) * exp (-(t * k)) := by
  have hr : exp (-t) < 1 := exp_lt_one' (by linarith)
  refine (hasSum_coe_mul_geometric_of_norm_lt_one (r := exp (-t))
    (by rw [Real.norm_of_nonneg (exp_pos _).le]; exact hr)).summable.congr fun k => ?_
  rw [← Real.exp_nat_mul]; congr 2; ring

/-- Occupied sizes above `R` divisible by `p`. -/
lemma big_le {p : ℕ} (hR : 0 ≤ R) : (model t).real {ω | ∃ k ∈ {k : ℕ | R < (k : ℝ) ∧ p ∣ k}, ω k ≠ 0} ≤
    ∑' k, Set.indicator {k : ℕ | R < (k : ℝ) ∧ p ∣ k} (fun k => exp (-(t * k))) k :=
  occupied_le ht _ (by simp [hR]) (summable_indicator ht _)

/-- The bound for one prime. -/
noncomputable def oneErr (t a R : ℝ) (p : ℕ) : ℝ :=
  (if 2 ≤ firstPow a p then eulerD (t * a) else 0) +
    ∑' k, Set.indicator {k : ℕ | R < (k : ℝ) ∧ p ∣ k} (fun k => exp (-(t * k))) k

omit ht in
lemma wexp_dep (p : ℕ) : DepOn (Ap a R p) (wexp a R p) := fun _ _ h => wexp_congr h

lemma low_le {p : ℕ} (hp : p.Prime) (h : 2 ≤ firstPow a p) :
    (model t).real (unocc (p ^ (firstPow a p - 1))) ≤ eulerD (t * a) := by
  rw [model_unocc ht (pow_pos hp.pos _)]
  have h1 := lt_firstPow (a := a) (p := p) (r := firstPow a p - 1) (by omega) (by omega)
  have h2 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  push_cast
  exact eulerD_mono (by positivity) (by gcongr)

lemma one_prime_tv {p : ℕ} (hp : p.Prime) (hR : 0 ≤ R) (E : Set ℕ) :
    |((model t).map (wexp a R p)).real E - (lawV t p).real E| ≤ oneErr t a R p := by
  have hw : Measurable (wexp a R p) := (wexp_dep p).measurable
  have hv := measurable_vmax_ae ht hp
  rw [lawV, map_measureReal_apply hw .of_discrete, measureReal_def (μ := (model t).map (vmax p)),
    Measure.map_apply_of_aemeasurable hv .of_discrete, ← measureReal_def]
  set B1 : Set (ℕ → ℕ) := {ω | 2 ≤ firstPow a p ∧ ω ∈ unocc (p ^ (firstPow a p - 1))} with hB1
  set B2 : Set (ℕ → ℕ) := {ω | ∃ k ∈ {k : ℕ | R < (k : ℝ) ∧ p ∣ k}, ω k ≠ 0} with hB2
  set N : Set (ℕ → ℕ) := {ω | ¬ {k | k ≠ 0 ∧ ω k ≠ 0}.Finite} with hN
  have hNz : (model t).real N = 0 := by
    rw [measureReal_def, ae_iff.1 (ae_finite ht)]; rfl
  have h1 : (model t).real B1 ≤ if 2 ≤ firstPow a p then eulerD (t * a) else 0 := by
    split_ifs with h
    · refine le_trans (measureReal_mono fun ω h => h.2) (low_le ht hp h)
    · rw [hB1]; simp [h]
  have h2 := big_le (t := t) ht (p := p) hR
  have hbad : (model t).real (N ∪ (B1 ∪ B2)) ≤ oneErr t a R p := by
    have h3 := measureReal_union_le (μ := model t) N (B1 ∪ B2)
    have h4 := measureReal_union_le (μ := model t) B1 B2
    unfold oneErr; linarith
  have heq : ∀ ω, ω ∉ N ∪ (B1 ∪ B2) → vmax p ω = wexp a R p ω := by
    intro ω hω
    simp only [Set.mem_union, not_or, hN, Set.mem_ofPred_eq, not_not, hB1, hB2, not_and,
      not_exists] at hω
    exact vmax_eq_wexp hp hω.1 hω.2.1 fun k hk hd => by
        exact hω.2.2 k ⟨hk, hd⟩
  have s1 : wexp a R p ⁻¹' E ⊆ vmax p ⁻¹' E ∪ (N ∪ (B1 ∪ B2)) := fun ω h => by
    by_cases hb : ω ∈ N ∪ (B1 ∪ B2)
    · exact Or.inr hb
    · left; rw [Set.mem_preimage, heq ω hb]; exact h
  have s2 : vmax p ⁻¹' E ⊆ wexp a R p ⁻¹' E ∪ (N ∪ (B1 ∪ B2)) := fun ω h => by
    by_cases hb : ω ∈ N ∪ (B1 ∪ B2)
    · exact Or.inr hb
    · left; rw [Set.mem_preimage, ← heq ω hb]; exact h
  have h5 := (measureReal_mono (μ := model t) s1).trans (measureReal_union_le _ _)
  have h6 := (measureReal_mono (μ := model t) s2).trans (measureReal_union_le _ _)
  rw [abs_le]; constructor <;> linarith

include ha in
/-- The one-prime errors add up to the exceptional weight. -/
lemma sum_oneErr_le : ∑ p ∈ primesR R, oneErr t a R p ≤ excep t a R := by
  unfold oneErr excep
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (eulerD_nonneg (by positivity))
    have h : (primesR R).filter (fun p => 2 ≤ firstPow a p) ⊆ Finset.Icc 1 ⌊a⌋₊ := by
      intro p hp
      rw [Finset.mem_filter, primesR, Finset.mem_filter, Finset.mem_Icc] at hp
      have h1 := lt_firstPow (a := a) (p := p) (r := 1) le_rfl (by omega)
      rw [pow_one] at h1
      exact Finset.mem_Icc.2 ⟨hp.1.1.1, Nat.le_floor h1.le⟩
    calc _ ≤ ((Finset.Icc 1 ⌊a⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card h
      _ = ⌊a⌋₊ := by simp
      _ ≤ a := Nat.floor_le ha.le
  · rw [← Summable.tsum_finsetSum fun p _ => summable_indicator ht _]
    refine (summable_sum fun p _ => summable_indicator ht _).tsum_le_tsum (fun k => ?_)
      ((summable_mul_exp ht).indicator _)
    by_cases hk : R < (k : ℝ)
    · rw [Set.indicator_of_mem (show k ∈ {k : ℕ | R < (k : ℝ)} from hk)]
      have h : ∀ p, Set.indicator {k : ℕ | R < (k : ℝ) ∧ p ∣ k} (fun k => exp (-(t * k))) k =
          if p ∣ k then exp (-(t * k)) else 0 := fun p => by
        simp [Set.indicator, hk]
      simp_rw [h]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · have : primesR R = ∅ := by
          rw [primesR, Nat.floor_of_nonpos (by simpa using hk.le)]; simp
        simp [this]
      · have h2 : (primesR R).filter (· ∣ k) ⊆ Finset.Icc 1 k := by
          intro p hp
          rw [Finset.mem_filter, primesR, Finset.mem_filter] at hp
          exact Finset.mem_Icc.2 ⟨hp.1.2.pos, Nat.le_of_dvd hk0 hp.2⟩
        have := Finset.card_le_card h2
        rw [Nat.card_Icc, Nat.add_sub_cancel] at this
        exact_mod_cast this
    · rw [Finset.sum_eq_zero fun p _ => Set.indicator_of_notMem (fun h => hk h.1) _]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _

lemma big_tail_le (hR : 0 ≤ R) :
    ∑' k, Set.indicator {k : ℕ | R < (k : ℝ)} (fun k => exp (-(t * k))) k ≤
      ∑' k : ℕ, Set.indicator {k : ℕ | R < (k : ℝ)} (fun k => k * exp (-(t * k))) k := by
  refine (summable_indicator ht _).tsum_le_tsum (fun k => ?_) ((summable_mul_exp ht).indicator _)
  by_cases hk : R < (k : ℝ)
  · rw [Set.indicator_of_mem (show k ∈ {k : ℕ | R < (k : ℝ)} from hk),
      Set.indicator_of_mem (show k ∈ {k : ℕ | R < (k : ℝ)} from hk)]
    have : (1 : ℝ) ≤ k := by
      have h0 : (0 : ℝ) < k := by linarith
      exact_mod_cast h0
    nlinarith [exp_pos (-(t * k))]
  · rw [Set.indicator_of_notMem (show k ∉ {k : ℕ | R < (k : ℝ)} from hk),
      Set.indicator_of_notMem (show k ∉ {k : ℕ | R < (k : ℝ)} from hk)]

lemma excep_nonneg (ha : 0 < a) : 0 ≤ excep t a R := by
  unfold excep
  have h1 := eulerD_nonneg (z := t * a) (by positivity)
  have h2 : 0 ≤ ∑' k : ℕ, Set.indicator {k : ℕ | R < (k : ℝ)} (fun k => k * exp (-(t * k))) k :=
    tsum_nonneg fun k => Set.indicator_nonneg (fun _ _ => by positivity) _
  positivity

end

/-- The integer with the exponents `f` at the primes up to `R`. -/
noncomputable def ordOf (R : ℝ) (f : primesR R → ℕ) : ℕ := ∏ p : primesR R, (p : ℕ) ^ f p

lemma prime_of_mem {R : ℝ} (p : primesR R) : (p : ℕ).Prime := (Finset.mem_filter.1 p.2).2

/-- The exceptional vectors for a partition. -/
def badSet (a R : ℝ) : Set (ℕ → ℕ) :=
  (⋃ p ∈ (primesR R).filter (fun p => 2 ≤ firstPow a p), unocc (p ^ (firstPow a p - 1))) ∪
    {ω | ∃ k ∈ {k : ℕ | R < (k : ℝ)}, ω k ≠ 0}

lemma badSet_le {t a R : ℝ} (ht : 0 < t) (ha : 0 < a) (hR : 0 ≤ R) :
    (model t).real (badSet a R) ≤ excep t a R := by
  refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc _ ≤ ∑ p ∈ (primesR R).filter (fun p => 2 ≤ firstPow a p), eulerD (t * a) :=
          Finset.sum_le_sum fun p hp => by
            rw [Finset.mem_filter, primesR, Finset.mem_filter] at hp
            exact low_le ht hp.1.2 hp.2
      _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (eulerD_nonneg (by positivity))
          have h : (primesR R).filter (fun p => 2 ≤ firstPow a p) ⊆ Finset.Icc 1 ⌊a⌋₊ := by
            intro p hp
            rw [Finset.mem_filter, primesR, Finset.mem_filter, Finset.mem_Icc] at hp
            have h1 := lt_firstPow (a := a) (p := p) (r := 1) le_rfl (by omega)
            rw [pow_one] at h1
            exact Finset.mem_Icc.2 ⟨hp.1.1.1, Nat.le_floor h1.le⟩
          calc _ ≤ ((Finset.Icc 1 ⌊a⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card h
            _ = ⌊a⌋₊ := by simp
            _ ≤ a := Nat.floor_le ha.le
  · exact (occupied_le ht _ (by simp; exact hR) (summable_indicator ht _)).trans
      (big_tail_le ht hR)

lemma prime_pow_dvd_lcm {n : ℕ} (μ : Nat.Partition n) {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    p ^ r ∣ μ.parts.lcm ↔ ∃ k ∈ μ.parts, p ^ r ∣ k := by
  constructor
  · generalize μ.parts = m
    induction m using Multiset.induction_on with
    | empty =>
      intro h
      rw [Multiset.lcm_zero, Nat.dvd_one] at h
      have := Nat.one_lt_pow (by omega : r ≠ 0) hp.one_lt
      omega
    | cons b m ih =>
      intro h
      rw [Multiset.lcm_cons] at h
      have h' : p ^ r ∣ Nat.lcm b m.lcm := h
      have h2 : p ^ r ∣ b ∨ p ^ r ∣ m.lcm := by
        by_cases hb : b = 0
        · left; simp [hb]
        by_cases hm : m.lcm = 0
        · right; simp [hm]
        rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hb hm),
          Nat.factorization_lcm hb hm, Finsupp.sup_apply, le_sup_iff] at h'
        rwa [hp.pow_dvd_iff_le_factorization hb, hp.pow_dvd_iff_le_factorization hm]
      rcases h2 with h2 | h2
      · exact ⟨b, Multiset.mem_cons_self b m, h2⟩
      · obtain ⟨k, hk, hk2⟩ := ih h2
        exact ⟨k, Multiset.mem_cons_of_mem hk, hk2⟩
  · rintro ⟨k, hk, h⟩
    exact h.trans (Multiset.dvd_lcm hk)

lemma lcm_ne_zero {n : ℕ} (μ : Nat.Partition n) : μ.parts.lcm ≠ 0 := by
  have h : ∀ m : Multiset ℕ, (∀ k ∈ m, 0 < k) → m.lcm ≠ 0 := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons b m ih =>
      intro h
      rw [Multiset.lcm_cons]
      exact Nat.lcm_ne_zero (h b (Multiset.mem_cons_self b m)).ne'
        (ih fun k hk => h k (Multiset.mem_cons_of_mem hk))
  exact h _ fun k hk => μ.parts_pos hk

lemma mult_ne_zero {n : ℕ} (μ : Nat.Partition n) (k : ℕ) : mult μ k ≠ 0 ↔ k ∈ μ.parts := by
  rw [mult, Multiset.count_ne_zero]

lemma mult_finite {n : ℕ} (μ : Nat.Partition n) : {k | k ≠ 0 ∧ mult μ k ≠ 0}.Finite :=
  (μ.parts.toFinset.finite_toSet).subset fun k hk => by
    simpa using (mult_ne_zero μ k).1 hk.2

/-- Off the exceptional set the order is recovered from the observed sizes. -/
lemma lcm_eq_ordOf {n : ℕ} (μ : Nat.Partition n) {a R : ℝ} (h : mult μ ∉ badSet a R) :
    μ.parts.lcm = ordOf R fun p => wexp a R p (mult μ) := by
  simp only [badSet, Set.mem_union, Set.mem_iUnion, not_or, not_exists, Set.mem_ofPred_eq,
    Finset.mem_filter, not_and, not_not] at h
  have hv : ∀ p : ℕ, p.Prime → (μ.parts.lcm).factorization p = vmax p (mult μ) := by
    intro p hp
    refine eq_of_forall_lt_iff fun c => ?_
    rw [Nat.lt_iff_add_one_le, ← hp.pow_dvd_iff_le_factorization (lcm_ne_zero μ),
      prime_pow_dvd_lcm μ hp (by omega), ← not_iff_not, not_lt, ← Nat.lt_succ_iff,
      vmax_lt_iff hp (mult_finite μ) (by omega)]
    simp only [not_exists, not_and, unocc, Set.mem_ofPred_eq]
    constructor
    · intro h k _ hd
      by_contra h0
      exact h k ((mult_ne_zero μ k).1 h0) hd
    · intro h k hk hd
      exact (mult_ne_zero μ k).2 hk (h k (μ.parts_pos hk).ne' hd)
  have hsub : (μ.parts.lcm).primeFactors ⊆ primesR R := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [← pow_one p, prime_pow_dvd_lcm μ hpp le_rfl, pow_one] at hd
    obtain ⟨k, hk, hpk⟩ := hd
    have h1 : (k : ℝ) ≤ R := by
      by_contra h'
      push Not at h'
      exact (mult_ne_zero μ k).2 hk (h.2 k h')
    rw [primesR, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpp.pos, (Nat.le_of_dvd (μ.parts_pos hk) hpk).trans (Nat.le_floor h1)⟩, hpp⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (lcm_ne_zero μ)]
  rw [Finsupp.prod_of_support_subset (s := primesR R) _ (by rwa [Nat.support_factorization]) _
    fun p _ => pow_zero p, ordOf, ← Finset.prod_coe_sort]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hp := prime_of_mem p
  rw [hv p hp, vmax_eq_wexp hp (mult_finite μ) (fun h2 => h.1 p ⟨p.2, h2⟩)
    fun k hk _ => h.2 k hk]

/-- Comparison of the order of a random class with independent exponents at the primes
up to `R`. -/
theorem order_vs_pi {n : ℕ} (hn : 0 < n) {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) (haR : R < a ^ 2)
    (E : Set ℕ) :
    |orderProb n E - (Measure.pi fun p : primesR R => lawV (scale n) p).real
      {f | ordOf R f ∈ E}| ≤
      excep (scale n) a R / (model (scale n)).real (sizeSet n) +
        condC * (delta (scale n) (obsA a R) + √(scale n)) + excep (scale n) a R := by
  have ht := scale_pos hn
  have hpe := fun B => partProb_eq ht n B
  have hc := fun F => conditioning_estimate hn (A := obsA a R) (by simp [obsA, Ap]) F
  set t := scale n with htdef
  have hprob : ∀ p : primesR R, IsProbabilityMeasure (lawV t p) :=
    fun p => isProb_lawV ht (prime_of_mem p)
  have hSpos := sizeSet_pos ht n
  set W : (ℕ → ℕ) → (primesR R → ℕ) := fun ω p => wexp a R p ω with hW
  set G : Set (ℕ → ℕ) := {ω | ordOf R (W ω) ∈ E} with hG
  -- step 1
  have h1 : |orderProb n E - partProb n {μ | mult μ ∈ G}| ≤
      excep t a R / (model t).real (sizeSet n) := by
    have hbad : partProb n {μ | mult μ ∈ badSet a R} ≤ excep t a R / (model t).real (sizeSet n) := by
      rw [hpe]; gcongr
      exact (measureReal_mono Set.inter_subset_left).trans (badSet_le ht ha hR)
    have hmono : ∀ X Y : Set (Nat.Partition n), X ⊆ Y ∪ {μ | mult μ ∈ badSet a R} →
        partProb n X ≤ partProb n Y + partProb n {μ | mult μ ∈ badSet a R} := by
      intro X Y h
      unfold partProb
      rw [← add_div]
      gcongr
      have h2 := (Set.ncard_le_ncard h (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      rw [Set.ncard_def, Set.ncard_def, Set.ncard_def] at h2
      exact_mod_cast h2
    have hiff : ∀ μ : Nat.Partition n, mult μ ∉ badSet a R →
        (μ.parts.lcm ∈ E ↔ mult μ ∈ G) := fun μ h => by
      rw [lcm_eq_ordOf μ h]; rfl
    rw [orderProb_eq]
    have h2 := hmono {μ | μ.parts.lcm ∈ E} {μ | mult μ ∈ G} fun μ h => by
      by_cases hb : mult μ ∈ badSet a R
      · exact Or.inr hb
      · exact Or.inl ((hiff μ hb).1 h)
    have h3 := hmono {μ | mult μ ∈ G} {μ | μ.parts.lcm ∈ E} fun μ h => by
      by_cases hb : mult μ ∈ badSet a R
      · exact Or.inr hb
      · exact Or.inl ((hiff μ hb).2 h)
    rw [abs_le]; constructor <;> linarith
  -- step 2
  have hdep : DepOn (obsA a R) W := fun ω ω' h => funext fun p =>
    wexp_congr fun k hk => h k (Finset.mem_biUnion.2 ⟨p, p.2, hk⟩)
  have h2 : |partProb n {μ | mult μ ∈ G} - (model t).real G| ≤
      condC * (delta t (obsA a R) + √t) := by
    have h := hc {g | ordOf R (W (extZ _ g)) ∈ E}
    have e : ∀ ω, (fun k : obsA a R => ω k) ∈ {g | ordOf R (W (extZ (obsA a R) g)) ∈ E} ↔
        ω ∈ G := fun ω => by
      change ordOf R (W (extZ (obsA a R) fun k => ω k)) ∈ E ↔ ordOf R (W ω) ∈ E
      rw [show W (extZ (obsA a R) fun k => ω k) = W ω from (congrFun hdep.factor ω).symm]
    have e1 : {μ : Nat.Partition n | (fun k : obsA a R => mult μ k) ∈
        {g | ordOf R (W (extZ (obsA a R) g)) ∈ E}} = {μ | mult μ ∈ G} := by
      ext μ; exact e (mult μ)
    have e2 : {ω : ℕ → ℕ | (fun k : obsA a R => ω k) ∈
        {g | ordOf R (W (extZ (obsA a R) g)) ∈ E}} = G := by
      ext ω; exact e ω
    rwa [e1, e2] at h
  -- step 3
  have hind : iIndepFun (fun (p : primesR R) ω => wexp a R p ω) (model t) :=
    blocks_indep (model_iIndepFun t) (fun p : primesR R => Ap a R p) _ (fun p => wexp_dep _) fun p q hpq =>
      Ap_disjoint (prime_of_mem p) (prime_of_mem q) (fun h => hpq (Subtype.ext h)) ha haR
  have hmeas : ∀ p : ℕ, Measurable (wexp a R p) := fun p => (wexp_dep p).measurable
  have hmap := iIndepFun.map_fun_eq_pi_map (fun p : primesR R => (hmeas p).aemeasurable) hind
  have h3 : |(model t).real G - (Measure.pi fun p : primesR R => lawV t p).real
      {f | ordOf R f ∈ E}| ≤ excep t a R := by
    have e : (model t).real G = (Measure.pi fun p : primesR R => (model t).map (wexp a R p)).real
        {f | ordOf R f ∈ E} := by
      rw [← hmap, map_measureReal_apply (measurable_pi_iff.2 fun p : primesR R => hmeas p)
        (Set.to_countable _).measurableSet]
      rfl
    have hp1 : ∀ p : primesR R, IsProbabilityMeasure ((model t).map (wexp a R p)) := fun p =>
      (Measure.isProbabilityMeasure_map_iff (hmeas p).aemeasurable).2 inferInstance
    rw [e]
    refine (pi_tv _ _ (fun p : primesR R => oneErr t a R p)
      (fun p F => one_prime_tv ht (prime_of_mem p) hR F) _).trans ?_
    rw [Finset.sum_coe_sort (primesR R) (oneErr t a R)]
    exact sum_oneErr_le ht ha
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end ErdosTuranConjugacyClassOrders
