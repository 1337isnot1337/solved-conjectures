import Conjectures.ErdosTuranConjugacyClassOrders.Conditioning

/-!
# Exponents read from a sparse set of sizes

For each prime `p` the first power `d_p` of `p` at or above a cutoff `a` is used to recover the
exponent of `p` from the occupied multiples of `d_p` up to a second cutoff `R`.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory

namespace ErdosTuranConjugacyClassOrders

/-- The least `r ≥ 1` with `p ^ r ≥ a`. -/
noncomputable def firstPow (a : ℝ) (p : ℕ) : ℕ := sInf {r | 1 ≤ r ∧ a ≤ (p : ℝ) ^ r}

/-- The sizes up to `R` divisible by the first power of `p` that is at least `a`. -/
noncomputable def Ap (a R : ℝ) (p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊R⌋₊).filter (p ^ firstPow a p ∣ ·)

open Classical in
/-- The exponent assigned to `p` from the occupied sizes in `Ap a R p`. -/
noncomputable def wexp (a R : ℝ) (p : ℕ) (ω : ℕ → ℕ) : ℕ :=
  max (firstPow a p - 1) (((Ap a R p).filter (ω · ≠ 0)).sup fun k => k.factorization p)

/-- The largest exponent of `p` in an occupied size. -/
noncomputable def vmax (p : ℕ) (ω : ℕ → ℕ) : ℕ :=
  sSup {e | ∃ k, k ≠ 0 ∧ ω k ≠ 0 ∧ e = k.factorization p}

/-- No multiple of `q` is occupied. -/
def unocc (q : ℕ) : Set (ℕ → ℕ) := {ω | ∀ k, k ≠ 0 → q ∣ k → ω k = 0}

section arith
variable {a R : ℝ} {p : ℕ} (hp : p.Prime)
include hp

lemma firstPow_mem (a : ℝ) : 1 ≤ firstPow a p ∧ a ≤ (p : ℝ) ^ firstPow a p := by
  have h : {r : ℕ | 1 ≤ r ∧ a ≤ (p : ℝ) ^ r}.Nonempty := by
    obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt a (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)
    refine ⟨r + 1, by omega, hr.le.trans ?_⟩
    exact pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)
  exact Nat.sInf_mem h

omit hp in
lemma lt_firstPow {r : ℕ} (hr : 1 ≤ r) (h : r < firstPow a p) : (p : ℝ) ^ r < a := by
  by_contra h'
  push Not at h'
  exact absurd (Nat.sInf_le (show r ∈ {r : ℕ | 1 ≤ r ∧ a ≤ (p : ℝ) ^ r} from ⟨hr, h'⟩))
    (not_le.2 h)

lemma vmax_lt_iff {ω : ℕ → ℕ} (hω : {k | k ≠ 0 ∧ ω k ≠ 0}.Finite) {r : ℕ} (hr : 1 ≤ r) :
    vmax p ω < r ↔ ω ∈ unocc (p ^ r) := by
  have hfin : {e | ∃ k, k ≠ 0 ∧ ω k ≠ 0 ∧ e = k.factorization p}.Finite :=
    (hω.image fun k => k.factorization p).subset (by
      rintro e ⟨k, h1, h2, rfl⟩; exact ⟨k, ⟨h1, h2⟩, rfl⟩)
  constructor
  · intro h k hk hdvd
    by_contra h0
    have h1 : k.factorization p ≤ vmax p ω := le_csSup hfin.bddAbove ⟨k, hk, h0, rfl⟩
    have h2 := (hp.pow_dvd_iff_le_factorization hk).1 hdvd
    omega
  · intro h
    rcases Set.eq_empty_or_nonempty {e | ∃ k, k ≠ 0 ∧ ω k ≠ 0 ∧ e = k.factorization p} with h0 | h0
    · rw [vmax, h0]; simp; omega
    · obtain ⟨k, h1, h2, h3⟩ := Nat.sSup_mem h0 hfin.bddAbove
      rw [vmax, h3]
      by_contra h4
      push Not at h4
      exact h2 (h k h1 ((hp.pow_dvd_iff_le_factorization h1).2 h4))

/-- Off two exceptional events the largest exponent is read off from `Ap`. -/
lemma vmax_eq_wexp {ω : ℕ → ℕ} (hω : {k | k ≠ 0 ∧ ω k ≠ 0}.Finite)
    (h1 : 2 ≤ firstPow a p → ω ∉ unocc (p ^ (firstPow a p - 1)))
    (h2 : ∀ k : ℕ, R < (k : ℝ) → p ∣ k → ω k = 0) : vmax p ω = wexp a R p ω := by
  classical
  have hr := (firstPow_mem hp a).1
  apply le_antisymm
  · by_contra h
    push Not at h
    set e := vmax p ω with he
    have he1 : firstPow a p ≤ e := by
      have : firstPow a p - 1 < e := lt_of_le_of_lt (le_max_left _ _) h
      omega
    have h3 : ¬ ω ∈ unocc (p ^ e) := fun h => by
      have := (vmax_lt_iff hp hω (r := e) (by omega)).2 h
      omega
    simp only [unocc, Set.mem_ofPred_eq, not_forall] at h3
    obtain ⟨k, hk0, hdvd, hk⟩ := h3
    have hpk : p ∣ k := (dvd_pow_self p (by omega)).trans hdvd
    have hkR : (k : ℝ) ≤ R := by
      by_contra h'; push Not at h'; exact hk (h2 k h' hpk)
    have hmem : k ∈ (Ap a R p).filter (ω · ≠ 0) := by
      rw [Finset.mem_filter, Ap, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨Nat.pos_of_ne_zero hk0, Nat.le_floor hkR⟩, (pow_dvd_pow p he1).trans hdvd⟩, hk⟩
    have h4 : k.factorization p ≤ wexp a R p ω :=
      (Finset.le_sup (f := fun k : ℕ => k.factorization p) hmem).trans (le_max_right _ _)
    have h5 := (hp.pow_dvd_iff_le_factorization hk0).1 hdvd
    omega
  · refine max_le ?_ (Finset.sup_le fun k hk => ?_)
    · rcases Nat.lt_or_ge (firstPow a p) 2 with h | h
      · omega
      · by_contra h'
        push Not at h'
        exact h1 h ((vmax_lt_iff hp hω (by omega)).1 h')
    · rw [Finset.mem_filter, Ap, Finset.mem_filter, Finset.mem_Icc] at hk
      by_contra h'
      push Not at h'
      have h3 := (vmax_lt_iff hp hω (r := k.factorization p) (by omega)).1 h'
      exact hk.2 (h3 k (by omega) (Nat.ordProj_dvd k p))

omit hp in
/-- `wexp` only looks at the sizes in `Ap`. -/
lemma wexp_congr {ω ω' : ℕ → ℕ} (h : ∀ k ∈ Ap a R p, ω k = ω' k) :
    wexp a R p ω = wexp a R p ω' := by
  classical
  unfold wexp
  congr 2
  exact Finset.filter_congr fun k hk => by rw [h k hk]

/-- Different primes look at disjoint sets of sizes. -/
lemma Ap_disjoint {q : ℕ} (hq : q.Prime) (hpq : p ≠ q) (ha : 0 < a) (haR : R < a ^ 2) :
    Disjoint (Ap a R p) (Ap a R q) := by
  rw [Finset.disjoint_left]
  intro k h1 h2
  rw [Ap, Finset.mem_filter, Finset.mem_Icc] at h1 h2
  have hc : Nat.Coprime (p ^ firstPow a p) (q ^ firstPow a q) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).2 hpq)
  have h3 := Nat.le_of_dvd (by omega) (hc.mul_dvd_of_dvd_of_dvd h1.2 h2.2)
  have h4 : (((p ^ firstPow a p * q ^ firstPow a q : ℕ)) : ℝ) ≤ k := by exact_mod_cast h3
  have h5 : (k : ℝ) ≤ R := by
    have h6 := h1.1.2
    by_contra h
    push Not at h
    have : ⌊R⌋₊ < k := (Nat.floor_lt' (by omega)).2 h
    omega
  have h7 : a ^ 2 ≤ ((p ^ firstPow a p * q ^ firstPow a q : ℕ) : ℝ) := by
    push_cast
    rw [sq]
    exact mul_le_mul (firstPow_mem hp a).2 (firstPow_mem hq a).2 ha.le (by positivity)
  linarith

end arith

section law
variable {t : ℝ} (ht : 0 < t)
include ht

/-- The probability that no multiple of `q` is occupied is `D(tq)`. -/
theorem model_unocc {q : ℕ} (hq : 0 < q) : (model t).real (unocc q) = eulerD (t * q) := by
  have hqt : 0 < t * q := by positivity
  let F : ℕ → Set (ℕ → ℕ) := fun N => {ω | ∀ k ∈ (Finset.range N).image fun j => (j + 1) * q, ω k = 0}
  have hanti : Antitone F := fun N M h ω hω k hk =>
    hω k (Finset.image_subset_image (Finset.range_subset_range.2 h) hk)
  have hint : ⋂ N, F N = unocc q := by
    ext ω
    simp only [F, Set.mem_iInter, Set.mem_ofPred_eq, unocc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro h k hk ⟨j, rfl⟩
      have hj : j ≠ 0 := by rintro rfl; simp at hk
      exact h j _ ⟨j - 1, by omega, by rw [Nat.sub_add_cancel (by omega), mul_comm]⟩
    · rintro h N k ⟨j, _, rfl⟩
      exact h _ (by positivity) (Dvd.intro_left _ rfl)
  have hmeas : ∀ N, MeasurableSet (F N) := fun N => by
    have : F N = ⋂ k ∈ (Finset.range N).image fun j => (j + 1) * q, {ω | ω k = 0} := by
      ext; simp [F]
    rw [this]
    exact Finset.measurableSet_biInter _ fun k _ =>
      (measurable_pi_apply k) (measurableSet_singleton _)
  have h1 := tendsto_measure_iInter_atTop (μ := model t) (fun N => (hmeas N).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hint] at h1
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
  refine tendsto_nhds_unique (h2.congr fun N => ?_) (tendsto_eulerD hqt)
  change (model t).real (F N) = _
  rw [model_unoccupied ht _ (by simp; omega), Finset.prod_image]
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 3; push_cast; ring
  · intro i _ j _ h
    simp only at h
    have := Nat.eq_of_mul_eq_mul_right hq h
    omega

omit ht in
lemma measurable_unocc (q : ℕ) : MeasurableSet (unocc q) := by
  have : unocc q = ⋂ k, {ω : ℕ → ℕ | k ≠ 0 → q ∣ k → ω k = 0} := by ext; simp [unocc]
  rw [this]
  refine MeasurableSet.iInter fun k => ?_
  by_cases h : k ≠ 0 ∧ q ∣ k
  · have : {ω : ℕ → ℕ | k ≠ 0 → q ∣ k → ω k = 0} = {ω | ω k = 0} := by ext; simp [h]
    rw [this]; exact (measurable_pi_apply k) (measurableSet_singleton _)
  · have : {ω : ℕ → ℕ | k ≠ 0 → q ∣ k → ω k = 0} = Set.univ := by
      ext; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact fun h1 h2 => absurd ⟨h1, h2⟩ h
    rw [this]; exact MeasurableSet.univ

/-- Almost surely only finitely many sizes are occupied. -/
lemma ae_finite : ∀ᵐ ω ∂(model t), {k | k ≠ 0 ∧ ω k ≠ 0}.Finite := by
  have h := ae_finite_setOfPred_mem (μ := model t) (s := fun k : ℕ => {ω | k ≠ 0 ∧ ω k ≠ 0}) (by
    have h1 : ∀ k : ℕ, (model t) {ω | k ≠ 0 ∧ ω k ≠ 0} ≤ ENNReal.ofReal (exp (-(t * k))) := by
      intro k
      by_cases hk : k = 0
      · simp [hk]
      · rw [← model_occupied ht hk, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact measure_mono fun ω h => h.2
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (exp_pos _).le) (summable_exp_nat ht)]
    exact ENNReal.ofReal_ne_top)
  exact h

lemma measurable_vmax_ae {p : ℕ} (hp : p.Prime) : AEMeasurable (vmax p) (model t) := by
  have hm : ∀ r : ℕ, NullMeasurableSet {ω | vmax p ω < r} (model t) := by
    intro r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · refine ((measurable_unocc (p ^ r)).nullMeasurableSet).congr ?_
      filter_upwards [ae_finite ht] with ω hω
      exact propext (vmax_lt_iff hp hω hr).symm
  refine NullMeasurable.aemeasurable fun s _ => ?_
  have h : vmax p ⁻¹' s = ⋃ j ∈ s, ({ω | vmax p ω < j + 1} \ {ω | vmax p ω < j}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_sdiff, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro h; exact ⟨_, h, by omega, by omega⟩
    · rintro ⟨j, hj, h1, h2⟩
      rwa [show vmax p ω = j by omega]
  rw [h]
  exact NullMeasurableSet.biUnion s.to_countable fun j _ => (hm _).diff (hm _)

/-- The law of the largest exponent of `p` in an occupied size. -/
noncomputable def lawV (t : ℝ) (p : ℕ) : Measure ℕ := (model t).map (vmax p)

lemma isProb_lawV {p : ℕ} (hp : p.Prime) : IsProbabilityMeasure (lawV t p) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_vmax_ae ht hp)).2 inferInstance

/-- `P(V_p < r) = D(t p^r)` for `r ≥ 1`. -/
lemma lawV_lt {p : ℕ} (hp : p.Prime) {r : ℕ} (hr : 1 ≤ r) :
    (lawV t p).real {j | j < r} = eulerD (t * p ^ r) := by
  rw [lawV, measureReal_def, Measure.map_apply_of_aemeasurable (measurable_vmax_ae ht hp)
    .of_discrete, ← Nat.cast_pow, ← model_unocc ht (pow_pos hp.pos r), measureReal_def]
  congr 1
  refine measure_congr ?_
  filter_upwards [ae_finite ht] with ω hω
  exact propext (vmax_lt_iff hp hω hr)

omit ht in
lemma law_ext {μ ν : Measure ℕ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ r : ℕ, 1 ≤ r → μ.real {j | j < r} = ν.real {j | j < r}) : μ = ν := by
  have h' : ∀ r : ℕ, μ.real {j | j < r} = ν.real {j | j < r} := fun r => by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · exact h r hr
  refine Measure.ext_of_singleton fun j => ?_
  have e : ({j} : Set ℕ) = {i | i < j + 1} \ {i | i < j} := by
    ext i; simp only [Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]; omega
  have hs : {i : ℕ | i < j} ⊆ {i | i < j + 1} := fun i hi => Nat.lt_succ_of_lt hi
  have h1 : μ.real {j} = ν.real {j} := by
    rw [e, measureReal_sdiff hs .of_discrete, measureReal_sdiff hs .of_discrete, h', h']
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1

/-- A law with the prescribed distribution function is `lawV`. -/
lemma eq_lawV {p : ℕ} (hp : p.Prime) {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h : ∀ r : ℕ, 1 ≤ r → μ.real {j | j < r} = eulerD (t * p ^ r)) : μ = lawV t p := by
  have := isProb_lawV ht hp
  exact law_ext fun r hr => by rw [h r hr, lawV_lt ht hp hr]

end law

section blocks

/-- `f` depends only on the coordinates in `A`. -/
def DepOn {β : Type*} (A : Finset ℕ) (f : (ℕ → ℕ) → β) : Prop :=
  ∀ ω ω' : ℕ → ℕ, (∀ k ∈ A, ω k = ω' k) → f ω = f ω'

/-- Extension by zero. -/
def extZ (A : Finset ℕ) (g : A → ℕ) (k : ℕ) : ℕ := if h : k ∈ A then g ⟨k, h⟩ else 0

lemma DepOn.factor {β : Type*} {A : Finset ℕ} {f : (ℕ → ℕ) → β} (hf : DepOn A f) :
    f = (fun g : A → ℕ => f (extZ A g)) ∘ fun ω (k : A) => ω k := by
  funext ω
  exact hf _ _ fun k hk => by simp [extZ, hk]

lemma DepOn.measurable {β : Type*} [MeasurableSpace β] {A : Finset ℕ} {f : (ℕ → ℕ) → β}
    (hf : DepOn A f) : Measurable f := by
  rw [hf.factor]
  exact (measurable_of_countable _).comp (by fun_prop)

/-- Functions of disjoint blocks of coordinates are independent. -/
lemma blocks_indep {ι β : Type*} [MeasurableSpace β] {μ : Measure (ℕ → ℕ)}
    (hμ : iIndepFun (fun (k : ℕ) (ω : ℕ → ℕ) => ω k) μ) (A : ι → Finset ℕ)
    (f : ι → (ℕ → ℕ) → β) (hf : ∀ i, DepOn (A i) (f i))
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) : iIndepFun f μ := by
  classical
  have := hμ.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, ← ih fun i hi => hsets i (Finset.mem_insert_of_mem hi),
      Finset.set_biInter_insert]
    have hdis : Disjoint (A a) (S.biUnion A) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun i hi => hd a i (by rintro rfl; exact ha hi)
    have h1 := hμ.indepFun_finset (A a) (S.biUnion A) hdis
      fun k => measurable_pi_apply k
    have hdep : DepOn (S.biUnion A) fun ω => ω ∈ ⋂ i ∈ S, f i ⁻¹' sets i := by
      intro ω ω' h
      simp only [Set.mem_iInter, Set.mem_preimage]
      refine propext (forall₂_congr fun i hi => ?_)
      rw [hf i ω ω' fun k hk => h k (Finset.mem_biUnion.2 ⟨i, hi, hk⟩)]
    have h2 := h1.measure_inter_preimage_eq_mul
      {g | f a (extZ _ g) ∈ sets a} {g | extZ _ g ∈ ⋂ i ∈ S, f i ⁻¹' sets i}
      (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet
    have e1 : (fun ω (i : A a) => ω i) ⁻¹' {g | f a (extZ _ g) ∈ sets a} = f a ⁻¹' sets a := by
      ext ω
      change f a (extZ _ _) ∈ sets a ↔ f a ω ∈ sets a
      rw [show f a (extZ (A a) fun i => ω i) = f a ω from (congrFun (hf a).factor ω).symm]
    have e2 : (fun ω (i : S.biUnion A) => ω i) ⁻¹' {g | extZ _ g ∈ ⋂ i ∈ S, f i ⁻¹' sets i} =
        ⋂ i ∈ S, f i ⁻¹' sets i := by
      ext ω
      exact iff_of_eq (congrFun hdep.factor ω).symm
    rwa [e1, e2] at h2

end blocks

end ErdosTuranConjugacyClassOrders
