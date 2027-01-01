import Conjectures.ExcursionCoverage.Law
import Conjectures.ExcursionCoverage.MInt
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # The law of the pieces at a fixed even time

The pieces at time `n` have the law of `q` independent excursion lengths conditioned to sum to `n`,
summed over `q` with the weights `n / q`. -/

open MeasureTheory Set
open scoped ENNReal

namespace ExcursionCoverage

lemma wallis_U (m : ℕ) : Real.Wallis.W m * (2 * m + 1) * U m ^ 2 = 1 := by
  induction m with
  | zero => simp [Real.Wallis.W]
  | succ m ih =>
    have h := U_succ m
    have h1 : U (m + 1) = (2 * m + 1) / (2 * m + 2) * U m := by
      field_simp; linarith
    rw [Real.Wallis.W_succ, h1]
    push_cast
    refine Eq.trans ?_ ih
    field_simp; ring

lemma U_sq_ge (m : ℕ) : 1 / Real.pi ≤ U m ^ 2 * (m + 1 / 2) := by
  have h := wallis_U m
  have h1 := Real.Wallis.W_le m
  have h2 := Real.Wallis.W_pos m
  rw [div_le_iff₀ Real.pi_pos]
  have : 0 < U m ^ 2 := pow_pos (U_pos m) 2
  have h3 : Real.Wallis.W m * ((2 * m + 1) * U m ^ 2) ≤ Real.pi / 2 * ((2 * m + 1) * U m ^ 2) := by
    gcongr
  nlinarith

lemma U_sq_le (m : ℕ) : U m ^ 2 * m ≤ 1 / Real.pi := by
  have h := wallis_U m
  have h1 := Real.Wallis.le_W m
  have h2 := Real.Wallis.W_pos m
  rw [le_div_iff₀ Real.pi_pos]
  have : 0 < U m ^ 2 := pow_pos (U_pos m) 2
  have h3 : ((2 : ℝ) * m + 1) / (2 * m + 2) * (Real.pi / 2) * ((2 * m + 1) * U m ^ 2) ≤
      Real.Wallis.W m * ((2 * m + 1) * U m ^ 2) := by gcongr
  have h4 : ((2 : ℝ) * m + 1) / (2 * m + 2) * (Real.pi / 2) * ((2 * m + 1) * U m ^ 2) =
      (2 * m + 1) ^ 2 / (4 * (m + 1)) * (Real.pi * U m ^ 2) := by field_simp; ring
  have h5 : (m : ℝ) ≤ (2 * m + 1) ^ 2 / (4 * (m + 1)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have h6 : (m : ℝ) * (Real.pi * U m ^ 2) ≤ (2 * m + 1) ^ 2 / (4 * (m + 1)) * (Real.pi * U m ^ 2) := by
    gcongr
  nlinarith

lemma exists_U_lt {u : ℝ} (hu : 0 < u) : ∃ m, U m < u := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (Real.pi * u ^ 2))
  refine ⟨m, lt_of_pow_lt_pow_left₀ 2 hu.le ?_⟩
  have h := U_sq_le m
  have hpos : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have h1 : U m ^ 2 ≤ 1 / Real.pi / m := by rw [le_div_iff₀ hpos]; exact h
  refine h1.trans_lt ?_
  rw [div_lt_iff₀ (by positivity)] at hm
  rw [div_div, div_lt_iff₀ (by positivity)]; linarith

/-- The excursion length as a function of a uniform variable. -/
noncomputable def g (u : ℝ) : ℕ := 2 * sInf {m | U m < u}

/-- The leading term of `g u` is `(2/π) u⁻²`. -/
noncomputable def J (u : ℝ) : ℝ := (u ^ 2)⁻¹

/-- The uniform law on `(0, 1)`. -/
noncomputable def lam : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsProbabilityMeasure lam := ⟨by simp [lam]⟩

lemma ae_lam : ∀ᵐ v ∂lam, v ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo

lemma g_eq_iff {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    g u = 2 * (m + 1) ↔ u ∈ Ioc (U (m + 1)) (U m) := by
  have hne : {m | U m < u}.Nonempty := exists_U_lt hu.1
  have e : g u = 2 * (m + 1) ↔ sInf {m | U m < u} = m + 1 := by unfold g; omega
  rw [e]
  constructor
  · intro h
    have h1 := Nat.sInf_mem hne
    rw [h] at h1
    exact ⟨h1, not_lt.1 fun h2 => Nat.notMem_of_lt_sInf (m := m) (by rw [h]; omega) h2⟩
  · rintro ⟨h1, h2⟩
    refine le_antisymm (Nat.sInf_le h1) ?_
    by_contra h3
    have h4 : U (sInf {m | U m < u}) < u := Nat.sInf_mem hne
    exact absurd (h4.trans_le h2) (not_lt.2 (U_anti (by omega)))

lemma exists_g {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : ∃ m, g u = 2 * (m + 1) := by
  have hne : {m | U m < u}.Nonempty := exists_U_lt hu.1
  have h4 : U (sInf {m | U m < u}) < u := Nat.sInf_mem hne
  have : sInf {m | U m < u} ≠ 0 := fun h => by
    rw [h, U_zero] at h4; exact absurd h4 (not_lt.2 hu.2.le)
  exact ⟨sInf {m | U m < u} - 1, by unfold g; omega⟩

lemma g_near {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : |(g u : ℝ) - 2 / Real.pi * J u| ≤ 2 := by
  obtain ⟨m, hm⟩ := exists_g hu
  obtain ⟨h1, h2⟩ := (g_eq_iff hu m).1 hm
  rw [hm, J]
  have hu2 : 0 < u ^ 2 := pow_pos hu.1 2
  have a1 : U (m + 1) ^ 2 ≤ u ^ 2 := by have := U_pos (m + 1); gcongr
  have a2 : u ^ 2 ≤ U m ^ 2 := by have := hu.1; gcongr
  have b1 := U_sq_ge (m + 1)
  have b2 := U_sq_le m
  have hpi := Real.pi_pos
  have c1 : 1 / Real.pi ≤ u ^ 2 * (m + 3 / 2) := b1.trans (by push_cast; nlinarith)
  have c2 : u ^ 2 * m ≤ 1 / Real.pi := le_trans (by gcongr) b2
  have d1 : 1 / Real.pi * (u ^ 2)⁻¹ ≤ m + 3 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hu2]; linarith
  have d2 : (m : ℝ) ≤ 1 / Real.pi * (u ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hu2]; linarith
  have e : 2 / Real.pi * (u ^ 2)⁻¹ = 2 * (1 / Real.pi * (u ^ 2)⁻¹) := by ring
  rw [e, abs_le]; push_cast
  constructor <;> linarith

lemma measurable_g : Measurable g := by
  have hE : ∀ k : ℕ, MeasurableSet {u : ℝ | ∃ m < k, U m < u} := fun k => by
    have : {u : ℝ | ∃ m < k, U m < u} = ⋃ m ∈ Finset.range k, Ioi (U m) := by ext; simp
    rw [this]; exact Finset.measurableSet_biUnion _ fun m _ => measurableSet_Ioi
  have h0 : Measurable fun u : ℝ => sInf {m | U m < u} := by
    refine measurable_of_Iio fun k => ?_
    by_cases hk : k = 0
    · subst hk; convert MeasurableSet.empty; ext; simp
    have : (fun u : ℝ => sInf {m | U m < u}) ⁻¹' Iio k = {u : ℝ | ∃ m < k, U m < u} ∪ Iic 0 := by
      ext u
      simp only [mem_preimage, mem_Iio, mem_union, mem_ofPred_eq, mem_Iic]
      constructor
      · intro h
        by_cases hu : 0 < u
        · exact Or.inl ⟨_, h, Nat.sInf_mem (exists_U_lt hu)⟩
        · exact Or.inr (not_lt.1 hu)
      · rintro (⟨m, hm, h⟩ | h)
        · exact (Nat.sInf_le h).trans_lt hm
        · have : {m | U m < u} = ∅ := by
            ext m; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
            exact h.trans (U_pos m).le
          rw [this]; simp; omega
    rw [this]; exact (hE k).union measurableSet_Iic
  exact (measurable_from_top (f := fun m : ℕ => 2 * m)).comp h0

lemma U_le_one (m : ℕ) : U m ≤ 1 := by simpa using U_anti (Nat.zero_le m)

/-- The law of an excursion length. -/
noncomputable def nu : Measure ℕ := lam.map g

instance : IsProbabilityMeasure nu := (Measure.isProbabilityMeasure_map_iff measurable_g.aemeasurable).2 inferInstance

lemma nu_singleton (t : ℕ) : nu {t} = ENNReal.ofReal (fr t) := by
  rw [nu, Measure.map_apply measurable_g (measurableSet_singleton t), lam,
    Measure.restrict_apply (measurable_g (measurableSet_singleton t))]
  by_cases h : ∃ m, t = 2 * (m + 1)
  · obtain ⟨m, rfl⟩ := h
    have : g ⁻¹' {2 * (m + 1)} ∩ Ioo 0 1 = Ioc (U (m + 1)) (U m) ∩ Ioo 0 1 := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact ⟨fun h => ⟨(g_eq_iff h.2 m).1 h.1, h.2⟩, fun h => ⟨(g_eq_iff h.2 m).2 h.1, h.2⟩⟩
    rw [this, fr_even]
    refine le_antisymm ((measure_mono inter_subset_left).trans (by rw [Real.volume_Ioc])) ?_
    rw [← Real.volume_Ioo]
    refine measure_mono fun u hu => ⟨⟨hu.1, hu.2.le⟩, (U_pos _).trans hu.1, hu.2.trans_le (U_le_one m)⟩
  · have h1 : g ⁻¹' {t} ∩ Ioo 0 1 = ∅ := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
        iff_false, not_and]
      intro hu hu'; obtain ⟨m, hm⟩ := exists_g hu'
      exact h ⟨m, by rw [← hu, hm]⟩
    have h2 : fr t = 0 := by
      obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' t
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · have : {x : ℕ → ℤ | FirstRet x (2 * 0)} = ∅ := by
            ext x; simp [FirstRet]
          rw [fr, this]; simp
        · exact absurd ⟨m - 1, by omega⟩ h
      · exact fr_odd m
    rw [h1, h2]; simp

lemma lintegral_nu (h : ℕ → ℝ≥0∞) : ∫⁻ t, h t ∂nu = ∑' t, h t * ENNReal.ofReal (fr t) := by
  rw [lintegral_countable']; simp only [nu_singleton]

lemma mm_nat (Φ : Multiset ℕ → ℝ≥0∞) : Mm Φ := fun _ => Measurable.of_discrete

lemma jm_nat (Φ : ℕ → Multiset ℕ → ℝ≥0∞) : JM Φ := fun _ => Measurable.of_discrete

/-- The weight of `q` excursions with total length `n`. -/
noncomputable def K (q n : ℕ) (Ψ : Multiset ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  G nu q fun s => if s.sum = n then Ψ s else 0

lemma ae_nu : ∀ᵐ t ∂nu, t ∈ Ici 1 := by
  rw [ae_iff]
  have : {a | a ∉ Ici 1} = {0} := by ext; simp
  rw [this, nu_singleton]
  have : {x : ℕ → ℤ | FirstRet x 0} = ∅ := by ext x; simp [FirstRet]
  rw [fr, this]; simp

lemma K_eq_zero {q n : ℕ} (h : n < q) (Ψ : Multiset ℕ → ℝ≥0∞) : K q n Ψ = 0 := by
  rw [K, G_congr_on nu q ae_nu (Ψ := fun _ => 0)]
  · simp [G]
  · intro s hs h1
    rw [ite_eq_right]
    have := Multiset.card_nsmul_le_sum (s := s) (a := 1) h1
    rw [hs] at this; simp at this; omega

/-- The expectation of `Ψ` of the pieces at time `n`. -/
noncomputable def Pr (n : ℕ) (Ψ : Multiset ℕ → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ x, Ψ (pieces x n) ∂W

lemma measurable_pieces (n : ℕ) (Ψ : Multiset ℕ → ℝ≥0∞) : Measurable fun x => Ψ (pieces x n) :=
  fun A _ => (dep_pieces n fun s => Ψ s ∈ A).measurableSet

lemma Pr_rec (n : ℕ) (Ψ : Multiset ℕ → ℝ≥0∞) :
    Pr n Ψ = W {x | NoRet x n} * Ψ {n} +
      ∑ t ∈ Finset.Icc 1 n, ENNReal.ofReal (fr t) * Pr (n - t) fun s => Ψ (t ::ₘ s) := by
  -- split the integral along the first return
  have h1 : ∀ x : ℕ → ℤ, Ψ (pieces x n) =
      {x | NoRet x n}.indicator (fun _ => Ψ {n}) x +
        ∑ t ∈ Finset.Icc 1 n, {x | FirstRet x t}.indicator
          (fun x => Ψ (t ::ₘ pieces (shift t x) (n - t))) x := by
    intro x
    by_cases h : NoRet x n
    · rw [indicator_of_mem (show x ∈ {x | NoRet x n} from h), pieces_of_noRet h,
        Finset.sum_eq_zero, add_zero]
      intro t ht
      rw [Finset.mem_Icc] at ht
      exact indicator_of_notMem (show x ∉ {x | FirstRet x t} from fun h' => h t ht.1 ht.2 h'.2.1) _
    · rw [indicator_of_notMem (show x ∉ {x | NoRet x n} from h)]
      have h' : ∃ i, 1 ≤ i ∧ i ≤ n ∧ S x i = 0 := by simpa [NoRet] using h
      classical
      have hs := Nat.find_spec h'
      have hf : FirstRet x (Nat.find h') :=
        ⟨hs.1, hs.2.2, fun i hi hi' h0 => Nat.find_min h' hi' ⟨hi, by omega, h0⟩⟩
      rw [zero_add, Finset.sum_eq_single_of_mem (Nat.find h') (Finset.mem_Icc.2 ⟨hs.1, hs.2.1⟩),
        indicator_of_mem (show x ∈ {x | FirstRet x _} from hf), ← pieces_of_firstRet hf,
        Nat.add_sub_cancel' hs.2.1]
      intro t _ htne
      refine indicator_of_notMem (show x ∉ {x | FirstRet x t} from fun h' => ?_) _
      rcases lt_trichotomy t (Nat.find ‹∃ i, _›) with h | h | h
      · exact hf.2.2 t h'.1 h h'.2.1
      · exact htne h
      · exact h'.2.2 _ hf.1 h hf.2.1
  have hm : ∀ t, Measurable fun x => Ψ (t ::ₘ pieces (shift t x) (n - t)) := fun t =>
    (measurable_pieces (n - t) fun s => Ψ (t ::ₘ s)).comp (measurable_shift t)
  rw [Pr, lintegral_congr h1, lintegral_add_left
    (measurable_const.indicator (dep_noRet n).measurableSet),
    lintegral_indicator (dep_noRet n).measurableSet, setLIntegral_const, mul_comm,
    lintegral_finsetSum _ fun t _ => (hm t).indicator (dep_firstRet t).measurableSet]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  -- the Markov property, for a function with countably many values
  have h2 : ∀ x : ℕ → ℤ, {x | FirstRet x t}.indicator
      (fun x => Ψ (t ::ₘ pieces (shift t x) (n - t))) x =
      ∑' s : Multiset ℕ, ({x | FirstRet x t} ∩ shift t ⁻¹' {x | pieces x (n - t) = s}).indicator
        (fun _ => Ψ (t ::ₘ s)) x := by
    intro x
    rw [tsum_eq_single (pieces (shift t x) (n - t))]
    · by_cases h : FirstRet x t
      · rw [indicator_of_mem (show x ∈ {x | FirstRet x t} from h), indicator_of_mem]
        exact ⟨h, rfl⟩
      · rw [indicator_of_notMem (show x ∉ {x | FirstRet x t} from h), indicator_of_notMem]
        exact fun h' => h h'.1
    · intro s hs
      exact indicator_of_notMem (fun h => hs h.2.symm) _
  have h3 : ∀ x : ℕ → ℤ, Ψ (t ::ₘ pieces x (n - t)) =
      ∑' s : Multiset ℕ, {x | pieces x (n - t) = s}.indicator (fun _ => Ψ (t ::ₘ s)) x := by
    intro x
    rw [tsum_eq_single (pieces x (n - t)), indicator_of_mem (by exact rfl)]
    intro s hs; exact indicator_of_notMem (show x ∉ {x | pieces x (n - t) = s} from fun h => hs (Eq.symm h)) _
  have hm1 : ∀ s, MeasurableSet {x | pieces x (n - t) = s} :=
    fun s => (dep_pieces (n - t) fun r => r = s).measurableSet
  have hm2 : ∀ s, MeasurableSet ({x | FirstRet x t} ∩ shift t ⁻¹' {x | pieces x (n - t) = s}) :=
    fun s => (dep_firstRet t).measurableSet.inter (measurable_shift t (hm1 s))
  rw [lintegral_congr h2, lintegral_tsum fun s => (measurable_const.indicator (hm2 s)).aemeasurable,
    Pr, lintegral_congr h3, lintegral_tsum fun s => (measurable_const.indicator (hm1 s)).aemeasurable,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun s => ?_
  rw [lintegral_indicator (hm2 s), setLIntegral_const, lintegral_indicator (hm1 s),
    setLIntegral_const, W_restart (dep_firstRet t) (hm1 s), fr, ofReal_measureReal]
  ring

lemma K_step (q n : ℕ) (Ψ : Multiset ℕ → ℝ≥0∞) :
    (q + 2 : ℝ≥0∞) * ∑ t ∈ Finset.Ico 1 n, ENNReal.ofReal (fr t) *
      (((n - t : ℕ) : ℝ≥0∞) * K (q + 1) (n - t) fun s => Ψ (t ::ₘ s)) =
    ((q + 1) * n : ℝ≥0∞) * K (q + 2) n Ψ := by
  have h := G_mark nu (q + 1)
    (h := fun t s => ((n - t : ℕ) : ℝ≥0∞) * if (t ::ₘ s).sum = n then Ψ (t ::ₘ s) else 0) (jm_nat _)
  have h1 : ∀ s : Multiset ℕ, s.card = q + 1 + 1 →
      (s.map fun v => ((n - v : ℕ) : ℝ≥0∞) *
        if (v ::ₘ s.erase v).sum = n then Ψ (v ::ₘ s.erase v) else 0).sum =
      ((q + 1) * n : ℝ≥0∞) * if s.sum = n then Ψ s else 0 := by
    intro s hs
    have e : s.map (fun v => ((n - v : ℕ) : ℝ≥0∞) *
        if (v ::ₘ s.erase v).sum = n then Ψ (v ::ₘ s.erase v) else 0) =
        s.map fun v => ((n - v : ℕ) : ℝ≥0∞) * if s.sum = n then Ψ s else 0 :=
      Multiset.map_congr rfl fun v hv => by rw [Multiset.cons_erase hv]
    rw [e, Multiset.sum_map_mul_right]
    by_cases hn : s.sum = n
    · congr 1
      have h2 : (s.map fun v => n - v).sum + s.sum = (q + 2) * n := by
        have h3 : (s.map fun v => (n - v) + v) = s.map fun _ => n :=
          Multiset.map_congr rfl fun v hv => by
            have := Multiset.single_le_sum (s := s) (by simp) v hv; omega
        have h4 := congrArg Multiset.sum h3
        rw [Multiset.sum_map_add, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, hs]
          at h4
        simpa using h4
      have h5 : (s.map fun v => n - v).sum = (q + 1) * n := by
        rw [hn] at h2; have : (q + 2) * n = (q + 1) * n + n := by ring
        omega
      have : (s.map fun v => ((n - v : ℕ) : ℝ≥0∞)).sum = ((s.map fun v => n - v).sum : ℕ) := by
        rw [Nat.cast_multiset_sum, Multiset.map_map]; rfl
      rw [this, h5]; push_cast; ring
    · simp [hn]
  rw [G_congr nu _ h1, G_const_mul nu _ _ (mm_nat _)] at h
  have h2 : ∫⁻ t, G nu (q + 1) (fun s => ((n - t : ℕ) : ℝ≥0∞) *
        if (t ::ₘ s).sum = n then Ψ (t ::ₘ s) else 0) ∂nu =
      ∑ t ∈ Finset.Ico 1 n, ENNReal.ofReal (fr t) *
      (((n - t : ℕ) : ℝ≥0∞) * K (q + 1) (n - t) fun s => Ψ (t ::ₘ s)) := by
    rw [lintegral_nu, tsum_eq_sum (s := Finset.Ico 1 n)]
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_Ico] at ht
      rw [G_const_mul nu _ _ (mm_nat _), mul_comm, K]
      congr 2
      refine G_congr _ _ fun s _ => ?_
      rw [Multiset.sum_cons]
      congr 1
      exact propext ⟨fun h => by omega, fun h => by omega⟩
    · intro t ht
      rw [Finset.mem_Ico, not_and_or] at ht
      rcases ht with ht | ht
      · have : fr t = 0 := by
          have h0 : t = 0 := by omega
          subst h0
          have : {x : ℕ → ℤ | FirstRet x 0} = ∅ := by ext x; simp [FirstRet]
          rw [fr, this]; simp
        rw [this]; simp
      · rw [show n - t = 0 by omega]; simp [G]
  rw [h2] at h
  rw [K]
  refine Eq.trans ?_ h.symm
  congr 1
  push_cast; ring

lemma Pr_eq (N : ℕ) : ∀ (Ψ : Multiset ℕ → ℝ≥0∞), (∀ s, Ψ (0 ::ₘ s) = Ψ s) →
    Pr (2 * (N + 1)) Ψ = ∑ q ∈ Finset.range (2 * (N + 1)),
      ((2 * (N + 1) : ℕ) : ℝ≥0∞) / (q + 1) * K (q + 1) (2 * (N + 1)) Ψ := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro Ψ h0
    set n := 2 * (N + 1) with hn
    rw [Pr_rec]
    have e0 : Pr (n - n) (fun s => Ψ (n ::ₘ s)) = Ψ {n} := by
      have : ∀ x : ℕ → ℤ, pieces x 0 = {0} := fun x => by simp [pieces]
      rw [Nat.sub_self, Pr]
      simp only [this]
      rw [show (n ::ₘ {0} : Multiset ℕ) = 0 ::ₘ {n} by
        rw [← Multiset.cons_zero, Multiset.cons_swap]; rfl, h0]
      simp
    have e1 : ∀ t ∈ Finset.Ico 1 n, ENNReal.ofReal (fr t) * Pr (n - t) (fun s => Ψ (t ::ₘ s)) =
        ∑ q ∈ Finset.range (n - 1), (q + 1 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (fr t) *
          (((n - t : ℕ) : ℝ≥0∞) * K (q + 1) (n - t) fun s => Ψ (t ::ₘ s))) := by
      intro t ht
      rw [Finset.mem_Ico] at ht
      obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' t
      · have h1 := ih (N - m) (by omega) (fun s => Ψ ((2 * m) ::ₘ s))
          fun s => by rw [Multiset.cons_swap, h0]
        rw [show 2 * (N - m + 1) = n - 2 * m by omega] at h1
        rw [h1, Finset.mul_sum]
        refine (Finset.sum_subset (s₂ := Finset.range (n - 1))
          (Finset.range_subset_range.2 (by omega)) ?_).trans ?_
        · intro q _ hq
          rw [Finset.mem_range, not_lt] at hq
          rw [K_eq_zero (q := q + 1) (n := n - 2 * m) (by omega)]; simp
        · refine Finset.sum_congr rfl fun q _ => ?_
          rw [ENNReal.div_eq_inv_mul]; ring
      · rw [fr_odd]; simp
    rw [← Finset.sum_Ico_add_eq_sum_Icc (show 1 ≤ n by omega), e0, Finset.sum_congr rfl e1,
      Finset.sum_comm]
    have e2 : ∀ q ∈ Finset.range (n - 1), ∑ t ∈ Finset.Ico 1 n, (q + 1 : ℝ≥0∞)⁻¹ *
        (ENNReal.ofReal (fr t) * (((n - t : ℕ) : ℝ≥0∞) * K (q + 1) (n - t) fun s => Ψ (t ::ₘ s))) =
        (n : ℝ≥0∞) / ((q + 1 : ℕ) + 1) * K (q + 1 + 1) n Ψ := by
      intro q _
      rw [← Finset.mul_sum]
      have h1 := K_step q n Ψ
      set X := ∑ t ∈ Finset.Ico 1 n, ENNReal.ofReal (fr t) *
        (((n - t : ℕ) : ℝ≥0∞) * K (q + 1) (n - t) fun s => Ψ (t ::ₘ s))
      have h2 : X = (q + 2 : ℝ≥0∞)⁻¹ * (((q + 1) * n : ℝ≥0∞) * K (q + 2) n Ψ) := by
        rw [← h1, ← mul_assoc, ENNReal.inv_mul_cancel (by positivity)
          (by finiteness), one_mul]
      rw [h2, ENNReal.div_eq_inv_mul]
      have h3 : (q + 1 : ℝ≥0∞)⁻¹ * (q + 1) = 1 :=
        ENNReal.inv_mul_cancel (by positivity) (by finiteness)
      have h4 : ((q + 1 : ℕ) + 1 : ℝ≥0∞) = q + 2 := by push_cast; ring
      rw [h4]
      calc _ = ((q + 1 : ℝ≥0∞)⁻¹ * (q + 1)) * ((q + 2 : ℝ≥0∞)⁻¹ * n * K (q + 2) n Ψ) := by ring
        _ = _ := by rw [h3, one_mul]
    rw [Finset.sum_congr rfl e2]
    have e3 : W {x | NoRet x n} * Ψ {n} + ENNReal.ofReal (fr n) * Ψ {n} = n * K 1 n Ψ := by
      have h1 : K 1 n Ψ = ENNReal.ofReal (fr n) * Ψ {n} := by
        rw [K, G_succ nu 0 (mm_nat _), lintegral_nu, tsum_eq_single n]
        · simp [mul_comm]
        · intro t ht; simp [ht]
      have h2 : W {x | NoRet x n} = ENNReal.ofReal (U (N + 1)) := by
        rw [← noRet_even, ofReal_measureReal]
      rw [h1, h2, ← add_mul, ← mul_assoc, ← ENNReal.ofReal_add (U_pos _).le (fr_nonneg _)]
      congr 1
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have := fr_mul N
      rw [← hn] at this
      rw [← this, hn]; push_cast; ring
    have : n = (n - 1) + 1 := by omega
    conv_rhs => rw [this, Finset.sum_range_succ']
    rw [← this, add_comm (∑ q ∈ _, _) (ENNReal.ofReal _ * _), ← add_assoc, e3, add_comm]
    simp

/-- The sum over the number of points with weights `1/q`. -/
noncomputable def M (Φ : Multiset ℝ → ℝ≥0∞) : ℝ≥0∞ := ∑' q : ℕ, (q + 1 : ℝ≥0∞)⁻¹ * G lam (q + 1) Φ

/-- The law of the pieces at the even time `n`. -/
theorem Pr_eq_M {n : ℕ} (hn : Even n) (h1 : 1 ≤ n) (Ψ : Multiset ℕ → ℝ≥0∞)
    (h0 : ∀ s, Ψ (0 ::ₘ s) = Ψ s) :
    Pr n Ψ = n * M fun s => if (s.map g).sum = n then Ψ (s.map g) else 0 := by
  obtain ⟨m, rfl⟩ := hn.exists_two_nsmul
  obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by simp at h1; omega⟩
  rw [smul_eq_mul, Pr_eq N Ψ h0, M, ← ENNReal.tsum_mul_left, tsum_eq_sum (s := Finset.range (2 * (N + 1)))]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [K, nu, G_map lam measurable_g _ (mm_nat _), ENNReal.div_eq_inv_mul]; ring
  · intro q hq
    rw [Finset.mem_range, not_lt] at hq
    have := K_eq_zero (q := q + 1) (n := 2 * (N + 1)) (by omega) Ψ
    rw [K, nu, G_map lam measurable_g _ (mm_nat _)] at this
    rw [this]; simp

end ExcursionCoverage
