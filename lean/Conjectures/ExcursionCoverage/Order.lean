import Conjectures.ExcursionCoverage.Rest

/-! # Disintegration with respect to the `k`th largest piece -/

open MeasureTheory Set
open scoped ENNReal

namespace ExcursionCoverage

/-- A submultiset of an image is the image of a submultiset. -/
lemma le_map {β : Type*} {g : β → ℝ} {t : Multiset ℝ} {s : Multiset β} (h : t ≤ s.map g) :
    ∃ t' ≤ s, t'.map g = t := by
  induction t using Multiset.induction generalizing s with
  | empty => exact ⟨0, Multiset.zero_le _, by simp⟩
  | cons a t ih =>
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le h (Multiset.mem_cons_self a t))
    obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hb
    rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at h
    obtain ⟨t', h1, h2⟩ := ih h
    exact ⟨b ::ₘ t', Multiset.cons_le_cons _ h1, by rw [Multiset.map_cons, h2]⟩

lemma measurable_residJ (k q : ℕ) : Measurable fun u : Fin q → ℝ => resid k ((ms u).map J) := by
  refine measurable_of_Iio fun c => ?_
  have hm : ∀ I : Finset (Fin q), Measurable fun u : Fin q → ℝ => ∑ i ∈ Iᶜ, J (u i) := fun I =>
    Finset.measurable_sum _ fun i _ => measurable_J.comp (measurable_pi_apply i)
  have h : (fun u : Fin q → ℝ => resid k ((ms u).map J)) ⁻¹' Iio c =
      ⋃ I ∈ (Finset.univ : Finset (Finset (Fin q))).filter fun I => I.card ≤ k,
        {u | ∑ i ∈ Iᶜ, J (u i) < c} := by
    ext u
    have hsum : ∀ I : Finset (Fin q), (I.val.map fun i => J (u i)) + (Iᶜ.val.map fun i => J (u i)) =
        (ms u).map J := by
      intro I
      rw [map_ms, ms, ← Multiset.map_add, ← Finset.disjUnion_val (h := disjoint_compl_right)]
      congr 2; simp
    simp only [mem_preimage, mem_Iio, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop, mem_ofPred_eq]
    have h0 : ∀ a ∈ (ms u).map J, 0 ≤ a := by
      intro a ha; obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 ha; exact J_nonneg b
    constructor
    · intro h
      obtain ⟨t, r, h1, h2, h3⟩ := exists_resid k ((ms u).map J)
      have h4 : t ≤ (Finset.univ : Finset (Fin q)).val.map fun i => J (u i) := by
        rw [map_ms, ms] at h1; rw [← h1]; exact Multiset.le_add_right _ _
      obtain ⟨t', ht', hte⟩ := le_map h4
      refine ⟨⟨t', Multiset.nodup_of_le ht' Finset.univ.nodup⟩, ?_, ?_⟩
      · rw [← hte, Multiset.card_map] at h2; exact h2
      · have h5 := hsum ⟨t', Multiset.nodup_of_le ht' Finset.univ.nodup⟩
        rw [← h1] at h5
        have h6 := congrArg Multiset.sum h5
        rw [Multiset.sum_add, Multiset.sum_add, h3] at h6
        have h7 : (t'.map fun i => J (u i)).sum = t.sum := by rw [hte]
        dsimp only at h6
        rw [h7] at h6
        have h8 := add_left_cancel h6
        change (Multiset.map (fun i => J (u i)) _).sum < c
        exact h8.trans_lt h
    · rintro ⟨I, hI, h⟩
      exact (resid_le h0 (hsum I) (by simpa using hI)).trans_lt h
  rw [h]
  exact Finset.measurableSet_biUnion _ fun I _ => measurableSet_lt (hm I) measurable_const

lemma mm_resid (k : ℕ) {φ : ℝ → ℝ → ℝ≥0∞} (h : Measurable (Function.uncurry φ)) :
    Mm fun s : Multiset ℝ => φ (resid k (s.map J)) (s.map J).sum :=
  fun q => h.comp ((measurable_residJ k q).prodMk (measurable_sumJ q))

/-- The number of points below `v`. -/
noncomputable def below (v : ℝ) (s : Multiset ℝ) : ℕ := (s.filter (· < v)).card

lemma below_eq (v : ℝ) (s : Multiset ℝ) : below v s = (s.map fun w => if w < v then 1 else 0).sum := by
  rw [below]
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    by_cases h : a < v
    · rw [Multiset.filter_cons_of_pos (p := (· < v)) _ h, Multiset.card_cons, ih, Multiset.map_cons,
        Multiset.sum_cons, ite_eq_left h, add_comm]
    · rw [Multiset.filter_cons_of_neg (p := (· < v)) _ h, ih, Multiset.map_cons, Multiset.sum_cons,
        ite_eq_right h, zero_add]

lemma jm_below (n : ℕ) : JM fun (v : ℝ) s => if below v s = n then (1 : ℝ≥0∞) else 0 := by
  intro q
  have h : Measurable fun p : ℝ × (Fin q → ℝ) => below p.1 (ms p.2) := by
    simp only [below_eq, sum_map_ms]
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite (measurableSet_lt ((measurable_pi_apply i).comp measurable_snd)
      measurable_fst) measurable_const measurable_const
  exact Measurable.ite (h (measurableSet_singleton n)) measurable_const measurable_const

/-- Points of an atomless law are almost surely distinct. -/
lemma G_nodup (q : ℕ) : G lam q (fun s => if s.Nodup then 0 else 1) = 0 := by
  have h0 : ∀ v, ∀ᵐ w ∂lam, w ∈ ({v}ᶜ : Set ℝ) := fun v => by
    refine compl_mem_ae_iff.2 (le_antisymm ((Measure.restrict_apply_le _ _).trans ?_) zero_le)
    simp
  cases q with
  | zero => simp
  | succ q =>
    have hJ : JM fun (v : ℝ) (s : Multiset ℝ) => if v ∈ s then (1 : ℝ≥0∞) else 0 := by
      intro q
      refine Measurable.ite ?_ measurable_const measurable_const
      have : {p : ℝ × (Fin q → ℝ) | p.1 ∈ ms p.2} = ⋃ i, {p | p.2 i = p.1} := by ext; simp [mem_ms]
      rw [this]
      exact MeasurableSet.iUnion fun i =>
        measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd) measurable_fst
    have h1 := G_mark lam q hJ
    have h2 : ∫⁻ v, G lam q (fun s => if v ∈ s then (1 : ℝ≥0∞) else 0) ∂lam = 0 := by
      rw [lintegral_eq_zero_iff (G_measurable lam q hJ)]
      refine Filter.Eventually.of_forall fun v => ?_
      have := G_congr_on lam q (h0 v) (Φ := fun s => if v ∈ s then (1 : ℝ≥0∞) else 0)
        (Ψ := fun _ => 0) fun s _ h => ite_eq_right fun hv => h v hv rfl
      dsimp only [Pi.zero_apply]
      rw [this, G]; simp
    rw [h2, mul_zero] at h1
    refine le_antisymm (le_trans (G_mono lam _ fun s _ => ?_) h1.le) zero_le
    split_ifs with hs
    · exact zero_le
    · rw [Multiset.nodup_iff_count_le_one] at hs
      push Not at hs
      obtain ⟨a, ha⟩ := hs
      have ha1 : a ∈ s := Multiset.count_pos.1 (by omega)
      have ha2 : a ∈ s.erase a := by
        rw [← Multiset.count_pos, Multiset.count_erase_self]; omega
      refine le_trans ?_ (Multiset.single_le_sum (fun _ _ => zero_le) _
        (Multiset.mem_map_of_mem (fun v => if v ∈ s.erase v then (1 : ℝ≥0∞) else 0) ha1))
      rw [ite_eq_left ha2]

/-- In a set exactly one point has `j` points below it. -/
lemma sum_below (s : Finset ℝ) (j : ℕ) :
    ∑ v ∈ s, (if below v (s.val.erase v) = j then (1 : ℝ≥0∞) else 0) = if j < s.card then 1 else 0 := by
  have e : ∀ v ∈ s, below v (s.val.erase v) = (s.filter (· < v)).card := by
    intro v hv
    have h1 : below v s.val = (s.filter (· < v)).card := rfl
    rw [← h1]
    conv_rhs => rw [← Multiset.cons_erase (show v ∈ s.val from hv)]
    rw [below, below, Multiset.filter_cons_of_neg (p := (· < v)) _ (lt_irrefl v)]
  have hinj : Set.InjOn (fun v => (s.filter (· < v)).card) (s : Set ℝ) := by
    have mono : ∀ v ∈ s, ∀ w, v < w → (s.filter (· < v)).card < (s.filter (· < w)).card := by
      intro v hv w hvw
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨v, ?_, ?_⟩)
      · intro a ha; rw [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.trans hvw⟩
      · simp [hv, hvw]
      · simp
    intro v hv w hw h
    rcases lt_trichotomy v w with h1 | h1 | h1
    · exact absurd h (mono v hv w h1).ne
    · exact h1
    · exact absurd h (mono w hw v h1).ne'
  have himg : s.image (fun v => (s.filter (· < v)).card) = Finset.range s.card := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro n hn
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hn
      rw [Finset.mem_range]
      exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨v, hv, lt_irrefl v⟩)
    · rw [Finset.card_range, Finset.card_image_of_injOn hinj]
  rw [Finset.sum_congr rfl fun v hv => by rw [e v hv],
    ← Finset.sum_image (f := fun n => if n = j then (1 : ℝ≥0∞) else 0) (g := fun v =>
      (s.filter (· < v)).card) (s := s) hinj, himg, Finset.sum_ite_eq']
  simp

/-- Marking the `k`th smallest point. -/
lemma G_kth {k : ℕ} (hk : 1 ≤ k) (q : ℕ) {Φ : Multiset ℝ → ℝ≥0∞} (hΦ : Mm Φ)
    (h0 : ∀ s : Multiset ℝ, s.card < k → Φ s = 0) :
    G lam (q + 1) Φ = (q + 1) * ∫⁻ v, G lam q (fun s =>
      (if below v s = k - 1 then 1 else 0) * Φ (v ::ₘ s)) ∂lam := by
  have hJ : JM fun (v : ℝ) s => (if below v s = k - 1 then (1 : ℝ≥0∞) else 0) * Φ (v ::ₘ s) :=
    fun q => (jm_below (k - 1) q).mul (hΦ.cons q)
  rw [← G_mark lam q hJ]
  have hae : ∀ᵐ u : Fin (q + 1) → ℝ ∂Measure.pi (fun _ => lam), (ms u).Nodup := by
    have h1 := G_nodup (q + 1)
    rw [G, lintegral_eq_zero_iff'] at h1
    · filter_upwards [h1] with u hu
      by_contra h; simp [h] at hu
    · refine (Measurable.ite ?_ measurable_const measurable_const).aemeasurable
      have : {u : Fin (q + 1) → ℝ | (ms u).Nodup} = ⋂ i, ⋂ j, {u | u i = u j → i = j} := by
        ext u
        have : (ms u).Nodup ↔ Function.Injective u := by
          rw [ms]; exact Finset.nodup_map_iff_injOn.trans (by simp [Set.injOn_univ])
        simp only [mem_ofPred_eq, this, mem_iInter]; rfl
      rw [this]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, imp_false]
        exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with u hu
  set s : Finset ℝ := ⟨ms u, hu⟩ with hs
  have hsc : s.card = q + 1 := by rw [hs, Finset.card_mk]; simp
  change Φ s.val = (s.val.map _).sum
  have : (s.val.map fun v => (if below v (s.val.erase v) = k - 1 then (1 : ℝ≥0∞) else 0) *
      Φ (v ::ₘ s.val.erase v)).sum = (∑ v ∈ s, if below v (s.val.erase v) = k - 1 then (1 : ℝ≥0∞) else 0)
        * Φ s.val := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun v hv => by rw [Multiset.cons_erase (show v ∈ s.val from hv)]
  rw [this, sum_below]
  split_ifs with h
  · rw [one_mul]
  · rw [zero_mul]; exact h0 _ (show s.card < k by omega)

lemma lam_split {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) : lam = volume.restrict (Ioo 0 v) + big v := by
  rw [lam, big, ← Ioc_union_Ioo_eq_Ioo hv.1.le hv.2,
    Measure.restrict_union (by rw [Set.disjoint_left]; intro a h1 h2; exact not_lt.2 h1.2 h2.1)
      measurableSet_Ioo, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]

lemma small_scale {v : ℝ} (hv : 0 < v) :
    volume.restrict (Ioo 0 v) = ENNReal.ofReal v • lam.map fun u => v * u := by
  refine Measure.ext fun A hA => ?_
  have hm : Measurable fun u : ℝ => v * u := by fun_prop
  rw [Measure.restrict_apply hA, Measure.smul_apply, Measure.map_apply hm hA, lam,
    Measure.restrict_apply (hm hA), smul_eq_mul]
  have e : (fun u => v * u) ⁻¹' A ∩ Ioo 0 1 = (fun u => v * u) ⁻¹' (A ∩ Ioo 0 v) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Ioo]
    refine and_congr_right fun _ => and_congr ?_ ?_
    · rw [mul_pos_iff_of_pos_left hv]
    · rw [mul_lt_iff_lt_one_right hv]
  rw [e, Real.volume_preimage_mul_left hv.ne', ← mul_assoc, ← ENNReal.ofReal_mul hv.le,
    abs_of_pos (by positivity), mul_inv_cancel₀ hv.ne']
  simp

/-- The points on both sides of the marked one. -/
lemma G_sides (k q : ℕ) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) {Φ : Multiset ℝ → ℝ≥0∞}
    (hΦ : Mm Φ) :
    G lam q (fun s => (if below v s = k - 1 then 1 else 0) * Φ s) =
      if k - 1 ≤ q then (q.choose (k - 1) : ℝ≥0∞) * ENNReal.ofReal (v ^ (k - 1)) *
        G lam (k - 1) (fun s => G (big v) (q - (k - 1)) fun t => Φ (s.map (v * ·) + t)) else 0 := by
  have hm : Mm fun s => (if below v s = k - 1 then (1 : ℝ≥0∞) else 0) * Φ s :=
    fun q => ((jm_below (k - 1)).mm v q).mul (hΦ q)
  have hae1 : ∀ᵐ w ∂volume.restrict (Ioo 0 v), w ∈ Ioo 0 v := ae_restrict_mem measurableSet_Ioo
  have hae2 : ∀ᵐ w ∂big v, w ∈ Ioo v 1 := ae_restrict_mem measurableSet_Ioo
  nth_rw 1 [lam_split hv]
  rw [G_add_measure _ _ q hm]
  have hterm : ∀ p ∈ Finset.antidiagonal q, (q.choose p.1 : ℝ≥0∞) * G (volume.restrict (Ioo 0 v)) p.1
      (fun s => G (big v) p.2 fun t => (if below v (s + t) = k - 1 then 1 else 0) * Φ (s + t)) =
      if p.1 = k - 1 then (q.choose (k - 1) : ℝ≥0∞) * ENNReal.ofReal (v ^ (k - 1)) *
        G lam (k - 1) (fun s => G (big v) (q - (k - 1)) fun t => Φ (s.map (v * ·) + t)) else 0 := by
    intro p hp
    have hpq := Finset.mem_antidiagonal.1 hp
    have h1 : G (volume.restrict (Ioo 0 v)) p.1 (fun s => G (big v) p.2 fun t =>
        (if below v (s + t) = k - 1 then 1 else 0) * Φ (s + t)) =
        G (volume.restrict (Ioo 0 v)) p.1 (fun s => G (big v) p.2 fun t =>
        (if p.1 = k - 1 then 1 else 0) * Φ (s + t)) := by
      refine G_congr_on _ _ hae1 fun s hs hs1 => G_congr_on _ _ hae2 fun t _ ht => ?_
      have : below v (s + t) = p.1 := by
        rw [below, Multiset.filter_add, Multiset.filter_eq_self.2 fun a ha => (hs1 a ha).2,
          Multiset.filter_eq_nil.2 fun a ha => not_lt.2 (ht a ha).1.le, add_zero, hs]
      rw [this]
    rw [h1]
    split_ifs with h
    · have h2 : p.2 = q - (k - 1) := by omega
      have hfin : IsFiniteMeasure (ENNReal.ofReal v • lam.map fun u => v * u) := by
        rw [← small_scale hv.1]; infer_instance
      have hm1 : Mm fun s => G (big v) (q - (k - 1)) fun t => Φ (s + t) :=
        fun i => (hΦ.add i _).lintegral_prod_right'
      have hmm : IsFiniteMeasure (lam.map fun u => v * u) := by infer_instance
      simp only [one_mul, h, h2]
      rw [small_scale hv.1, G_smul _ _ _ hm1, G_map lam (by fun_prop) _ hm1, mul_assoc,
        ENNReal.ofReal_pow hv.1.le]
    · simp only [zero_mul]; rw [G]; simp [G]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem (k - 1, q - (k - 1)) (by rw [Finset.mem_antidiagonal]; omega)]
    · simp
    · rintro ⟨i, j⟩ hij hne
      refine ite_eq_right fun h2 => hne ?_
      have := Finset.mem_antidiagonal.1 hij
      dsimp only at h2 this ⊢
      rw [Prod.mk.injEq]; omega
  · refine Finset.sum_eq_zero fun p hp => ite_eq_right ?_
    have := Finset.mem_antidiagonal.1 hp; omega

/-- **The `k`th largest piece.** The law of `(R, total)` in the points model, disintegrated. -/
theorem M_resid {k : ℕ} (hk : 1 ≤ k) {φ : ℝ → ℝ → ℝ≥0∞} (h : Measurable (Function.uncurry φ))
    (h0 : ∀ t, φ 0 t = 0) :
    M (fun s => φ (resid k (s.map J)) (s.map J).sum) =
      ∫⁻ v, ENNReal.ofReal v⁻¹ * E k v (fun y H => φ (y / v ^ 2) ((H + y) / v ^ 2)) ∂lam := by
  have hΦ := mm_resid k h
  have hz : ∀ s : Multiset ℝ, s.card < k → φ (resid k (s.map J)) (s.map J).sum = 0 := by
    intro s hs
    have : resid k (s.map J) = 0 := by
      refine le_antisymm ?_ (resid_nonneg ?_)
      · have := resid_le (k := k) (s := s.map J) (t := s.map J) (r := 0) ?_ (by simp) (by simpa using hs.le)
        · simpa using this
        · intro a ha; obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 ha; exact J_nonneg b
      · intro a ha; obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 ha; exact J_nonneg b
    rw [this, h0]
  have e1 : ∀ q : ℕ, (q + 1 : ℝ≥0∞)⁻¹ * G lam (q + 1) (fun s => φ (resid k (s.map J)) (s.map J).sum) =
      ∫⁻ v, G lam q (fun s => (if below v s = k - 1 then 1 else 0) *
        φ (resid k ((v ::ₘ s).map J)) ((v ::ₘ s).map J).sum) ∂lam := by
    intro q
    rw [G_kth hk q hΦ hz, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  have hJ : JM fun (v : ℝ) s => (if below v s = k - 1 then (1 : ℝ≥0∞) else 0) *
      φ (resid k ((v ::ₘ s).map J)) ((v ::ₘ s).map J).sum :=
    fun q => (jm_below (k - 1) q).mul (hΦ.cons q)
  rw [M, tsum_congr e1, ← lintegral_tsum fun q => (G_measurable lam q hJ).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lam] with v hv
  have hv0 : 0 < v := hv.1
  have hcons : Mm fun s => φ (resid k ((v ::ₘ s).map J)) ((v ::ₘ s).map J).sum := hΦ.cons.mm v
  simp only [G_sides k _ hv hcons]
  rw [← Summable.sum_add_tsum_nat_add' (k := k - 1) ENNReal.summable, Finset.sum_eq_zero, zero_add]
  swap
  · intro q hq; refine ite_eq_right ?_; have := Finset.mem_range.1 hq; omega
  have hm2 : Measurable (Function.uncurry fun y H : ℝ => φ (y / v ^ 2) ((H + y) / v ^ 2)) := by
    refine h.comp (f := fun p : ℝ × ℝ => (p.1 / v ^ 2, (p.2 + p.1) / v ^ 2)) ?_
    fun_prop
  rw [E, lintegral_rest k v (E_inner_meas (k - 1) hm2), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [ite_eq_left (by omega), Nat.add_sub_cancel, ← mul_assoc]
  congr 1
  · rw [nb, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; field_simp
  · -- the residual and the total of the configuration
    have hmm : Measurable fun p : (Fin (k - 1) → ℝ) × (Fin j → ℝ) =>
        φ (v ^ 2 * ((ms p.2).map J).sum / v ^ 2) ((1 + ((ms p.1).map J).sum +
          v ^ 2 * ((ms p.2).map J).sum) / v ^ 2) := by
      have a1 : Measurable fun p : (Fin (k - 1) → ℝ) × (Fin j → ℝ) => ((ms p.2).map J).sum :=
        (measurable_sumJ j).comp measurable_snd
      have a2 : Measurable fun p : (Fin (k - 1) → ℝ) × (Fin j → ℝ) => ((ms p.1).map J).sum :=
        (measurable_sumJ (k - 1)).comp measurable_fst
      exact h.comp (((a1.const_mul _).div_const _).prodMk (((a2.const_add _).add
        (a1.const_mul _)).div_const _))
    calc _ = G lam (k - 1) fun s => G (big v) j fun t => φ (v ^ 2 * (t.map J).sum / v ^ 2)
          ((1 + (s.map J).sum + v ^ 2 * (t.map J).sum) / v ^ 2) := by
          refine G_congr_on _ _ ae_lam fun s hs hs1 =>
            G_congr_on _ _ (ae_restrict_mem measurableSet_Ioo) fun t _ ht => ?_
          have hJv : ∀ u : ℝ, J (v * u) = J u / v ^ 2 := fun u => by
            rw [J, J, mul_pow, mul_inv, div_eq_mul_inv, mul_comm]
          have hanti : ∀ a b : ℝ, 0 < a → a ≤ b → J b ≤ J a := fun a b ha hab => by
            rw [J, J]; gcongr
          have e2 : ((v ::ₘ (s.map (v * ·) + t)).map J) =
              (v ::ₘ s.map (v * ·)).map J + t.map J := by
            rw [← Multiset.cons_add, Multiset.map_add]
          have hc : ((v ::ₘ s.map (v * ·)).map J).card = k := by simp [hs]; omega
          have e3 := resid_split (a := (v ::ₘ s.map (v * ·)).map J) (b := t.map J) (by
            intro x hx y hy
            obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hy
            obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
            have hb1 := (ht b hb).1
            rcases Multiset.mem_cons.1 ha with rfl | ha
            · exact hanti _ _ hv0 hb1.le
            · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 ha
              have := hs1 c hc
              exact hanti _ _ (mul_pos hv0 this.1) (by nlinarith [this.1, this.2]))
          rw [hc] at e3
          rw [e2, e3]
          have e4 : ((v ::ₘ s.map (v * ·)).map J).sum = (1 + (s.map J).sum) / v ^ 2 := by
            rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_map,
              show (J ∘ fun x => v * x) = fun u => J u / v ^ 2 from funext hJv,
              Multiset.sum_map_div, add_div, J, one_div]
          rw [Multiset.sum_add, e4]
          congr 1 <;> field_simp
      _ = _ := lintegral_lintegral_swap (ν := Measure.pi fun _ : Fin j => big v)
          (f := fun p1 p2 => φ (v ^ 2 * ((ms p2).map J).sum / v ^ 2) ((1 + ((ms p1).map J).sum +
          v ^ 2 * ((ms p2).map J).sum) / v ^ 2)) hmm.aemeasurable

end ExcursionCoverage
