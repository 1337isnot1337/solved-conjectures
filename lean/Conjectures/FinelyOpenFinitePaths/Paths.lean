import Conjectures.FinelyOpenFinitePaths.Transport
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Gradient paths parametrized by arc length

For a flow `Φ` with velocity `X` and a closed set `A`, the path from the first point of the orbit
of `z` in `A` back to `z`, parametrized on `[0, 1]` proportionally to arc length.
-/

open MeasureTheory Set Filter Metric Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian Gradient unitInterval

namespace FinelyOpenFinitePaths

variable {n : ℕ}

/-- The path `γ` as a function on the real line, constant outside `[0, 1]`. -/
noncomputable def ext (γ : C(I, Eu n)) (p : ℝ) : Eu n := γ (projIcc 0 1 zero_le_one p)

lemma continuous_ext : Continuous fun q : C(I, Eu n) × ℝ => ext q.1 q.2 :=
  continuous_eval.comp (continuous_fst.prodMk
    ((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_snd))

lemma ext_coe (γ : C(I, Eu n)) (p : I) : ext γ p = γ p := by rw [ext, projIcc_val]

/-- The length of the orbit of `z` between the times `0` and `s`. -/
noncomputable def arc (X : Eu n → Eu n) (Φ : Eu n → ℝ → Eu n) (z : Eu n) (s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..s, ‖X (Φ z |r|)‖

/-- The first time at which the orbit of `z` is in `A`. -/
noncomputable def hit (Φ : Eu n → ℝ → Eu n) (A : Set (Eu n)) (z : Eu n) : ℝ :=
  sInf {s | 0 ≤ s ∧ Φ z s ∈ A}

/-- The length of the orbit up to the first time in `A`. -/
noncomputable def len (X : Eu n → Eu n) (Φ : Eu n → ℝ → Eu n) (A : Set (Eu n)) (z : Eu n) : ℝ :=
  arc X Φ z (hit Φ A z)

/-- The time that belongs to the parameter `p`. -/
noncomputable def par (X : Eu n → Eu n) (Φ : Eu n → ℝ → Eu n) (A : Set (Eu n)) (z : Eu n)
    (p : ℝ) : ℝ :=
  sInf {s | 0 ≤ s ∧ (1 - p) * len X Φ A z ≤ arc X Φ z s}

namespace IsFlow
variable {X : Eu n → Eu n} {K C : ℝ≥0} {Φ : Eu n → ℝ → Eu n} {A : Set (Eu n)}

lemma continuous_arc (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (hC : ∀ z, ‖X z‖ ≤ C) :
    Continuous fun q : Eu n × ℝ => arc X Φ q.1 q.2 := by
  have h1 : Continuous (Function.uncurry fun (z : Eu n) (r : ℝ) => ‖X (Φ z |r|)‖) :=
    (hX.continuous.comp (hΦ.continuous_joint hX hC)).norm
  exact intervalIntegral.continuous_parametric_primitive_of_continuous (a₀ := 0) h1

lemma continuous_speed (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (z : Eu n) :
    Continuous fun r : ℝ => ‖X (Φ z |r|)‖ :=
  (hX.continuous.comp ((hΦ.continuous_right z).comp continuous_abs)).norm

lemma hasDerivAt_arc (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (z : Eu n) (s : ℝ) :
    HasDerivAt (arc X Φ z) ‖X (Φ z |s|)‖ s :=
  intervalIntegral.integral_hasDerivAt_right ((hΦ.continuous_speed hX z).intervalIntegrable 0 s)
    (hΦ.continuous_speed hX z).aestronglyMeasurable.stronglyMeasurableAtFilter
    (hΦ.continuous_speed hX z).continuousAt

lemma arc_mono (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (z : Eu n) : Monotone (arc X Φ z) :=
  monotone_of_deriv_nonneg (fun s => (hΦ.hasDerivAt_arc hX z s).differentiableAt) fun s => by
    rw [(hΦ.hasDerivAt_arc hX z s).deriv]; exact norm_nonneg _

lemma arc_zero (z : Eu n) : arc X Φ z 0 = 0 := intervalIntegral.integral_same

lemma dist_le_arc (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (z : Eu n) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : dist (Φ z s) (Φ z t) ≤ arc X Φ z t - arc X Φ z s := by
  have hc : Continuous fun r => X (Φ z r) := hX.continuous.comp (hΦ.continuous_right z)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hΦ.deriv z r)
    (hc.intervalIntegrable s t)
  rw [dist_comm, dist_eq_norm, ← h1, arc, arc, intervalIntegral.integral_interval_sub_left
    ((hΦ.continuous_speed hX z).intervalIntegrable _ _)
    ((hΦ.continuous_speed hX z).intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_integral_norm hst).trans (le_of_eq ?_)
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hst] at hr
  simp only [abs_of_nonneg (hs.trans hr.1)]

lemma dist_le_abs_arc (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (z : Eu n) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : dist (Φ z s) (Φ z t) ≤ |arc X Φ z s - arc X Φ z t| := by
  rcases le_total s t with h | h
  · rw [abs_sub_comm]; exact (hΦ.dist_le_arc hX z hs h).trans (le_abs_self _)
  · rw [dist_comm]; exact (hΦ.dist_le_arc hX z ht h).trans (le_abs_self _)

lemma hit_nonneg (z : Eu n) : 0 ≤ hit Φ A z := Real.sInf_nonneg fun _ h => h.1

lemma hit_mem (hΦ : IsFlow X Φ) (hA : IsClosed A) {z : Eu n} (hz : ∃ s, 0 ≤ s ∧ Φ z s ∈ A) :
    Φ z (hit Φ A z) ∈ A := by
  have h1 : IsClosed {s | 0 ≤ s ∧ Φ z s ∈ A} :=
    (isClosed_le continuous_const continuous_id).inter (hA.preimage (hΦ.continuous_right z))
  exact (h1.csInf_mem hz ⟨0, fun _ h => h.1⟩).2

lemma len_nonneg (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (z : Eu n) : 0 ≤ len X Φ A z := by
  have := hΦ.arc_mono hX z (hit_nonneg (Φ := Φ) (A := A) z)
  rwa [arc_zero] at this

lemma par_mem (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (z : Eu n) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ par X Φ A z p ∧ (1 - p) * len X Φ A z ≤ arc X Φ z (par X Φ A z p) := by
  have hc : Continuous (arc X Φ z) := continuous_iff_continuousAt.2 fun s =>
    (hΦ.hasDerivAt_arc hX z s).continuousAt
  have h1 : IsClosed {s | 0 ≤ s ∧ (1 - p) * len X Φ A z ≤ arc X Φ z s} :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_const hc)
  refine h1.csInf_mem ⟨hit Φ A z, hit_nonneg z, ?_⟩ ⟨0, fun _ h => h.1⟩
  have := hΦ.len_nonneg hX (A := A) z
  change _ ≤ len X Φ A z
  nlinarith

lemma arc_par (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (z : Eu n) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    arc X Φ z (par X Φ A z p) = (1 - p) * len X Φ A z := by
  refine le_antisymm ?_ (hΦ.par_mem hX z hp.1).2
  have hl := hΦ.len_nonneg hX (A := A) z
  have hc : ContinuousOn (arc X Φ z) (Icc 0 (hit Φ A z)) := fun s _ =>
    (hΦ.hasDerivAt_arc hX z s).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc (hit_nonneg z) hc
    (show (1 - p) * len X Φ A z ∈ _ from ⟨by rw [arc_zero]; nlinarith [hp.2], by
      change _ ≤ len X Φ A z; nlinarith [hp.1]⟩)
  rw [← hs']
  exact hΦ.arc_mono hX z (csInf_le ⟨0, fun _ h => h.1⟩ ⟨hs.1, hs'.ge⟩)

lemma par_anti (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (z : Eu n) {p q : ℝ} (hp : 0 ≤ p)
    (hpq : p ≤ q) : par X Φ A z q ≤ par X Φ A z p := by
  obtain ⟨h1, h2⟩ := hΦ.par_mem hX (A := A) z hp
  refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨h1, le_trans ?_ h2⟩
  have := hΦ.len_nonneg hX (A := A) z
  nlinarith

lemma dist_par (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (z : Eu n) (p q : I) :
    dist (Φ z (par X Φ A z p)) (Φ z (par X Φ A z q)) ≤ len X Φ A z * dist p q := by
  refine (hΦ.dist_le_abs_arc hX z (hΦ.par_mem hX z p.2.1).1 (hΦ.par_mem hX z q.2.1).1).trans
    (le_of_eq ?_)
  rw [hΦ.arc_par hX z p.2, hΦ.arc_par hX z q.2, Subtype.dist_eq, Real.dist_eq,
    show (1 - (p : ℝ)) * len X Φ A z - (1 - q) * len X Φ A z = len X Φ A z * -(p - q) by ring,
    abs_mul, abs_neg, abs_of_nonneg (hΦ.len_nonneg hX z)]

/-- The path from `A` to `z`. -/
noncomputable def path (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (A : Set (Eu n)) (z : Eu n) :
    C(I, Eu n) where
  toFun p := Φ z (par X Φ A z p)
  continuous_toFun := (LipschitzWith.of_dist_le_mul (K := (len X Φ A z).toNNReal) fun p q => by
    rw [Real.coe_toNNReal _ (hΦ.len_nonneg hX z)]; exact hΦ.dist_par hX z p q).continuous

lemma path_one (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (z : Eu n) : hΦ.path hX A z 1 = z := by
  have h1 : par X Φ A z 1 = 0 := le_antisymm (csInf_le ⟨0, fun _ h => h.1⟩ ⟨le_rfl, by
    rw [arc_zero]; simp⟩) (hΦ.par_mem hX z zero_le_one).1
  change Φ z (par X Φ A z ((1 : I) : ℝ)) = z
  rw [show ((1 : I) : ℝ) = 1 from rfl, h1, hΦ.zero]

lemma path_zero (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (hA : IsClosed A) {z : Eu n}
    (hz : ∃ s, 0 ≤ s ∧ Φ z s ∈ A) : hΦ.path hX A z 0 ∈ A := by
  have h1 : Φ z (par X Φ A z 0) = Φ z (hit Φ A z) := by
    refine dist_le_zero.1 ((hΦ.dist_le_abs_arc hX z (hΦ.par_mem hX z le_rfl).1
      (hit_nonneg z)).trans (le_of_eq ?_))
    rw [hΦ.arc_par hX z ⟨le_rfl, zero_le_one⟩, len, sub_zero, one_mul, sub_self, abs_zero]
  change Φ z (par X Φ A z ((0 : I) : ℝ)) ∈ A
  rw [show ((0 : I) : ℝ) = 0 from rfl, h1]
  exact hΦ.hit_mem hA hz

lemma measurable_hit (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (hC : ∀ z, ‖X z‖ ≤ C)
    (hA : IsClosed A) : Measurable (hit Φ A) := by
  have hcl : ∀ s : ℝ, IsClosed {z | ∃ r ∈ Icc 0 s, Φ z r ∈ A} := by
    intro s
    have h1 : IsClosed {q : Eu n × Icc 0 s | Φ q.1 |(q.2 : ℝ)| ∈ A} :=
      hA.preimage ((hΦ.continuous_joint hX hC).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    have h2 := isClosedMap_fst_of_compactSpace _ h1
    convert h2 using 1
    ext z
    constructor
    · rintro ⟨r, hr, h⟩
      exact ⟨(z, ⟨r, hr⟩), by simpa [abs_of_nonneg hr.1] using h, rfl⟩
    · rintro ⟨⟨w, r⟩, h, rfl⟩
      exact ⟨r, r.2, by simpa [abs_of_nonneg r.2.1] using h⟩
  refine measurable_of_Iic fun s => ?_
  rcases lt_or_ge s 0 with hs | hs
  · convert MeasurableSet.empty using 1
    refine eq_empty_of_forall_notMem fun z hz => ?_
    exact absurd (hit_nonneg (Φ := Φ) (A := A) z) (not_le.2 (lt_of_le_of_lt hz hs))
  · have h3 : hit Φ A ⁻¹' Iic s = {z | ∃ r ∈ Icc 0 s, Φ z r ∈ A} ∪
        (⋃ k : ℕ, {z | ∃ r ∈ Icc (0 : ℝ) k, Φ z r ∈ A})ᶜ := by
      ext z
      simp only [mem_preimage, mem_Iic, mem_union, mem_compl_iff, mem_iUnion]
      constructor
      · intro h
        by_cases hz : ∃ r, 0 ≤ r ∧ Φ z r ∈ A
        · exact Or.inl ⟨_, ⟨hit_nonneg z, h⟩, hΦ.hit_mem hA hz⟩
        · exact Or.inr fun ⟨k, r, hr, h'⟩ => hz ⟨r, hr.1, h'⟩
      · rintro (⟨r, hr, h⟩ | h)
        · exact (csInf_le (⟨0, fun _ h => h.1⟩ : BddBelow {s | 0 ≤ s ∧ Φ z s ∈ A}) ⟨hr.1, h⟩).trans hr.2
        · have : {s | 0 ≤ s ∧ Φ z s ∈ A} = ∅ := by
            refine eq_empty_of_forall_notMem fun r hr => h ?_
            obtain ⟨k, hk⟩ := exists_nat_ge r
            exact ⟨k, r, ⟨hr.1, hk⟩, hr.2⟩
          rw [hit, this, Real.sInf_empty]; exact hs
    rw [h3]
    exact (hcl s).measurableSet.union (MeasurableSet.iUnion fun k : ℕ => (hcl k).measurableSet).compl

lemma measurable_len (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (hC : ∀ z, ‖X z‖ ≤ C)
    (hA : IsClosed A) : Measurable (len X Φ A) := by
  have h1 : Measurable fun z => (z, hit Φ A z) := measurable_id.prodMk (hΦ.measurable_hit hX hC hA)
  have h2 := (hΦ.continuous_arc hX hC).measurable.comp h1
  rw [Function.comp_def] at h2
  unfold len
  exact h2

lemma measurable_path (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (hC : ∀ z, ‖X z‖ ≤ C)
    (hA : IsClosed A) : Measurable (hΦ.path hX A) := by
  refine ContinuousMap.measurable_iff_eval.2 fun p => ?_
  have h1 : Measurable fun z => par X Φ A z p := by
    refine measurable_of_Iic fun s => ?_
    rcases lt_or_ge s 0 with hs | hs
    · convert MeasurableSet.empty using 1
      refine eq_empty_of_forall_notMem fun z hz => ?_
      exact absurd (hΦ.par_mem hX (A := A) z p.2.1).1 (not_le.2 (lt_of_le_of_lt hz hs))
    · have : (fun z => par X Φ A z p) ⁻¹' Iic s = {z | (1 - (p : ℝ)) * len X Φ A z ≤ arc X Φ z s} := by
        ext z
        constructor
        · intro h
          exact (hΦ.par_mem hX (A := A) z p.2.1).2.trans (hΦ.arc_mono hX z h)
        · intro h
          exact csInf_le (⟨0, fun _ h => h.1⟩ :
            BddBelow {s | 0 ≤ s ∧ (1 - (p : ℝ)) * len X Φ A z ≤ arc X Φ z s}) ⟨hs, h⟩
      rw [this]
      have h2 := (hΦ.continuous_arc hX hC).measurable.comp
        (measurable_id.prodMk (measurable_const (a := s)))
      rw [Function.comp_def] at h2
      exact measurableSet_le ((hΦ.measurable_len hX hC hA).const_mul _) h2
  have h3 : Measurable fun z => (z, par X Φ A z p) := measurable_id.prodMk h1
  have h4 := (hΦ.continuous_joint hX hC).measurable.comp h3
  rw [Function.comp_def] at h4
  have h5 : (fun z => hΦ.path hX A z p) = fun z => Φ z |par X Φ A z p| := funext fun z => by
    rw [abs_of_nonneg (hΦ.par_mem hX (A := A) z p.2.1).1]; rfl
  rw [h5]
  exact h4

/-- Integrals along the path with respect to arc length. -/
lemma lintegral_path (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (z : Eu n) (ρ : Eu n → ℝ≥0∞) :
    ENNReal.ofReal (len X Φ A z) * ∫⁻ p in Icc (0 : ℝ) 1, ρ (ext (hΦ.path hX A z) p) ≤
      ∫⁻ s in {s | 0 < s ∧ ∀ r ∈ Icc 0 s, Φ z r ∉ A}, ρ (Φ z s) * ‖X (Φ z s)‖ₑ := by
  set γ := hΦ.path hX A z with hγ
  set L := len X Φ A z with hL
  rcases (hΦ.len_nonneg hX (A := A) z).eq_or_lt with h0 | h0
  · rw [hL, ← h0, ENNReal.ofReal_zero, zero_mul]; exact zero_le
  set u : ℝ → ℝ≥0∞ := fun v => ρ (ext γ (1 - v / L)) with hu
  have hLp : 0 < L := h0
  have hext : ∀ p ∈ Icc (0 : ℝ) 1, ext γ p = Φ z (par X Φ A z p) := fun p hp => by
    rw [ext, projIcc_of_mem _ hp]; rfl
  have h1 : ∫⁻ v in Icc 0 L, u v = ENNReal.ofReal L * ∫⁻ p in Icc (0 : ℝ) 1, ρ (ext γ p) := by
    have him : (fun p : ℝ => (1 - p) * L) '' Icc 0 1 = Icc 0 L := by
      ext v
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨by nlinarith [hp.2], by nlinarith [hp.1]⟩
      · intro hv
        exact ⟨1 - v / L, ⟨by rw [sub_nonneg, div_le_one hLp]; exact hv.2, by
          have := div_nonneg hv.1 hLp.le; linarith⟩, by field_simp; ring⟩
    rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc (f' := fun _ => -L)
      (fun p _ => by
        simpa using (((hasDerivAt_id p).const_sub 1).mul_const L).hasDerivWithinAt)
      (fun p _ q _ h => by
        have := mul_right_cancel₀ hLp.ne' h
        linarith), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun p => ?_
    have h3 : 1 - (1 - p) * L / L = p := by field_simp; ring
    simp only [hu, h3, abs_neg, abs_of_pos hLp]
  have h2 : arc X Φ z '' Icc 0 (hit Φ A z) = Icc 0 L := by
    have hc : ContinuousOn (arc X Φ z) (Icc 0 (hit Φ A z)) := fun s _ =>
      (hΦ.hasDerivAt_arc hX z s).continuousAt.continuousWithinAt
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      have := hΦ.arc_mono hX z hs.1
      rw [arc_zero] at this
      exact ⟨this, hΦ.arc_mono hX z hs.2⟩
    · have := intermediate_value_Icc (hit_nonneg (Φ := Φ) (A := A) z) hc
      rwa [arc_zero] at this
  rw [← h1, ← h2, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Icc
    (fun s _ => (hΦ.hasDerivAt_arc hX z s).hasDerivWithinAt) ((hΦ.arc_mono hX z).monotoneOn _),
    ← setLIntegral_congr (Ioo_ae_eq_Icc (α := ℝ))]
  have hsub : Ioo 0 (hit Φ A z) ⊆ {s | 0 < s ∧ ∀ r ∈ Icc 0 s, Φ z r ∉ A} := fun s hs =>
    ⟨hs.1, fun r hr h => absurd (csInf_le
      (⟨0, fun _ h => h.1⟩ : BddBelow {s | 0 ≤ s ∧ Φ z s ∈ A}) ⟨hr.1, h⟩)
      (not_le.2 (hr.2.trans_lt hs.2))⟩
  refine le_trans (le_of_eq ?_) (lintegral_mono_set hsub)
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have hm : arc X Φ z s ∈ Icc 0 L := h2 ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hs)
  have hq : 1 - arc X Φ z s / L ∈ Icc (0 : ℝ) 1 := ⟨by
    rw [sub_nonneg, div_le_one hLp]; exact hm.2, by
    have := div_nonneg hm.1 hLp.le; linarith⟩
  have h3 : ext γ (1 - arc X Φ z s / L) = Φ z s := by
    rw [hext _ hq]
    refine dist_le_zero.1 ((hΦ.dist_le_abs_arc hX z (hΦ.par_mem hX z hq.1).1 hs.1.le).trans
      (le_of_eq ?_))
    rw [hΦ.arc_par hX z hq, ← hL]
    rw [abs_eq_zero]; field_simp; ring
  simp only [hu]
  rw [h3, abs_of_pos hs.1, mul_comm, ofReal_norm]

end IsFlow

end FinelyOpenFinitePaths
