import Conjectures.SimmonsWeissHausdorff.Dim
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Laws with uniformly positive conditional probabilities

For a probability law on `ℕ → α` whose next letter has, after every finite history, conditional
probability at least `η`: it has no atoms, and a prescribed word follows infinitely many of the
visits of any event determined by the past.
-/

open Filter Topology MeasureTheory
open scoped ENNReal

namespace SimmonsWeissHausdorff

variable {α : Type*} [Finite α] [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α]
  [BorelSpace α]

/-- After every finite history every next letter has conditional probability at least `η`. -/
def Branching (μ : Measure (ℕ → α)) (η : ℝ) : Prop :=
  ∀ (ω : ℕ → α) (n : ℕ) (a : α),
    ENNReal.ofReal η * μ (cyl ω n) ≤ μ (cyl ω n ∩ {x | x n = a})

/-- A density lemma for cylinders. -/
lemma measure_eq_zero_of_cyl (μ : Measure (ℕ → α)) [IsFiniteMeasure μ] (E : Set (ℕ → α))
    {c : ℝ≥0∞} (hc : c < 1)
    (h : ∀ ω ∈ E, ∀ m, ∃ n ≥ m, μ (E ∩ cyl ω n) ≤ c * μ (cyl ω n)) : μ E = 0 := by
  by_contra h0
  have hfin : μ E ≠ ⊤ := measure_ne_top _ _
  obtain ⟨r, hr1, hr2⟩ : ∃ r, μ E < r ∧ c * r < μ E := by
    have h1 : c * μ E < μ E := by
      calc c * μ E < 1 * μ E := ENNReal.mul_lt_mul_left h0 hfin hc
        _ = μ E := one_mul _
    have h2 : Tendsto (fun r => c * r) (𝓝[>] μ E) (𝓝 (c * μ E)) :=
      (ENNReal.Tendsto.const_mul tendsto_id (Or.inr (ne_top_of_lt hc))).mono_left
        nhdsWithin_le_nhds
    have : (𝓝[>] μ E).NeBot := nhdsGT_neBot_of_exists_gt ⟨⊤, hfin.lt_top⟩
    obtain ⟨r, hr, hr'⟩ := ((h2.eventually (gt_mem_nhds h1)).and self_mem_nhdsWithin).exists
    exact ⟨r, hr', hr⟩
  obtain ⟨U, hEU, hU, hUr⟩ := Set.exists_isOpen_lt_of_lt E r hr1
  set P : (ℕ → α) → ℕ → Prop := fun ω n =>
    cyl ω n ⊆ U ∧ μ (E ∩ cyl ω n) ≤ c * μ (cyl ω n) with hP
  set S : Set (Set (ℕ → α)) := {C | ∃ ω ∈ E, ∃ n, C = cyl ω n ∧ P ω n ∧ ∀ m < n, ¬ P ω m}
    with hS
  have hScount : S.Countable := by
    refine (Set.countable_range fun p : Σ n, Fin n → α =>
      {x : ℕ → α | ∀ i : Fin p.1, x i = p.2 i}).mono ?_
    rintro C ⟨ω, -, n, rfl, -⟩
    refine ⟨⟨n, fun i => ω i⟩, ?_⟩
    ext x
    exact ⟨fun hx i hi => hx ⟨i, hi⟩, fun hx i => hx i i.isLt⟩
  have hopen : ∀ C ∈ S, MeasurableSet C := by
    rintro C ⟨ω, -, n, rfl, -⟩
    exact (isOpen_cyl ω n).measurableSet
  have hcyl : ∀ {ω σ : ℕ → α} {m n : ℕ} {z}, z ∈ cyl ω n → z ∈ cyl σ m → m ≤ n →
      cyl ω m = cyl σ m := by
    intro ω σ m n z h1 h2 hmn
    have : ∀ i < m, ω i = σ i := fun i hi =>
      (h1 i (lt_of_lt_of_le hi hmn)).symm.trans (h2 i hi)
    ext x
    exact ⟨fun hx i hi => (hx i hi).trans (this i hi),
      fun hx i hi => (hx i hi).trans (this i hi).symm⟩
  have hdisj : S.PairwiseDisjoint id := by
    rintro C ⟨ω, -, n, rfl, hPn, hmin⟩ C' ⟨σ, -, m, rfl, hPm, hmin'⟩ hne
    refine Set.disjoint_left.2 fun z hz hz' => hne ?_
    have aux : ∀ {ω σ : ℕ → α} {n m : ℕ}, z ∈ cyl ω n → z ∈ cyl σ m → m ≤ n → P σ m →
        (∀ k < n, ¬ P ω k) → cyl ω n = cyl σ m := by
      intro ω σ n m h1 h2 hmn hPm hmin
      have e := hcyl h1 h2 hmn
      rcases hmn.lt_or_eq with hlt | heq
      · refine absurd ?_ (hmin m hlt)
        simp only [hP] at hPm ⊢
        rwa [e]
      · rw [← heq]; exact e
    rcases le_total m n with hmn | hmn
    · exact aux hz hz' hmn hPm hmin
    · exact (aux hz' hz hmn hPn hmin').symm
  have hcover : E ⊆ ⋃ C ∈ S, E ∩ C := by
    intro ω hω
    have hex : ∃ n, P ω n := by
      obtain ⟨k, hk⟩ := exists_cyl_subset hU (hEU hω)
      obtain ⟨n, hn, hle⟩ := h ω hω k
      exact ⟨n, hk n hn, hle⟩
    classical
    refine Set.mem_biUnion (x := cyl ω (Nat.find hex))
      ⟨ω, hω, _, rfl, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
      ⟨hω, self_mem_cyl _ _⟩
  have hsub : ⋃₀ S ⊆ U := by
    refine Set.sUnion_subset fun C hC => ?_
    obtain ⟨ω, -, n, rfl, hPn, -⟩ := hC
    exact hPn.1
  have key : μ E ≤ c * r := by
    calc μ E ≤ μ (⋃ C ∈ S, E ∩ C) := measure_mono hcover
      _ ≤ ∑' C : S, μ (E ∩ C) := measure_biUnion_le μ hScount _
      _ ≤ ∑' C : S, c * μ (C : Set (ℕ → α)) := by
          refine ENNReal.tsum_le_tsum fun C => ?_
          obtain ⟨ω, -, n, e, hPn, -⟩ := C.2
          rw [e]
          exact hPn.2
      _ = c * μ (⋃₀ S) := by
          rw [ENNReal.tsum_mul_left, measure_sUnion hScount hdisj hopen]
      _ ≤ c * r := mul_le_mul_right (le_trans (measure_mono hsub) hUr.le) _
  exact absurd (lt_of_le_of_lt key hr2) (lt_irrefl _)

omit [Finite α] [TopologicalSpace α] [DiscreteTopology α] [BorelSpace α] in
/-- A whole word follows with probability at least `η ^ ℓ`. -/
lemma branching_word {μ : Measure (ℕ → α)} {η : ℝ} (hη : 0 ≤ η) (hb : Branching μ η)
    (σ : ℕ → α) (n ℓ : ℕ) : ENNReal.ofReal (η ^ ℓ) * μ (cyl σ n) ≤ μ (cyl σ (n + ℓ)) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have e : cyl σ (n + (ℓ + 1)) = cyl σ (n + ℓ) ∩ {x | x (n + ℓ) = σ (n + ℓ)} := by
      ext x
      refine ⟨fun hx => ⟨fun i hi => hx i (by omega), hx _ (by omega)⟩, fun hx i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < n + ℓ + 1 by omega) with h | h
      · exact hx.1 i h
      · rw [h]; exact hx.2
    rw [e, pow_succ', ENNReal.ofReal_mul hη, mul_assoc]
    exact le_trans (mul_le_mul_right ih _) (hb σ _ _)

/-- Such a law has no atoms. -/
lemma measure_singleton_eq_zero [Nontrivial α] (μ : Measure (ℕ → α)) [IsProbabilityMeasure μ]
    {η : ℝ} (hη : 0 < η) (hb : Branching μ η) (ω : ℕ → α) : μ {ω} = 0 := by
  have step : ∀ n, μ (cyl ω (n + 1)) ≤ (1 - ENNReal.ofReal η) * μ (cyl ω n) := by
    intro n
    obtain ⟨a, ha⟩ := exists_ne (ω n)
    have hdisj : Disjoint (cyl ω (n + 1)) (cyl ω n ∩ {x | x n = a}) :=
      Set.disjoint_left.2 fun x h1 h2 => ha (h2.2.symm.trans (h1 n (by omega)))
    have hsub : cyl ω (n + 1) ∪ (cyl ω n ∩ {x | x n = a}) ⊆ cyl ω n :=
      Set.union_subset (fun x hx i hi => hx i (by omega)) Set.inter_subset_left
    have hm : MeasurableSet (cyl ω n ∩ {x : ℕ → α | x n = a}) :=
      (isOpen_cyl ω n).measurableSet.inter
        (measurableSet_eq_fun (measurable_pi_apply n) measurable_const)
    have h := measure_mono (μ := μ) hsub
    rw [measure_union hdisj hm] at h
    rw [ENNReal.sub_mul fun _ _ => measure_ne_top _ _, one_mul]
    exact ENNReal.le_sub_of_add_le_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (le_trans (add_le_add le_rfl (hb ω n a)) h)
  have pow : ∀ n, μ (cyl ω n) ≤ (1 - ENNReal.ofReal η) ^ n := by
    intro n
    induction n with
    | zero => simpa using prob_le_one
    | succ n ih =>
      rw [pow_succ']
      exact le_trans (step n) (mul_le_mul_right ih _)
  have hlt : 1 - ENNReal.ofReal η < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.2 hη).ne'
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt)
    fun n => ?_) zero_le
  exact le_trans (measure_mono (Set.singleton_subset_iff.2 (self_mem_cyl ω n))) (pow n)

/-- If an event determined by the past happens infinitely often then, almost surely, it is
infinitely often followed by the word `v` of length `ℓ`. -/
lemma ae_frequently_word (μ : Measure (ℕ → α)) [IsFiniteMeasure μ] {η : ℝ} (hη : 0 < η)
    (hb : Branching μ η) (V : (ℕ → α) → ℕ → Prop)
    (hV : ∀ (ω σ : ℕ → α) n, σ ∈ cyl ω n → V ω n → V σ n) (v : ℕ → α) (ℓ : ℕ) :
    ∀ᵐ ω ∂μ, (∃ᶠ n in atTop, V ω n) → ∃ᶠ n in atTop, V ω n ∧ ∀ i < ℓ, ω (n + i) = v i := by
  have bad : ∀ m0, μ {ω | (∃ᶠ n in atTop, V ω n) ∧
      ∀ n ≥ m0, V ω n → ¬ ∀ i < ℓ, ω (n + i) = v i} = 0 := by
    intro m0
    refine measure_eq_zero_of_cyl μ _ (c := 1 - ENNReal.ofReal (η ^ ℓ))
      (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
        (ENNReal.ofReal_pos.2 (pow_pos hη ℓ)).ne') fun ω hω m => ?_
    obtain ⟨n, hn, hVn⟩ := frequently_atTop.1 hω.1 (max m m0)
    refine ⟨n, le_trans (le_max_left _ _) hn, ?_⟩
    set σ : ℕ → α := fun i => if i < n then ω i else v (i - n) with hσ
    have e : cyl σ n = cyl ω n := by
      ext x
      constructor
      · intro hx i hi
        exact (hx i hi).trans (ite_eq_left hi)
      · intro hx i hi
        exact (hx i hi).trans (ite_eq_left hi).symm
    have hsub : cyl σ (n + ℓ) ⊆ cyl ω n := e ▸ fun x hx i hi => hx i (by omega)
    have hword : ENNReal.ofReal (η ^ ℓ) * μ (cyl ω n) ≤ μ (cyl σ (n + ℓ)) :=
      e ▸ branching_word hη.le hb σ n ℓ
    refine le_trans (measure_mono (t := cyl ω n \ cyl σ (n + ℓ)) ?_) ?_
    · rintro x ⟨hx, hxc⟩
      refine ⟨hxc, fun hm => hx.2 n (le_trans (le_max_right _ _) hn) (hV ω x n hxc hVn) ?_⟩
      intro i hi
      rw [hm (n + i) (by omega), hσ]
      show (if n + i < n then ω (n + i) else v (n + i - n)) = v i
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    · rw [measure_sdiff hsub (isOpen_cyl _ _).measurableSet.nullMeasurableSet (measure_ne_top _ _),
        ENNReal.sub_mul fun _ _ => measure_ne_top _ _, one_mul]
      exact tsub_le_tsub_left hword _
  have : ∀ᵐ ω ∂μ, ∀ m0, ¬ ((∃ᶠ n in atTop, V ω n) ∧
      ∀ n ≥ m0, V ω n → ¬ ∀ i < ℓ, ω (n + i) = v i) := by
    rw [ae_all_iff]
    intro m0
    rw [ae_iff]
    simpa only [not_not] using bad m0
  filter_upwards [this] with ω hω hfreq
  refine frequently_atTop.2 fun m0 => ?_
  by_contra hc
  push Not at hc
  refine hω m0 ⟨hfreq, fun n hn hVn hm => ?_⟩
  obtain ⟨i, hi, hne⟩ := hc n hn hVn
  exact hne (hm i hi)

end SimmonsWeissHausdorff
