import Conjectures.MinimalSpanningForests.Separation
import Conjectures.MinimalSpanningForests.Ends
import Conjectures.MinimalSpanningForests.Invariance

/-!
# Non-uniqueness is an open condition

Step 1 in the proof of Proposition 5 and the proposition: if uniqueness fails at `p` in
`[1 / 2, 3 / 5)`, then it fails at some larger parameter.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology
open WiredMinimalSpanningForestEnds (Labels law openGraph)

namespace MinimalSpanningForests

variable {B : Type} [Group B]

/-! ## Measurability and invariance of `Σ'` -/

section Fin

variable [Finite B]

omit [Finite B] in
lemma measurableSet_Nw (p p' : ℝ) (e : (Gr B).edgeSet) :
    MeasurableSet {ω : Om B | Nw ω p p' e} := by
  have h : Measurable fun ω : Om B ↦ (ω e : ℝ) :=
    measurable_subtype_coe.comp (measurable_pi_apply e)
  exact (measurableSet_lt measurable_const h).inter (measurableSet_le h measurable_const)

lemma measurableSet_Flip (p p' : ℝ) (x : Gam B) : MeasurableSet (Flip p p' x) := by
  have : Flip p p' x = ⋃ W : an (Gr B) x, {ω | UB ω p W} ∩
      ⋃ e : {e : (Gr B).edgeSet // ∃ v ∈ (W : Finset (Gam B)), v ∈ e.1}, {ω | Nw ω p p' e} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, Subtype.exists, exists_prop]
    constructor
    · rintro ⟨W, h1, h2, ⟨e, he⟩, h3, h4⟩; exact ⟨W, h1, h2, e, he, h3, h4⟩
    · rintro ⟨W, h1, h2, e, he, h3, h4⟩; exact ⟨W, h1, h2, ⟨e, he⟩, h3, h4⟩
  rw [this]
  exact .iUnion fun W ↦ (measurableSet_UB p _).inter (.iUnion fun e ↦ measurableSet_Nw p p' _)

lemma measurableSet_InDang (p : ℝ) (x : Gam B) : MeasurableSet (InDang p x) := by
  have : InDang p x = ⋃ W : an (Gr B) x, {ω | UB ω p W} ∩
      ⋃ s : {s : Finset (Gam B) // (s : Set (Gam B)) ⊆ Exits (W : Finset (Gam B)) ∧ s.card = 3},
        ⋂ y ∈ (s : Finset (Gam B)), {ω | Sig ω p y} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, Subtype.exists, exists_prop, mem_iInter]
    constructor
    · rintro ⟨W, h1, h2, s, h3, h4, h5⟩; exact ⟨W, h1, h2, s, ⟨h3, h4⟩, h5⟩
    · rintro ⟨W, h1, h2, s, ⟨h3, h4⟩, h5⟩; exact ⟨W, h1, h2, s, h3, h4, h5⟩
  rw [this]
  exact .iUnion fun W ↦ (measurableSet_UB p _).inter (.iUnion fun s ↦
    Finset.measurableSet_biInter _ fun y _ ↦ measurableSet_Sig p y)

lemma measurableSet_Sgp (p p' : ℝ) (x : Gam B) : MeasurableSet {ω : Om B | Sgp ω p p' x} :=
  (measurableSet_Sig p x).inter ((measurableSet_Nw p p' _).compl.inter
    (((measurableSet_InDang p _).compl.inter (measurableSet_InDang p _).compl).inter
      ((measurableSet_Flip p p' _).compl.inter (measurableSet_Flip p p' _).compl)))

/-! ## New open edges at a blob -/

omit [Finite B] in
lemma UB_subset {ω : Om B} {p : ℝ} {x : Gam B} {W W' : Finset (Gam B)} (hW : W ∈ an (Gr B) x)
    (hx : x ∈ W') (h : UB ω p W) (h' : UB ω p W') : W ⊆ W' := by
  intro y hy
  refine conn_induction hW.2 (P := fun y ↦ y ∈ W') (fun a _ b hb hab ha' ↦ ?_) hW.1 hy hx
  by_contra hb'
  exact h.1 b hb (h'.2 a ha' b hb' hab)

/-- The set of edges that are considered at the bridge at `x`. -/
def Fb (p p' : ℝ) (x : Gam B) : Set (Om B) :=
  {ω | Nw ω p p' (bE x)} ∪ (Flip p p' x ∪ Flip p p' (x * brg))

omit [Finite B] in
lemma Flip_mono {p p' p'' : ℝ} (h : p' ≤ p'') (x : Gam B) : Flip p p' x ⊆ Flip p p'' x := by
  rintro ω ⟨W, h1, h2, e, h3, h4, h5⟩; exact ⟨W, h1, h2, e, h3, h4, h5.trans h⟩

lemma exists_not_Flip (ω : Om B) (p : ℝ) (x : Gam B) : ∃ p' > p, ω ∉ Flip p p' x := by
  classical
  by_cases hex : ∃ W ∈ an (Gr B) x, UB ω p W
  swap
  · exact ⟨p + 1, by linarith, fun ⟨W, h1, h2, _⟩ ↦ hex ⟨W, h1, h2⟩⟩
  obtain ⟨W, hW, hUB⟩ := hex
  have hfin : {e : (Gr B).edgeSet | ∃ v ∈ W, v ∈ e.1}.Finite := by
    refine Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    refine (W.finite_toSet.biUnion fun v _ ↦
      ((SA_finite (B := B)).union (finite_singleton brg)).image fun s ↦ s(v, v * s)).subset ?_
    rintro _ ⟨⟨e, he⟩, ⟨v, hv, hve⟩, rfl⟩
    obtain ⟨w, rfl⟩ := hve
    refine mem_iUnion₂.2 ⟨v, hv, v⁻¹ * w, ?_, by simp only [mul_inv_cancel_left]⟩
    rcases gr_adj.1 he with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      change w = v * brg at h
      rw [h, mem_singleton_iff, inv_mul_cancel_left]
  obtain ⟨p', h1, h2⟩ : ∃ p' > p, ∀ e ∈ hfin.toFinset, p < (ω e : ℝ) → p' < (ω e : ℝ) := by
    generalize hfin.toFinset = F
    induction F using Finset.induction_on with
    | empty => exact ⟨p + 1, by linarith, by simp⟩
    | insert e F _ ih =>
      obtain ⟨p', h1, h2⟩ := ih
      by_cases he : p < (ω e : ℝ)
      · refine ⟨min p' ((p + ω e) / 2), lt_min h1 (by linarith), fun e' he' hlt ↦ ?_⟩
        rcases Finset.mem_insert.1 he' with rfl | he'
        · exact (min_le_right _ _).trans_lt (by linarith)
        · exact (min_le_left _ _).trans_lt (h2 e' he' hlt)
      · refine ⟨p', h1, fun e' he' hlt ↦ ?_⟩
        rcases Finset.mem_insert.1 he' with rfl | he'
        · exact (he hlt).elim
        · exact h2 e' he' hlt
  refine ⟨p', h1, fun ⟨W', h3, h4, e, ⟨v, hv, hve⟩, h5, h6⟩ ↦ ?_⟩
  have := UB_subset h3 hW.1 h4 hUB hv
  exact (h2 e (hfin.mem_toFinset.2 ⟨v, this, hve⟩) h5).not_ge h6

lemma measurableSet_Fb (p p' : ℝ) (x : Gam B) : MeasurableSet (Fb p p' x) :=
  (measurableSet_Nw p p' _).union ((measurableSet_Flip p p' _).union (measurableSet_Flip p p' _))

/-- The probability that a blob at `x` touches a new open edge tends to zero. -/
lemma exists_law_Fb_lt (p : ℝ) (x : Gam B) {ε : ℝ≥0∞} (hε : 0 < ε) {q : ℝ} (hq : p < q) :
    ∃ p', p < p' ∧ p' < q ∧ law (Gr B) (Fb p p' x) < ε := by
  let u : ℕ → ℝ := fun n ↦ p + (q - p) / (n + 2)
  have hu : Antitone u := fun m n h ↦ by
    have : ((m : ℝ) + 2) ≤ n + 2 := by have := (Nat.cast_le (α := ℝ)).2 h; linarith
    have := div_le_div_of_nonneg_left (sub_nonneg.2 hq.le) (by positivity) this
    dsimp only [u]; linarith
  have hu0 : Tendsto u atTop (𝓝 p) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have := (tendsto_const_nhds (x := q - p)).div_atTop h1
    simpa [u] using this.const_add p
  have hmono : Antitone fun n ↦ Fb p (u n) x := fun m n h ↦
    union_subset_union (fun ω hω ↦ ⟨hω.1, hω.2.trans (hu h)⟩)
      (union_subset_union (Flip_mono (hu h) _) (Flip_mono (hu h) _))
  have hemp : ⋂ n, Fb p (u n) x = ∅ := by
    refine eq_empty_of_forall_notMem fun ω hω ↦ ?_
    obtain ⟨p₁, h1, h1'⟩ := exists_not_Flip ω p x
    obtain ⟨p₂, h2, h2'⟩ := exists_not_Flip ω p (x * brg)
    have h3 : ∃ p₃ > p, ¬ Nw ω p p₃ (bE x) := by
      by_cases h : p < (ω (bE x) : ℝ)
      · exact ⟨(p + ω (bE x)) / 2, by linarith, fun h' ↦ by have := h'.2; linarith⟩
      · exact ⟨p + 1, by linarith, fun h' ↦ h h'.1⟩
    obtain ⟨p₃, h3, h3'⟩ := h3
    obtain ⟨n, hn⟩ := ((hu0.eventually_lt_const h1).and ((hu0.eventually_lt_const h2).and
      (hu0.eventually_lt_const h3))).exists
    rcases mem_iInter.1 hω n with h | h | h
    · exact h3' ⟨h.1, h.2.trans hn.2.2.le⟩
    · exact h1' (Flip_mono hn.1.le _ h)
    · exact h2' (Flip_mono hn.2.1.le _ h)
  have hlim := tendsto_measure_iInter_atTop (μ := law (Gr B))
    (fun n ↦ (measurableSet_Fb p (u n) x).nullMeasurableSet) hmono ⟨0, measure_ne_top _ _⟩
  rw [hemp, measure_empty] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hε).exists
  refine ⟨u n, ?_, ?_, hn⟩
  · have : 0 < (q - p) / (n + 2) := div_pos (by linarith) (by positivity)
    dsimp only [u]; linarith
  · have : (q - p) / (n + 2) < q - p := div_lt_self (by linarith) (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    dsimp only [u]; linarith

/-! ## The average degree -/

/-- The bridges of the sheet of `1` that are in `Σ'`. -/
def Ssh (p p' : ℝ) (ω : Om B) : Set Lam := {μ | Sgp ω p p' (mv 1 μ)}

omit [Finite B] in
lemma law_Out (p p' : ℝ) (μ : Lam) :
    law (Gr B) {ω | Out (Ssh p p' ω) μ} = law (Gr B) {ω | Out (Ssh p p' ω) 1} := by
  rw [← law_shift (tr (mv 1 μ)) {ω | Out (Ssh p p' ω) 1}]
  congr 1
  ext ω
  have : Ssh p p' (shift (tr (mv 1 μ)) ω) = {ν | μ * ν ∈ Ssh p p' ω} := by
    ext ν
    change Sgp (shift _ _) p p' _ ↔ Sgp _ _ _ _
    rw [sgp_shift, mul_mv, mul_one, mv_mv]
  change _ ↔ Out (Ssh p p' (shift (tr (mv 1 μ)) ω)) 1
  rw [this, Out_left, mul_one]; rfl

omit [Finite B] in
lemma law_sig_eq (p : ℝ) (x : Gam B) :
    law (Gr B) {ω | Sig ω p x} = law (Gr B) {ω | Sig ω p 1} := by
  rw [← law_shift (tr x) {ω | Sig ω p 1}]
  congr 1; ext ω
  change _ ↔ Sig (shift (tr x) ω) p 1
  rw [sig_shift, mul_one]; rfl

/-- **Proposition 5.** If uniqueness fails at `p ∈ [1 / 2, 3 / 5)`, then it fails at some larger
parameter. -/
theorem exists_not_UIC_gt (hM : 200 ≤ Nat.card B) {p : ℝ} (h0 : 1 / 2 ≤ p) (h1 : p < 3 / 5)
    (h : ¬ UIC B p) : ∃ p' > p, ¬ UIC B p' := by
  classical
  have h1' : p ≤ 1 := by linarith
  let P := (law (Gr B)).real
  have hpos : 0 < aa B p := by
    refine (not_UIC hM h0 h1' h).2.trans_le ?_
    rw [← law_II p (1 : Gam B)]
    exact measure_mono fun ω hω ↦ Sig.mem_II hω
  set a := (aa B p).toReal
  have ha : 0 < a := ENNReal.toReal_pos hpos.ne' (aa_ne_top p)
  have ha3 : aa B p ^ 3 = ENNReal.ofReal (a ^ 3) := by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (aa_ne_top p)]
  have a3 : 0 < a ^ 3 := pow_pos ha 3
  obtain ⟨p', hp, -, hF⟩ := exists_law_Fb_lt (B := B) p 1
    (ENNReal.ofReal_pos.2 (show 0 < 1 / 1000 * a ^ 3 by positivity)) (lt_add_one p)
  refine ⟨p', hp, fun hu ↦ ?_⟩
  have hae := (ae_Un (B := B) hM h0 h1').and ((ae_Ex hM h0 h1').and (ae_Bl hM h0 h1'))
  have hT : ∀ᵐ ω ∂law (Gr B), ¬ TwoSided (Ssh p p' ω) := by
    filter_upwards [hu, hae] with ω h1 ⟨h2, h3, h4⟩ ⟨π, h5, h6⟩
    exact not_oneInfinite_of_path hp.le h2 h3 h4 h5 h6 h1
  have hSs : ∀ (ω : Om B) μ, μ * sg ∈ Ssh p p' ω ↔ μ ∈ Ssh p p' ω := fun ω μ ↦ by
    change Sgp ω p p' (mv 1 (μ * sg)) ↔ _
    rw [← mv_mv]; exact sgp_mul_brg
  -- the events
  let S1 : Set (Om B) := {ω | (1 : Lam) ∈ Ssh p p' ω}
  let O : Lam → Set (Om B) := fun μ ↦ {ω | Out (Ssh p p' ω) μ}
  let Sg : Fin 3 → Set (Om B) := fun i ↦ {ω | Sig ω p (mv 1 (Tr i))}
  let V : Set (Om B) := ⋃ i, Sg i
  let T : Set (Om B) := ⋂ i, Sg i
  have mO : ∀ μ, MeasurableSet (O μ) := measurableSet_Out fun μ ↦ measurableSet_Sgp p p' _
  have mSg : ∀ i, MeasurableSet (Sg i) := fun i ↦ measurableSet_Sig p _
  have mV : MeasurableSet V := .iUnion mSg
  have mT : MeasurableSet T := .iInter mSg
  -- the edges of `Σ'`
  have e1 : P S1 ≤ 2 * P (O 1) := by
    have h2 : S1 ⊆ O 1 ∪ O sg := fun ω hω ↦ by
      have := out_or (hSs ω) hω; rwa [one_mul] at this
    have h3 := (measureReal_mono h2).trans (measureReal_union_le (μ := law (Gr B)) _ _)
    have h4 : P (O sg) = P (O 1) := congrArg ENNReal.toReal (law_Out p p' sg)
    change P S1 ≤ P (O 1) + P (O sg) at h3
    linarith
  have e2 : 3 * P (O 1) ≤ P V := by
    have h2 : ∑ i : Fin 3, P (O (Tr i * sg)) = P (⋃ i, O (Tr i * sg)) := by
      change _ = (law (Gr B) _).toReal
      rw [measure_iUnion₀ ?_ fun i ↦ (mO _).nullMeasurableSet, tsum_fintype,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
      · rfl
      intro i j hij
      refine measure_mono_null ?_ (ae_iff.1 hT)
      rintro ω ⟨h1, h2⟩
      refine fun hn ↦ out_unique (hSs ω) hn 1 hij ?_ ?_
      · rw [one_mul]; exact h1
      · rw [one_mul]; exact h2
    have h3 : ∀ i, P (O (Tr i * sg)) = P (O 1) := fun i ↦
      congrArg ENNReal.toReal (law_Out p p' _)
    simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h2
    rw [nsmul_eq_mul] at h2
    have h4 : ⋃ i, O (Tr i * sg) ⊆ V := iUnion_mono fun i ω hω ↦ ((hSs ω _).1 hω.1).1
    have h5 : P (⋃ i, O (Tr i * sg)) ≤ P V := measureReal_mono h4
    push_cast at h2; linarith
  -- the edges of `Σ`
  have e3 : 2 * P V + P T ≤ 3 * P {ω | Sig ω p 1} := by
    have h3 : ∀ i, P (Sg i) = P {ω | Sig ω p 1} := fun i ↦ congrArg ENNReal.toReal (law_sig_eq p _)
    have hi : ∀ {E : Set (Om B)}, MeasurableSet E → Integrable (E.indicator (1 : Om B → ℝ))
        (law (Gr B)) := fun hE ↦ (integrable_const 1).indicator hE
    have h4 : ∫ ω, (2 * V.indicator (1 : Om B → ℝ) ω + T.indicator (1 : Om B → ℝ) ω) ∂law (Gr B) ≤
        ∫ ω, ∑ i, (Sg i).indicator (1 : Om B → ℝ) ω ∂law (Gr B) := by
      refine integral_mono_ae (((hi mV).const_mul 2).add (hi mT))
        (integrable_finsetSum _ fun i _ ↦ hi (mSg i)) ?_
      filter_upwards [hae] with ω ⟨hU, hE, _⟩
      have hch : ∀ i, ω ∈ Sg i → ω ∈ Sg (i + 2) ∨ ω ∈ Sg (i + 1) := by
        intro i hi
        have ht : ∀ j, Tr i * Tr j = Tr (i + j) := fun j ↦ by
          have := Tr_inv_mul i (i + j)
          rw [add_sub_cancel_left, inv_mul_eq_iff_eq_mul] at this; exact this.symm
        have hc : ∀ j μ, Tr j * sg = μ → Sig ω p (mv (mv 1 (Tr i)) μ) → ω ∈ Sg (i + j) := by
          rintro j _ rfl h
          rw [mv_mv, ← mul_assoc, ht, ← mv_mv] at h
          exact sig_mul_brg.1 h
        exact (sig_children hU hE hi).imp (hc 2 _ ta_sq_mul_sg) (hc 1 _ ta_mul_sg)
      have hV : ω ∈ V ↔ ω ∈ Sg 0 ∨ ω ∈ Sg 1 ∨ ω ∈ Sg 2 := by
        rw [mem_iUnion]; simp [Fin.exists_fin_succ]
      have hT' : ω ∈ T ↔ ω ∈ Sg 0 ∧ ω ∈ Sg 1 ∧ ω ∈ Sg 2 := by
        rw [mem_iInter]; simp [Fin.forall_fin_succ]
      have c0 := hch 0
      have c1 := hch 1
      have c2 := hch 2
      simp only [show (0 : Fin 3) + 2 = 2 from rfl, show (0 : Fin 3) + 1 = 1 from rfl,
        show (1 : Fin 3) + 2 = 0 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
        show (2 : Fin 3) + 2 = 1 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] at c0 c1 c2
      change 2 * V.indicator (1 : Om B → ℝ) ω + T.indicator (1 : Om B → ℝ) ω ≤
        ∑ i, (Sg i).indicator (1 : Om B → ℝ) ω
      rw [Fin.sum_univ_three]
      simp only [indicator_apply, hV, hT', Pi.one_apply]
      by_cases h0 : ω ∈ Sg 0 <;> by_cases h1 : ω ∈ Sg 1 <;> by_cases h2 : ω ∈ Sg 2 <;>
        simp only [h0, h1, h2, or_self, or_true, and_self, and_true, and_false,
          ite_true, ite_false, true_implies, or_false] at c0 c1 c2 ⊢ <;> norm_num
    rw [integral_add ((hi mV).const_mul 2) (hi mT), integral_const_mul,
      integral_finsetSum _ fun i _ ↦ hi (mSg i), integral_indicator_one mV,
      integral_indicator_one mT] at h4
    rw [Finset.sum_congr rfl fun i _ ↦ integral_indicator_one (mSg i)] at h4
    change 2 * P V + P T ≤ ∑ i, P (Sg i) at h4
    rw [Finset.sum_congr rfl fun i _ ↦ h3 i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h4
    push_cast at h4; exact h4
  have e4 : 3 / 100 * a ^ 3 ≤ P T := by
    have h2 := law_T3_ge hM h0 h1.le (1 : Gam B)
    have h3 : T3 p (1 : Gam B) = T := by
      ext ω
      rw [mem_iInter]
      refine forall_congr' fun i ↦ ?_
      change Sig ω p (mv 1 (Tr i * sg)) ↔ Sig ω p (mv 1 (Tr i))
      rw [← mv_mv]; exact sig_mul_brg
    rw [h3, ha3, ← ENNReal.ofReal_mul (by norm_num)] at h2
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h2
  have e5 : P {ω | Sig ω p 1} ≤ P S1 + (1 / 1000 * a ^ 3 + 1 / 1000 * a ^ 3 + 1 / 1000 * a ^ 3) := by
    have hsub : {ω : Om B | Sig ω p 1} ⊆
        S1 ∪ ((InDang p 1 ∪ InDang p (1 * brg)) ∪ Fb p p' 1) := by
      intro ω hω
      by_contra hcon
      simp only [mem_union, not_or] at hcon
      obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hcon
      unfold Fb at h4
      simp only [mem_union, not_or] at h4
      refine h1 ?_
      change Sgp ω p p' (mv 1 1)
      rw [mv_one]; exact ⟨hω, h4.1, ⟨h2, h3⟩, h4.2⟩
    have hD : ∀ x, P (InDang p x) ≤ 1 / 1000 * a ^ 3 := fun x ↦ by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((law_InDang_le hM h0 h1' x).trans ?_)
      rw [ENNReal.ofReal_mul (by norm_num), ha3]
    have hF' : P (Fb p p' 1) ≤ 1 / 1000 * a ^ 3 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hF.le
    have g1 : P {ω | Sig ω p 1} ≤ P S1 + P ((InDang p 1 ∪ InDang p (1 * brg)) ∪ Fb p p' 1) :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    have g2 : P ((InDang p 1 ∪ InDang p (1 * brg)) ∪ Fb p p' 1) ≤
        P (InDang p 1 ∪ InDang p (1 * brg)) + P (Fb p p' 1) := measureReal_union_le _ _
    have g3 : P (InDang p 1 ∪ InDang p (1 * brg)) ≤ P (InDang p 1) + P (InDang p (1 * brg)) :=
      measureReal_union_le _ _
    have := hD 1; have := hD (1 * brg)
    linarith
  linarith

end Fin

end MinimalSpanningForests
