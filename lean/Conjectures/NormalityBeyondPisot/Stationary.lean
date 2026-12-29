import Conjectures.NormalityBeyondPisot.Criterion
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Blocks of a stationary observable

Entropy rates of the blocks `D, D ∘ S, …, D ∘ S ^ (m - 1)` for a measure preserving map `S`, and a
criterion for an auxiliary variable to carry a sublinear amount of information about them.
-/

open MeasureTheory Filter Topology Set Real ProbabilityTheory Asymptotics
open scoped ENNReal

namespace NormalityBeyondPisot

section info

variable {Ω : Type*} {m 𝓤 mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ι κ : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {W : Ω → ι} {V : Ω → κ}

omit [IsProbabilityMeasure P] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma H_congr_ae {W' : Ω → ι} (h : W =ᵐ[P] W') : H P m W = H P m W' := by
  have : ∀ w, cp P m (W ⁻¹' {w}) =ᵐ[P] cp P m (W' ⁻¹' {w}) := fun w => by
    refine condExp_congr_ae ?_
    filter_upwards [h] with ω h
    by_cases hw : W' ω = w
    · rw [indicator_of_mem (by simpa [h] using hw), indicator_of_mem (by simpa using hw)]
    · rw [indicator_of_notMem (by simpa [h] using hw), indicator_of_notMem (by simpa using hw)]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 this] with ω h
  simp only [h]

omit [Fintype ι] [MeasurableSingletonClass ι] in
lemma sup_comap_le (hm : m ≤ mΩ) (hW : Measurable W) : m ⊔ MeasurableSpace.comap W ‹_› ≤ mΩ :=
  sup_le hm hW.comap_le

lemma info_nonneg (hm : m ≤ mΩ) (h𝓤 : 𝓤 ≤ mΩ) (hW : Measurable W) : 0 ≤ info P 𝓤 m W :=
  sub_nonneg.2 (H_anti le_sup_left (sup_le hm h𝓤) hW)

lemma info_prod (hm : m ≤ mΩ) (h𝓤 : 𝓤 ≤ mΩ) (hW : Measurable W) (hV : Measurable V) :
    info P 𝓤 m (fun ω => (W ω, V ω))
      = info P 𝓤 m W + info P 𝓤 (m ⊔ MeasurableSpace.comap W ‹_›) V := by
  rw [info, info, info, H_prod hm hW hV, H_prod (sup_le hm h𝓤) hW hV, sup_right_comm]; ring

/-- Data processing. -/
lemma info_comp_le (hm : m ≤ mΩ) (h𝓤 : 𝓤 ≤ mΩ) (hW : Measurable W) (f : ι → κ) :
    info P 𝓤 m (fun ω => f (W ω)) ≤ info P 𝓤 m W := by
  have hf : Measurable fun ω => f (W ω) := (measurable_of_countable f).comp hW
  have h1 := info_prod (P := P) hm h𝓤 hf hW
  have h2 := info_nonneg (P := P) (sup_comap_le hm hf) h𝓤 hW
  have h3 := info_prod (P := P) hm h𝓤 hW hf
  have h4 : ∀ m₂ : MeasurableSpace Ω, m₂ ≤ mΩ →
      H P (m₂ ⊔ MeasurableSpace.comap W ‹_›) (fun ω => f (W ω)) = 0 := fun m₂ h₂ =>
    H_eq_zero (sup_comap_le h₂ hW) (((measurable_of_countable f).comp (comap_measurable W)).mono
      le_sup_right le_rfl)
  have h5 : info P 𝓤 (m ⊔ MeasurableSpace.comap W ‹_›) (fun ω => f (W ω)) = 0 := by
    rw [info, h4 _ hm, sup_right_comm, h4 _ (sup_le hm h𝓤), sub_zero]
  have h6 : info P 𝓤 m (fun ω => (W ω, f (W ω))) = info P 𝓤 m (fun ω => (f (W ω), W ω)) := by
    rw [info, info, H_swap, H_swap (m := m ⊔ 𝓤)]
  rw [h5, add_zero, h6, h1] at h3
  linarith

/-- A bounded extra observable costs a bounded amount of information. -/
lemma info_prod_le (hm : m ≤ mΩ) (h𝓤 : 𝓤 ≤ mΩ) (hW : Measurable W) (hV : Measurable V) :
    info P 𝓤 m (fun ω => (W ω, V ω)) ≤ info P 𝓤 m W + log (Fintype.card κ) := by
  rw [info_prod hm h𝓤 hW hV]
  have h1 := H_le_log (P := P) (sup_comap_le hm hW) hV
  have h2 := H_nonneg (P := P) (sup_le (sup_comap_le hm hW) h𝓤) hV
  rw [info]
  rw [info]
  linarith

omit [IsProbabilityMeasure P] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma info_congr_ae {W' : Ω → ι} (h : W =ᵐ[P] W') : info P 𝓤 m W = info P 𝓤 m W' := by
  rw [info, info, H_congr_ae h, H_congr_ae h]

/-- Changing the conditioning variable on a null set does not change entropy. -/
lemma H_sup_congr {β : Type*} {mβ : MeasurableSpace β} (hm : m ≤ mΩ) (hW : Measurable W)
    {t t' : Ω → β} (ht : Measurable t) (ht' : Measurable t') (h : t =ᵐ[P] t') :
    H P (m ⊔ mβ.comap t) W = H P (m ⊔ mβ.comap t') W := by
  have key : ∀ {t : Ω → β}, Measurable t → H P (m ⊔ mβ.comap t) W
      = H (P.map fun ω => (ω, t ω)) (@Prod.instMeasurableSpace Ω β m mβ) (fun x => W x.1) :=
    fun {t} ht => by
      have hS : Measurable fun ω => (ω, t ω) := measurable_id.prodMk ht
      have hP : IsProbabilityMeasure (P.map fun ω => (ω, t ω)) :=
        (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
      have hle : @Prod.instMeasurableSpace Ω β m mβ ≤ @Prod.instMeasurableSpace Ω β mΩ mβ :=
        sup_le_sup (MeasurableSpace.comap_mono hm) le_rfl
      have := H_comap (P' := P) (m := @Prod.instMeasurableSpace Ω β m mβ)
        (W := fun x : Ω × β => W x.1) ⟨hS, rfl⟩ hle (hW.comp measurable_fst)
      rw [← this]
      congr 1
      change _ = (m.comap Prod.fst ⊔ mβ.comap Prod.snd).comap _
      rw [MeasurableSpace.comap_sup,
        MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
      congr 1
      exact MeasurableSpace.comap_id.symm
  rw [key ht, key ht']
  congr 1
  exact Measure.map_congr (h.mono fun ω h => by simp only [h])

/-- Dyadic cells from an approximation. -/
lemma cell_of_approx {n : ℕ} {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (h1 : y ≤ x)
    (h2 : x ≤ y + (2⁻¹) ^ n) : ∃ e : Fin 2,
      cell n x = ⟨min (⌊(2 : ℝ) ^ n * y⌋ + e.1).toNat (2 ^ n), Nat.lt_succ_of_le (min_le_right _ _)⟩ := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have e1 : (2 : ℝ) ^ n * (2⁻¹) ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  have h3 : ⌊(2 : ℝ) ^ n * y⌋ ≤ ⌊(2 : ℝ) ^ n * x⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_left h1 h2n.le)
  have h4 : ⌊(2 : ℝ) ^ n * x⌋ ≤ ⌊(2 : ℝ) ^ n * y⌋ + 1 := by
    rw [← Int.floor_add_one]
    refine Int.floor_mono ?_
    calc _ ≤ (2 : ℝ) ^ n * (y + (2⁻¹) ^ n) := mul_le_mul_of_nonneg_left h2 h2n.le
      _ = _ := by rw [mul_add, e1]
  have h5 := cell_val (n := n) hx
  have h6 := (cell n x).2
  have : ∃ e : Fin 2, ⌊(2 : ℝ) ^ n * x⌋ = ⌊(2 : ℝ) ^ n * y⌋ + e.1 := by
    rcases h3.eq_or_lt with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp only [Fin.val_one, Nat.cast_one]; omega⟩
  obtain ⟨e, he⟩ := this
  refine ⟨e, Fin.ext ?_⟩
  simp only
  rw [← he, ← h5, Int.toNat_natCast]
  omega

omit [IsProbabilityMeasure P] in
/-- The cell of a point is determined by an approximation and one bit. -/
lemma exists_cell_eq (n : ℕ) {X : Ω → ℝ} (hX : Measurable X) (hW : Measurable W)
    (f : ι → ℝ) (h : ∀ᵐ ω ∂P, X ω ∈ Icc (0 : ℝ) 1 ∧ f (W ω) ≤ X ω ∧ X ω ≤ f (W ω) + (2⁻¹) ^ n) :
    ∃ e : Ω → Fin 2, Measurable e ∧ ∃ g : ι × Fin 2 → Fin (2 ^ n + 1),
      (fun ω => cell n (X ω)) =ᵐ[P] fun ω => g (W ω, e ω) := by
  classical
  set g : ι × Fin 2 → Fin (2 ^ n + 1) := fun q =>
    ⟨min (⌊(2 : ℝ) ^ n * f q.1⌋ + q.2.1).toNat (2 ^ n), Nat.lt_succ_of_le (min_le_right _ _)⟩ with hg
  set A : Set Ω := {ω | cell n (X ω) = g (W ω, 0)} with hA
  have hAm : MeasurableSet A := measurableSet_eq_fun ((measurable_cell n).comp hX)
    ((measurable_of_countable fun w => g (w, 0)).comp hW)
  refine ⟨fun ω => if ω ∈ A then 0 else 1, Measurable.ite hAm measurable_const measurable_const, g, ?_⟩
  filter_upwards [h] with ω h
  obtain ⟨e, he⟩ := cell_of_approx h.1 h.2.1 h.2.2
  split_ifs with hω
  · exact hω
  · have : e = 1 := by
      fin_cases e
      · exact (hω he).elim
      · rfl
    rw [this] at he; exact he

lemma H_cell_le {n : ℕ} (hm : m ≤ mΩ) {X : Ω → ℝ} (hX : Measurable X) (hW : Measurable W)
    (f : ι → ℝ) (h : ∀ᵐ ω ∂P, X ω ∈ Icc (0 : ℝ) 1 ∧ f (W ω) ≤ X ω ∧ X ω ≤ f (W ω) + (2⁻¹) ^ n) :
    H P m (fun ω => cell n (X ω)) ≤ H P m W + log 2 := by
  obtain ⟨e, he, g, hg⟩ := exists_cell_eq n hX hW f h
  rw [H_congr_ae hg]
  refine (H_comp_le hm (hW.prodMk he) g).trans ((H_prod_le hm hW he).trans ?_)
  have := H_le_log (P := P) hm he
  simp only [Fintype.card_fin, Nat.cast_ofNat] at this
  linarith

/-- Information about a pair of cells from information about approximations. -/
lemma info_cells_le {n : ℕ} (hm : m ≤ mΩ) (h𝓤 : 𝓤 ≤ mΩ) {X Y : Ω → ℝ} (hX : Measurable X)
    (hY : Measurable Y) (hW : Measurable W) (f f' : ι → ℝ)
    (h : ∀ᵐ ω ∂P, X ω ∈ Icc (0 : ℝ) 1 ∧ f (W ω) ≤ X ω ∧ X ω ≤ f (W ω) + (2⁻¹) ^ n)
    (h' : ∀ᵐ ω ∂P, Y ω ∈ Icc (0 : ℝ) 1 ∧ f' (W ω) ≤ Y ω ∧ Y ω ≤ f' (W ω) + (2⁻¹) ^ n) :
    info P 𝓤 m (fun ω => (cell n (X ω), cell n (Y ω))) ≤ info P 𝓤 m W + log 4 := by
  obtain ⟨e, he, g, hg⟩ := exists_cell_eq n hX hW f h
  obtain ⟨e', he', g', hg'⟩ := exists_cell_eq n hY hW f' h'
  set F : ι × Fin 2 × Fin 2 → Fin (2 ^ n + 1) × Fin (2 ^ n + 1) :=
    fun q => (g (q.1, q.2.1), g' (q.1, q.2.2)) with hF
  have hE : (fun ω => (cell n (X ω), cell n (Y ω))) =ᵐ[P] fun ω => F (W ω, e ω, e' ω) := by
    filter_upwards [hg, hg'] with ω h1 h2
    rw [h1, h2]
  have h1 : info P 𝓤 m (fun ω => F (W ω, e ω, e' ω)) ≤ info P 𝓤 m fun ω => (W ω, e ω, e' ω) :=
    info_comp_le hm h𝓤 (hW.prodMk (he.prodMk he')) F
  have h2 := info_prod_le (P := P) hm h𝓤 hW (he.prodMk he')
  have h3 : (Fintype.card (Fin 2 × Fin 2) : ℝ) = 4 := by
    rw [Fintype.card_prod, Fintype.card_fin]; norm_num
  rw [h3] at h2
  exact (info_congr_ae hE).trans_le (h1.trans h2)

end info

/-! ### Blocks -/

section block

variable {Ω : Type*} {𝓛 mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {S : Ω → Ω} {D : Ω → ι}

/-- The block of the first `m` values of `D` along the orbit. -/
def block (S : Ω → Ω) (D : Ω → ι) (m : ℕ) (ω : Ω) : Fin m → ι := fun i => D (S^[i] ω)

omit [IsProbabilityMeasure P] [Fintype ι] [MeasurableSingletonClass ι] in
lemma measurable_block (hS : Measurable S) (hD : Measurable D) (m : ℕ) : Measurable (block S D m) :=
  measurable_pi_iff.2 fun i => hD.comp (hS.iterate i)

/-- **The entropy rate as the entropy of one symbol given the future.** -/
theorem tendsto_rate_future (hS : MeasurePreserving S P P) (hD : Measurable D) :
    Tendsto (fun m : ℕ => H P ⊥ (block S D m) / m) atTop
      (𝓝 (H P (⨆ m : ℕ, MeasurableSpace.comap (fun ω => block S D m (S ω)) inferInstance) D)) := by
  have hB := measurable_block hS.measurable hD
  have hBS : ∀ m, Measurable fun ω => block S D m (S ω) := fun m => (hB m).comp hS.measurable
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun m => MeasurableSpace.comap (fun ω => block S D m (S ω)) inferInstance
      mono' := by
        intro m m' hmm
        change MeasurableSpace.comap (fun ω => block S D m (S ω)) inferInstance
          ≤ MeasurableSpace.comap (fun ω => block S D m' (S ω)) inferInstance
        have : (fun ω => block S D m (S ω))
            = (fun w : Fin m' → ι => fun i : Fin m => w (Fin.castLE hmm i)) ∘
              fun ω => block S D m' (S ω) := by
          ext ω i; rfl
        rw [this, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_pi_iff.2 fun i => measurable_pi_apply _).comap_le
      le' := fun m => (hBS m).comap_le }
  have h1 : Tendsto (fun m => H P (ℱ m) D) atTop (𝓝 (H P (⨆ m, ℱ m) D)) := tendsto_H ℱ hD
  have hstep : ∀ m, H P ⊥ (block S D (m + 1)) = H P ⊥ (block S D m) + H P (ℱ m) D := by
    intro m
    have e1 : H P ⊥ (block S D (m + 1)) = H P ⊥ (fun ω => (block S D m (S ω), D ω)) := by
      rw [H_swap, ← H_equiv (Fin.consEquiv fun _ : Fin (m + 1) => ι)]
      congr 1
      ext ω i
      refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · simp [block, Fin.consEquiv, Function.iterate_succ_apply]
    rw [e1, H_prod bot_le (hBS m) hD, bot_sup_eq]
    congr 1
    have := H_comap (P' := P) hS bot_le (hB m)
    rwa [MeasurableSpace.comap_bot] at this
  have hsum : ∀ m, H P ⊥ (block S D m) = ∑ i ∈ Finset.range m, H P (ℱ i) D := by
    intro m
    induction m with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty]
      exact H_eq_zero bot_le (@measurable_of_subsingleton_codomain _ _ ⊥ _ _ _)
    | succ m ih => rw [hstep, Finset.sum_range_succ, ih]
  refine (h1.cesaro).congr fun m => ?_
  rw [hsum, div_eq_inv_mul]

/-- The entropy of a block given `𝓛` by the forward chain rule. -/
lemma H_block (hS : Measurable S) (hD : Measurable D) (h𝓛 : 𝓛 ≤ mΩ) (m : ℕ) :
    H P 𝓛 (block S D m) = ∑ j ∈ Finset.range m,
      H P (𝓛 ⊔ MeasurableSpace.comap (block S D j) inferInstance) (fun ω => D (S^[j] ω)) := by
  induction m with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    exact H_eq_zero h𝓛 (@measurable_of_subsingleton_codomain _ _ 𝓛 _ _ _)
  | succ m ih =>
    have e : H P 𝓛 (fun ω => (block S D m ω, D (S^[m] ω))) = _ :=
      H_prod (P := P) h𝓛 (measurable_block hS hD m) (hD.comp (hS.iterate m))
    rw [Finset.sum_range_succ, ← ih]
    refine Eq.trans ?_ e
    rw [H_swap, ← H_equiv (Fin.snocEquiv fun _ : Fin (m + 1) => ι)]
    congr 1
    ext ω i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [block, Fin.snocEquiv]
    · simp [block, Fin.snocEquiv]

end block

end NormalityBeyondPisot
