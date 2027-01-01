import Conjectures.PythagoreanAverages.SingleClass

/-!
# Pythagorean averages: the spectral decomposition

The first function is decomposed into countably many components carried by single classes of
phases and a remainder for which two independent draws are almost surely inequivalent.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter MeasureTheory Topology
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem proj_union {U : Rep H} (f : H) {A B : Set Phase} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : Disjoint A B) :
    proj U f (hA.union hB) = proj U f hA + proj U f hB := by
  unfold proj
  rw [← map_add, ← map_add]
  congr 2
  ext ξ
  have : ξ ∈ A → ξ ∉ B := fun h1 h2 => Set.disjoint_left.mp hAB h1 h2
  by_cases h1 : ξ ∈ A <;> by_cases h2 : ξ ∈ B <;> simp_all [indF]

/-- The normalized averages tend to zero. -/
def Decays {U : Rep H} {G : H} (Mu : Multiplier U G) (q : Fin 3 → Quad) (c : ℕ) (f : H) : Prop :=
  Tendsto (fun N : ℕ => ‖pairSum Mu q c f N‖ / (N : ℝ) ^ 2) atTop (𝓝 0)

theorem pairSum_add {U : Rep H} {G : H} (Mu : Multiplier U G) (q : Fin 3 → Quad) (c : ℕ) (f g : H)
    (N : ℕ) : pairSum Mu q c (f + g) N = pairSum Mu q c f N + pairSum Mu q c g N := by
  simp only [pairSum, map_add, sum_add_distrib]

theorem norm_pairSum_le {U : Rep H} {G : H} (Mu : Multiplier U G) (q : Fin 3 → Quad) (c : ℕ) (f : H)
    (N : ℕ) : ‖pairSum Mu q c f N‖ ≤ (N : ℝ) ^ 2 * (Mu.bound * ‖f‖) := by
  refine (norm_sum_le_of_le _ (fun x _ => ?_ : ∀ x ∈ tri c N, _ ≤ Mu.bound * ‖f‖)).trans ?_
  · exact (Mu.norm_apply_le _ _).trans_eq (by rw [norm_op])
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_tri_le c N)
      (mul_nonneg Mu.bound_nonneg (norm_nonneg f))

theorem Decays.add {U : Rep H} {G : H} {Mu : Multiplier U G} {q : Fin 3 → Quad} {c : ℕ} {f g : H}
    (hf : Decays Mu q c f) (hg : Decays Mu q c g) : Decays Mu q c (f + g) := by
  have h := Tendsto.add hf hg
  rw [add_zero] at h
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) h
  rw [← add_div, pairSum_add]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)

theorem Decays.of_approx {U : Rep H} {G : H} {Mu : Multiplier U G} {q : Fin 3 → Quad} {c : ℕ}
    {f : H} (h : ∀ ε : ℝ, 0 < ε → ∃ g r : H, f = g + r ∧ Decays Mu q c g ∧ ‖r‖ ≤ ε) :
    Decays Mu q c f := by
  have hb := Mu.bound_nonneg
  refine tendsto_of_eventually_le (A := Mu.bound + 1) (by positivity) (fun _ => norm_nonneg _)
    fun ε hε => ?_
  obtain ⟨g, r, rfl, hg, hr⟩ := h ε hε
  filter_upwards [hg.eventually_le_const hε, eventually_ge_atTop 1] with N h1 hN
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  rw [div_le_iff₀ hN2] at h1
  rw [pairSum_add]
  refine (norm_add_le _ _).trans ((add_le_add h1 (norm_pairSum_le Mu q c r N)).trans ?_)
  have h2 : (N : ℝ) ^ 2 * (Mu.bound * ‖r‖) ≤ (N : ℝ) ^ 2 * (Mu.bound * ε) := by gcongr
  linarith

/-- The equivalence classes of phases. -/
instance phaseSetoid : Setoid Phase where
  r := Equi
  iseqv := ⟨Equi.refl, Equi.symm, Equi.trans⟩

theorem phaseClass_disjoint :
    Pairwise (Function.onFun Disjoint fun a : Quotient phaseSetoid => phaseClass a.out) := by
  intro a b hab
  refine Set.disjoint_left.mpr fun ξ h1 h2 => hab ?_
  have h3 : a.out ≈ b.out := Equi.trans (Equi.symm h1) h2
  rw [← Quotient.out_eq a, ← Quotient.out_eq b]
  exact Quotient.sound h3

theorem inequivalent_of_null {ν : Measure Phase} [IsFiniteMeasure ν]
    (h : ∀ γ, ν (phaseClass γ) = 0) : (ν.prod ν) {x | Equi x.1 x.2} = 0 := by
  rw [Measure.measure_prod_null measurableSet_equi]
  refine .of_forall fun ξ => measure_mono_null (fun ζ hζ => ?_) (h ξ)
  exact Equi.symm hζ

/-- **Vanishing theorem, abstract form.**  If the spectral measure of `f` gives no mass to the
pretentious phases, both functions satisfy (C), and the first numerator splits, then the
normalized averages tend to zero. -/
theorem vanishing (hFKM : FKMTheorem) {U : Rep H} {f G : H} (hf : CondC U f) (hG : CondC U G)
    (Mu : Multiplier U G) (hp : specMeasure U f pretSet = 0) {q : Fin 3 → Quad}
    (hq : Function.Injective q) {c : ℕ} (hc : ∀ j, (q j).slope ≤ c) (hc2 : c ≤ 2)
    (h0 : q 0 ≠ .add) : Decays Mu q c f := by
  set ν := specMeasure U f with hν
  let As : Quotient phaseSetoid → Set Phase := fun a => phaseClass a.out
  have hAm : ∀ a, MeasurableSet (As a) := fun a => measurableSet_phaseClass _
  have hcount : {a | 0 < ν (As a)}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion hAm phaseClass_disjoint
  have hnp : ∀ a, 0 < ν (As a) → a.out ∉ pretSet := fun a ha hmem =>
    ha.ne' (measure_mono_null (fun ξ hξ => pretSet_of_equi hξ hmem) hp)
  have hcomp : ∀ {C : Set Phase} (hC : MeasurableSet C),
      (∀ a, 0 < ν (As a) → As a ⊆ Cᶜ) → Decays Mu q c (proj U f hC) := by
    intro C hC h
    refine decay_inequivalent (hf.of_le (norm_sub_proj_le f hC)) hG Mu (isSpec_proj f hC)
      (inequivalent_of_null fun γ => ?_) hq hc h0
    rw [Measure.restrict_apply (measurableSet_phaseClass γ)]
    have hγ : phaseClass γ = As ⟦γ⟧ := by
      have h1 : Equi (⟦γ⟧ : Quotient phaseSetoid).out γ := Quotient.mk_out γ
      ext ξ
      exact ⟨fun h2 => Equi.trans h2 h1.symm, fun h2 => Equi.trans h2 h1⟩
    rw [hγ]
    rcases eq_or_ne (ν (As ⟦γ⟧)) 0 with h0 | h0
    · exact measure_mono_null Set.inter_subset_left h0
    · have := h _ (pos_iff_ne_zero.mpr h0)
      rw [Set.inter_comm, (Set.disjoint_compl_right_iff_subset.mpr subset_rfl |>.mono_right
        this).inter_eq, measure_empty]
  rcases Set.eq_empty_or_nonempty {a | 0 < ν (As a)} with he | hne
  · have h1 := hcomp MeasurableSet.univ fun a ha =>
      absurd (show a ∈ {a | 0 < ν (As a)} from ha) (by rw [he]; exact Set.notMem_empty a)
    have h2 := hcomp MeasurableSet.univ.compl fun a ha =>
      absurd (show a ∈ {a | 0 < ν (As a)} from ha) (by rw [he]; exact Set.notMem_empty a)
    have h3 := h1.add h2
    rwa [proj_add_compl] at h3
  obtain ⟨e, he⟩ := hcount.exists_eq_range hne
  have he' : ∀ n, 0 < ν (As (e n)) := fun n => by
    have : e n ∈ {a | 0 < ν (As a)} := by rw [he]; exact ⟨n, rfl⟩
    exact this
  let B : ℕ → Set Phase := fun n => ⋃ k ∈ range n, As (e k)
  have hBm : ∀ n, MeasurableSet (B n) := fun n =>
    Finset.measurableSet_biUnion _ fun k _ => hAm _
  have hBs : ∀ n, B (n + 1) = B n ∪ (As (e n) \ B n) := fun n => by
    rw [Set.union_sdiff_self]
    ext ξ
    simp only [B, Set.mem_iUnion, Finset.mem_range, Set.mem_union, exists_prop]
    constructor
    · rintro ⟨k, hk, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | rfl
      · exact Or.inl ⟨k, h1, h⟩
      · exact Or.inr h
    · rintro (⟨k, hk, h⟩ | h)
      · exact ⟨k, by omega, h⟩
      · exact ⟨n, by omega, h⟩
  have hBmono : Monotone B := monotone_nat_of_le_succ fun n => by
    rw [hBs]; exact Set.subset_union_left
  have hdec : ∀ n, Decays Mu q c (proj U f (hBm n)) := by
    intro n
    induction n with
    | zero =>
      have h1 : proj U f (hBm 0) = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_proj_sq]; simp [B]
      rw [h1]; simp [Decays, pairSum]
    | succ n ih =>
      have h1 : proj U f (hBm (n + 1)) =
          proj U f (hBm n) + proj U f (MeasurableSet.diff (hAm (e n)) (hBm n)) := by
        rw [← proj_union f (hBm n) (MeasurableSet.diff (hAm (e n)) (hBm n)) Set.disjoint_sdiff_right]
        congr 1; exact hBs n
      rw [h1]
      refine ih.add (decay_single hFKM Mu (isSpec_proj f _) (hnp _ (he' n)) ?_ hq hc hc2 h0)
      rw [Measure.restrict_apply (hAm _).compl]
      have : (As (e n))ᶜ ∩ (As (e n) \ B n) = ∅ := by ext ξ; simp; tauto
      exact (congrArg ν this).trans measure_empty
  have hVm : MeasurableSet (⋃ n, B n) := MeasurableSet.iUnion hBm
  have hV : Decays Mu q c (proj U f hVm) := by
    refine Decays.of_approx fun ε hε => ?_
    have h1 : Tendsto (fun n => ν.real (B n)) atTop (𝓝 (ν.real (⋃ n, B n))) :=
      (ENNReal.tendsto_toReal (measure_ne_top ν (⋃ n, B n))).comp
        (tendsto_measure_iUnion_atTop (μ := ν) hBmono)
    obtain ⟨n, hn⟩ := (h1.eventually (lt_mem_nhds (sub_lt_self _ (show 0 < ε ^ 2 by positivity)))).exists
    have h2 : (⋃ n, B n) = B n ∪ ((⋃ n, B n) \ B n) :=
      (Set.union_sdiff_cancel (Set.subset_iUnion B n)).symm
    refine ⟨proj U f (hBm n), proj U f (MeasurableSet.diff hVm (hBm n)), ?_, hdec n, ?_⟩
    · rw [← proj_union f (hBm n) (MeasurableSet.diff hVm (hBm n)) Set.disjoint_sdiff_right]
      congr 1
    · refine le_of_sq_le_sq ?_ hε.le
      rw [norm_proj_sq, measureReal_sdiff (Set.subset_iUnion B n) (hBm n)]
      linarith
  have hVc : Decays Mu q c (proj U f hVm.compl) := by
    refine hcomp hVm.compl fun a ha => ?_
    rw [compl_compl]
    have : a ∈ Set.range e := by rw [← he]; exact ha
    obtain ⟨n, rfl⟩ := this
    refine Set.subset_iUnion_of_subset (n + 1) ?_
    rw [hBs, Set.union_sdiff_self]; exact Set.subset_union_right
  have h3 := hV.add hVc
  rwa [proj_add_compl] at h3

end PythagoreanAverages

end
