import Conjectures.RothbergerPropertySorgenfrey.Martin
import Mathlib.NumberTheory.Real.Irrational

/-!
# Rothberger's property for the usual topology and for the Sorgenfrey topology of the line

D. H. Fremlin (*Measure Theory*, 534Z(e)) asks whether the usual topology and the right-facing
Sorgenfrey topology of `ℝ` must have the same sets with Rothberger's property.

* `rbg_sorgenfrey_eq_usual_iff`: the two families are equal if and only if every set of irrational
  numbers that has strong measure zero has Rothberger's property in the space of irrational numbers.
* `rbg_ne_of_mCountable_eq_continuum`, `rbg_ne_of_martinsAxiom`, `rbg_ne_of_continuumHypothesis`:
  the two families are different if `𝔪_countable = 𝔠`, in particular under Martin's axiom or the
  continuum hypothesis.
* `rbg_eq_of_borelConjecture`: they are equal if the Borel conjecture is true.

No published theorem is assumed.  The consistency of the Borel conjecture with ZFC (Laver) and the
consistency of the continuum hypothesis are statements about ZFC and are not formalized here.
-/

open Set Topology Cardinal

namespace RothbergerPropertySorgenfrey

/-- The space `ℝ \ ℚ` with its usual topology. -/
abbrev Irr : Type := {x : ℝ // Irrational x}

/-- Condition (ii) of the theorem: every set of irrational numbers that has strong measure zero
has Rothberger's property in the space of irrational numbers. -/
def IrrationalCondition : Prop :=
  ∀ B : Set ℝ, (∀ x ∈ B, Irrational x) → StrongMeasureZero B →
    ((↑) ⁻¹' B : Set Irr) ∈ Rbg Irr inferInstance

/-- The Borel conjecture: every set of reals of strong measure zero is countable. -/
def BorelConjecture : Prop := ∀ A : Set ℝ, StrongMeasureZero A → A.Countable

theorem dense_rat : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast

/-- The usual interiors of the members of a cover by Sorgenfrey-open sets cover all but countably
many points. -/
theorem countable_compl_interiors {𝒢 : Set (Set ℝ)} (h : IsOpenCover sorgenfrey 𝒢) :
    {x | ∀ G ∈ 𝒢, x ∉ interior G}.Countable := by
  have h1 : ∀ x : ℝ, ∃ G ∈ 𝒢, ∃ e > 0, Ico x (x + e) ⊆ G := by
    intro x
    obtain ⟨G, hG, hx⟩ := mem_sUnion.1 (h.2.2.symm ▸ mem_univ x)
    exact ⟨G, hG, isOpen_sorgenfrey_iff.1 (h.2.1 G hG) x hx⟩
  choose G hG e he hsub using h1
  refine Set.PairwiseDisjoint.countable_of_Ioo (y := fun x => x + e x) ?_
    fun x _ => by linarith [he x]
  have key : ∀ x y, (∀ G ∈ 𝒢, y ∉ interior G) → x < y → x + e x ≤ y := by
    intro x y hy hxy
    by_contra hlt
    exact hy (G x) (hG x) (interior_maximal (Ioo_subset_Ico_self.trans (hsub x)) isOpen_Ioo
      ⟨hxy, not_le.1 hlt⟩)
  intro x hx y hy hxy
  refine Set.disjoint_left.2 fun z hz hz' => ?_
  rcases lt_or_gt_of_ne hxy with h | h
  · linarith [key x y hy h, hz.2, hz'.1]
  · linarith [key y x hx h, hz'.2, hz.1]

theorem rbg_eq_of_irrationalCondition (h : IrrationalCondition) :
    Rbg ℝ sorgenfrey = Rbg ℝ usual := by
  refine Subset.antisymm rbg_sorgenfrey_subset fun A hA 𝒢 h𝒢 => ?_
  let C : Set ℝ := range ((↑) : ℚ → ℝ) ∪ ⋃ n, {x | ∀ G ∈ 𝒢 n, x ∉ interior G}
  have hC : C.Countable :=
    (countable_range _).union (countable_iUnion fun n => countable_compl_interiors (h𝒢 n))
  have hCd : Dense C := dense_rat.mono subset_union_left
  obtain ⟨φ, hφ⟩ := exists_orderIso_image_eq hC hCd (countable_range _) dense_rat
  have hB : StrongMeasureZero (φ '' (A \ C)) :=
    ((mem_rbg_usual_iff.1 hA).mono sdiff_subset).image φ.continuous
  have hBi : ∀ x ∈ φ '' (A \ C), Irrational x := by
    rintro _ ⟨x, hx, rfl⟩ hr
    rw [← hφ] at hr
    exact hx.2 (φ.injective.mem_set_image.1 hr)
  obtain ⟨V, hV, hcov⟩ := h _ hBi hB
    (fun n => {V | ∃ G ∈ 𝒢 (2 * n), V = {z : Irr | φ.symm z ∈ interior G}}) (by
      intro n
      refine ⟨?_, ?_, eq_univ_of_forall fun z => ?_⟩
      · obtain ⟨G, hG⟩ := (h𝒢 (2 * n)).1
        exact ⟨_, G, hG, rfl⟩
      · rintro _ ⟨G, -, rfl⟩
        exact isOpen_interior.preimage (φ.symm.continuous.comp continuous_subtype_val)
      · have hz : φ.symm z ∉ C := by
          intro hz
          refine z.2 ?_
          rw [← hφ]
          exact ⟨_, hz, φ.apply_symm_apply _⟩
        have h1 : ¬∀ G ∈ 𝒢 (2 * n), φ.symm z ∉ interior G := fun h1 =>
          hz (Or.inr (mem_iUnion.2 ⟨2 * n, h1⟩))
        push Not at h1
        obtain ⟨G, hG, hzG⟩ := h1
        exact ⟨_, ⟨G, hG, rfl⟩, hzG⟩)
  choose G hG hVG using hV
  obtain ⟨G', hG', hcov'⟩ := countable_mem_rbg sorgenfrey hC (fun n => 𝒢 (2 * n + 1))
    fun n => h𝒢 _
  refine ⟨fun n => if n % 2 = 0 then G (n / 2) else G' (n / 2), fun n => ?_, fun x hx => ?_⟩
  · simp only
    split_ifs with hn
    · have := hG (n / 2)
      rwa [show 2 * (n / 2) = n by omega] at this
    · have := hG' (n / 2)
      rwa [show 2 * (n / 2) + 1 = n by omega] at this
  · by_cases hxC : x ∈ C
    · obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov' hxC)
      refine mem_iUnion.2 ⟨2 * n + 1, ?_⟩
      rw [ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]
      exact hn
    · have hmem : φ x ∈ φ '' (A \ C) := ⟨x, ⟨hx, hxC⟩, rfl⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 (@hcov ⟨φ x, hBi _ hmem⟩ hmem)
      refine mem_iUnion.2 ⟨2 * n, ?_⟩
      rw [ite_eq_left (by omega), show 2 * n / 2 = n by omega]
      rw [hVG n, mem_ofPred_eq, φ.symm_apply_apply] at hn
      exact interior_subset hn

theorem irrationalCondition_of_rbg_eq (h : Rbg ℝ sorgenfrey = Rbg ℝ usual) :
    IrrationalCondition := by
  intro B hB hBs ℋ hℋ
  obtain ⟨φ, hφ⟩ := exists_orderIso_image_eq (countable_range ((↑) : ℚ → ℝ)) dense_rat
    dyadic_countable dyadic_dense
  have hirr : ∀ x, φ x ∉ dyadic ↔ Irrational x := by
    intro x
    rw [← hφ, φ.injective.mem_set_image]
    rfl
  have hA : code '' (φ '' B) ∈ Rbg ℝ sorgenfrey := by
    rw [h, mem_rbg_usual_iff]
    exact (hBs.image φ.continuous).code_image
  have hcov : ∀ n, ∀ y : ℝ, ∃ G, (IsOpen[sorgenfrey] G ∧ ∃ H ∈ ℋ n, ∀ x : Irr,
      code (φ x) ∈ G → x ∈ H) ∧ y ∈ G := by
    intro n y
    rcases local_structure y with ⟨U, hU, hy, hUe⟩ | ⟨k, f, hf, rfl, hloc⟩
    · obtain ⟨H, hH⟩ := (hℋ n).1
      exact ⟨U, ⟨hU, H, hH, fun x hx =>
        absurd hx (hUe _ _ (infOften_dig ((hirr x).2 x.2)))⟩, hy⟩
    · obtain ⟨u, hu, hu0, hud⟩ := exists_code_eq k hf
      obtain ⟨x, rfl⟩ := φ.surjective u
      have hx := (hirr x).1 hu
      obtain ⟨H, hH, hxH⟩ := mem_sUnion.1 ((hℋ n).2.2.symm ▸ mem_univ (⟨x, hx⟩ : Irr))
      obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 ((hℋ n).2.1 H hH)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hO.preimage φ.symm.continuous) (φ x) (by
        rw [mem_preimage, φ.symm_apply_apply]
        exact hxH)
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr (show (1 : ℝ) / 2 < 1 by norm_num)
      obtain ⟨U, hU, hy, hUe⟩ := hloc N
      refine ⟨U, ⟨isOpen_sorgenfrey_of_isOpen hU, _, hH, fun z hz => ?_⟩, hy⟩
      obtain ⟨h0, hd⟩ := hUe _ _ hz
      have h1 : fl (φ z) N = fl (φ x) N :=
        fl_eq_of_dig_eq (h0.trans hu0.symm) fun i hi => by rw [hd i hi, hud]
      have h2 : φ z ∈ Metric.ball (φ x) r := by
        rw [Metric.mem_ball, Real.dist_eq]
        exact (abs_sub_lt_of_fl_eq h1).trans hN
      have h3 := hball h2
      rwa [mem_preimage, φ.symm_apply_apply] at h3
  obtain ⟨G, hG, hAG⟩ := hA (fun n => {G | IsOpen[sorgenfrey] G ∧ ∃ H ∈ ℋ n, ∀ x : Irr,
      code (φ x) ∈ G → x ∈ H}) (by
    intro n
    refine ⟨?_, fun G hG => hG.1, eq_univ_of_forall fun y => ?_⟩
    · obtain ⟨G, hG, -⟩ := hcov n 0
      exact ⟨G, hG⟩
    · obtain ⟨G, hG, hy⟩ := hcov n y
      exact ⟨G, hG, hy⟩)
  choose _ H hH hGH using hG
  refine ⟨H, hH, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hAG ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
  exact mem_iUnion.2 ⟨n, hGH n x hn⟩

/-- **Theorem.** The usual topology and the Sorgenfrey topology of the line have the same sets with
Rothberger's property if and only if every set of irrational numbers that has strong measure zero
has Rothberger's property in the space of irrational numbers. -/
theorem rbg_sorgenfrey_eq_usual_iff :
    Rbg ℝ sorgenfrey = Rbg ℝ usual ↔ IrrationalCondition :=
  ⟨irrationalCondition_of_rbg_eq, rbg_eq_of_irrationalCondition⟩

/-- **Corollary.** The two families are different if `𝔪_countable = 𝔠`. -/
theorem rbg_ne_of_mCountable_eq_continuum (h : mCountable = 𝔠) :
    Rbg ℝ sorgenfrey ≠ Rbg ℝ usual := by
  obtain ⟨A, hA, hA'⟩ := exists_mem_usual_not_mem_sorgenfrey h
  exact fun heq => hA' (heq ▸ hA)

/-- If `𝔪_countable = 𝔠`, some set of irrational numbers has strong measure zero, but does not have
Rothberger's property in the space of irrational numbers. -/
theorem not_irrationalCondition_of_mCountable_eq_continuum (h : mCountable = 𝔠) :
    ¬IrrationalCondition :=
  fun hi => rbg_ne_of_mCountable_eq_continuum h (rbg_eq_of_irrationalCondition hi)

/-- **Corollary.** The two families are different under Martin's axiom. -/
theorem rbg_ne_of_martinsAxiom (h : MartinsAxiom) : Rbg ℝ sorgenfrey ≠ Rbg ℝ usual :=
  rbg_ne_of_mCountable_eq_continuum (mCountable_eq_of_martinsAxiom h)

/-- **Corollary.** The two families are different under the continuum hypothesis. -/
theorem rbg_ne_of_continuumHypothesis (h : ContinuumHypothesis) :
    Rbg ℝ sorgenfrey ≠ Rbg ℝ usual :=
  rbg_ne_of_mCountable_eq_continuum (mCountable_eq_of_continuumHypothesis h)

/-- **Corollary.** If the Borel conjecture is true, the two families are equal. -/
theorem rbg_eq_of_borelConjecture (h : BorelConjecture) : Rbg ℝ sorgenfrey = Rbg ℝ usual :=
  rbg_eq_of_irrationalCondition fun B _ hBs =>
    countable_mem_rbg _ ((h B hBs).preimage Subtype.val_injective)

/-- Subsets of sets with Rothberger's property have it. -/
theorem rbg_mono {X : Type*} {t : TopologicalSpace X} {A B : Set X} (hB : B ∈ Rbg X t)
    (h : A ⊆ B) : A ∈ Rbg X t := fun 𝒢 h𝒢 =>
  let ⟨G, hG, hBG⟩ := hB 𝒢 h𝒢
  ⟨G, hG, h.trans hBG⟩

/-- Countable unions of sets with Rothberger's property have it. -/
theorem rbg_iUnion {X : Type*} {t : TopologicalSpace X} {A : ℕ → Set X}
    (hA : ∀ k, A k ∈ Rbg X t) : (⋃ k, A k) ∈ Rbg X t := by
  intro 𝒢 h𝒢
  choose G hG hAG using fun k => hA k (fun m => 𝒢 (Nat.pair k m)) fun m => h𝒢 _
  refine ⟨fun n => G (Nat.unpair n).1 (Nat.unpair n).2, fun n => ?_, ?_⟩
  · have := hG (Nat.unpair n).1 (Nat.unpair n).2
    rwa [Nat.pair_unpair] at this
  · refine iUnion_subset fun k x hx => ?_
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hAG k hx)
    refine mem_iUnion.2 ⟨Nat.pair k m, ?_⟩
    simpa only [Nat.unpair_pair] using hm

/-- Fremlin 534D(b-iv): for a closed subspace `F` of `X`, a subset of `F` has Rothberger's property
in `F` if and only if it has it in `X`. -/
theorem mem_rbg_closed_subtype_iff {X : Type*} [t : TopologicalSpace X] {F : Set X}
    (hF : IsClosed F) {A : Set F} : A ∈ Rbg F inferInstance ↔ (↑) '' A ∈ Rbg X t := by
  refine ⟨rbg_image continuous_subtype_val, fun hA ℋ hℋ => ?_⟩
  obtain ⟨G, hG, hAG⟩ := hA
    (fun n => {G | IsOpen G ∧ ∃ H ∈ ℋ n, ∀ x : F, (x : X) ∈ G → x ∈ H}) (by
      intro n
      obtain ⟨H₀, hH₀⟩ := (hℋ n).1
      have h0 : Fᶜ ∈ {G | IsOpen G ∧ ∃ H ∈ ℋ n, ∀ x : F, (x : X) ∈ G → x ∈ H} :=
        ⟨hF.isOpen_compl, H₀, hH₀, fun x hx => absurd x.2 hx⟩
      refine ⟨⟨_, h0⟩, fun G hG => hG.1, eq_univ_of_forall fun x => ?_⟩
      by_cases hx : x ∈ F
      · obtain ⟨H, hH, hxH⟩ := mem_sUnion.1 ((hℋ n).2.2.symm ▸ mem_univ (⟨x, hx⟩ : F))
        obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 ((hℋ n).2.1 H hH)
        exact ⟨O, ⟨hO, _, hH, fun _ h => h⟩, hxH⟩
      · exact ⟨_, h0, hx⟩)
  choose _ H hH hGH using hG
  refine ⟨H, hH, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hAG ⟨x, hx, rfl⟩)
  exact mem_iUnion.2 ⟨n, hGH n x hn⟩

/-- The part of Fremlin's example 534S(b) that the written proof cites: if `𝔪_countable = 𝔠`, some
set of irrational numbers in `[0, 1]` has Rothberger's property in `ℝ`, but not in the space of
irrational numbers. -/
theorem exists_subset_Icc_of_mCountable_eq_continuum (h : mCountable = 𝔠) :
    ∃ A : Set ℝ, A ⊆ Icc 0 1 ∧ (∀ x ∈ A, Irrational x) ∧ A ∈ Rbg ℝ usual ∧
      ((↑) ⁻¹' A : Set Irr) ∉ Rbg Irr inferInstance := by
  have h1 := not_irrationalCondition_of_mCountable_eq_continuum h
  unfold IrrationalCondition at h1
  push Not at h1
  obtain ⟨B, hB, hBs, hBn⟩ := h1
  obtain ⟨g, hg⟩ := exists_surjective_nat ℤ
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ((↑) ⁻¹' (B ∩ Icc (k : ℝ) (k + 1)) : Set Irr) ∉
      Rbg Irr inferInstance := by
    by_contra hcon
    push Not at hcon
    refine hBn (rbg_mono (rbg_iUnion fun n => hcon (g n)) fun x hx => ?_)
    obtain ⟨n, hn⟩ := hg ⌊(x : ℝ)⌋
    refine mem_iUnion.2 ⟨n, hx, ?_⟩
    rw [hn]
    exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  refine ⟨(fun x => x - k) '' (B ∩ Icc (k : ℝ) (k + 1)), ?_, ?_, ?_, fun hA => hk ?_⟩
  · rintro _ ⟨x, ⟨-, h1, h2⟩, rfl⟩
    exact ⟨by simpa using h1, by simp only; linarith⟩
  · rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
    exact (hB x hx).sub_intCast k
  · exact mem_rbg_usual_iff.2 ((hBs.mono inter_subset_left).image (by fun_prop))
  · let f : Irr → Irr := fun x => ⟨x + k, x.2.add_intCast k⟩
    have hf : Continuous f := (continuous_subtype_val.add continuous_const).subtype_mk _
    refine rbg_mono (rbg_image hf hA) fun x hx => ?_
    exact ⟨⟨x - k, x.2.sub_intCast k⟩, ⟨x, hx, rfl⟩, Subtype.ext (sub_add_cancel _ _)⟩

/-- If `𝔪_countable = 𝔠`, the Sorgenfrey family is strictly smaller than the usual one. -/
theorem rbg_sorgenfrey_ssubset_of_mCountable_eq_continuum (h : mCountable = 𝔠) :
    Rbg ℝ sorgenfrey ⊂ Rbg ℝ usual :=
  rbg_sorgenfrey_subset.ssubset_of_ne (rbg_ne_of_mCountable_eq_continuum h)

end RothbergerPropertySorgenfrey
