import Conjectures.HomogeneousCompactTwoInvariantMeasures.Homogeneous
import Conjectures.HomogeneousCompactTwoInvariantMeasures.Recursion

/-!
# Homeomorphisms and invariant measures of the space with split points

Proposition 7 of the written proof says that for the set `A` of Lemma 6 every homeomorphism of
`Spl A` preserves the lift of every atomless `Λ`-invariant probability measure on `B`. The second
part of the file shows that the `Λ`-invariant probability measures on `B` lie in the segment between
`m false` and `m true`.
-/

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped NNReal ENNReal

namespace HomogeneousCompactTwoInvariantMeasures

namespace Spl

variable {A Q : Set B}

/-- The points of `Q` on the side of `z` converge to `z` when they approach `z.pt`. -/
lemma tendsto_lift (z : Spl A) : Tendsto (fun q : Q ↦ lift A q.1)
    (nbq Q z.pt ⊓ 𝓟 {q | q.1 ∈ z.side}) (𝓝 z) := by
  refine z.nhds_hasBasis.tendsto_right_iff.2 fun n _ ↦ ?_
  filter_upwards [mem_inf_of_left ((nbq_hasBasis z.pt).mem_of_mem (i := n) trivial),
    mem_inf_of_right (mem_principal_self _)] with q hq hq'
  exact Or.inr ⟨hq', hq.1⟩

lemma neBot_side (hQ : Dense Q) (z : Spl A) :
    (nbq Q z.pt ⊓ 𝓟 {q | q.1 ∈ z.side}).NeBot := by
  refine ((nbq_hasBasis z.pt).inf_principal _).neBot_iff.2 fun {n} _ ↦ ?_
  obtain ⟨q, hq, hqQ⟩ := hQ.inter_open_nonempty _
    (z.isSide.isOpen.inter (isClopen_cell n z.pt).isOpen) (z.isSide.nonempty n)
  refine ⟨⟨q, hqQ⟩, ⟨hq.2, ?_⟩, hq.1⟩
  intro h
  exact z.isSide.notMem ((show q = z.pt from h) ▸ hq.1)

lemma finite_fiber (x : B) : {z : Spl A | z.pt = x}.Finite := by
  refine Set.Finite.of_finite_image (f := Spl.sd) (toFinite _) fun z hz w hw h ↦ ?_
  exact Spl.ext ((show z.pt = x from hz).trans (show w.pt = x from hw).symm) h

/-- The map `δ` of a homeomorphism `h`: the projection of `h` on the points over `Q`. -/
def del (Q : Set B) (h : Spl A ≃ₜ Spl A) : Q → B := fun q ↦ (h (lift A q.1)).pt

lemma tendsto_del (h : Spl A ≃ₜ Spl A) (z : Spl A) :
    Tendsto (del Q h) (nbq Q z.pt ⊓ 𝓟 {q | q.1 ∈ z.side}) (𝓝 (h z).pt) :=
  ((continuous_pt.comp h.continuous).tendsto z).comp (tendsto_lift z)

/-- Step 1 of the proof of Proposition 7: over the points of `Dom δ` the homeomorphism `h` lies over
the map `limit δ`. -/
lemma pt_homeo (hQ : Dense Q) (h : Spl A ≃ₜ Spl A) (z : Spl A) (hz : z.pt ∈ Dom (del Q h)) :
    (h z).pt = limit (del Q h) z.pt := by
  have := neBot_side hQ z
  exact tendsto_nhds_unique (tendsto_del h z) ((tendsto_limit hz).mono_left inf_le_left)

/-- Step 1 of the proof of Proposition 7: the points outside `A` lie in `Dom δ`. -/
lemma mem_Dom_of_notMem (h : Spl A ≃ₜ Spl A) {x : B} (hx : x ∉ A) : x ∈ Dom (del Q h) := by
  refine ⟨_, (tendsto_del h (lift A x)).mono_left (le_inf le_rfl (le_principal_iff.2 ?_))⟩
  refine mem_of_superset ((nbq_hasBasis x).mem_of_mem (i := 0) trivial) fun q hq ↦ ?_
  change q.1 ∈ (lift A x).side
  rw [side, ite_eq_right (show (lift A x).pt ∉ A from hx)]
  exact hq.2

/-- Statement (6) of the written proof. -/
lemma limit_mem (hQ : Dense Q) (h : Spl A ≃ₜ Spl A) {x : B} (hx : x ∈ Dom (del Q h)) (hxA : x ∈ A) :
    limit (del Q h) x ∈ A := by
  by_contra hA
  have h1 : ∀ s, h ⟨x, s, fun h ↦ absurd hxA h⟩ = lift A (limit (del Q h) x) := by
    intro s
    have h2 := pt_homeo hQ h ⟨x, s, fun h ↦ absurd hxA h⟩ hx
    rw [← h2]
    exact eq_lift (h2 ▸ hA)
  have h3 := h.injective ((h1 true).trans (h1 false).symm)
  exact absurd (congrArg Spl.sd h3) (by simp)

/-- Statement (7) of the written proof, first part: the fibres of `limit δ` are finite. -/
lemma finite_limit_fiber (hQ : Dense Q) (h : Spl A ≃ₜ Spl A) (y : B) :
    {x ∈ Dom (del Q h) | limit (del Q h) x = y}.Finite := by
  refine Set.Finite.of_finite_image (f := fun x ↦ h (lift A x))
    ((finite_fiber (A := A) y).subset ?_) fun x _ x' _ h1 ↦ ?_
  · rintro _ ⟨x, ⟨hx, rfl⟩, rfl⟩
    exact pt_homeo hQ h (lift A x) hx
  · exact congrArg Spl.pt (h.injective h1)

/-- Statement (7) of the written proof, second part: if a fibre has two points, then it lies over a
point of `A`. -/
lemma mem_of_limit_eq (hQ : Dense Q) (h : Spl A ≃ₜ Spl A) {x x' : B} (hx : x ∈ Dom (del Q h))
    (hx' : x' ∈ Dom (del Q h)) (hne : x ≠ x') (heq : limit (del Q h) x = limit (del Q h) x') :
    limit (del Q h) x ∈ A := by
  by_contra hA
  have h1 : (h (lift A x)).pt = limit (del Q h) x := pt_homeo hQ h (lift A x) hx
  have h2 : (h (lift A x')).pt = limit (del Q h) x := (pt_homeo hQ h (lift A x') hx').trans heq.symm
  have h3 : h (lift A x) = h (lift A x') := by
    rw [eq_lift (h1 ▸ hA : (h (lift A x)).pt ∉ A), eq_lift (h2 ▸ hA : (h (lift A x')).pt ∉ A), h1,
      h2]
  exact hne (congrArg Spl.pt (h.injective h3))

/-- **Proposition 7.** Let `A` have the properties of Lemma 6. Then every homeomorphism of `Spl A`
preserves the lift `ν` of an atomless `Λ`-invariant probability measure `μ` on `B`. -/
theorem map_homeo (hQ : Dense Q) (hA1 : ∀ E ⊆ A, MeasurableSet E → E.Countable)
    (hA2 : ∀ δ : Q → B, ¬ (Mov δ).Countable → (∀ y, {x ∈ Dom δ | limit δ x = y}.Countable) →
      ∃ a ∈ A ∩ Mov δ, limit δ a ∉ A)
    {μ : Measure B} [IsProbabilityMeasure μ] (h0 : ∀ x, μ {x} = 0)
    (hμ : ∀ g ∈ Lam, μ.map g = μ) {ν : Measure (Spl A)} [ν.Regular]
    (hν : ∀ V, IsClopen V → ν V = μ (pt '' V)) (h : Spl A ≃ₜ Spl A) : ν.map h = ν := by
  set δ := del Q h with hδ
  have hfib := finite_limit_fiber hQ h
  -- Step 2: `limit δ` agrees with elements of `Λ` outside a countable set
  have hMov : (Mov δ).Countable := by
    by_contra hc
    obtain ⟨x, ⟨hxA, hx⟩, hx'⟩ := hA2 δ hc fun y ↦ (hfib y).countable
    exact hx' (limit_mem hQ h hx.1 hxA)
  have hDom : (Dom δ)ᶜ.Countable := hA1 _ (fun x hx ↦ not_not.1 fun hxA ↦
    hx (mem_Dom_of_notMem h hxA)) (measurableSet_Dom hQ δ).compl
  obtain ⟨g, hg⟩ := exists_surjective_nat Lam
  let E : ℕ → Set B := fun n ↦ {x ∈ Dom δ | limit δ x = (g n).1 x}
  have hE : ∀ n, MeasurableSet (E n) := fun n ↦ measurableSet_agree hQ δ (g n).1.continuous
  have hP : ∀ n, disjointed E n ⊆ E n := disjointed_subset E
  have hcov : μ (⋃ n, disjointed E n)ᶜ = 0 := by
    rw [iUnion_disjointed]
    refine null_of_countable h0 ((hDom.union hMov).mono fun x hx ↦ ?_)
    by_cases hxD : x ∈ Dom δ
    · refine Or.inr ⟨hxD, fun k hk h1 ↦ hx ?_⟩
      obtain ⟨n, hn⟩ := hg ⟨k, hk⟩
      refine mem_iUnion.2 ⟨n, hxD, ?_⟩
      rw [hn]
      exact h1
    · exact Or.inl hxD
  have hpre : ∀ S, MeasurableSet S → μ (limit δ ⁻¹' S) = μ S := fun S hS ↦ by
    refine measure_preimage_eq_of_pieces (limit δ) (disjointed E)
      (fun n ↦ (g n).1.toMeasurableEquiv) (fun n ↦ MeasurableSet.disjointed hE n) hcov
      (fun n ↦ hμ _ (g n).2) (fun n x hx ↦ (hP n hx).2) (fun i j hij ↦ ?_) hS
    refine null_of_countable h0 (hA1 _ ?_ ?_)
    · rintro _ ⟨⟨x, hx, rfl⟩, ⟨x', hx', h1⟩⟩
      have h2 : limit δ x = (g i).1 x := (hP i hx).2
      have h3 : limit δ x' = (g j).1 x' := (hP j hx').2
      have h4 : (g j).1 x' = (g i).1 x := h1
      change (g i).1 x ∈ A
      rw [← h2]
      refine mem_of_limit_eq hQ h (hP i hx).1 (hP j hx').1 ?_ (by rw [← hδ, h2, h3, h4])
      rintro rfl
      exact disjoint_left.1 (disjoint_disjointed E hij) hx hx'
    · exact ((g i).1.toMeasurableEquiv.measurableSet_image.2 (MeasurableSet.disjointed hE i)).inter
        ((g j).1.toMeasurableEquiv.measurableSet_image.2 (MeasurableSet.disjointed hE j))
  -- Step 3: back to `Spl A`
  have := Measure.Regular.map (μ := ν) h
  refine ext_of_clopen fun V hV ↦ ?_
  rw [Measure.map_apply h.continuous.measurable hV.isOpen.measurableSet,
    hν _ (hV.preimage h.continuous), hν V hV,
    ← hpre _ (isClosed_image_pt hV.isClosed).measurableSet]
  have hZ : ((Dom δ)ᶜ ∪ ⋃ y ∈ cut V, {x ∈ Dom δ | limit δ x = y}).Countable :=
    hDom.union ((finite_cut hV).countable.biUnion fun y _ ↦ (hfib y).countable)
  refine measure_congr (eventuallyEqSet_iff.2 (measure_mono_null (fun x hx ↦ ?_)
    (null_of_countable h0 hZ)))
  by_contra hxZ
  rw [mem_union, not_or, notMem_compl_iff] at hxZ
  obtain ⟨hxD, hxZ⟩ := hxZ
  have hxc : limit δ x ∉ cut V := fun hc ↦ hxZ (mem_iUnion₂.2 ⟨_, hc, hxD, rfl⟩)
  refine hx ⟨?_, fun h1 ↦ ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨h z, hz, pt_homeo hQ h z hxD⟩
  · refine ⟨lift A x, ?_, rfl⟩
    by_contra h2
    exact hxc ⟨h1, h (lift A x), h2, pt_homeo hQ h (lift A x) hxD⟩

end Spl

/-! ### The invariant measures on `B` -/

lemma exists_ty (n : ℕ) (s : Bool) : ∃ x, ty n x = s := by
  cases n with
  | zero =>
    cases s
    · exact ⟨0, rfl⟩
    · refine ⟨Function.update 0 0 (1 : Fin 2), ?_⟩
      have h : (Function.update 0 0 (1 : Fin 2) : B) 0 = (1 : Fin 2) :=
        Function.update_self (0 : ℕ) (1 : Fin 2) (0 : B)
      rw [ty, h]
      rfl
  | succ n =>
    obtain ⟨z, -, hz⟩ := exists_subcell n 0 s
    exact ⟨z, hz⟩

/-- The `Λ`-invariant probability measures on `B` lie in the segment between the two measures. -/
theorem exists_combination {μ : Measure B} [IsProbabilityMeasure μ]
    (hμ : ∀ g ∈ Lam, μ.map g = μ) :
    ∃ p q : ℝ≥0, p + q = 1 ∧ μ = p • m false + q • m true := by
  choose x hx using exists_ty
  let α : ℕ → Bool → ℝ := fun n s ↦ μ.real (cell n (x n s))
  have hα : ∀ n y, μ.real (cell n y) = α n (ty n y) := by
    intro n y
    obtain ⟨g, hg, h1⟩ := exists_map_cell (hx n (ty n y))
    have h2 : g ⁻¹' cell n y = cell n (x n (ty n y)) := by
      ext z
      exact h1 z
    change _ = μ.real (cell n (x n (ty n y)))
    rw [← h2, ← map_measureReal_apply g.continuous.measurable (measurableSet_cell n y), hμ g hg]
  have hrec : IsRec α := by
    intro n s
    have h1 := measureReal_eq_tot (hα (n + 1)) ((sat_cell n (x n s)).mono n.le_succ)
    rw [tot_subcells _ (sat_cell n (x n s)), tot_cell, hx] at h1
    exact h1
  have h0 : α 0 false + α 0 true = 1 := by
    rw [← tot_zero_univ, ← measureReal_eq_tot (hα 0) (fun _ _ ↦ subset_univ _)]
    exact probReal_univ
  set s₀ := α 0 false - α 0 true with hs₀
  have hsum : ∀ n, α n false + α n true = 2 * l n := by
    intro n
    induction n with
    | zero => rw [h0]; norm_num [l]
    | succ n ih =>
      have h1 := hrec n false
      have h2 := hrec n true
      simp only [Bool.not_false, Bool.not_true] at h1 h2
      have h3 : ((K n : ℝ) + 1) * (α (n + 1) false + α (n + 1) true) =
          (K n + 1) * (2 * l (n + 1)) := by
        have := l_succ n
        linarith
      exact mul_left_cancel₀ (by positivity) h3
  have hdiff : ∀ n, α n false - α n true = 2 * s₀ * e n := by
    intro n
    induction n with
    | zero => rw [e, hs₀]; ring
    | succ n ih =>
      have h1 := hrec n false
      have h2 := hrec n true
      simp only [Bool.not_false, Bool.not_true] at h1 h2
      have h3 : ((K n : ℝ) - 1) * (α (n + 1) false - α (n + 1) true) =
          (K n - 1) * (2 * s₀ * e (n + 1)) := by
        rw [e_succ] at ih
        linarith
      exact mul_left_cancel₀ (by linarith [four_le_K' n]) h3
  have hnn : ∀ n s, 0 ≤ α n s := fun _ _ ↦ measureReal_nonneg
  have hle : ∀ n, |s₀| ≤ r n := by
    intro n
    have h1 := hsum n
    have h2 := hdiff n
    have h3 := hnn n false
    have h4 := hnn n true
    rw [r, abs_le, neg_le, le_div_iff₀ (e_pos n), le_div_iff₀ (e_pos n)]
    constructor <;> linarith
  have hθ : |s₀| ≤ theta := le_ciInf hle
  obtain ⟨hθ1, hθ2⟩ := abs_le.1 hθ
  have hpos := theta_pos
  have hp : 0 ≤ (theta + s₀) / (2 * theta) := div_nonneg (by linarith) (by linarith)
  have hq : 0 ≤ (theta - s₀) / (2 * theta) := div_nonneg (by linarith) (by linarith)
  obtain ⟨p, hp'⟩ : ∃ p : ℝ≥0, (p : ℝ) = (theta + s₀) / (2 * theta) := ⟨⟨_, hp⟩, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q : ℝ≥0, (q : ℝ) = (theta - s₀) / (2 * theta) := ⟨⟨_, hq⟩, rfl⟩
  refine ⟨p, q, ?_, ?_⟩
  · refine NNReal.eq ?_
    rw [NNReal.coe_add, NNReal.coe_one, hp', hq']
    field_simp
    ring
  · refine ext_of_cell 0 (c := α) (fun n _ y ↦ hα n y) fun n _ y ↦ ?_
    rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply, m_cell,
      m_cell, hp', hq']
    have h1 := hsum n
    have h2 := hdiff n
    cases ty n y
    · have h3 : α n false = l n + s₀ * e n := by linarith
      rw [h3]
      simp only [val, a, b, ite_true, Bool.false_eq_true, ite_false]
      field_simp
      ring
    · have h3 : α n true = l n - s₀ * e n := by linarith
      rw [h3]
      simp only [val, a, b, ite_true, Bool.true_eq_false, ite_false]
      field_simp
      ring

end HomogeneousCompactTwoInvariantMeasures
