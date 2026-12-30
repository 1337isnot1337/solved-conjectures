import Conjectures.PeriodicDecompositionAbelianGroups.Characters
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Compact open subgroups or a real direction

A locally compact abelian group has a compact open subgroup, or a closed subgroup `P` with a
continuous homomorphism onto the real line that has compact preimages of compact sets.
-/

open Filter Topology Set Pointwise

namespace PeriodicDecompositionAbelianGroups

universe u

variable {A : Type u} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

omit [IsTopologicalAddGroup A] in
/-- A homomorphism onto `ℝ` with compact preimages of bounded closed sets is a proper map. -/
lemma isProperMap_real {χ : A →+ ℝ} (hχ : Continuous χ) (hK : ∀ R : ℝ, IsCompact {x | |χ x| ≤ R}) :
    IsProperMap χ := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨hχ, fun K hKc => ?_⟩
  obtain ⟨R, hR⟩ := hKc.isBounded.exists_norm_le
  exact (hK R).of_isClosed_subset (hKc.isClosed.preimage hχ) fun x hx => hR _ hx

omit [IsTopologicalAddGroup A] in
lemma isQuotientMap_real {χ : A →+ ℝ} (hχ : Continuous χ) (hs : Function.Surjective χ)
    (hK : ∀ R : ℝ, IsCompact {x | |χ x| ≤ R}) : IsQuotientMap χ :=
  (isProperMap_real hχ hK).isClosedMap.isQuotientMap hχ hs

/-- Elements close to `0` with a small positive value of `χ`. -/
lemma exists_small {χ : A →+ ℝ} (hχ : Continuous χ) (hs : Function.Surjective χ)
    (hK : ∀ R : ℝ, IsCompact {x | |χ x| ≤ R}) {V : Set A} (hV : V ∈ 𝓝 0) :
    ∃ x ∈ V, 0 < χ x ∧ χ x < 1 := by
  have ho : IsOpenMap χ :=
    (AddMonoidHom.isOpenQuotientMap_of_isQuotientMap (isQuotientMap_real hχ hs hK)).isOpenMap
  have h1 : χ '' V ∈ 𝓝 (0 : ℝ) := by simpa using ho.image_mem_nhds hV
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
  obtain ⟨x, hx, hx'⟩ := h2 (show min (ε / 2) (1 / 2) ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact (min_le_left _ _).trans_lt (by linarith))
  refine ⟨x, hx, ?_, ?_⟩
  · rw [hx']; positivity
  · rw [hx']; exact (min_le_right _ _).trans_lt (by norm_num)

/-- A compact abelian torsion group has bounded exponent. -/
lemma exists_exponent [CompactSpace A] [T2Space A] (h : ∀ x : A, IsOfFinAddOrder x) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : A, N • x = 0 := by
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed (X := A)
    (f := fun n : ℕ => {x : A | (n + 1) • x = 0})
    (fun n => isClosed_eq (continuous_nsmul _) continuous_const)
    (eq_univ_of_forall fun x => by
      obtain ⟨n, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (h x)
      exact mem_iUnion.2 ⟨n - 1, by rw [mem_ofPred_eq, Nat.sub_add_cancel hn]; exact hx⟩)
  obtain ⟨x, hx⟩ := hn
  let U : AddSubgroup A := (nsmulAddMonoidHom (α := A) (n + 1)).ker
  have hU : IsOpen (U : Set A) :=
    AddSubgroup.isOpen_of_mem_nhds U (g := x) (mem_interior_iff_mem_nhds.1 hx)
  have : Finite (A ⧸ U) := AddSubgroup.quotient_finite_of_isOpen U hU
  refine ⟨(n + 1) * Nat.card (A ⧸ U), Nat.mul_pos (Nat.succ_pos n) Nat.card_pos, fun x => ?_⟩
  have h1 : Nat.card (A ⧸ U) • (QuotientAddGroup.mk x : A ⧸ U) = 0 := card_nsmul_eq_zero'
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h1
  rw [mul_nsmul']; exact h1

/-- If the kernel of the quotient map `χ : P → T` is killed by `N`, then multiplication by `N`
factors through `χ`. -/
lemma exists_section {P T : Type*} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [AddCommGroup T] [TopologicalSpace T] {χ : P →+ T} (hq : IsQuotientMap χ) {N : ℕ}
    (hN : ∀ x, χ x = 0 → N • x = 0) : ∃ φ : T →+ P, Continuous φ ∧ ∀ x, φ (χ x) = N • x := by
  let s := Function.surjInv hq.surjective
  have hs : ∀ t, χ (s t) = t := Function.surjInv_eq hq.surjective
  have key : ∀ x y, χ x = χ y → N • x = N • y := fun x y h => by
    rw [← sub_eq_zero, ← nsmul_sub]; exact hN _ (by rw [map_sub, h, sub_self])
  let φ : T →+ P := AddMonoidHom.mk' (fun t => N • s t) fun t u => by
    rw [← nsmul_add]; exact key _ _ (by rw [map_add, hs, hs, hs])
  have hφ : ∀ x, φ (χ x) = N • x := fun x => key _ _ (hs _)
  refine ⟨φ, hq.continuous_iff.2 ?_, hφ⟩
  rw [show φ ∘ χ = fun x => N • x from funext hφ]
  exact continuous_nsmul N

variable [LocallyCompactSpace A] [T2Space A]

/-- A locally compact abelian group has a compact open subgroup, or it has a closed subgroup with a
continuous proper homomorphism onto the real line. -/
theorem compact_open_or_real : (∃ U : AddSubgroup A, IsOpen (U : Set A) ∧ IsCompact (U : Set A)) ∨
    ∃ (P : AddSubgroup A) (χ : P →+ ℝ), IsClosed (P : Set A) ∧ Continuous χ ∧
      Function.Surjective χ ∧ ∀ R : ℝ, IsCompact {x | |χ x| ≤ R} := by
  classical
  obtain ⟨U, hU, -, K, hK, hgen⟩ := exists_open_cg (A := A) isCompact_empty
  have hUe := hU.isOpenEmbedding_subtypeVal
  have hUc := (U.isClosed_of_isOpen hU).isClosedEmbedding_subtypeVal
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  obtain ⟨S, X, hX, hXK⟩ := exists_proper_real hK hgen
  by_cases hd : ∃ r > 0, ∀ x, ‖X x‖ < r → X x = 0
  · left
    obtain ⟨r, hr, hd⟩ := hd
    refine ⟨X.ker.map U.subtype, ?_, ?_⟩
    · have h1 : (X.ker : Set U) = {x | ‖X x‖ < r} := by
        ext x; exact ⟨fun h => by
          have : X x = 0 := h
          simp [this, hr], hd x⟩
      rw [AddSubgroup.coe_map]
      refine hUe.isOpenMap _ ?_
      rw [h1]; exact isOpen_lt hX.norm continuous_const
    · have h1 : (X.ker : Set U) = {x | ‖X x‖ ≤ 0} := by
        ext x; exact (norm_le_zero_iff (a := X x)).symm
      rw [AddSubgroup.coe_map, h1]
      exact (hXK 0).image continuous_subtype_val
  · right
    push Not at hd
    -- the image of `X` is closed
    have hcl : ∀ y ∈ closure (range X), y ∈ range X := by
      intro y hy
      have h1 : IsClosed (X '' {x | ‖X x‖ ≤ ‖y‖ + 1}) := ((hXK _).image hX).isClosed
      refine image_subset_range X {x | ‖X x‖ ≤ ‖y‖ + 1} (h1.closure_subset_iff.2 subset_rfl ?_)
      refine mem_closure_iff_nhds.2 fun V hV => ?_
      have h2 : {z : S → ℝ | ‖z‖ < ‖y‖ + 1} ∈ 𝓝 y :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
      obtain ⟨_, ⟨hz, hz'⟩, x, rfl⟩ := mem_closure_iff_nhds.1 hy _ (inter_mem hV h2)
      exact ⟨_, hz, x, show ‖X x‖ ≤ ‖y‖ + 1 from le_of_lt hz', rfl⟩
    -- a direction in the image
    choose x hx hx0 using fun n : ℕ => hd (1 / ((n : ℝ) + 1)) (by positivity)
    have hpos : ∀ n, 0 < ‖X (x n)‖ := fun n => norm_pos_iff.2 (hx0 n)
    obtain ⟨v, hv, ψ, hψ, hψv⟩ := (isCompact_sphere (0 : S → ℝ) 1).tendsto_subseq
      (x := fun n => ‖X (x n)‖⁻¹ • X (x n)) (fun n => by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos n).ne'])
    have hv1 : ‖v‖ = 1 := by simpa using hv
    have hline : ∀ t : ℝ, t • v ∈ range X := by
      intro t
      refine hcl _ (mem_closure_of_tendsto (f := fun n =>
        X (⌊t / ‖X (x (ψ n))‖⌋ • x (ψ n))) (b := atTop) ?_ (Eventually.of_forall fun n => ⟨_, rfl⟩))
      have hx1 : Tendsto (fun n => ‖X (x (ψ n))‖) atTop (𝓝 0) :=
        squeeze_zero (fun n => norm_nonneg _) (fun n => (hx (ψ n)).le)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
      have h1 : Tendsto (fun n => t • (‖X (x (ψ n))‖⁻¹ • X (x (ψ n)))) atTop (𝓝 (t • v)) :=
        hψv.const_smul t
      have h2 : Tendsto (fun n => X (⌊t / ‖X (x (ψ n))‖⌋ • x (ψ n)) -
          t • (‖X (x (ψ n))‖⁻¹ • X (x (ψ n)))) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n => ?_) hx1
        have h3 : X (⌊t / ‖X (x (ψ n))‖⌋ • x (ψ n)) - t • (‖X (x (ψ n))‖⁻¹ • X (x (ψ n))) =
            ((⌊t / ‖X (x (ψ n))‖⌋ : ℝ) - t / ‖X (x (ψ n))‖) • X (x (ψ n)) := by
          rw [map_zsmul, sub_smul, smul_smul, div_eq_mul_inv, Int.cast_smul_eq_zsmul]
        rw [h3, norm_smul]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        rw [Real.norm_eq_abs, abs_sub_comm, Int.self_sub_floor, Int.abs_fract]
        exact (Int.fract_lt_one _).le
      simpa using h2.add h1
    obtain ⟨s, hs⟩ : ∃ s, v s ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have : v = 0 := funext hcon
      rw [this, norm_zero] at hv1; exact zero_ne_one hv1
    let P' : AddSubgroup U := (Submodule.span ℝ {v}).toAddSubgroup.comap X
    have hP'cl : IsClosed (P' : Set U) :=
      (Submodule.closed_of_finiteDimensional (Submodule.span ℝ {v})).preimage hX
    let P : AddSubgroup A := P'.map U.subtype
    have hPU : ∀ x : P, (x : A) ∈ U := by rintro ⟨_, y, _, rfl⟩; exact y.2
    have hPP : ∀ x : P, (⟨x, hPU x⟩ : U) ∈ P' := by rintro ⟨_, y, hy, rfl⟩; exact hy
    let χ : P →+ ℝ := AddMonoidHom.mk' (fun x => X ⟨x, hPU x⟩ s / v s) fun x y => by
      rw [← add_div, ← Pi.add_apply, ← map_add]; rfl
    have hχv : ∀ x : P, X ⟨x, hPU x⟩ = χ x • v := fun x => by
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (hPP x)
      have : χ x = t := by
        show X ⟨x, hPU x⟩ s / v s = t
        rw [← ht, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hs]
      rw [this, ht]
    have hχ : Continuous χ := by
      have h1 : Continuous fun x : P => X ⟨x, hPU x⟩ :=
        hX.comp (continuous_subtype_val.subtype_mk _)
      exact ((continuous_apply s).comp h1).div_const _
    refine ⟨P, χ, ?_, hχ, fun t => ?_, fun R => ?_⟩
    · rw [AddSubgroup.coe_map]; exact hUc.isClosedMap _ hP'cl
    · obtain ⟨y, hy⟩ := hline t
      let p : P := ⟨y, y, show X y ∈ _ from hy ▸ Submodule.smul_mem _ t
        (Submodule.mem_span_singleton_self v), rfl⟩
      refine ⟨p, ?_⟩
      show X ⟨p, hPU p⟩ s / v s = t
      have : X ⟨p, hPU p⟩ = t • v := hy
      rw [this, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hs]
    · refine Topology.IsInducing.subtypeVal.isCompact_iff.2 ?_
      have h1 : IsCompact ((P' : Set U) ∩ {x | ‖X x‖ ≤ R}) := (hXK R).inter_left hP'cl
      have h2 : (Subtype.val '' {x : P | |χ x| ≤ R}) =
          Subtype.val '' ((P' : Set U) ∩ {x | ‖X x‖ ≤ R}) := by
        ext a
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨⟨x, hPU x⟩, ⟨hPP x, ?_⟩, rfl⟩
          rw [mem_ofPred_eq, hχv, norm_smul, hv1, mul_one]; exact hx
        · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
          let p : P := ⟨y, y, hy, rfl⟩
          refine ⟨p, ?_, rfl⟩
          have h3 := hχv p
          have h4 : ‖X y‖ = |χ p| := by
            show ‖X ⟨p, hPU p⟩‖ = _
            rw [h3, norm_smul, hv1, mul_one]; rfl
          rw [mem_ofPred_eq, ← h4]; exact hy'
      exact (congrArg IsCompact h2).mpr (h1.image continuous_subtype_val)

end PeriodicDecompositionAbelianGroups
