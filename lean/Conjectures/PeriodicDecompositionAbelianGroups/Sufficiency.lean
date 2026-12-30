import Conjectures.PeriodicDecompositionAbelianGroups.Envelope
import Conjectures.PeriodicDecompositionAbelianGroups.Glue
import Conjectures.PeriodicDecompositionAbelianGroups.Necessity
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Lemma 4, Lemma 5 and Theorem 2

If the closure `H` of `ℤ a + ℤ b` is compact, discrete or open, then the solutions of `Δ_a Δ_b f = 0`
have decompositions (`lemma4`). Each of the conditions (a), (b) and (c) implies that `H` is compact,
discrete or open for all `a` and `b` (`lemma5`). With the necessity part this gives Theorem 2.
-/

open Filter Topology Set

namespace PeriodicDecompositionAbelianGroups

universe u

variable {A : Type u} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

/-- Part (iv) of Lemma 4: the closure of `ℤ a + ℤ b` is open. -/
theorem dec_two_of_open {a b : A}
    (ho : IsOpen ((AddSubgroup.closure {a, b}).topologicalClosure : Set A)) {f : A → ℝ} (hf : BC f)
    (hd : diffs [a, b] f = 0) : Dec [a, b] f := by
  have h1 : Per a (f - av b f) := per_iff.2 (diffs_sub_av (l := [a]) hf.2
    ((diffs_perm (List.Perm.swap a b []) f).trans hd))
  have h2 : ∀ x, (f - av b f) (x + b) = (f - av b f) x + fwdDiff b f x := fun x => by
    simp only [Pi.sub_apply, fwdDiff, av_per b hf.2 x]; ring
  obtain ⟨h3, h4, h5⟩ := up_solution (hf.2.sub (av_bdd b hf.2)) h1 (hf.fwdDiff b).1 h2 ho
  refine ⟨_, h3, h4, _, hf.sub h3, fun x => ?_, sub_self _⟩
  simp only [Pi.sub_apply, h5 x, fwdDiff]; ring

lemma compactElt_of_mem {K : AddSubgroup A} (hK : IsCompact (K : Set A)) [T2Space A] {a : A}
    (ha : a ∈ K) : CompactElt a :=
  hK.of_isClosed_subset (AddSubgroup.isClosed_topologicalClosure _)
    (AddSubgroup.topologicalClosure_minimal _ (AddSubgroup.zmultiples_le_of_mem ha) hK.isClosed)

/-- **Lemma 4.** Let `H` be the closure of `ℤ a + ℤ b`. If `H` is compact, discrete or open, then
each `f` in `BC(A)` with `Δ_a Δ_b f = 0` is a sum of an `a`-periodic and a `b`-periodic function in
`BC(A)`. -/
theorem lemma4 [LocallyCompactSpace A] [T2Space A] {a b : A}
    (h : IsCompact ((AddSubgroup.closure {a, b}).topologicalClosure : Set A) ∨
      DiscreteTopology (AddSubgroup.closure {a, b}).topologicalClosure ∨
      IsOpen ((AddSubgroup.closure {a, b}).topologicalClosure : Set A))
    {f : A → ℝ} (hf : BC f) (hd : fwdDiff a (fwdDiff b f) = 0) :
    ∃ g₁ g₂ : A → ℝ, BC g₁ ∧ BC g₂ ∧ Per a g₁ ∧ Per b g₂ ∧ f = g₁ + g₂ := by
  have hle := AddSubgroup.le_topologicalClosure (AddSubgroup.closure {a, b})
  have key : Dec [a, b] f := by
    rcases h with h | h | h
    · refine dec_of_compactElt (fun x hx => compactElt_of_mem h (hle (AddSubgroup.subset_closure ?_)))
        hf hd
      simpa using hx
    · have h1 : {x | x ∈ [a, b]} = {a, b} := by ext x; simp
      refine dec_of_discrete ?_ hf hd
      rw [h1]
      exact DiscreteTopology.of_continuous_injective (continuous_inclusion hle)
        (AddSubgroup.inclusion_injective hle)
    · exact dec_two_of_open h hf hd
  obtain ⟨g, hg, hga, g', hg', hgb, h2⟩ := key
  have h3 : f - g - g' = 0 := h2
  exact ⟨g, g', hg, hg', hga, hgb, by rw [sub_sub, sub_eq_zero] at h3; exact h3⟩

/-- Every closed subgroup is discrete or open. -/
def ClosedDich (B : Type*) [AddCommGroup B] [TopologicalSpace B] : Prop :=
  ∀ L : AddSubgroup B, IsClosed (L : Set B) → DiscreteTopology L ∨ IsOpen (L : Set B)

lemma closedDich_real : ClosedDich ℝ := by
  intro L hL
  rcases AddSubgroup.dense_or_isCyclic L with h | h
  · right
    rw [← hL.closure_eq, h.closure_eq]; exact isOpen_univ
  · left
    obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top _).1 h
    rw [← hg]; infer_instance

lemma closedDich_circle : ClosedDich UnitAddCircle := by
  intro L hL
  by_cases h : Dense (L : Set UnitAddCircle)
  · right
    rw [← hL.closure_eq, h.closure_eq]; exact isOpen_univ
  · left
    rw [AddCircle.dense_addSubgroup_iff_ne_zmultiples] at h
    push Not at h
    obtain ⟨a, ha, rfl⟩ := h
    have : Finite (AddSubgroup.zmultiples a) :=
      finite_zmultiples.2 (addOrderOf_pos_iff.1 (Nat.pos_of_ne_zero ha))
    infer_instance

lemma closedDich_padic (p : ℕ) [Fact p.Prime] : ClosedDich ℤ_[p] := by
  intro L hL
  by_cases h : ∃ x ∈ L, x ≠ 0
  · right
    obtain ⟨x, hx, hx0⟩ := h
    have h1 : ∀ z, x * z ∈ L := by
      have hcl : IsClosed {z | x * z ∈ L} := hL.preimage (by fun_prop)
      have h2 : range (Int.cast : ℤ → ℤ_[p]) ⊆ {z | x * z ∈ L} := by
        rintro _ ⟨n, rfl⟩
        show x * n ∈ L
        rw [mul_comm, ← zsmul_eq_mul]; exact zsmul_mem hx n
      intro z
      exact closure_minimal h2 hcl (PadicInt.denseRange_intCast z)
    refine AddSubgroup.isOpen_of_mem_nhds L (g := 0) ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℤ_[p]) (norm_pos_iff.2 hx0)] with y hy
    rw [mem_closedBall_zero_iff] at hy
    have hx' : (x : ℚ_[p]) ≠ 0 := fun h => hx0 (Subtype.ext h)
    have hz : ‖(y : ℚ_[p]) / x‖ ≤ 1 := by
      rw [norm_div]; exact div_le_one_of_le₀ hy (norm_nonneg _)
    have h3 : y = x * ⟨_, hz⟩ := Subtype.ext (by
      show (y : ℚ_[p]) = x * (y / x)
      rw [mul_div_cancel₀ _ hx'])
    rw [h3]; exact h1 _
  · left
    push Not at h
    have : L = ⊥ := (AddSubgroup.eq_bot_iff_forall _).2 h
    rw [this]; infer_instance

/-- The dichotomy passes from an open subgroup to the group. -/
lemma ClosedDich.of_openEmbedding {B : Type*} [AddCommGroup B] [TopologicalSpace B]
    (h : ClosedDich B) {φ : B →+ A} (hφ : IsOpenEmbedding φ) : ClosedDich A := by
  intro H hH
  rcases h (H.comap φ) (hH.preimage hφ.continuous) with h | h
  · left
    obtain ⟨O, hO, hOH⟩ := isOpen_induced_iff.1 (isOpen_discrete ({0} : Set (H.comap φ)))
    refine discreteTopology_of_isOpen_singleton_zero ?_
    refine isOpen_induced_iff.2 ⟨φ '' O, hφ.isOpenMap _ hO, ?_⟩
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨y, hy, rfl : φ y = x⟩
      have h1 : (⟨y, hx⟩ : H.comap φ) ∈ Subtype.val ⁻¹' O := hy
      rw [hOH] at h1
      have h2 : y = 0 := congrArg Subtype.val h1
      exact Subtype.ext (by show φ y = 0; rw [h2, map_zero])
    · intro h1
      have h2 : x = 0 := congrArg Subtype.val h1
      have h3 : (0 : H.comap φ) ∈ Subtype.val ⁻¹' O := by rw [hOH]; rfl
      exact ⟨0, h3, by rw [map_zero]; exact h2.symm⟩
  · right
    refine AddSubgroup.isOpen_of_mem_nhds H (g := 0) ?_
    have h1 : φ '' (H.comap φ) ∈ 𝓝 (0 : A) := (hφ.isOpenMap _ h).mem_nhds ⟨0, zero_mem _, map_zero φ⟩
    exact mem_of_superset h1 (image_subset_iff.2 fun x hx => hx)

lemma CondC.closedDich (h : CondC A) : ClosedDich A := by
  rcases h with h | h | ⟨p, hp, h⟩ <;> obtain ⟨φ, hφ⟩ := hasOpenCopy_iff.1 h
  · exact closedDich_real.of_openEmbedding hφ
  · exact closedDich_circle.of_openEmbedding hφ
  · exact (closedDich_padic p).of_openEmbedding hφ

/-- In case (b) finitely generated subgroups are discrete. -/
lemma CondB.discrete [T2Space A] (h : CondB A) {s : Set A} (hs : s.Finite) :
    DiscreteTopology (AddSubgroup.closure s) := by
  obtain ⟨U, hU, -, htor⟩ := h
  let L := AddSubgroup.closure s
  have hfg : Module.Finite ℤ L := by
    have := hs.to_subtype
    exact Module.Finite.iff_addGroup_fg.2 (AddGroup.closure_finite_fg s)
  let M : AddSubgroup L := U.comap L.subtype
  have hMf : Finite (AddSubgroup.toIntSubmodule M) := by
    refine Module.finite_of_fg_torsion _ fun x => ?_
    obtain ⟨n, hn, h1⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (htor _ x.2)
    refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩, ?_⟩
    refine Subtype.ext (Subtype.ext ?_)
    show (n : ℤ) • (((x : AddSubgroup.toIntSubmodule M) : L) : A) = 0
    rw [natCast_zsmul]; exact h1
  have hMf' : (M : Set L).Finite := hMf
  have hMo : IsOpen (M : Set L) := hU.preimage continuous_subtype_val
  refine discreteTopology_of_isOpen_singleton_zero ?_
  have h1 : ({0} : Set L) = (M : Set L) \ ((M : Set L) \ {0}) := by
    rw [Set.sdiff_sdiff_right_self]
    exact (inter_eq_right.2 (singleton_subset_iff.2 (zero_mem M))).symm
  rw [h1]
  exact hMo.sdiff (hMf'.subset sdiff_subset).isClosed

/-- **Lemma 5.** If one of the conditions (a), (b) and (c) holds, then for all `a` and `b` the closure
of `ℤ a + ℤ b` is compact, discrete or open. -/
theorem lemma5 [T2Space A] (h : CondA A ∨ CondB A ∨ CondC A) (a b : A) :
    IsCompact ((AddSubgroup.closure {a, b}).topologicalClosure : Set A) ∨
      DiscreteTopology (AddSubgroup.closure {a, b}).topologicalClosure ∨
      IsOpen ((AddSubgroup.closure {a, b}).topologicalClosure : Set A) := by
  rcases h with h | h | h
  · left
    have h1 := isCompact_sup (J := (AddSubgroup.zmultiples a).topologicalClosure)
      (K := (AddSubgroup.zmultiples b).topologicalClosure) (h a) (h b)
    refine h1.of_isClosed_subset (AddSubgroup.isClosed_topologicalClosure _)
      (AddSubgroup.topologicalClosure_minimal _ ((AddSubgroup.closure_le _).2 ?_) h1.isClosed)
    rintro x (rfl | rfl)
    · exact AddSubgroup.mem_sup_left (AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples _))
    · exact AddSubgroup.mem_sup_right (AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples _))
  · right; left
    have h1 := h.discrete (s := {a, b}) (by simp)
    have h2 : IsClosed (AddSubgroup.closure {a, b} : Set A) := AddSubgroup.isClosed_of_discreteTopology
    have h3 : (AddSubgroup.closure {a, b}).topologicalClosure = AddSubgroup.closure {a, b} :=
      SetLike.coe_injective h2.closure_eq
    rw [h3]; exact h1
  · right
    exact h.closedDich _ (AddSubgroup.isClosed_topologicalClosure _)

/-- **Theorem 2, sufficiency.** -/
theorem sufficiency [LocallyCompactSpace A] [T2Space A] (h : CondA A ∨ CondB A ∨ CondC A) :
    DecompositionProperty 2 A := by
  refine decompositionProperty_of_dec fun l hl f hf hd => ?_
  match l, hl with
  | [a, b], _ =>
    obtain ⟨g₁, g₂, h1, h2, h3, h4, h5⟩ := lemma4 (lemma5 h a b) hf hd
    refine ⟨g₁, h1, h3, g₂, h2, h4, ?_⟩
    show f - g₁ - g₂ = 0
    rw [h5]; abel

/-- **Theorem 2.** For a locally compact abelian Hausdorff group `A` the space `BC(A)` has the
`2`-decomposition property if and only if (a) every element of `A` is compact, or (b) `A` has an open
subgroup that is a compact torsion group, or (c) `A` has an open subgroup isomorphic to `ℝ`, to `𝕋` or
to the `p`-adic integers for some prime `p`. -/
theorem theorem2 [LocallyCompactSpace A] [T2Space A] :
    DecompositionProperty 2 A ↔ CondA A ∨ CondB A ∨ CondC A := by
  refine ⟨fun h => ?_, sufficiency⟩
  by_contra hcon
  rw [not_or, not_or] at hcon
  obtain ⟨a, b, hab⟩ := necessity hcon.1 hcon.2.1 hcon.2.2
  exact hab.not_dec h

end PeriodicDecompositionAbelianGroups
