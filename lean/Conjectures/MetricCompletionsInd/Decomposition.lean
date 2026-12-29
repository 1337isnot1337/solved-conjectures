import Conjectures.WeakSelectionsMetrizable.Example
import Mathlib.Topology.InductiveDimension.Functions

/-!
# Decompositions into zero-dimensional subspaces

* `clopenSeparated_of_closed_cover`: a countable sum theorem in dimension zero;
* `exists_decomposition`: a separable metrizable space with `ind < n` is the union of `n`
  subspaces with a base of clopen sets;
* `hasSmallInductiveDimensionLT_of_decomposition`: the converse;
* `dimLE_of_decomposition`: a metrizable space that is the union of `n + 1` subspaces of covering
  dimension `0` has covering dimension at most `n`.
-/

open Set Topology WeakSelectionsMetrizable

namespace MetricCompletionsInd

universe u v

section Basic
variable {X : Type u} [TopologicalSpace X]

theorem zeroDim_of_inducing {Y : Type v} [TopologicalSpace Y] {f : Y → X} (hf : IsInducing f)
    (h : ZeroDim X) : ZeroDim Y :=
  (h.fine hf.continuous).zeroDim hf

/-- A second countable space with a base of clopen sets has a countable base of clopen sets. -/
theorem exists_clopen_seq [SecondCountableTopology X] (h : ZeroDim X) : ∃ C : ℕ → Set X,
    (∀ j, IsClopen (C j)) ∧ ∀ x O, IsOpen O → x ∈ O → ∃ j, x ∈ C j ∧ C j ⊆ O := by
  obtain ⟨v, hv, hvc, hb⟩ := TopologicalSpace.IsTopologicalBasis.exists_countable h
  obtain ⟨C, hC⟩ := (hvc.insert ∅).exists_eq_range (insert_nonempty _ _)
  refine ⟨C, fun j => ?_, fun x O hO hx => ?_⟩
  · have : C j ∈ insert ∅ v := hC ▸ mem_range_self j
    rcases this with e | h
    · rw [e]; exact isClopen_empty
    · exact hv h
  · obtain ⟨V, hV, hxV, hVO⟩ := hb.exists_subset_of_mem_open hx hO
    obtain ⟨j, rfl⟩ : V ∈ range C := hC ▸ mem_insert_of_mem _ hV
    exact ⟨j, hxV, hVO⟩

/-- A second countable metrizable space with a base of clopen sets is strongly zero-dimensional. -/
theorem clopenSeparated_of_zeroDim [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
    (h : ZeroDim X) : ClopenSeparated X := by
  classical
  obtain ⟨C, hcl, hb⟩ := exists_clopen_seq h
  refine covDim_eq_zero_iff_clopen.1 (covDim_eq_zero_of_partitions
    (D := fun _ => Bool) (fun j x => decide (x ∈ C j)) (fun j => ?_) fun x O hO hx => ?_)
  · refine continuous_discrete_rng.2 fun b => ?_
    cases b with
    | true => simpa [preimage] using (hcl j).isOpen
    | false => simpa [preimage, compl_def] using (hcl j).compl.isOpen
  · obtain ⟨j, hxV, hVO⟩ := hb x O hO hx
    refine ⟨j, fun y hy => hVO ?_⟩
    simpa [hxV] using hy

theorem exists_open_disjoint_closure [NormalSpace X] {A B : Set X} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : Disjoint A B) : ∃ G H, IsOpen G ∧ IsOpen H ∧ A ⊆ G ∧ B ⊆ H ∧
      Disjoint (closure G) (closure H) := by
  obtain ⟨G, hG, h1, h2⟩ := normal_exists_closure_subset hA hB.isOpen_compl hAB.subset_compl_right
  obtain ⟨H, hH, h3, h4⟩ := normal_exists_closure_subset hB isClosed_closure.isOpen_compl
    (subset_compl_comm.1 h2)
  exact ⟨G, H, hG, hH, h1, h3, (disjoint_compl_right.mono_right h4)⟩

/-- A countable sum theorem. The normal space `X` is covered by closed sets `C j`, and closed
sets inside `C j` that miss all `C i`, `i < j`, are strongly zero-dimensional. -/
theorem clopenSeparated_of_closed_cover [NormalSpace X] (C : ℕ → Set X) (hC : ∀ j, IsClosed (C j))
    (hcov : ⋃ j, C j = univ) (h : ∀ j, ∀ K : Set X, IsClosed K → K ⊆ C j →
      (∀ i < j, Disjoint K (C i)) → ClopenSeparated K) : ClopenSeparated X := by
  intro A B hA hB hAB
  let St := {p : Set X × Set X // IsOpen p.1 ∧ IsOpen p.2 ∧ Disjoint (closure p.1) (closure p.2)}
  have step : ∀ (j : ℕ) (p : St), ∃ q : St, (∀ i < j, C i ⊆ p.1.1 ∪ p.1.2) →
      p.1.1 ⊆ q.1.1 ∧ p.1.2 ⊆ q.1.2 ∧ C j ⊆ q.1.1 ∪ q.1.2 := by
    rintro j ⟨⟨G, H⟩, hG, hH, hGH⟩
    by_cases hp : ∀ i < j, C i ⊆ G ∪ H
    swap
    · exact ⟨⟨⟨G, H⟩, hG, hH, hGH⟩, fun h => absurd h hp⟩
    let K := C j \ (G ∪ H)
    have hK : IsClosed K := (hC j).sdiff (hG.union hH)
    obtain ⟨P, hP, h1, h2⟩ := h j K hK sdiff_subset
      (fun i hi => disjoint_left.2 fun x hx hx' => hx.2 (hp i hi hx'))
      (Subtype.val ⁻¹' closure G) (Subtype.val ⁻¹' closure H)
      (isClosed_closure.preimage continuous_subtype_val)
      (isClosed_closure.preimage continuous_subtype_val) (hGH.preimage _)
    have c1 : IsClosed (closure G ∪ Subtype.val '' P) :=
      isClosed_closure.union (hK.isClosedMap_subtype_val _ hP.isClosed)
    have c2 : IsClosed (closure H ∪ Subtype.val '' Pᶜ) :=
      isClosed_closure.union (hK.isClosedMap_subtype_val _ hP.compl.isClosed)
    obtain ⟨G', H', hG', hH', g1, g2, g3⟩ := exists_open_disjoint_closure c1 c2 (by
      rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      refine ⟨⟨hGH, ?_⟩, ?_, ?_⟩
      · exact disjoint_left.2 fun x hx ⟨y, hy, e⟩ => hy (h1 (by rw [mem_preimage, e]; exact hx))
      · exact disjoint_left.2 fun x ⟨y, hy, e⟩ hx =>
          h2.le_bot ⟨hy, by rw [mem_preimage, e]; exact hx⟩
      · exact (disjoint_image_iff Subtype.val_injective).2 disjoint_compl_right)
    refine ⟨⟨⟨G', H'⟩, hG', hH', g3⟩, fun _ => ⟨subset_closure.trans (subset_union_left.trans g1),
      subset_closure.trans (subset_union_left.trans g2), fun x hx => ?_⟩⟩
    by_cases hx' : x ∈ G ∪ H
    · exact hx'.imp (fun h => g1 (Or.inl (subset_closure h))) fun h => g2 (Or.inl (subset_closure h))
    · by_cases hxP : (⟨x, hx, hx'⟩ : K) ∈ P
      · exact Or.inl (g1 (Or.inr ⟨_, hxP, rfl⟩))
      · exact Or.inr (g2 (Or.inr ⟨_, hxP, rfl⟩))
  choose next hnext using step
  obtain ⟨G₀, H₀, hG₀, hH₀, a0, b0, d0⟩ := exists_open_disjoint_closure hA hB hAB
  let T : ℕ → St := fun j => Nat.rec ⟨(G₀, H₀), hG₀, hH₀, d0⟩ next j
  have hT : ∀ j, T (j + 1) = next j (T j) := fun j => rfl
  have hcv : ∀ j, ∀ i < j, C i ⊆ (T j).1.1 ∪ (T j).1.2 := by
    intro j
    induction j with
    | zero => exact fun i hi => absurd hi (Nat.not_lt_zero i)
    | succ j ih =>
      intro i hi
      obtain ⟨h1, h2, h3⟩ := hnext j (T j) ih
      rw [hT]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact (ih i hi).trans (union_subset_union h1 h2)
      · exact h3
  have hm1 : Monotone fun j => (T j).1.1 :=
    monotone_nat_of_le_succ fun j => (hnext j (T j) (hcv j)).1
  have hm2 : Monotone fun j => (T j).1.2 :=
    monotone_nat_of_le_succ fun j => (hnext j (T j) (hcv j)).2.1
  have hd : Disjoint (⋃ j, (T j).1.1) (⋃ j, (T j).1.2) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
    exact (T (max i j)).2.2.2.le_bot ⟨subset_closure (hm1 (le_max_left i j) hi),
      subset_closure (hm2 (le_max_right i j) hj)⟩
  have hc : (⋃ j, (T j).1.1) = (⋃ j, (T j).1.2)ᶜ := by
    refine subset_antisymm hd.subset_compl_right fun x hx => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ▸ mem_univ x)
    rcases hcv (i + 1) i (Nat.lt_succ_self i) hi with h | h
    · exact mem_iUnion.2 ⟨i + 1, h⟩
    · exact absurd (mem_iUnion.2 ⟨i + 1, h⟩) hx
  refine ⟨⋃ j, (T j).1.1, ⟨?_, isOpen_iUnion fun j => (T j).2.1⟩,
    a0.trans (subset_iUnion (fun j => (T j).1.1) 0),
    hd.mono_right (b0.trans (subset_iUnion (fun j => (T j).1.2) 0))⟩
  rw [hc]
  exact (isOpen_iUnion fun j => (T j).2.2.1).isClosed_compl

/-- Disjoint closed sets are separated by an open set whose boundary misses a given strongly
zero-dimensional subspace. -/
theorem exists_open_frontier_disjoint [TopologicalSpace.MetrizableSpace X] {Z : Set X}
    (hZ : ClopenSeparated Z) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) :
    ∃ G, IsOpen G ∧ A ⊆ G ∧ Disjoint G B ∧ Disjoint (frontier G) Z := by
  obtain ⟨V, V', hV, hV', hAV, hBV, hVV⟩ := exists_open_disjoint_closure hA hB hAB
  obtain ⟨P, hP, h1, h2⟩ := hZ (Subtype.val ⁻¹' closure V) (Subtype.val ⁻¹' closure V')
      (isClosed_closure.preimage continuous_subtype_val)
      (isClosed_closure.preimage continuous_subtype_val) (hVV.preimage _)
  have e1 : Disjoint (closure (Subtype.val '' P)) B := by
    refine disjoint_left.2 fun x hx hxB => ?_
    obtain ⟨_, hy, y, hyP, rfl⟩ := mem_closure_iff.1 hx V' hV' (hBV hxB)
    exact h2.le_bot ⟨hyP, subset_closure hy⟩
  have e2 : Disjoint A (closure (Subtype.val '' Pᶜ)) := by
    refine disjoint_left.2 fun x hxA hx => ?_
    obtain ⟨_, hy, y, hyP, rfl⟩ := mem_closure_iff.1 hx V hV (hAV hxA)
    exact hyP (h1 (subset_closure hy))
  obtain ⟨G, H, hG, hH, hAG, hBH, hGH⟩ : SeparatedNhds (A ∪ Subtype.val '' P)
      (B ∪ Subtype.val '' Pᶜ) := by
    refine separatedNhds_iff_disjoint.2 (completely_normal ?_ ?_)
    · rw [closure_union, hA.closure_eq, disjoint_union_left, disjoint_union_right,
        disjoint_union_right]
      exact ⟨⟨hAB, e2.mono_right subset_closure⟩, e1,
        disjoint_closure_val hP.compl.isOpen disjoint_compl_right⟩
    · rw [closure_union, hB.closure_eq, disjoint_union_left, disjoint_union_right,
        disjoint_union_right]
      exact ⟨⟨hAB, e2⟩, e1.mono_left subset_closure,
        (disjoint_closure_val hP.isOpen disjoint_compl_left).symm⟩
  refine ⟨G, hG, subset_union_left.trans hAG, hGH.mono_right (subset_union_left.trans hBH),
    disjoint_left.2 fun x hx hxZ => ?_⟩
  rw [hG.frontier_eq] at hx
  by_cases hxP : (⟨x, hxZ⟩ : Z) ∈ P
  · exact hx.2 (hAG (Or.inr ⟨_, hxP, rfl⟩))
  · have hxH : x ∈ H := hBH (Or.inr ⟨_, hxP, rfl⟩)
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx.1 H hH hxH
    exact hGH.le_bot ⟨hy', hy⟩

end Basic

/-- A second countable metrizable space with `ind < n` is the union of `n` subspaces with a base of
clopen sets. -/
theorem exists_decomposition (n : ℕ) : ∀ (X : Type u) [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X],
    HasSmallInductiveDimensionLT X n →
      ∃ Z : Fin n → Set X, ⋃ k, Z k = univ ∧ ∀ k, ZeroDim (Z k) := by
  induction n with
  | zero =>
    intro X _ _ _ h
    have := hasSmallInductiveDimensionLT_zero_iff.1 h
    exact ⟨fun _ => ∅, Subsingleton.elim _ _, fun k => k.elim0⟩
  | succ n ih =>
    intro X _ _ _ h
    cases h with
    | succ _ s hs hfr =>
    obtain ⟨v, hv, hvc, hb⟩ := TopologicalSpace.IsTopologicalBasis.exists_countable hs
    obtain ⟨b, hbr⟩ := (hvc.insert ∅).exists_eq_range (insert_nonempty _ _)
    have hbm : ∀ j, b j = ∅ ∨ b j ∈ v := fun j => by
      have : b j ∈ insert ∅ v := hbr ▸ mem_range_self j
      exact this
    have hbo : ∀ j, IsOpen (b j) := fun j => (hbm j).elim (fun e => e ▸ isOpen_empty) hb.isOpen
    have hbF : ∀ j, HasSmallInductiveDimensionLT (frontier (b j)) n := fun j =>
      (hbm j).elim (fun e => by
        have : IsEmpty (frontier (b j)) := by rw [e, frontier_empty]; infer_instance
        infer_instance) fun h => hfr _ (hv h)
    choose Z hZc hZ using fun j => ih (frontier (b j)) (hbF j)
    let F : ℕ → Set X := fun j => frontier (b j)
    let W : Fin n → Set X := fun k =>
      ⋃ j, {x | (∃ h : x ∈ F j, (⟨x, h⟩ : F j) ∈ Z j k) ∧ ∀ i < j, x ∉ F i}
    refine ⟨Fin.cons (⋃ j, F j)ᶜ W, ?_, Fin.cases ?_ fun k => ?_⟩
    · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      by_cases hx : ∃ j, x ∈ F j
      · classical
        have h1 := Nat.find_spec hx
        obtain ⟨k, hk⟩ := mem_iUnion.1 ((hZc (Nat.find hx)).symm ▸ mem_univ (⟨x, h1⟩ : F _))
        refine ⟨k.succ, ?_⟩
        rw [Fin.cons_succ]
        exact mem_iUnion.2 ⟨Nat.find hx, ⟨h1, hk⟩, fun i hi => Nat.find_min hx hi⟩
      · refine ⟨0, ?_⟩
        rw [Fin.cons_zero]
        exact fun h => hx (mem_iUnion.1 h)
    · rw [Fin.cons_zero]
      refine zeroDim_iff.2 fun x O hO hx => ?_
      obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
      obtain ⟨V, hV, hxV, hVO⟩ := hb.exists_subset_of_mem_open hx hO'
      obtain ⟨j, rfl⟩ : V ∈ range b := hbr ▸ mem_insert_of_mem _ hV
      refine ⟨Subtype.val ⁻¹' b j, ⟨?_, (hbo j).preimage continuous_subtype_val⟩, hxV,
        preimage_mono hVO⟩
      have : (Subtype.val ⁻¹' b j : Set ↥(⋃ j, F j)ᶜ) = Subtype.val ⁻¹' closure (b j) := by
        ext y
        refine ⟨fun h => subset_closure h, fun h => ?_⟩
        by_contra hn
        exact y.2 (mem_iUnion.2 ⟨j, by
          change _ ∈ frontier _; rw [(hbo j).frontier_eq]; exact ⟨h, hn⟩⟩)
      rw [this]
      exact isClosed_closure.preimage continuous_subtype_val
    · rw [Fin.cons_succ]
      have hsep : ClopenSeparated (W k) := by
        refine clopenSeparated_of_closed_cover (fun j => Subtype.val ⁻¹' F j)
          (fun j => isClosed_frontier.preimage continuous_subtype_val) ?_ ?_
        · refine eq_univ_of_forall fun x => ?_
          obtain ⟨j, ⟨h, -⟩, -⟩ := mem_iUnion.1 x.2
          exact mem_iUnion.2 ⟨j, h⟩
        · intro j K hK hKj hKi
          have hm : ∀ x : K, ∃ h : x.1.1 ∈ F j, (⟨x.1.1, h⟩ : F j) ∈ Z j k := by
            intro x
            obtain ⟨j', ⟨h1, h2⟩, h3⟩ := mem_iUnion.1 x.1.2
            have hj : j' = j := by
              rcases lt_trichotomy j' j with h | h | h
              · exact ((hKi j' h).le_bot ⟨x.2, h1⟩).elim
              · exact h
              · exact (h3 j h (hKj x.2)).elim
            subst hj
            exact ⟨h1, h2⟩
          let g : K → Z j k := fun x => ⟨⟨x.1.1, (hm x).choose⟩, (hm x).choose_spec⟩
          have hval : IsInducing fun x : K => x.1.1 :=
            IsInducing.subtypeVal.comp IsInducing.subtypeVal
          have hg : Continuous g := (hval.continuous.subtype_mk _).subtype_mk _
          have hgi : IsInducing g := IsInducing.of_comp hg
            (continuous_subtype_val.comp continuous_subtype_val) hval
          exact clopenSeparated_of_zeroDim (zeroDim_of_inducing hgi (hZ j k))
      refine zeroDim_iff.2 fun x O hO hx => ?_
      obtain ⟨C, h1, h2, h3⟩ := hsep {x} Oᶜ isClosed_singleton hO.isClosed_compl
        (disjoint_singleton_left.2 fun h => h hx)
      exact ⟨C, h1, h2 rfl, disjoint_compl_right_iff_subset.1 h3⟩

/-- A second countable metrizable space that is the union of `n` subspaces with a base of clopen
sets satisfies `ind < n`. -/
theorem hasSmallInductiveDimensionLT_of_decomposition (n : ℕ) : ∀ (X : Type u) [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] (Z : Fin n → Set X),
    ⋃ k, Z k = univ → (∀ k, ZeroDim (Z k)) → HasSmallInductiveDimensionLT X n := by
  induction n with
  | zero =>
    intro X _ _ _ Z hc _
    refine hasSmallInductiveDimensionLT_zero_iff.2 ⟨fun x => ?_⟩
    obtain ⟨k, -⟩ := mem_iUnion.1 (hc.symm ▸ mem_univ x)
    exact k.elim0
  | succ n ih =>
    intro X _ _ _ Z hc hZ
    refine .succ n {G | IsOpen G ∧ HasSmallInductiveDimensionLT (frontier G) n} ?_ fun G h => h.2
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun G h => h.1) ?_
    intro x O hx hO
    obtain ⟨G, hG, h1, h2, h3⟩ := exists_open_frontier_disjoint
      (clopenSeparated_of_zeroDim (hZ 0)) (isClosed_singleton (x := x)) hO.isClosed_compl
      (disjoint_singleton_left.2 fun h => h hx)
    refine ⟨G, ⟨hG, ih (frontier G) (fun k => Subtype.val ⁻¹' Z k.succ) ?_ fun k => ?_⟩, h1 rfl,
      disjoint_compl_right_iff_subset.1 h2⟩
    · refine eq_univ_of_forall fun y => ?_
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hc.symm ▸ mem_univ y.1)
      induction k using Fin.cases with
      | zero => exact (h3.le_bot ⟨y.2, hk⟩).elim
      | succ k => exact mem_iUnion.2 ⟨k, hk⟩
    · let g : (Subtype.val ⁻¹' Z k.succ : Set (frontier G)) → Z k.succ := fun y => ⟨y.1.1, y.2⟩
      have hval : IsInducing fun y : (Subtype.val ⁻¹' Z k.succ : Set (frontier G)) => y.1.1 :=
        IsInducing.subtypeVal.comp IsInducing.subtypeVal
      exact zeroDim_of_inducing (f := g) (IsInducing.of_comp (hval.continuous.subtype_mk _)
        continuous_subtype_val hval) (hZ k.succ)

/-- Disjoint open subsets of a subspace of a metrizable space extend to disjoint open sets. -/
theorem exists_disjoint_extension {X : Type u} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] {Z : Set X} {ι : Type v} (W : ι → Set Z)
    (hW : ∀ i, IsOpen (W i)) (hd : ∀ i j, ∀ z ∈ W i, z ∈ W j → i = j) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, Subtype.val '' W i ⊆ V i) ∧
      ∀ i j x, x ∈ V i → x ∈ V j → i = j := by
  let := TopologicalSpace.metrizableSpaceMetric X
  have : ∀ i, ∀ z : W i, ∃ r > 0, ∀ w : Z, dist w.1 z.1.1 < r → w ∈ W i := by
    intro i z
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 (hW i) z.1 z.2
    exact ⟨r, hr, fun w hw => h hw⟩
  choose r hr h using this
  refine ⟨fun i => ⋃ z : W i, Metric.ball z.1.1 (r i z / 2),
    fun i => isOpen_iUnion fun z => Metric.isOpen_ball, ?_, ?_⟩
  · rintro i _ ⟨z, hz, rfl⟩
    exact mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hr i _))⟩
  · intro i j x hi hj
    obtain ⟨z, hz⟩ := mem_iUnion.1 hi
    obtain ⟨w, hw⟩ := mem_iUnion.1 hj
    have h1 : dist z.1.1 w.1.1 < r i z / 2 + r j w / 2 :=
      (dist_triangle_left _ _ x).trans_lt (add_lt_add hz hw)
    rcases le_total (r i z) (r j w) with hle | hle
    · exact hd i j z.1 z.2 (h j w z.1 (by linarith))
    · exact hd i j w.1 (h i z w.1 (by rw [dist_comm]; linarith)) w.2

/-- A metrizable space that is the union of `n + 1` subspaces of covering dimension `0` has covering
dimension at most `n`. -/
theorem dimLE_of_decomposition {X : Type u} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] {n : ℕ} (Z : Fin (n + 1) → Set X) (hc : ⋃ k, Z k = univ)
    (hZ : ∀ k, DimLE (Z k) 0) : DimLE X n := by
  classical
  refine dimLE_of_shrink fun ι _ U hU hUc => ?_
  have : ∀ k, ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧ Z k ⊆ ⋃ i, V i ∧
      ∀ i j x, x ∈ V i → x ∈ V j → i = j := by
    intro k
    obtain ⟨W, w1, w2, w3, w4⟩ := (hZ k).shrink (fun i => Subtype.val ⁻¹' U i)
      (fun i => (hU i).preimage continuous_subtype_val) (by rw [← preimage_iUnion, hUc]; rfl)
    obtain ⟨V, v1, v2, v3⟩ := exists_disjoint_extension W w1 fun i j z hi hj => by
      have := w4 z
      rw [Nat.cast_zero, zero_add, encard_le_one_iff] at this
      exact this i j hi hj
    refine ⟨fun i => V i ∩ U i, fun i => (v1 i).inter (hU i), fun i => inter_subset_right, ?_,
      fun i j x hi hj => v3 i j x hi.1 hj.1⟩
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (w3.symm ▸ mem_univ (⟨x, hx⟩ : Z k))
    exact mem_iUnion.2 ⟨i, v2 i ⟨_, hi, rfl⟩, w2 i hi⟩
  choose V v1 v2 v3 v4 using this
  refine ⟨fun i => ⋃ k, V k i, fun i => isOpen_iUnion fun k => v1 k i,
    fun i => iUnion_subset fun k => v2 k i, ?_, fun x => ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hc ▸ mem_univ x)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (v3 k hk)
    exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨k, hi⟩⟩
  · let f : ι → Fin (n + 1) := fun i => if h : ∃ k, x ∈ V k i then h.choose else 0
    have hf : ∀ i, x ∈ ⋃ k, V k i → x ∈ V (f i) i := fun i hi => by
      have h := mem_iUnion.1 hi
      simp only [f, h, dite_true]
      exact h.choose_spec
    refine (encard_le_encard_of_injOn (t := univ) (f := f) (fun _ _ => mem_univ _) ?_).trans ?_
    · intro i hi j hj e
      exact v4 (f i) i j x (hf i hi) (e ▸ hf j hj)
    · rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      simp

end MetricCompletionsInd
