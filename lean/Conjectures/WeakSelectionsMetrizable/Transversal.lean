import Conjectures.WeakSelectionsMetrizable.Upper
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.List.OfFn
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Theorem 1: a subspace of the same dimension with an injective projection

The discrete space `D` is chosen such that `D^ℕ` has as many points as `D` has subsets. Then
every closed subset of `X × D^ℕ` gets its own slice `X × {y}`.
-/

open Set Topology

namespace WeakSelectionsMetrizable

universe u v

instance metrizableSpace_seq (A : Type u) [TopologicalSpace A]
    [TopologicalSpace.MetrizableSpace A] : TopologicalSpace.MetrizableSpace (ℕ → A) := by
  let := TopologicalSpace.metrizableSpaceMetric A
  infer_instance

section BigType

/-- The iterated power sets over a set. -/
def Tower (P : Type u) : ℕ → Type u
  | 0 => P ⊕ ULift.{u} ℕ
  | i + 1 => Set (Tower P i)

/-- For every set `P` there is an infinite set `D ⊇ P` with an injection from the power set of
`D` into `D^ℕ`. (Its cardinality is a strong limit cardinal of countable cofinality.) -/
theorem exists_big (P : Type u) : ∃ D : Type u, Infinite D ∧ Nonempty (P ↪ D) ∧
    Nonempty (Set D ↪ (ℕ → D)) := by
  refine ⟨Σ i, Tower P i, ?_, ⟨⟨fun p => ⟨0, Sum.inl p⟩, ?_⟩⟩,
    ⟨⟨fun S i => ⟨i + 1, ({t : Tower P i | (⟨i, t⟩ : Σ i, Tower P i) ∈ S} : Set (Tower P i))⟩,
      ?_⟩⟩⟩
  · refine Infinite.of_injective (fun n : ℕ => (⟨0, Sum.inr ⟨n⟩⟩ : Σ i, Tower P i)) ?_
    intro a b hab
    have := eq_of_heq (Sigma.mk.inj hab).2
    exact congrArg ULift.down (Sum.inr.inj this)
  · intro a b hab
    exact Sum.inl.inj (eq_of_heq (Sigma.mk.inj hab).2)
  · intro S S' h
    ext ⟨i, t⟩
    have h1 := eq_of_heq (Sigma.mk.inj (congrFun h i)).2
    have h2 : t ∈ ({t : Tower P i | (⟨i, t⟩ : Σ i, Tower P i) ∈ S} : Set (Tower P i)) ↔
      t ∈ ({t : Tower P i | (⟨i, t⟩ : Σ i, Tower P i) ∈ S'} : Set (Tower P i)) :=
      iff_of_eq (congrArg (t ∈ ·) h1)
    exact h2

variable {D : Type u} [Infinite D]

theorem embedding_prod {A B : Type u} (f : Nonempty (A ↪ D)) (g : Nonempty (B ↪ D)) :
    Nonempty (A × B ↪ D) := by
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  have : Cardinal.mk (D × D) = Cardinal.mk D := by
    rw [Cardinal.mk_prod, Cardinal.lift_id]
    exact Cardinal.mul_eq_self (Cardinal.aleph0_le_mk D)
  obtain ⟨e⟩ := Cardinal.eq.1 this
  exact ⟨(f.prodMap g).trans e.toEmbedding⟩

theorem embedding_tuples : Nonempty ((Σ m, Fin m → D) ↪ D) := by
  obtain ⟨e⟩ := Cardinal.eq.1 (Cardinal.mk_list_eq_mk D)
  exact ⟨(List.equivSigmaTuple.symm.trans e).toEmbedding⟩

theorem embedding_nat : Nonempty (ULift.{u} ℕ ↪ D) :=
  ⟨Equiv.ulift.toEmbedding.trans (Infinite.natEmbedding D)⟩

end BigType

section Codes
variable {X : Type u} [MetricSpace X] {D : Type u} [TopologicalSpace D] [DiscreteTopology D]

/-- The code of a subset of `X × D^ℕ`: the basic open sets that meet it. -/
def code (F : Set (X × (ℕ → D))) : Set ((X × ULift.{u} ℕ) × Σ m, Fin m → D) :=
  {c | ∃ p ∈ F, dist p.1 c.1.1 < 1 / ((c.1.2.down : ℝ) + 1) ∧ ∀ j : Fin c.2.1, p.2 j = c.2.2 j}

omit [DiscreteTopology D] in
theorem subset_of_code {F F' : Set (X × (ℕ → D))} (hF' : IsClosed F') (h : code F ⊆ code F') :
    F ⊆ F' := by
  rintro ⟨x, y⟩ hx
  by_contra hn
  obtain ⟨O1, O2, h1, h2, hx1, hy2, h12⟩ := isOpen_prod_iff.1 hF'.isOpen_compl x y hn
  obtain ⟨m, hm⟩ := exists_cylinder h2 hy2
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h1 x hx1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hc : (((x, ⟨n⟩), ⟨m, fun j => y j⟩) : (X × ULift.{u} ℕ) × Σ m, Fin m → D) ∈ code F := by
    refine ⟨(x, y), hx, ?_, fun _ => rfl⟩
    rw [dist_self]
    exact Nat.one_div_pos_of_nat
  obtain ⟨⟨x', y'⟩, hp, hd, hy⟩ := h hc
  refine h12 ⟨hb ?_, hm ?_⟩ hp
  · exact Metric.mem_ball.2 (hd.trans hn)
  · exact fun i hi => hy ⟨i, hi⟩

omit [DiscreteTopology D] in
theorem code_injOn : InjOn (code (X := X) (D := D)) {F | IsClosed F} := fun _ hF _ hF' h =>
  Subset.antisymm (subset_of_code hF' h.subset) (subset_of_code hF h.superset)

end Codes

/-- A discrete space `D` and a subspace `E` of `X × D^ℕ` with injective projection to `D^ℕ` that
meets every closed set which meets all slices `X × {y}`. -/
theorem exists_transversal (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] :
    ∃ (D : Type u) (_ : TopologicalSpace D) (_ : DiscreteTopology D) (E : Set (X × (ℕ → D))),
      InjOn Prod.snd E ∧
      ∀ N : Set (X × (ℕ → D)), IsClosed N → (∀ y, ∃ x, (x, y) ∈ N) → (E ∩ N).Nonempty := by
  let := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨D, hD, hX, ⟨s⟩⟩ := exists_big X
  let : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  obtain ⟨c⟩ := embedding_prod (embedding_prod hX embedding_nat) (embedding_tuples (D := D))
  -- the slice reserved for a closed set
  let y : Set (X × (ℕ → D)) → (ℕ → D) := fun N => s (c '' code N)
  have hy : InjOn y {N | IsClosed N} := by
    intro N hN N' hN' h
    exact code_injOn hN hN' (c.injective.image_injective (s.injective h))
  refine ⟨D, inferInstance, inferInstance,
    {p | ∃ N : Set (X × (ℕ → D)), IsClosed N ∧ ∃ h : ∃ x, (x, y N) ∈ N, p = (h.choose, y N)},
    ?_, ?_⟩
  · rintro _ ⟨N, hN, h, rfl⟩ _ ⟨N', hN', h', rfl⟩ e
    obtain rfl := hy hN hN' e
    rfl
  · intro N hN hall
    exact ⟨_, ⟨N, hN, hall (y N), rfl⟩, (hall (y N)).choose_spec⟩

theorem disjoint_closure_val {Z : Type u} [TopologicalSpace Z] {E : Set Z} {U V : Set E}
    (hV : IsOpen V) (hUV : Disjoint U V) :
    Disjoint (closure (Subtype.val '' U)) (Subtype.val '' V) := by
  refine disjoint_left.2 ?_
  rintro _ hz ⟨e, he, rfl⟩
  obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
  obtain ⟨_, h1, ⟨e', he', rfl⟩⟩ := mem_closure_iff.1 hz V' hV' he
  exact hUV.le_bot ⟨he', h1⟩

/-- The lower bound in Theorem 1. -/
theorem DimLE.of_transversal {X : Type u} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] {Y : Type v} [TopologicalSpace Y]
    [TopologicalSpace.MetrizableSpace Y] {E : Set (X × Y)}
    (hE : ∀ N : Set (X × Y), IsClosed N → (∀ y, ∃ x, (x, y) ∈ N) → (E ∩ N).Nonempty)
    {m : ℕ} (h : DimLE E m) : DimLE X m := by
  refine Inessential.dimLE fun A B hA hB hAB => ?_
  have hφ : ∀ l, ∃ φ : C(X, ℝ), EqOn φ 0 (A l) ∧ EqOn φ 1 (B l) ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1 :=
    fun l => exists_continuous_zero_one_of_isClosed (hA l) (hB l) (hAB l)
  choose φ hφ0 hφ1 hφI using hφ
  have hcont : ∀ l, Continuous fun e : E => φ l e.1.1 := fun l =>
    (φ l).continuous.comp (continuous_fst.comp continuous_subtype_val)
  obtain ⟨M, hM, hMe⟩ := h.inessential (fun l => {e : E | φ l e.1.1 ≤ 1 / 3})
    (fun l => {e : E | 2 / 3 ≤ φ l e.1.1}) (fun l => isClosed_le (hcont l) continuous_const)
    (fun l => isClosed_le continuous_const (hcont l)) (fun l => by
      refine disjoint_left.2 fun e h1 h2 => ?_
      have h1' : φ l e.1.1 ≤ 1 / 3 := h1
      have h2' : 2 / 3 ≤ φ l e.1.1 := h2
      linarith)
  choose hMc G H hG hH hGH hAG hBH hMGH using hM
  have hfst : ∀ (S : Set X), IsClosed S → IsClosed (Prod.fst ⁻¹' S : Set (X × Y)) :=
    fun S hS => hS.preimage continuous_fst
  -- the enlarged sets are separated in the product
  have hsep : ∀ l, SeparatedNhds
      (Subtype.val '' G l ∪ (Prod.fst ⁻¹' A l : Set (X × Y)))
      (Subtype.val '' H l ∪ (Prod.fst ⁻¹' B l : Set (X × Y))) := by
    intro l
    have a1 : Disjoint (closure (Subtype.val '' G l)) (Prod.fst ⁻¹' B l : Set (X × Y)) := by
      refine disjoint_left.2 fun z hz hzB => ?_
      have ho : IsOpen {z : X × Y | 2 / 3 < φ l z.1} :=
        isOpen_lt continuous_const ((φ l).continuous.comp continuous_fst)
      have hz1 : φ l z.1 = 1 := hφ1 l hzB
      obtain ⟨_, h1, ⟨e, he, rfl⟩⟩ := mem_closure_iff.1 hz _ ho
        (show 2 / 3 < φ l z.1 by rw [hz1]; norm_num)
      exact (hGH l).le_bot ⟨he, hBH l (show 2 / 3 ≤ φ l e.1.1 from le_of_lt h1)⟩
    have a2 : Disjoint (closure (Subtype.val '' H l)) (Prod.fst ⁻¹' A l : Set (X × Y)) := by
      refine disjoint_left.2 fun z hz hzB => ?_
      have ho : IsOpen {z : X × Y | φ l z.1 < 1 / 3} :=
        isOpen_lt ((φ l).continuous.comp continuous_fst) continuous_const
      have hz1 : φ l z.1 = 0 := hφ0 l hzB
      obtain ⟨_, h1, ⟨e, he, rfl⟩⟩ := mem_closure_iff.1 hz _ ho
        (show φ l z.1 < 1 / 3 by rw [hz1]; norm_num)
      exact (hGH l).le_bot ⟨hAG l (show φ l e.1.1 ≤ 1 / 3 from le_of_lt h1), he⟩
    have hAB' : Disjoint (Prod.fst ⁻¹' A l : Set (X × Y)) (Prod.fst ⁻¹' B l) :=
      (hAB l).preimage _
    refine separatedNhds_iff_disjoint.2 (completely_normal (X := X × Y) ?_ ?_)
    · rw [closure_union, (hfst _ (hA l)).closure_eq, disjoint_union_left, disjoint_union_right,
        disjoint_union_right]
      exact ⟨⟨disjoint_closure_val (hH l) (hGH l), a1⟩, (a2.mono_left subset_closure).symm, hAB'⟩
    · rw [closure_union, (hfst _ (hB l)).closure_eq, disjoint_union_left, disjoint_union_right,
        disjoint_union_right]
      exact ⟨⟨(disjoint_closure_val (hG l) (hGH l).symm).symm, a1.mono_left subset_closure⟩,
        a2.symm, hAB'⟩
  choose G' H' hG' hH' hGG' hHH' hGH' using hsep
  -- the intersection of the separators misses `E`, so it misses a slice
  have hy : ∃ y, ∀ x, (x, y) ∉ ⋂ l, (G' l ∪ H' l)ᶜ := by
    by_contra hn
    push Not at hn
    obtain ⟨z, hzE, hz⟩ := hE _
      (isClosed_iInter fun l => ((hG' l).union (hH' l)).isClosed_compl) hn
    have : (⟨z, hzE⟩ : E) ∈ ⋂ l, M l := by
      refine mem_iInter.2 fun l => ?_
      by_contra hl
      have h1 : (⟨z, hzE⟩ : E) ∈ G l ∪ H l := hMGH l ▸ hl
      refine mem_iInter.1 hz l (h1.imp (fun h => hGG' l (Or.inl ⟨_, h, rfl⟩))
        fun h => hHH' l (Or.inl ⟨_, h, rfl⟩))
    rw [hMe] at this
    exact this
  obtain ⟨y, hy⟩ := hy
  have hc : Continuous fun x : X => (x, y) := by fun_prop
  refine ⟨fun l => (fun x => (x, y)) ⁻¹' (G' l ∪ H' l)ᶜ, fun l =>
    ⟨((hG' l).union (hH' l)).isClosed_compl.preimage hc, (fun x => (x, y)) ⁻¹' G' l,
      (fun x => (x, y)) ⁻¹' H' l, (hG' l).preimage hc, (hH' l).preimage hc,
      (hGH' l).preimage _, fun x hx => hGG' l (Or.inr hx), fun x hx => hHH' l (Or.inr hx), ?_⟩, ?_⟩
  · rw [← preimage_compl, compl_compl, preimage_union]
  · refine eq_empty_of_forall_notMem fun x hx => hy x ?_
    exact mem_iInter.2 fun l => mem_iInter.1 hx l

/-- **Theorem 1.** For every nonempty metrizable space `X` there are a discrete space `D` and a
nonempty subspace `E` of `X × D^ℕ` such that the projection `E → D^ℕ` is injective and
`dim E = dim X`. -/
theorem theorem_1 (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [Nonempty X] :
    ∃ (D : Type u) (_ : TopologicalSpace D) (_ : DiscreteTopology D) (E : Set (X × (ℕ → D))),
      E.Nonempty ∧ InjOn Prod.snd E ∧ covDim E = covDim X := by
  obtain ⟨D, tD, dD, E, h1, h2⟩ := exists_transversal X
  refine ⟨D, tD, dD, E, ?_, h1, covDim_eq_of_iff fun n => ⟨fun h => h.of_transversal h2,
    fun h => h.of_isInducing (D := D) IsInducing.subtypeVal⟩⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨e, he, -⟩ := h2 univ isClosed_univ fun y => ⟨x, mem_univ _⟩
  exact ⟨e, he⟩

end WeakSelectionsMetrizable
