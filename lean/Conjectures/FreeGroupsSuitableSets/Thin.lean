import Conjectures.FreeGroupsSuitableSets.Pieces
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Topology.DerivedSet

/-!
# Thin sets, and compact spaces from almost disjoint families

`lemma_1`: if `F(X)` or `A(X)` has a suitable set for a compact space `X`, then `X` has a thin set.
`lemma_2` gives the consequence for the open and closed subsets of `X`.

`ADSpace A` is the space `X(N, 𝒜)` of the written proof for a family `A : I → Set N` of sets with
pairwise finite intersections.
-/

universe u v

open Set Filter Topology Cardinal

namespace FreeGroupsSuitableSets

/-! ## Thin sets -/

section Thin

variable {X : Type u}

/-- The sets `S n ⊆ A(X)` form a thin set for `X`: the elements of `S n` have length at most `n`,
the union generates a dense subgroup, and each `S n` converges to the neutral element. -/
structure IsThin [TopologicalSpace X] (S : ℕ → Set (FreeTopAbGroup X)) : Prop where
  subset_words : ∀ n, S n ⊆ words FreeTopAbGroup.of n
  dense : Dense (Subgroup.closure (⋃ n, S n) : Set (FreeTopAbGroup X))
  converges : ∀ n, Converges (S n)

theorem ofFree_mem_words {n : ℕ} {w : FreeTopGroup X} (hw : w ∈ words FreeTopGroup.of n) :
    FreeTopAbGroup.ofFree X w ∈ words FreeTopAbGroup.of n := by
  have h1 : FreeTopAbGroup.ofFree X '' words FreeTopGroup.of n ⊆ words FreeTopAbGroup.of n := by
    rw [words, words, Set.image_pow]
    refine Set.pow_subset_pow_left ?_
    rintro _ ⟨w, rfl | ⟨x, rfl⟩ | ⟨x, hx⟩, rfl⟩
    · exact .inl (map_one _)
    · exact .inr (.inl ⟨x, rfl⟩)
    · exact .inr (.inr ⟨x, by rw [← map_inv, ← hx]; rfl⟩)
  exact h1 (mem_image_of_mem _ hw)

variable [TopologicalSpace X]

/-- The bounded parts of a suitable set converge to the neutral element. -/
theorem converges_of_isSuitable {G : Type v} [Group G] [TopologicalSpace G] {R K : Set G}
    (hR : IsSuitable R) (hK : IsCompact K) : Converges (R ∩ K) := by
  intro V hV
  obtain ⟨W, hWV, hW, h1⟩ := mem_nhds_iff.1 hV
  refine Finite.subset (s := ((R ∪ {1}) ∩ K) \ W) ?_ fun g hg =>
    ⟨⟨.inl hg.1.1, hg.1.2⟩, fun h => hg.2 (hWV h)⟩
  have hc : IsCompact (((R ∪ {1}) ∩ K) \ W) := (hK.inter_left hR.2.1).diff hW
  refine hc.finite (hR.1.isDiscrete.mono ?_)
  rintro g ⟨⟨hg | hg, -⟩, hgW⟩
  · exact hg
  · exact (hgW (hg ▸ h1)).elim

/-- **Lemma 1.** If `F(X)` or `A(X)` has a suitable set, then `X` has a thin set. -/
theorem lemma_1 [CompactSpace X] (h : (∃ R : Set (FreeTopGroup X), IsSuitable R) ∨
    ∃ R : Set (FreeTopAbGroup X), IsSuitable R) :
    ∃ S : ℕ → Set (FreeTopAbGroup X), IsThin S := by
  rcases h with ⟨R, hR⟩ | ⟨R, hR⟩
  · refine ⟨fun n => FreeTopAbGroup.ofFree X '' (R ∩ words FreeTopGroup.of n), ?_, ?_, fun n => ?_⟩
    · rintro n _ ⟨w, hw, rfl⟩
      exact ofFree_mem_words hw.2
    · rw [← image_iUnion, ← inter_iUnion, iUnion_words (FreeTopGroup.closure_range_of X),
        inter_univ, ← MonoidHom.map_closure, Subgroup.coe_map]
      exact (FreeTopAbGroup.ofFree_surjective X).denseRange.dense_image
        FreeTopAbGroup.continuous_ofFree hR.2.2
    · exact (converges_of_isSuitable hR (isCompact_words FreeTopGroup.continuous_of n)).image
        FreeTopAbGroup.continuous_ofFree (map_one _)
  · refine ⟨fun n => R ∩ words FreeTopAbGroup.of n, fun n => inter_subset_right, ?_, fun n =>
      converges_of_isSuitable hR (isCompact_words FreeTopAbGroup.continuous_of n)⟩
    rw [← inter_iUnion, iUnion_words (FreeTopAbGroup.closure_range_of X), inter_univ]
    exact hR.2.2

variable {S : ℕ → Set (FreeTopAbGroup X)}

/-- The convergence property of a thin set, as it is stated in Lemma 1. -/
theorem IsThin.finite_hom (hS : IsThin S) {H : Type*} [Group H] [TopologicalSpace H]
    {φ : FreeTopAbGroup X →* H} (hφ : Continuous φ) {V : Set H} (hV : V ∈ 𝓝 1) (n : ℕ) :
    {s | s ∈ S n ∧ φ s ∉ V}.Finite :=
  hS.converges n _ (hφ.continuousAt.preimage_mem_nhds (by rwa [map_one]))

theorem IsThin.finite_pair (hS : IsThin S) {f : X → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε)
    (n : ℕ) : {s | s ∈ S n ∧ ε ≤ |pair f s|}.Finite := by
  refine (hS.converges n (pair f ⁻¹' Metric.ball 0 ε)
    ((continuous_pair hf).continuousAt.preimage_mem_nhds ?_)).subset ?_
  · rw [show pair f 1 = 0 by simp [pair]]
    exact Metric.ball_mem_nhds 0 hε
  · rintro s ⟨hs, h⟩
    exact ⟨hs, fun h' => h.not_gt (by simpa using h')⟩

theorem IsThin.exists_pair_ne (hS : IsThin S) {f : X → ℝ} (hf : Continuous f) {x : X}
    (hx : f x ≠ 0) : ∃ n, ∃ s ∈ S n, pair f s ≠ 0 := by
  by_contra! h
  have h1 : Subgroup.closure (⋃ n, S n) ≤ (pairHom f).ker := by
    refine (Subgroup.closure_le _).2 (iUnion_subset fun n s hs => ?_)
    exact congrArg Multiplicative.ofAdd (h n s hs)
  have h2 : IsClosed ((pairHom f).ker : Set (FreeTopAbGroup X)) :=
    isClosed_singleton.preimage (continuous_pairHom hf)
  have h3 : .of x ∈ (pairHom f).ker := h2.closure_subset_iff.2 h1 (hS.dense _)
  have h4 : pair f (.of x) = 0 := congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1 h3)
  exact hx (by rwa [pair_of] at h4)

open Classical in
/-- The homomorphism `χ_C`: the sum of the coefficients at the points of `C`. -/
noncomputable def chi (C : Set X) (s : FreeTopAbGroup X) : ℤ :=
  s.coeff.sum fun x k => if x ∈ C then k else 0

omit [TopologicalSpace X] in
theorem pair_indicator (C : Set X) (s : FreeTopAbGroup X) :
    pair (C.indicator 1) s = chi C s := by
  classical
  rw [pair, chi, Finsupp.sum, Finsupp.sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ C <;> simp [h]

omit [TopologicalSpace X] in
/-- If `s` has only one coefficient in `C` that is not `0`, it is the value of `χ_C`. -/
theorem chi_eq {C : Set X} {s : FreeTopAbGroup X} {q : X} (hq : q ∈ C)
    (h : ∀ x ∈ C, x ≠ q → s.coeff x = 0) : chi C s = s.coeff q := by
  classical
  rw [chi, Finsupp.sum, Finset.sum_eq_single q, ite_eq_left hq]
  · intro x _ hx
    by_cases hxC : x ∈ C
    · rw [ite_eq_left hxC, h x hxC hx]
    · rw [ite_eq_right hxC]
  · intro h1
    rw [ite_eq_left hq, Finsupp.notMem_support_iff.1 h1]

/-- **Lemma 2.** -/
theorem lemma_2 (hS : IsThin S) {C : Set X} (hC : IsClopen C) (hne : C.Nonempty) :
    (∀ n, {s | s ∈ S n ∧ chi C s ≠ 0}.Finite) ∧
      {s | s ∈ ⋃ n, S n ∧ chi C s ≠ 0}.Countable ∧ {s | s ∈ ⋃ n, S n ∧ chi C s ≠ 0}.Nonempty := by
  have hf : Continuous (C.indicator (1 : X → ℝ)) :=
    continuous_indicator (by simp [hC.frontier_eq]) continuousOn_const
  have h1 n : {s | s ∈ S n ∧ chi C s ≠ 0}.Finite := by
    refine (hS.finite_pair hf one_pos n).subset ?_
    rintro s ⟨hs, h⟩
    refine ⟨hs, ?_⟩
    rw [pair_indicator, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h
  refine ⟨h1, (countable_iUnion fun n => (h1 n).countable).mono ?_, ?_⟩
  · rintro s ⟨hs, h⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 hs
    exact mem_iUnion.2 ⟨n, hn, h⟩
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨n, s, hs, h⟩ := hS.exists_pair_ne hf (x := x) (by simp [hx])
    refine ⟨s, mem_iUnion.2 ⟨n, hs⟩, ?_⟩
    rw [pair_indicator] at h
    exact_mod_cast h

end Thin

/-! ## The space `X(N, 𝒜)` -/

/-- The set `N ∪ {p_i : i ∈ I} ∪ {∞}`. The family `A` determines the topology. -/
def ADSpace {N : Type u} {I : Type v} (_A : I → Set N) : Type (max u v) := Option (N ⊕ I)

namespace ADSpace

variable {N : Type u} {I : Type v} {A : I → Set N}

/-- The isolated point `q ∈ N`. -/
def iso (q : N) : ADSpace A := some (.inl q)

/-- The limit point `p_i`. -/
def lim (i : I) : ADSpace A := some (.inr i)

/-- The point `∞`. -/
def infty : ADSpace A := none

theorem iso_injective : Function.Injective (iso (A := A)) := fun _ _ h =>
  Sum.inl_injective (Option.some.inj h)

theorem lim_injective : Function.Injective (lim (A := A)) := fun _ _ h =>
  Sum.inr_injective (Option.some.inj h)

theorem iso_ne_lim (q : N) (i : I) : iso (A := A) q ≠ lim i := fun h =>
  Sum.inl_ne_inr (Option.some.inj h)

/-- The sets `{q}` and `{p_i} ∪ A i`. -/
def base : N ⊕ I → Set (ADSpace A)
  | .inl q => {iso q}
  | .inr i => insert (lim i) (iso '' A i)

@[simp] theorem infty_notMem_base (p : N ⊕ I) : infty (A := A) ∉ base p := by
  rcases p with q | i
  · exact fun h => (Option.some_ne_none _ (mem_singleton_iff.1 h).symm)
  · rintro (h | ⟨q, -, h⟩)
    · exact Option.some_ne_none _ h.symm
    · exact Option.some_ne_none _ h

@[simp] theorem iso_mem_base_inl {q q' : N} : iso (A := A) q ∈ base (.inl q') ↔ q = q' :=
  mem_singleton_iff.trans iso_injective.eq_iff

@[simp] theorem lim_notMem_base_inl {i : I} {q : N} : lim (A := A) i ∉ base (.inl q) :=
  fun h => iso_ne_lim _ _ (mem_singleton_iff.1 h).symm

@[simp] theorem iso_mem_base_inr {q : N} {i : I} : iso (A := A) q ∈ base (.inr i) ↔ q ∈ A i := by
  refine ⟨?_, fun h => .inr ⟨q, h, rfl⟩⟩
  rintro (h | ⟨q', h', h⟩)
  · exact (iso_ne_lim _ _ h).elim
  · exact iso_injective h ▸ h'

@[simp] theorem lim_mem_base_inr {i j : I} : lim (A := A) i ∈ base (.inr j) ↔ i = j := by
  refine ⟨?_, fun h => .inl (h ▸ rfl)⟩
  rintro (h | ⟨q, -, h⟩)
  · exact lim_injective h
  · exact (iso_ne_lim _ _ h).elim

open Classical in
/-- The coarsest topology in which all sets `base p` are open and closed. The basic neighborhoods
are described in `nhds_iso` and `nhds_lim`. -/
noncomputable instance : TopologicalSpace (ADSpace A) :=
  ⨅ p : N ⊕ I, TopologicalSpace.induced (fun x => decide (x ∈ base p)) ⊥

theorem le_nhds_iff {f : Filter (ADSpace A)} {x : ADSpace A} :
    f ≤ 𝓝 x ↔ ∀ p, ∀ᶠ y in f, (y ∈ base p ↔ x ∈ base p) := by
  classical
  have h : 𝓝 x = ⨅ p : N ⊕ I, 𝓟 {y : ADSpace A | y ∈ base p ↔ x ∈ base p} := by
    refine nhds_iInf.trans (iInf_congr fun p => ?_)
    rw [nhds_induced, @nhds_discrete _ ⊥ ⟨rfl⟩, comap_pure]
    congr 1
    ext y
    simp
  simp only [h, le_iInf_iff, le_principal_iff]
  rfl

theorem isClopen_base (p : N ⊕ I) : IsClopen (base (A := A) p) := by
  have h (x : ADSpace A) : ∀ᶠ y in 𝓝 x, (y ∈ base p ↔ x ∈ base p) := le_nhds_iff.1 le_rfl p
  refine ⟨⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩, isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
  · filter_upwards [h x] with y hy using fun h' => hx (hy.1 h')
  · filter_upwards [h x] with y hy using hy.2 hx

theorem eq_infty_or (x : ADSpace A) : x = infty ∨ (∃ q, x = iso q) ∨ ∃ i, x = lim i := by
  rcases x with _ | q | i
  · exact .inl rfl
  · exact .inr (.inl ⟨q, rfl⟩)
  · exact .inr (.inr ⟨i, rfl⟩)

theorem exists_separating {x y : ADSpace A} (h : x ≠ y) :
    ∃ p, (x ∈ base p ∧ y ∉ base p) ∨ (x ∉ base p ∧ y ∈ base p) := by
  rcases eq_infty_or x with rfl | ⟨q, rfl⟩ | ⟨i, rfl⟩
  · rcases eq_infty_or y with rfl | ⟨q, rfl⟩ | ⟨i, rfl⟩
    · exact (h rfl).elim
    · exact ⟨.inl q, .inr (by simp)⟩
    · exact ⟨.inr i, .inr (by simp)⟩
  · exact ⟨.inl q, .inl ⟨rfl, fun h' => h (mem_singleton_iff.1 h').symm⟩⟩
  · rcases eq_infty_or y with rfl | ⟨q, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨.inr i, .inl (by simp)⟩
    · exact ⟨.inl q, .inr (by simp)⟩
    · exact ⟨.inr i, .inl ⟨by simp, fun h' => h (congrArg lim (lim_mem_base_inr.1 h').symm)⟩⟩

instance : T2Space (ADSpace A) := by
  refine ⟨fun x y h => ?_⟩
  obtain ⟨p, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := exists_separating h
  · exact ⟨base p, (base p)ᶜ, (isClopen_base p).isOpen, (isClopen_base p).compl.isOpen, hx, hy,
      disjoint_compl_right⟩
  · exact ⟨(base p)ᶜ, base p, (isClopen_base p).compl.isOpen, (isClopen_base p).isOpen, hx, hy,
      disjoint_compl_left⟩

/-- The space is compact if the sets of the family have pairwise finite intersections. -/
theorem compactSpace (hA : Pairwise fun i j => (A i ∩ A j).Finite) : CompactSpace (ADSpace A) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun f _ => ?_⟩
  by_cases h0 : ∃ x, f = pure x
  · obtain ⟨x, rfl⟩ := h0
    exact ⟨x, mem_univ _, pure_le_nhds x⟩
  have hfin (s : Set (ADSpace A)) (hs : s.Finite) : ∀ᶠ x in f, x ∉ s :=
    Ultrafilter.compl_mem_iff_notMem.2 fun h => by
      obtain ⟨x, -, hx⟩ := Ultrafilter.eq_pure_of_finite_mem hs h
      exact h0 ⟨x, hx⟩
  by_cases h1 : ∃ i, base (.inr i) ∈ f
  · obtain ⟨i, hi⟩ := h1
    refine ⟨lim i, mem_univ _, le_nhds_iff.2 fun p => ?_⟩
    rcases p with q | j
    · filter_upwards [hfin _ (finite_singleton (iso q))] with y hy
      exact iff_of_false hy lim_notMem_base_inl
    · by_cases h : i = j
      · subst h
        filter_upwards [hi] with y hy
        exact iff_of_true hy (.inl rfl)
      · filter_upwards [hi, hfin _ (((hA h).image iso).insert (lim i))] with y hy hy'
        refine iff_of_false (fun hy2 => hy' ?_) (by simpa using h)
        rcases hy with rfl | ⟨q, hq, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨q, ⟨hq, iso_mem_base_inr.1 hy2⟩, rfl⟩
  · push Not at h1
    refine ⟨infty, mem_univ _, le_nhds_iff.2 fun p => ?_⟩
    have : ∀ᶠ y in (f : Filter (ADSpace A)), y ∉ base p := by
      rcases p with q | i
      · exact hfin _ (finite_singleton _)
      · exact Ultrafilter.compl_mem_iff_notMem.2 (h1 i)
    filter_upwards [this] with y hy
    exact iff_of_false hy (infty_notMem_base p)

/-- The points of `N` are isolated. -/
theorem nhds_iso (q : N) : 𝓝 (iso (A := A) q) = pure (iso q) :=
  le_antisymm (le_pure_iff.2 ((isClopen_base (.inl q)).isOpen.mem_nhds rfl)) (pure_le_nhds _)

/-- The sets `{p_i} ∪ A i ∖ F` with `F` finite are the basic neighborhoods of `p_i`. -/
theorem nhds_lim (hA : Pairwise fun i j => (A i ∩ A j).Finite) (i : I) :
    (𝓝 (lim (A := A) i)).HasBasis (fun F : Set N => F.Finite)
      fun F => insert (lim i) (iso '' (A i \ F)) := by
  have hc := compactSpace hA
  refine ⟨fun U => ⟨fun hU => ?_, ?_⟩⟩
  · obtain ⟨V, hVU, hV, hiV⟩ := mem_nhds_iff.1 hU
    have h1 : IsCompact (base (.inr i) \ V) := (isClopen_base (.inr i)).isClosed.isCompact.diff hV
    have h2 : (base (.inr i) \ V).Finite := by
      refine h1.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 ?_)
      rintro x ⟨rfl | ⟨q, hq, rfl⟩, hxV⟩
      · exact (hxV hiV).elim
      · exact ⟨base (.inl q), (isClopen_base _).isOpen, by
          ext y; constructor
          · rintro ⟨h, -⟩; exact h
          · rintro rfl; exact ⟨rfl, .inr ⟨q, hq, rfl⟩, hxV⟩⟩
    refine ⟨iso ⁻¹' (base (.inr i) \ V), h2.preimage iso_injective.injOn, ?_⟩
    rintro _ (rfl | ⟨q, ⟨hq, hqF⟩, rfl⟩)
    · exact hVU hiV
    · by_contra h
      exact hqF ⟨.inr ⟨q, hq, rfl⟩, fun h' => h (hVU h')⟩
  · rintro ⟨F, hF, h⟩
    refine mem_of_superset (((isClopen_base (.inr i)).isOpen.sdiff
      (hF.image iso).isClosed).mem_nhds ⟨.inl rfl, ?_⟩) (subset_trans ?_ h)
    · rintro ⟨q, -, h⟩; exact iso_ne_lim _ _ h
    · rintro _ ⟨rfl | ⟨q, hq, rfl⟩, h⟩
      · exact .inl rfl
      · exact .inr ⟨q, ⟨hq, fun h' => h ⟨q, h', rfl⟩⟩, rfl⟩

/-- The third Cantor–Bendixson derivative of the space is empty. -/
theorem derivedSet_three : derivedSet (derivedSet (derivedSet (univ : Set (ADSpace A)))) = ∅ := by
  have h1 : derivedSet (univ : Set (ADSpace A)) ⊆ insert infty (range lim) := by
    intro x hx
    rcases eq_infty_or x with rfl | ⟨q, rfl⟩ | ⟨i, rfl⟩
    · exact .inl rfl
    · have := accPt_iff_frequently.1 hx
      rw [nhds_iso, frequently_pure] at this
      exact (this.1 rfl).elim
    · exact .inr ⟨i, rfl⟩
  have h2 : derivedSet (derivedSet (univ : Set (ADSpace A))) ⊆ {infty} := by
    intro x hx
    rcases h1 ((isClosed_iff_derivedSet_subset _).1 (isClosed_derivedSet _) hx) with rfl | ⟨i, rfl⟩
    · rfl
    · have := accPt_iff_frequently.1 hx
      obtain ⟨y, ⟨hy, hy'⟩, hyi⟩ :=
        (this.and_eventually ((isClopen_base (.inr i)).isOpen.mem_nhds (.inl rfl))).exists
      rcases h1 hy' with rfl | ⟨j, rfl⟩
      · exact (infty_notMem_base (.inr i) hyi).elim
      · exact (hy (congrArg lim (lim_mem_base_inr.1 hyi))).elim
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨y, hy, hy'⟩ := (accPt_iff_frequently.1 hx).exists
  have hx' := h2 ((isClosed_iff_derivedSet_subset _).1 (isClosed_derivedSet _) hx)
  exact hy ((h2 hy').trans hx'.symm)

end ADSpace

/-! ## Scattered spaces -/

/-- A space is scattered if every nonempty subset has an isolated point. -/
def IsScattered (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ S : Set X, S.Nonempty → ∃ x ∈ S, ¬ AccPt x (𝓟 S)

theorem isScattered_of_derivedSet {X : Type u} [TopologicalSpace X]
    (h : derivedSet (derivedSet (derivedSet (univ : Set X))) = ∅) : IsScattered X := by
  intro S ⟨x, hx⟩
  by_contra! hS
  have h1 : S ⊆ derivedSet (univ : Set X) := fun x hx =>
    (hS x hx).mono (principal_mono.2 (subset_univ _))
  have h2 : S ⊆ derivedSet (derivedSet (univ : Set X)) := fun x hx =>
    (hS x hx).mono (principal_mono.2 h1)
  have h3 : x ∈ derivedSet (derivedSet (derivedSet (univ : Set X))) :=
    (hS x hx).mono (principal_mono.2 h2)
  exact (h ▸ h3 : x ∈ (∅ : Set X))

end FreeGroupsSuitableSets
