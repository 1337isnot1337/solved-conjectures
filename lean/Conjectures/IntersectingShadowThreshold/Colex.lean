import Conjectures.IntersectingShadowThreshold.Basic
import Conjectures.BellSkandera.Complex

/-!
# Intersecting shadow thresholds: colex segments of sets of naturals

The numbers `L_{u,v}(a)` of Section 6, and the Kruskal–Katona theorem for families of finite
sets of naturals, transferred from Mathlib's version for `Fin N`.
-/

namespace IntersectingShadowThreshold

open Finset
open scoped FinsetFamily

/-- The first `a` sets of size `u` in the colex order on finite sets of naturals
(see `colexSeg_spec`). They all lie in `range (u + a)`, and a set belongs to the segment if fewer
than `a` sets of size `u` precede it. -/
def colexSeg (u a : ℕ) : Finset (Finset ℕ) :=
  (powersetCard u (range (u + a))).filter fun X =>
    #((powersetCard u (range (u + a))).filter fun Y => toColex Y < toColex X) < a

/-- `L_{u,v}(a)`: the number of `v`-sets contained in at least one of the first `a` sets of
size `u`, for `v ≤ u`. -/
def colexShadow (u v a : ℕ) : ℕ := #(∂^[u - v] (colexSeg u a))

lemma shadow_iterate_map {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    (𝒜 : Finset (Finset α)) (i : ℕ) :
    ∂^[i] (𝒜.map (mapEmbedding f).toEmbedding) = (∂^[i] 𝒜).map (mapEmbedding f).toEmbedding := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      BellSkandera.shadow_map_mapEmbedding]

lemma colex_map_lt {N : ℕ} {s t : Finset (Fin N)} :
    toColex (s.map Fin.valEmbedding) < toColex (t.map Fin.valEmbedding) ↔
      toColex s < toColex t := by
  rw [map_eq_image, map_eq_image]
  exact Colex.toColex_image_lt_toColex_image Fin.val_strictMono

lemma range_of_colex_lt {N : ℕ} {X Y : Finset ℕ} (hX : X ⊆ range N)
    (h : toColex Y < toColex X) : Y ⊆ range N := fun b hb =>
  mem_range.2 (Colex.forall_lt_mono h.le (fun _ hc => mem_range.1 (hX hc)) b hb)

/-- Initial segments of `Fin N` are initial segments of the naturals. -/
lemma initSeg_map {N r : ℕ} {C : Finset (Finset (Fin N))} (h : Colex.IsInitSeg C r) :
    Colex.IsInitSeg (C.map (mapEmbedding Fin.valEmbedding).toEmbedding) r := by
  constructor
  · intro X hX
    obtain ⟨s, hs, rfl⟩ := mem_map.1 hX
    simpa using h.1 hs
  · rintro X Y hX ⟨h1, h2⟩
    obtain ⟨s, hs, rfl⟩ := mem_map.1 hX
    have hsN : (mapEmbedding Fin.valEmbedding).toEmbedding s ⊆ range N := by
      intro b hb
      obtain ⟨c, -, rfl⟩ := mem_map.1 hb
      exact mem_range.2 c.2
    have hY := range_of_colex_lt hsN h1
    obtain ⟨A', hA', -⟩ := BellSkandera.exists_fin_preimage (N := N) (h := r) (A := {Y})
      (by rw [singleton_subset_iff, mem_powersetCard]; exact ⟨hY, h2⟩)
    obtain ⟨u, -, rfl⟩ := mem_map.1 (hA' ▸ mem_singleton_self Y)
    refine mem_map_of_mem _ (h.2 hs ⟨colex_map_lt.1 h1, ?_⟩)
    simpa using h2

lemma initSeg_comap {N r : ℕ} {C : Finset (Finset (Fin N))}
    (h : Colex.IsInitSeg (C.map (mapEmbedding Fin.valEmbedding).toEmbedding) r) :
    Colex.IsInitSeg C r := by
  constructor
  · intro s hs
    simpa using h.1 (mem_coe.2 (mem_map_of_mem _ hs))
  · rintro s t hs ⟨h1, h2⟩
    have := h.2 (mem_map_of_mem _ hs) (t := t.map Fin.valEmbedding)
      ⟨colex_map_lt.2 h1, by simpa using h2⟩
    obtain ⟨u, hu, he⟩ := mem_map.1 this
    rw [map_injective _ he] at hu
    exact hu

/-- `colexSeg u a` is an initial segment of the colex order with `a` members. The hypothesis
excludes only the case of at least two sets of size zero. -/
theorem colexSeg_spec {u a : ℕ} (h : 1 ≤ u ∨ a ≤ 1) :
    Colex.IsInitSeg (colexSeg u a) u ∧ #(colexSeg u a) = a := by
  have hle : a ≤ (u + a).choose u := by
    rcases h with h | h
    · rw [add_comm]; exact BellSkandera.le_choose_add a u h
    · exact h.trans (Nat.choose_pos (by omega))
  obtain ⟨C, hC, hc⟩ := BellSkandera.exists_isInitSeg (u + a) u a hle
  set C' := C.map (mapEmbedding Fin.valEmbedding).toEmbedding with hC'
  have hI : Colex.IsInitSeg C' u := initSeg_map hC
  have hcard : #C' = a := by rw [hC', card_map, hc]
  have hsub : C' ⊆ powersetCard u (range (u + a)) := by
    intro X hX
    refine mem_powersetCard.2 ⟨?_, hI.1 hX⟩
    obtain ⟨s, -, rfl⟩ := mem_map.1 hX
    intro b hb
    obtain ⟨c, -, rfl⟩ := mem_map.1 hb
    exact mem_range.2 c.2
  suffices colexSeg u a = C' by rw [this]; exact ⟨hI, hcard⟩
  ext X
  rw [colexSeg, mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hn
    refine absurd h2 (not_lt.2 ?_)
    refine hcard.ge.trans (card_le_card fun Z hZ => mem_filter.2 ⟨hsub hZ, ?_⟩)
    by_contra h3
    rcases (not_lt.1 h3).lt_or_eq with h4 | h4
    · exact hn (hI.2 hZ ⟨h4, (mem_powersetCard.1 h1).2⟩)
    · rw [toColex_inj.1 h4] at hn; exact hn hZ
  · intro hX
    refine ⟨hsub hX, ?_⟩
    have : (powersetCard u (range (u + a))).filter (fun Y => toColex Y < toColex X) ⊆
        C'.erase X := by
      intro Y hY
      obtain ⟨h1, h2⟩ := mem_filter.1 hY
      exact mem_erase.2 ⟨fun he => by rw [he] at h2; exact lt_irrefl _ h2,
        hI.2 hX ⟨h2, (mem_powersetCard.1 h1).2⟩⟩
    have h1 := card_le_card this
    rw [card_erase_of_mem hX, hcard] at h1
    have : 0 < #C' := card_pos.2 ⟨X, hX⟩
    omega

lemma colexSeg_subset (u a : ℕ) : colexSeg u a ⊆ powersetCard u (range (u + a)) :=
  filter_subset _ _

lemma shadow_initSeg {u N : ℕ} {C : Finset (Finset ℕ)} (hC : Colex.IsInitSeg C u)
    (hN : C ⊆ powersetCard u (range N)) (i : ℕ) : Colex.IsInitSeg (∂^[i] C) (u - i) := by
  obtain ⟨C', rfl, -⟩ := BellSkandera.exists_fin_preimage hN
  rw [shadow_iterate_map]
  refine initSeg_map ?_
  have := initSeg_comap hC
  clear hC hN
  induction i with
  | zero => simpa using this
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← Nat.sub_sub]
    exact ih.shadow

/-- **Kruskal–Katona** for families of finite sets of naturals. -/
theorem colexShadow_le {u v : ℕ} {𝒜 : Finset (Finset ℕ)} (h : (𝒜 : Set (Finset ℕ)).Sized u) :
    colexShadow u v #𝒜 ≤ #(∂^[u - v] 𝒜) := by
  have hu : 1 ≤ u ∨ #𝒜 ≤ 1 := by
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · right
      refine card_le_one.2 fun X hX Y hY => ?_
      rw [card_eq_zero.1 (h hX), card_eq_zero.1 (h hY)]
    · exact Or.inl hu
  obtain ⟨h1, h2⟩ := colexSeg_spec hu
  obtain ⟨M, hM⟩ := BellSkandera.exists_bound 𝒜
  set N := max M (u + #𝒜)
  have hA : 𝒜 ⊆ powersetCard u (range N) := fun X hX => mem_powersetCard.2
    ⟨fun x hx => mem_range.2 ((hM X hX x hx).trans_le (le_max_left _ _)), h hX⟩
  have hC : colexSeg u #𝒜 ⊆ powersetCard u (range N) :=
    (colexSeg_subset _ _).trans (powersetCard_mono (range_mono (le_max_right _ _)))
  obtain ⟨A', hA', hAs⟩ := BellSkandera.exists_fin_preimage hA
  obtain ⟨C', hC', -⟩ := BellSkandera.exists_fin_preimage hC
  unfold colexShadow
  have hcard : #C' ≤ #A' := by
    have e1 : #C' = #(colexSeg u #𝒜) := by rw [← hC', card_map]
    have e2 : #A' = #𝒜 := by rw [← hA', card_map]
    omega
  rw [← hC'] at h1
  rw [← hC']
  conv_rhs => rw [← hA']
  rw [shadow_iterate_map, shadow_iterate_map, card_map, card_map]
  exact iterated_kk hAs hcard (initSeg_comap h1)

/-- A finite union of nested families is as large as its largest member. -/
lemma card_biUnion_chain {ι : Type*} (I : Finset ι) (F : ι → Finset (Finset ℕ))
    (h : ∀ i ∈ I, ∀ i' ∈ I, F i ⊆ F i' ∨ F i' ⊆ F i) :
    #(I.biUnion F) ≤ I.sup fun i => #(F i) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨i, hi, hmax⟩ := exists_max_image I (fun i => #(F i)) hne
    refine le_trans (card_le_card (t := F i) ?_) (le_sup (f := fun i => #(F i)) hi)
    refine biUnion_subset.2 fun i' hi' => ?_
    rcases h i' hi' i hi with h1 | h1
    · exact h1
    · exact (eq_of_subset_of_card_le h1 (hmax i' hi')).ge

end IntersectingShadowThreshold
