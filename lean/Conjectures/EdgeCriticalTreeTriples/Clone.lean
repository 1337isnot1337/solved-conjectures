import Conjectures.EdgeCriticalTreeTriples.Stability

/-!
# Cloning a vertex class, and the cover construction
-/

namespace EdgeCriticalTreeTriples

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α} [DecidableRel T.Adj]

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The system on `C` and `k` new points: the triples of `H` in `C`, each pair of `F` with each new
point, and each member of `W` with each pair of new points. -/
def cloned (H : Finset (Finset V)) (C W : Finset V) (F : Finset (Finset V)) (k : ℕ) :
    Finset (Finset (C ⊕ Fin k)) :=
  ({h ∈ H | h ⊆ C}.image fun h => (h.subtype (· ∈ C)).map Function.Embedding.inl) ∪
    ((F ×ˢ univ).image fun q => insert (Sum.inr q.2)
      ((q.1.subtype (· ∈ C)).map Function.Embedding.inl)) ∪
    (((W.subtype (· ∈ C)) ×ˢ powersetCard 2 univ).image fun q => insert (Sum.inl q.1)
      (q.2.map Function.Embedding.inr))

omit [DecidableEq α] [Fintype V] in
/-- Cloning a class of enough similar vertices keeps the number of triples and admissibility. -/
theorem clone_bound {H : Finset (Finset V)} (hfree : ExpansionFree T H) {C W Q : Finset V}
    (hWC : W ⊆ C) (hQC : Disjoint Q C) (hQ : Fintype.card α + #T.edgeFinset ≤ #Q)
    {F : Finset (Finset V)} (hF : ∀ e ∈ F, e ⊆ C ∧ #e = 2) (hFH : ∀ e ∈ F, ∀ y ∈ Q, insert y e ∈ H)
    (hWH : ∀ w ∈ W, ∀ y ∈ Q, ∀ y' ∈ Q, y ≠ y' → {w, y, y'} ∈ H) (k : ℕ) :
    #{h ∈ H | h ⊆ C} + #F * k + #W * k.choose 2 ≤ exTriples (#C + k) T := by
  classical
  have hval : ∀ e : Finset V, e ⊆ C → ∀ ι : C ⊕ Fin k → V, (∀ c : C, ι (.inl c) = c) →
      ((e.subtype (· ∈ C)).map Function.Embedding.inl).image ι = e := by
    intro e he ι hι
    ext v
    simp only [mem_image, mem_map, mem_subtype, Function.Embedding.inl_apply]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩; rwa [hι]
    · intro hv; exact ⟨_, ⟨⟨v, he hv⟩, hv, rfl⟩, hι _⟩
  have hsize : ∀ e : Finset V, e ⊆ C → #((e.subtype (· ∈ C)).map Function.Embedding.inl :
      Finset (C ⊕ Fin k)) = #e := by
    intro e he
    rw [card_map, ← card_map (Function.Embedding.subtype (· ∈ C)), subtype_map_of_mem he]
  have hfree' : ExpansionFree T (cloned H C W F k) := by
    constructor
    · intro h hh
      simp only [cloned, mem_union, mem_image] at hh
      rcases hh with (⟨h, hh, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
      · obtain ⟨h1, h2⟩ := mem_filter.1 hh
        rw [hsize h h2]; exact hfree.1 h h1
      · have := hF q.1 (mem_product.1 hq).1
        rw [card_insert_of_notMem (by simp), hsize _ this.1, this.2]
      · rw [card_insert_of_notMem (by simp), card_map,
          (mem_powersetCard.1 (mem_product.1 hq).2).2]
    · rintro ⟨φ, hφ⟩
      -- send the used new points to distinct members of `Q`
      let U : Finset (Fin k) := {i | ∃ v, φ v = .inr i}
      have hU : #U ≤ #Q := by
        refine le_trans ?_ hQ
        have h1 : U.image Sum.inr ⊆ univ.image φ := by
          intro v hv
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
          obtain ⟨w, hw⟩ := (mem_filter.1 hi).2
          exact mem_image.2 ⟨w, mem_univ _, hw⟩
        have h2 := (card_le_card h1).trans card_image_le
        rw [card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_sum] at h2
        rwa [show Fintype.card T.edgeSet = #T.edgeFinset from (T.edgeFinset_card).symm] at h2
      obtain ⟨j, hj⟩ : ∃ j : U → Q, Function.Injective j := by
        have : Fintype.card U ≤ Fintype.card Q := by simpa using hU
        obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le this
        exact ⟨j, j.injective⟩
      by_cases hQe : Q.Nonempty
      swap
      · rw [not_nonempty_iff_eq_empty] at hQe
        have h0 : IsEmpty α := by
          rw [← Fintype.card_eq_zero_iff]; simp [hQe] at hQ; omega
        exact hfree.2 ⟨⟨fun v => v.elim (fun a => isEmptyElim a)
          fun e => isEmptyElim (Quot.out e.1).1, fun v => v.elim (fun a => isEmptyElim a)
          fun e => isEmptyElim (Quot.out e.1).1⟩, fun e => isEmptyElim (Quot.out e.1).1⟩
      obtain ⟨q₀, hq₀⟩ := hQe
      let ι : C ⊕ Fin k → V := Sum.elim (↑) fun i => if h : i ∈ U then (j ⟨i, h⟩ : V) else q₀
      have hιQ : ∀ i, ι (.inr i) ∈ Q := by
        intro i
        by_cases h : i ∈ U
        · simp only [ι, Sum.elim_inr, h, dite_true]; exact (j ⟨i, h⟩).2
        · simpa only [ι, Sum.elim_inr, h, dite_false] using hq₀
      have hιinj : Function.Injective (ι ∘ φ) := by
        intro a b hab
        have hU' : ∀ a i, φ a = .inr i → i ∈ U := fun a i h => mem_filter.2 ⟨mem_univ _, a, h⟩
        apply φ.injective
        simp only [Function.comp] at hab
        rcases ha : φ a with c | i <;> rcases hb : φ b with c' | i' <;> rw [ha, hb] at hab
        · exact congrArg _ (Subtype.ext hab)
        · exact absurd (hab ▸ c.2 : ι (.inr i') ∈ C) (disjoint_left.1 hQC (hιQ i'))
        · exact absurd (hab ▸ c'.2 : ι (.inr i) ∈ C) (disjoint_left.1 hQC (hιQ i))
        · have h1 := hU' a i ha
          have h2 := hU' b i' hb
          simp only [ι, Sum.elim_inr, h1, h2, dite_true] at hab
          have := hj (Subtype.ext hab)
          rw [Subtype.mk.injEq] at this; rw [this]
      refine hfree.2 ⟨⟨ι ∘ φ, hιinj⟩, fun e => ?_⟩
      have he := hφ e
      have hmap : (expansionEdge T e).map ⟨ι ∘ φ, hιinj⟩ = ((expansionEdge T e).map φ).image ι := by
        rw [map_eq_image, map_eq_image, image_image]; rfl
      have hc3 : #(((expansionEdge T e).map φ).image ι) = #((expansionEdge T e).map φ) := by
        rw [← hmap, card_map, card_map]
      rw [hmap]
      generalize (expansionEdge T e).map φ = h at he hc3 ⊢
      simp only [cloned, mem_union, mem_image] at he
      rcases he with (⟨h, hh, rfl⟩ | ⟨⟨e, i⟩, hq, rfl⟩) | ⟨⟨w, s⟩, hq, rfl⟩
      · obtain ⟨h1, h2⟩ := mem_filter.1 hh
        rwa [hval h h2 ι fun c => rfl]
      · have heF := (mem_product.1 hq).1
        rw [image_insert, hval e (hF e heF).1 ι fun c => rfl]
        exact hFH e heF _ (hιQ i)
      · obtain ⟨hw, hs⟩ := mem_product.1 hq
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hs).2
        have hw' : (w : V) ∈ W := by simpa using hw
        have himg : (insert (Sum.inl w) (({a, b} : Finset (Fin k)).map Function.Embedding.inr) :
            Finset (C ⊕ Fin k)).image ι = {(w : V), ι (.inr a), ι (.inr b)} := by
          simp only [map_insert, map_singleton, image_insert, image_singleton]; rfl
        have hc3' : #({(w : V), ι (.inr a), ι (.inr b)} : Finset V) = 3 := by
          rw [← himg]; refine hc3.trans ?_
          rw [card_insert_of_notMem (by simp), card_map, card_pair hab]
        rw [himg]
        refine hWH w hw' _ (hιQ a) _ (hιQ b) fun h => ?_
        rw [h] at hc3'; simp at hc3'
        have := card_le_two (a := (w : V)) (b := ι (.inr b)); omega
  have hle := card_le_exTriples hfree'
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hle
  refine le_trans (le_of_eq ?_) hle
  -- the three kinds are counted injectively and are disjoint
  have hsub_inj : ∀ e e' : Finset V, e ⊆ C → e' ⊆ C →
      ((e.subtype (· ∈ C)).map Function.Embedding.inl : Finset (C ⊕ Fin k)) =
        (e'.subtype (· ∈ C)).map Function.Embedding.inl → e = e' := by
    intro e e' he he' h
    rw [← subtype_map_of_mem he, map_injective _ h, subtype_map_of_mem he']
  have hr : ∀ (h : Finset (C ⊕ Fin k)) (e : Finset V) (i : Fin k),
      Sum.inr i ∉ ((e.subtype (· ∈ C)).map Function.Embedding.inl : Finset (C ⊕ Fin k)) := by simp
  rw [cloned, card_union_of_disjoint, card_union_of_disjoint, card_image_of_injOn,
    card_image_of_injOn, card_image_of_injOn, card_product, card_product, card_powersetCard,
    card_univ, Fintype.card_fin, ← card_map (Function.Embedding.subtype (· ∈ C)) (s := W.subtype _),
    subtype_map_of_mem hWC]
  · rintro ⟨w, s⟩ - ⟨w', s'⟩ - h
    simp only at h
    have h1 : w = w' := by
      have : Sum.inl w ∈ insert (Sum.inl w') (s'.map Function.Embedding.inr :
        Finset (C ⊕ Fin k)) := by rw [← h]; simp
      simpa using this
    subst h1
    have h2 : (s.map Function.Embedding.inr : Finset (C ⊕ Fin k)) = s'.map Function.Embedding.inr := by
      rw [← erase_insert (a := Sum.inl w) (s := s.map Function.Embedding.inr) (by simp), h,
        erase_insert (by simp)]
    rw [map_injective _ h2]
  · rintro ⟨e, i⟩ he ⟨e', i'⟩ he' h
    simp only at h
    simp only [coe_product, Set.mem_prod, mem_coe] at he he'
    have h1 : i = i' := by
      have : Sum.inr i ∈ insert (Sum.inr i') ((e'.subtype (· ∈ C)).map Function.Embedding.inl :
        Finset (C ⊕ Fin k)) := by rw [← h]; simp
      simpa using this
    subst h1
    have h2 : ((e.subtype (· ∈ C)).map Function.Embedding.inl : Finset (C ⊕ Fin k)) =
        (e'.subtype (· ∈ C)).map Function.Embedding.inl := by
      rw [← erase_insert (a := Sum.inr i) (s := (e.subtype (· ∈ C)).map Function.Embedding.inl)
        (by simp), h, erase_insert (by simp)]
    rw [hsub_inj e e' (hF e he.1).1 (hF e' he'.1).1 h2]
  · intro h hh h' hh' he
    exact hsub_inj h h' (mem_filter.1 hh).2 (mem_filter.1 hh').2 he
  · rw [disjoint_left]
    intro h h1 h2
    obtain ⟨h, -, rfl⟩ := mem_image.1 h1
    obtain ⟨q, -, h2⟩ := mem_image.1 h2
    have : Sum.inr q.2 ∈ ((h.subtype (· ∈ C)).map Function.Embedding.inl :
      Finset (C ⊕ Fin k)) := by rw [← h2]; simp
    simp at this
  · rw [disjoint_left]
    intro h h1 h2
    obtain ⟨⟨w, s⟩, hs, rfl⟩ := mem_image.1 h2
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 (mem_product.1 hs).2).2
    rcases mem_union.1 h1 with h1 | h1
    · obtain ⟨h, -, h1⟩ := mem_image.1 h1
      have : Sum.inr a ∈ ((h.subtype (· ∈ C)).map Function.Embedding.inl :
        Finset (C ⊕ Fin k)) := by rw [h1]; simp
      simp at this
    · obtain ⟨⟨e, i⟩, -, h1⟩ := mem_image.1 h1
      have m1 : Sum.inr a ∈ insert (Sum.inr i) ((e.subtype (· ∈ C)).map Function.Embedding.inl :
        Finset (C ⊕ Fin k)) := by rw [h1]; simp
      have m2 : Sum.inr b ∈ insert (Sum.inr i) ((e.subtype (· ∈ C)).map Function.Embedding.inl :
        Finset (C ⊕ Fin k)) := by rw [h1]; simp
      simp at m1 m2
      exact hab (m1.trans m2.symm)

omit [Fintype α] [DecidableEq α] [DecidableRel T.Adj] [Fintype V] in
/-- A system all of whose triples meet a small set has no copy. -/
theorem free_of_cover {H : Finset (Finset V)} (hH : IsTripleSystem H) {W : Finset V}
    (hW : (#W : ℕ∞) < T.vertexCoverNum) (hc : ∀ h ∈ H, ∃ w ∈ W, w ∈ h) : ExpansionFree T H := by
  classical
  refine ⟨hH, fun hcon => ?_⟩
  obtain ⟨f, g, hf, hg, hfg, hT⟩ := hcon.exists_maps
  -- replace a private vertex by an end of its edge
  let r : V → Set α := fun w => {a | f a = w ∨ ∃ e : T.edgeSet, g e = w ∧ a = (Quot.out e.1).1}
  have hr : ∀ w, (r w).Subsingleton := by
    intro w a ha b hb
    rcases ha with ha | ⟨e, he, rfl⟩ <;> rcases hb with hb | ⟨e', he', rfl⟩
    · exact hf (ha.trans hb.symm)
    · exact absurd (he'.trans ha.symm) (hfg _ _)
    · exact absurd (he.trans hb.symm) (hfg _ _)
    · rw [hg (he.trans he'.symm)]
  have hcov : T.IsVertexCover (⋃ w ∈ W, r w) := by
    intro a b hab
    obtain ⟨w, hw, hwh⟩ := hc _ (hT a b hab)
    simp only [Set.mem_iUnion]
    simp only [mem_insert, mem_singleton] at hwh
    rcases hwh with h | h | h
    · exact .inl ⟨w, hw, .inl h.symm⟩
    · exact .inr ⟨w, hw, .inl h.symm⟩
    · have hm := Sym2.out_fst_mem s(a, b)
      rcases Sym2.mem_iff.1 hm with h' | h'
      · exact .inl ⟨w, hw, .inr ⟨⟨s(a, b), hab⟩, h.symm, h'.symm⟩⟩
      · exact .inr ⟨w, hw, .inr ⟨⟨s(a, b), hab⟩, h.symm, h'.symm⟩⟩
  refine absurd (hcov.vertexCoverNum_le.trans ?_) (not_le.2 hW)
  clear hc hW hcov
  induction W using Finset.induction with
  | empty => simp
  | insert w W hw ih =>
    rw [set_biUnion_insert, card_insert_of_notMem hw]
    refine (Set.encard_union_le _ _).trans ?_
    rw [add_comm]; push_cast
    exact add_le_add ih (Set.encard_le_one_iff_subsingleton.2 (hr w))

end

omit [Fintype α] [DecidableEq α] [DecidableRel T.Adj] in
/-- The cover construction: the triples with one vertex in a `t`-set. -/
theorem cover_lower {t : ℕ} (hτ : T.vertexCoverNum = (t + 1 : ℕ)) (k : ℕ) :
    t * k.choose 2 ≤ exTriples (t + k) T := by
  classical
  let H : Finset (Finset (Fin t ⊕ Fin k)) :=
    ((univ : Finset (Fin t)) ×ˢ powersetCard 2 (univ : Finset (Fin k))).image fun q =>
      insert (Sum.inl q.1) (q.2.map Function.Embedding.inr)
  have hfree : ExpansionFree T H := by
    refine free_of_cover (W := univ.map Function.Embedding.inl) ?_ ?_ ?_
    · intro h hh
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hh
      rw [card_insert_of_notMem (by simp), card_map, (mem_powersetCard.1 (mem_product.1 hq).2).2]
    · rw [hτ, card_map, card_univ, Fintype.card_fin]; exact_mod_cast Nat.lt_succ_self t
    · intro h hh
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hh
      exact ⟨.inl q.1, by simp, by simp⟩
  have hle := card_le_exTriples hfree
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle
  refine le_trans (le_of_eq ?_) hle
  rw [card_image_of_injOn, card_product, card_powersetCard, card_univ, card_univ, Fintype.card_fin,
    Fintype.card_fin]
  rintro ⟨w, s⟩ - ⟨w', s'⟩ - h
  simp only at h
  have h1 : w = w' := by
    have : Sum.inl w ∈ insert (Sum.inl w') (s'.map Function.Embedding.inr :
      Finset (Fin t ⊕ Fin k)) := by rw [← h]; simp
    simpa using this
  subst h1
  have h2 : (s.map Function.Embedding.inr : Finset (Fin t ⊕ Fin k)) =
      s'.map Function.Embedding.inr := by
    rw [← erase_insert (a := Sum.inl w) (s := s.map Function.Embedding.inr) (by simp), h,
      erase_insert (by simp)]
  rw [map_injective _ h2]

end EdgeCriticalTreeTriples
