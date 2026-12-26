import BoyerForts

/-!
# Completing variations of a cut to forts

A triangle on three chosen neighbours of each vertex outside `A` is enough.
There is no need to put conflicts on internal edges of the cut side. Whenever
a removed vertex has exactly one neighbour in the current fort candidate,
add another neighbour from outside the cut side. This vertex can never
trigger a second addition, even if other removed vertices become deficient.
-/

namespace Boyer
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Repair the vertices of `T`, retaining any vertices already added to `R`.
A step removes one vertex from consideration and adds one new neighbour. -/
private theorem repair (F B T R : Finset V) (hR : R ⊆ B)
    (hT : ∀ x ∈ T, 2 ≤ (G.neighborFinset x ∩ B).card) :
    ∃ Q : Finset V, R ⊆ Q ∧ Q ⊆ B ∧ Q.card ≤ R.card + T.card ∧
      ∀ x ∈ T, (G.neighborFinset x ∩ (F ∪ Q)).card ≠ 1 := by
  induction T using Finset.strongInductionOn generalizing R with
  | _ T ih =>
    by_cases done : ∀ x ∈ T, (G.neighborFinset x ∩ (F ∪ R)).card ≠ 1
    · exact ⟨R, Subset.rfl, hR, Nat.le_add_right _ _, done⟩
    push Not at done
    obtain ⟨x, hx, hbad⟩ := done
    have hlt : (G.neighborFinset x ∩ (F ∪ R)).card < (G.neighborFinset x ∩ B).card := by
      rw [hbad]
      exact hT x hx
    obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨hyn, hyB⟩ := mem_inter.mp hy
    obtain ⟨Q, hQ, hQB, hsize, hfix⟩ :=
      ih (T.erase x) (erase_ssubset hx) (insert y R) (insert_subset hyB hR)
        (fun z hz => hT z (mem_of_mem_erase hz))
    have hRQ : R ⊆ Q := (subset_insert y R).trans hQ
    refine ⟨Q, hRQ, hQB, ?_, ?_⟩
    · have := card_insert_le y R
      have := card_erase_add_one hx
      omega
    intro z hz
    by_cases hzx : z = x
    · subst z
      have hsub : G.neighborFinset x ∩ (F ∪ R) ⊆ G.neighborFinset x ∩ (F ∪ Q) :=
        inter_subset_inter_left (union_subset_union_right hRQ)
      have hmem : y ∈ G.neighborFinset x ∩ (F ∪ Q) :=
        mem_inter.mpr ⟨hyn, mem_union_right _ (hQ (mem_insert_self _ _))⟩
      have hstrict := card_lt_card ((ssubset_iff_of_subset hsub).mpr ⟨y, hmem, hy'⟩)
      exact ne_of_gt (hbad ▸ hstrict)
    exact hfix z (mem_erase.mpr ⟨hzx, hz⟩)

/-- An independent set can remove at most one of the three chosen neighbours. -/
private theorem surviving_pair {A : Finset V} (v : V) (x y z : ↥A)
    (hx : x.val ∈ G.neighborFinset v) (hy : y.val ∈ G.neighborFinset v)
    (hz : z.val ∈ G.neighborFinset v) {H : SimpleGraph (↥A)}
    (hxy : H.Adj x y) (hxz : H.Adj x z) (hyz : H.Adj y z)
    {S : Finset (↥A)} (hS : H.IsIndepSet (S : Set (↥A))) :
    2 ≤ (G.neighborFinset v ∩ (A \ S.image Subtype.val)).card := by
  have keep (p : ↥A) (hp : p.val ∈ G.neighborFinset v) (hp' : p ∉ S) :
      p.val ∈ G.neighborFinset v ∩ (A \ S.image Subtype.val) := by
    refine mem_inter.mpr ⟨hp, mem_sdiff.mpr ⟨p.property, ?_⟩⟩
    rintro h
    obtain ⟨q, hq, heq⟩ := mem_image.mp h
    exact hp' (Subtype.val_injective heq ▸ hq)
  have avoid {p q : ↥A} (hp : p ∈ S) (hpq : H.Adj p q) : q ∉ S :=
    fun hq => hS hp hq hpq.ne hpq
  apply one_lt_card.mpr
  by_cases hx' : x ∈ S
  · exact ⟨y.val, keep y hy (avoid hx' hxy), z.val, keep z hz (avoid hx' hxz),
      fun h => hyz.ne (Subtype.ext h)⟩
  refine ⟨x.val, keep x hx hx', ?_⟩
  by_cases hy' : y ∈ S
  · exact ⟨z.val, keep z hz (avoid hy' hyz), fun h => hxz.ne (Subtype.ext h)⟩
  exact ⟨y.val, keep y hy hy', fun h => hxy.ne (Subtype.ext h)⟩

/-- One triangle per exterior vertex suffices to encode deletions from `A`.
Every proper independent set gives a fort after at most one addition per deletion. -/
theorem exists_conflict (A : Finset V) (hA : ∀ v ∈ A, 2 ≤ (G.neighborFinset v ∩ Aᶜ).card)
    (hB : ∀ v ∈ Aᶜ, 3 ≤ (G.neighborFinset v ∩ A).card) :
    ∃ (H : SimpleGraph (↥A)) (_ : DecidableRel H.Adj),
      H.edgeFinset.card ≤ 3 * (Aᶜ).card ∧
      ∀ (S : Finset (↥A)), H.IsIndepSet (S : Set (↥A)) → S.card < A.card →
        ∃ R : Finset V, R ⊆ Aᶜ ∧ R.card ≤ S.card ∧ IsFort G ((A \ S.image Subtype.val) ∪ R) := by
  have triples (v : ↥(Aᶜ)) : ∃ x y z : ↥A, x.val ∈ G.neighborFinset v.val ∧
      y.val ∈ G.neighborFinset v.val ∧ z.val ∈ G.neighborFinset v.val ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.mp (hB v.val v.property)
    obtain ⟨hx, hxA⟩ := mem_inter.mp hx
    obtain ⟨hy, hyA⟩ := mem_inter.mp hy
    obtain ⟨hz, hzA⟩ := mem_inter.mp hz
    exact ⟨⟨x, hxA⟩, ⟨y, hyA⟩, ⟨z, hzA⟩, hx, hy, hz, fun h => hxy (congrArg Subtype.val h),
      fun h => hxz (congrArg Subtype.val h), fun h => hyz (congrArg Subtype.val h)⟩
  choose x y z hx hy hz hxy hxz hyz using triples
  let triangle (v : ↥(Aᶜ)) : Finset (Sym2 (↥A)) :=
    {s(x v, y v), s(x v, z v), s(y v, z v)}
  let E := univ.biUnion triangle
  let H := SimpleGraph.fromEdgeSet (E : Set (Sym2 (↥A)))
  refine ⟨H, inferInstance, ?_, ?_⟩
  · refine le_trans (b := E.card) (card_le_card ?_) ?_
    · intro e he
      have he' := (@mem_edgeFinset _ H e H.fintypeEdgeSet).mp he
      unfold H at he'
      rw [edgeSet_fromEdgeSet] at he'
      exact he'.1
    have htri (v : ↥(Aᶜ)) (_ : v ∈ univ) : (triangle v).card ≤ 3 := by
      unfold triangle
      apply (card_insert_le _ _).trans
      have := card_insert_le s(x v, z v) ({s(y v, z v)} : Finset (Sym2 (↥A)))
      rw [card_singleton] at this
      omega
    simpa only [card_univ, Fintype.card_coe, mul_comm] using
      card_biUnion_le_card_mul univ triangle 3 htri
  intro S hS hsize
  have hT : S.image Subtype.val ⊆ A := by
    intro v hv
    obtain ⟨w, _, rfl⟩ := mem_image.mp hv
    exact w.property
  have hcard := card_image_of_injective S Subtype.val_injective
  obtain ⟨R, _, hR, hsizeR, hfix⟩ :=
    repair G (A \ S.image Subtype.val) Aᶜ (S.image Subtype.val) ∅ (empty_subset _)
      (fun v hv => hA v (hT hv))
  refine ⟨R, hR, by simpa only [card_empty, zero_add, hcard] using hsizeR, ?_, ?_⟩
  · have hpos : (A \ S.image Subtype.val).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hT, hcard]
      exact Nat.sub_pos_of_lt hsize
    exact hpos.mono subset_union_left
  intro v hv
  by_cases hvA : v ∈ A
  · apply hfix
    by_contra h
    exact hv (mem_union_left _ (mem_sdiff.mpr ⟨hvA, h⟩))
  let w : ↥(Aᶜ) := ⟨v, mem_compl.mpr hvA⟩
  have edge {p q : ↥A} (hpq : p ≠ q) (he : s(p, q) ∈ triangle w) : H.Adj p q :=
    (fromEdgeSet_adj _).mpr ⟨mem_biUnion.mpr ⟨w, mem_univ _, he⟩, hpq⟩
  have hkeep := surviving_pair G v (x w) (y w) (z w) (hx w) (hy w) (hz w)
    (edge (hxy w) (by simp [triangle])) (edge (hxz w) (by simp [triangle]))
    (edge (hyz w) (by simp [triangle])) hS
  exact ne_of_gt (lt_of_lt_of_le hkeep (card_le_card (inter_subset_inter_left subset_union_left)))

end Boyer
