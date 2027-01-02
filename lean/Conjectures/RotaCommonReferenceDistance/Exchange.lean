import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Set.Card

/-!
# Exchange labellings and bases in a column

Every base `R` of a matroid can be labelled by a reference base `B` so that common elements label
themselves and every other element can replace its label in `B` (`exists_isExchangeLabelling`).
A family of elements labelled in this way spans the labels whenever the fundamental-circuit
dependencies between its nonreference elements have no directed cycle
(`label_mem_closure_of_acyclic`).
-/

open Set

namespace RotaCommonReferenceDistance

variable {α : Type*}

/-- A decomposition of the rows `Bs i` into transversal bases.  Row `i` is the base `Bs i`, and
`T i a` is the element that it contributes to column `a`.  Every element of a row is used in
exactly one column, and the entries of a column are distinct and form a base.  Equal elements in
different rows are different occurrences. -/
structure IsTransversalDecomposition {ι κ : Type*} (M : Matroid α) (Bs : ι → Set α)
    (T : ι → κ → α) : Prop where
  row : ∀ i, BijOn (T i) univ (Bs i)
  injective : ∀ a, Function.Injective fun i => T i a
  isBase : ∀ a, M.IsBase (range fun i => T i a)

/-- An exchange labelling of the base `R` by the reference base `B`: `r x` is the element of `R`
with label `x ∈ B`.  Common elements are labelled by themselves, and every other element may
replace its label in `B`. -/
structure IsExchangeLabelling (M : Matroid α) (B R : Set α) (r : α → α) : Prop where
  bijOn : BijOn r B R
  fixed : ∀ x ∈ B ∩ R, r x = x
  exchange : ∀ x ∈ B \ R, M.IsBase (insert (r x) (B \ {x}))

section Labelling

variable {M : Matroid α} {B R : Set α} {r : α → α}

lemma IsExchangeLabelling.eq_self_iff (h : IsExchangeLabelling M B R r) {x : α} (hx : x ∈ B) :
    r x = x ↔ x ∈ R :=
  ⟨fun hxr => hxr ▸ h.bijOn.mapsTo hx, fun hxR => h.fixed x ⟨hx, hxR⟩⟩

lemma IsExchangeLabelling.notMem (h : IsExchangeLabelling M B R r) {x : α} (hx : x ∈ B)
    (hne : r x ≠ x) : r x ∉ B := fun hB => hne
  (h.bijOn.injOn hB hx (h.fixed _ ⟨hB, h.bijOn.mapsTo hx⟩))

lemma IsExchangeLabelling.mem_fundCircuit (h : IsExchangeLabelling M B R r) (hB : M.IsBase B)
    {x : α} (hx : x ∈ B) (hne : r x ≠ x) : x ∈ M.fundCircuit (r x) B := by
  have hb := h.exchange x ⟨hx, fun hR => hne (h.fixed x ⟨hx, hR⟩)⟩
  have hE : r x ∈ M.E := hb.subset_ground (mem_insert _ _)
  have hn := h.notMem hx hne
  rw [hB.indep.mem_fundCircuit_iff (by rwa [hB.closure_eq]) hn,
    ← insert_sdiff_singleton_comm hne]
  exact hb.indep

/-- **Exchange labellings exist**, by Hall's theorem for fundamental circuits. -/
theorem exists_isExchangeLabelling (hB : M.IsBase B) (hR : M.IsBase R) (hfin : B.Finite) :
    ∃ r, IsExchangeLabelling M B R r := by
  classical
  have hRfin : R.Finite := hB.finite_of_finite hfin hR
  have f1 : (R \ B).Finite := hRfin.sdiff
  have f2 : (B \ R).Finite := hfin.sdiff
  have := f1.fintype
  let t : ↥(R \ B) → Finset α := fun e => f2.toFinset.filter fun x => x ∈ M.fundCircuit e.1 B
  have hall : ∀ s : Finset ↥(R \ B), s.card ≤ (s.biUnion t).card := by
    intro s
    have hX : ((s.image Subtype.val : Finset α) : Set α) ⊆ R \ B := by
      intro e he
      obtain ⟨e', _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
      exact e'.2
    have hind : M.Indep (((s.image Subtype.val : Finset α) : Set α) ∪ (B ∩ R)) :=
      hR.indep.subset (union_subset (hX.trans sdiff_subset) inter_subset_right)
    have hY : ((s.biUnion t : Finset α) : Set α) ⊆ B \ R := by
      intro y hy
      obtain ⟨e, _, hy⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hy)
      simpa using (Finset.mem_filter.1 hy).1
    have hcl : ((s.image Subtype.val : Finset α) : Set α) ∪ (B ∩ R) ⊆
        M.closure (((s.biUnion t : Finset α) : Set α) ∪ (B ∩ R)) := by
      have hgr : ((s.biUnion t : Finset α) : Set α) ∪ (B ∩ R) ⊆ M.E :=
        union_subset ((hY.trans sdiff_subset).trans hB.subset_ground)
          (inter_subset_left.trans hB.subset_ground)
      refine union_subset ?_ (subset_union_right.trans (M.subset_closure _ hgr))
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
      have hC := hB.fundCircuit_isCircuit (hR.subset_ground e'.2.1) e'.2.2
      refine M.closure_subset_closure ?_ (hC.mem_closure_sdiff_singleton_of_mem
        (M.mem_fundCircuit e'.1 B))
      rintro y ⟨hy, hye⟩
      have hyB : y ∈ B := (mem_insert_iff.1 (M.fundCircuit_subset_insert _ _ hy)).resolve_left hye
      by_cases hyR : y ∈ R
      · exact Or.inr ⟨hyB, hyR⟩
      · exact Or.inl (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨e', he',
          Finset.mem_filter.2 ⟨by simpa using ⟨hyB, hyR⟩, hy⟩⟩))
    have h1 := (hind.encard_le_eRk_of_subset hcl).trans
      ((M.eRk_closure_eq _).le.trans (M.eRk_le_encard _))
    rw [encard_union_eq (disjoint_left.2 fun e he he' => (hX he).2 he'.1),
      encard_union_eq (disjoint_left.2 fun e he he' => (hY he).2 he'.2),
      encard_coe_eq_coe_finsetCard, encard_coe_eq_coe_finsetCard,
      Finset.card_image_of_injective _ Subtype.val_injective] at h1
    have h2 : (B ∩ R).encard ≠ ⊤ := encard_ne_top_iff.2 (hfin.inter_of_left _)
    exact_mod_cast (ENat.add_le_add_iff_right h2).1 h1
  obtain ⟨g, hg1, hg2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hg : ∀ e, g e ∈ B \ R ∧ g e ∈ M.fundCircuit e.1 B := fun e => by
    simpa [t, and_assoc] using hg2 e
  have hsurj : ∀ x ∈ B \ R, ∃ e, g e = x := by
    have h1 : range g = B \ R := by
      have hsub : range g ⊆ B \ R := range_subset_iff.2 fun e => (hg e).1
      refine f2.eq_of_subset_of_encard_le' hsub ?_
      rw [hB.encard_sdiff_comm hR, ← image_univ, hg1.encard_image, encard_univ,
        ← ENat.card_coe_set_eq]
    intro x hx
    rw [← h1] at hx
    exact hx
  choose! k hk using fun x (hx : x ∈ B \ R) =>
    (⟨(hsurj x hx).choose.1, (hsurj x hx).choose, rfl, (hsurj x hx).choose_spec⟩ :
      ∃ y : α, ∃ e : ↥(R \ B), e.1 = y ∧ g e = x)
  refine ⟨fun x => if x ∈ R then x else k x, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    dsimp only
    split_ifs with h
    · exact h
    · obtain ⟨e, he, _⟩ := hk x ⟨hx, h⟩
      exact he ▸ e.2.1
  · intro x hx y hy hxy
    dsimp only at hxy
    split_ifs at hxy with h1 h2 h2
    · exact hxy
    · obtain ⟨e, he, _⟩ := hk y ⟨hy, h2⟩
      exact absurd hx (hxy ▸ he ▸ e.2.2)
    · obtain ⟨e, he, _⟩ := hk x ⟨hx, h1⟩
      exact absurd hy (hxy ▸ he ▸ e.2.2)
    · obtain ⟨e, he, hex⟩ := hk x ⟨hx, h1⟩
      obtain ⟨e', he', hex'⟩ := hk y ⟨hy, h2⟩
      have : e = e' := Subtype.ext (by rw [he, he', hxy])
      rw [← hex, ← hex', this]
  · intro y hy
    by_cases hyB : y ∈ B
    · exact ⟨y, hyB, ite_eq_left hy⟩
    · have h1 := (hg ⟨y, hy, hyB⟩).1
      refine ⟨g ⟨y, hy, hyB⟩, h1.1, ?_⟩
      dsimp only
      rw [ite_eq_right h1.2]
      obtain ⟨e, he, hex⟩ := hk _ h1
      rw [← he, hg1 hex]
  · intro x hx
    exact ite_eq_left hx.2
  · intro x hx
    obtain ⟨e, he, hex⟩ := hk x hx
    rw [ite_eq_right hx.2, ← he]
    have hxe : e.1 ≠ x := fun h => e.2.2 (h ▸ hx.1)
    refine hB.exchange_isBase_of_indep e.2.2 ?_
    rw [insert_sdiff_singleton_comm hxe, ← hB.indep.mem_fundCircuit_iff
      (by rw [hB.closure_eq]; exact hR.subset_ground e.2.1) e.2.2, ← hex]
    exact (hg e).2

end Labelling

section Column

variable {M : Matroid α} {B : Set α} {J : Type*}

/-- **Acyclic columns span their labels.**  The entry `ent j` is either its label `lab j` or an
element outside `B` whose fundamental circuit contains the label.  Suppose that every nonempty set
`S` of nonreference positions has a member whose circuit meets `B` only in its own label and in
labels of positions outside `S`.  Then every label lies in the closure of the entries. -/
theorem label_mem_closure_of_acyclic (hB : M.IsBase B) (lab ent : J → α)
    (hE : ∀ j, ent j ∈ M.E)
    (h : ∀ j, ent j = lab j ∨ ent j ∉ B ∧ lab j ∈ M.fundCircuit (ent j) B)
    (hacyc : ∀ S : Set J, S.Nonempty → (∀ j ∈ S, ent j ≠ lab j) →
      ∃ j ∈ S, ∀ y ∈ M.fundCircuit (ent j) B, y ∈ B → y ≠ lab j → ∃ k ∉ S, lab k = y) (j : J) :
    lab j ∈ M.closure (range ent) := by
  have hsub : range ent ⊆ M.closure (range ent) :=
    M.subset_closure _ (by rintro _ ⟨j, rfl⟩; exact hE j)
  by_contra hj
  obtain ⟨k, hk, hk'⟩ := hacyc {j | lab j ∉ M.closure (range ent)} ⟨j, hj⟩
    (fun k hk hh => hk (hh ▸ hsub (mem_range_self k)))
  refine hk ?_
  rcases h k with h1 | ⟨h1, h2⟩
  · exact h1 ▸ hsub (mem_range_self k)
  have hC := hB.fundCircuit_isCircuit (hE k) h1
  refine M.closure_subset_closure_of_subset_closure ?_ (hC.mem_closure_sdiff_singleton_of_mem h2)
  rintro y ⟨hy, hyk⟩
  rcases mem_insert_iff.1 (M.fundCircuit_subset_insert _ _ hy) with rfl | hyB
  · exact hsub (mem_range_self k)
  · obtain ⟨l, hl, rfl⟩ := hk' y hy hyB hyk
    exact not_not.1 hl

/-- As many elements as the rank that span a base are distinct and form a base. -/
theorem injective_and_isBase_of_subset_closure [Fintype J] (hB : M.IsBase B)
    (hr : M.eRank = Fintype.card J) {ent : J → α} (hE : ∀ j, ent j ∈ M.E)
    (h : B ⊆ M.closure (range ent)) : Function.Injective ent ∧ M.IsBase (range ent) := by
  have hE' : range ent ⊆ M.E := by rintro _ ⟨j, rfl⟩; exact hE j
  have hsp : M.Spanning (range ent) := by
    rw [M.spanning_iff_closure_eq hE']
    refine (M.closure_subset_ground _).antisymm ?_
    rw [← hB.closure_eq]
    exact M.closure_subset_closure_of_subset_closure h
  obtain ⟨B', hB', hBs⟩ := hsp.exists_isBase_subset
  have h1 : B'.encard = Fintype.card J := hB'.encard_eq_eRank.trans hr
  have h2 : (range ent).encard ≤ Fintype.card J := by
    rw [← image_univ]
    exact (encard_image_le _ _).trans (by rw [encard_univ, ENat.card_eq_coe_fintype_card])
  have h3 : B' = range ent := (finite_range ent).eq_of_subset_of_encard_le' hBs
    (h2.trans h1.ge)
  refine ⟨?_, h3 ▸ hB'⟩
  rw [← injOn_univ]
  refine finite_univ.injOn_of_encard_image_eq ?_
  rw [image_univ, ← h3, h1, encard_univ, ENat.card_eq_coe_fintype_card]

end Column

end RotaCommonReferenceDistance
