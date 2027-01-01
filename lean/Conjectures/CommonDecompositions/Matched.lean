import Conjectures.CommonDecompositions.Matchings

/-!
# Common decompositions of two graphs

`Matched A B k` says that the edge sets `A` and `B` have a common decomposition into `k`
possibly empty parts. This file collects the ways of building one.
-/

namespace CommonDecompositions

open Finset

variable {V : Type*} [DecidableEq V]

set_option linter.unusedSectionVars false

/-- `A` and `B` split into `k` pairwise corresponding isomorphic parts. -/
def Matched (A B : Finset (Sym2 V)) (k : ℕ) : Prop :=
  ∃ P Q : Fin k → Finset (Sym2 V), Splits A P ∧ Splits B Q ∧ ∀ i, Iso (P i) (Q i)

lemma Matched.symm {A B : Finset (Sym2 V)} {k : ℕ} (h : Matched A B k) : Matched B A k :=
  let ⟨P, Q, hA, hB, hi⟩ := h
  ⟨Q, P, hB, hA, fun i => (hi i).symm⟩

lemma Matched.can {A B : Finset (Sym2 V)} {k : ℕ} (h : Matched A B k) : Can {A, B} k := by
  obtain ⟨P, Q, hA, hB, hi⟩ := h
  refine ⟨P, fun G hG => ?_⟩
  rcases hG with rfl | hG
  · exact ⟨P, hA, fun _ => Iso.refl _⟩
  · rw [Set.mem_singleton_iff] at hG
    exact hG ▸ ⟨Q, hB, hi⟩

/-- Parts indexed by any finite type with at most `k` elements. -/
lemma Matched.of_fintype {ι : Type*} [Fintype ι] {A B : Finset (Sym2 V)} {k : ℕ}
    (P Q : ι → Finset (Sym2 V)) (hA : Splits A P) (hB : Splits B Q) (hi : ∀ i, Iso (P i) (Q i))
    (hk : Fintype.card ι ≤ k) : Matched A B k := by
  classical
  obtain ⟨f⟩ : Nonempty (ι ↪ Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hk)
  set ext : (ι → Finset (Sym2 V)) → Fin k → Finset (Sym2 V) :=
    fun R j => Function.extend f R (fun _ => ∅) j with hext
  have hap : ∀ R i, ext R (f i) = R i := fun R i => f.injective.extend_apply _ _ _
  have hout : ∀ R j, (¬ ∃ i, f i = j) → ext R j = ∅ := fun R j h =>
    Function.extend_apply' _ _ _ h
  have hsplit : ∀ (G : Finset (Sym2 V)) R, Splits G R → Splits G (ext R) := by
    intro G R ⟨hd, hc⟩
    refine ⟨fun a b hab => ?_, fun e => ?_⟩
    · by_cases ha : ∃ i, f i = a
      · by_cases hb : ∃ i, f i = b
        · obtain ⟨i, rfl⟩ := ha
          obtain ⟨j, rfl⟩ := hb
          rw [Function.onFun, hap, hap]
          exact hd fun h => hab (congrArg f h)
        · rw [Function.onFun, hout R b hb]
          exact disjoint_empty_right _
      · rw [Function.onFun, hout R a ha]
        exact disjoint_empty_left _
    · rw [hc]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨f i, by rwa [hap]⟩
      · rintro ⟨j, hj⟩
        by_cases h : ∃ i, f i = j
        · obtain ⟨i, rfl⟩ := h
          exact ⟨i, by rwa [hap] at hj⟩
        · rw [hout R j h] at hj
          exact absurd hj (notMem_empty _)
  refine ⟨ext P, ext Q, hsplit _ _ hA, hsplit _ _ hB, fun j => ?_⟩
  by_cases h : ∃ i, f i = j
  · obtain ⟨i, rfl⟩ := h
    rw [hap, hap]
    exact hi i
  · rw [hout P j h, hout Q j h]
    exact Iso.refl _

lemma Matched.mono {A B : Finset (Sym2 V)} {k l : ℕ} (h : Matched A B k) (hkl : k ≤ l) :
    Matched A B l :=
  let ⟨P, Q, hA, hB, hi⟩ := h
  Matched.of_fintype P Q hA hB hi (by simpa using hkl)

lemma Matched.empty (k : ℕ) : Matched (∅ : Finset (Sym2 V)) ∅ k :=
  ⟨fun _ => ∅, fun _ => ∅, ⟨fun _ _ _ => disjoint_empty_left _, by simp⟩,
    ⟨fun _ _ _ => disjoint_empty_left _, by simp⟩, fun _ => Iso.refl _⟩

/-- Decompositions of disjoint pieces add up. -/
lemma Matched.add {A A' B B' : Finset (Sym2 V)} {k l : ℕ} (h : Matched A B k)
    (h' : Matched A' B' l) (hA : Disjoint A A') (hB : Disjoint B B') :
    Matched (A ∪ A') (B ∪ B') (k + l) := by
  obtain ⟨P, Q, hPA, hQB, hi⟩ := h
  obtain ⟨P', Q', hPA', hQB', hi'⟩ := h'
  have key : ∀ (G G' : Finset (Sym2 V)) (R : Fin k → Finset (Sym2 V))
      (R' : Fin l → Finset (Sym2 V)), Splits G R → Splits G' R' → Disjoint G G' →
      Splits (G ∪ G') (Sum.elim R R') := by
    intro G G' R R' hR hR' hG
    have hsub : ∀ i, R i ⊆ G := fun i e he => (hR.2 e).2 ⟨i, he⟩
    have hsub' : ∀ i, R' i ⊆ G' := fun i e he => (hR'.2 e).2 ⟨i, he⟩
    refine ⟨?_, fun e => ?_⟩
    · rintro (i | i) (j | j) hij <;> simp only [Function.onFun, Sum.elim_inl, Sum.elim_inr]
      · exact hR.1 fun h => hij (congrArg _ h)
      · exact disjoint_of_subset_left (hsub _) (disjoint_of_subset_right (hsub' _) hG)
      · exact (disjoint_of_subset_left (hsub _) (disjoint_of_subset_right (hsub' _) hG)).symm
      · exact hR'.1 fun h => hij (congrArg _ h)
    · rw [mem_union, hR.2, hR'.2]
      constructor
      · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        exacts [⟨Sum.inl i, hi⟩, ⟨Sum.inr i, hi⟩]
      · rintro ⟨i | i, hi⟩
        exacts [Or.inl ⟨i, hi⟩, Or.inr ⟨i, hi⟩]
  refine Matched.of_fintype (Sum.elim P P') (Sum.elim Q Q') (key _ _ _ _ hPA hPA' hA)
    (key _ _ _ _ hQB hQB' hB) ?_ (by simp)
  rintro (i | i)
  exacts [hi i, hi' i]

/-- One part. -/
lemma Matched.single {P Q : Finset (Sym2 V)} (h : Iso P Q) : Matched P Q 1 :=
  ⟨fun _ => P, fun _ => Q,
    ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, by simp⟩,
    ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, by simp⟩, fun _ => h⟩

/-- Group the edges by a key and pair them by a bijection `f : S → T`. -/
lemma Matched.of_fibers {κ : Type*} [DecidableEq κ] {S T : Finset (Sym2 V)}
    (f : Sym2 V → Sym2 V) (hf : Set.InjOn f S) (hT : S.image f = T) (key : Sym2 V → κ)
    (I : Finset κ) (hI : ∀ e ∈ S, key e ∈ I)
    (hiso : ∀ j ∈ I, Iso (S.filter (key · = j)) ((S.filter (key · = j)).image f))
    {k : ℕ} (hk : I.card ≤ k) : Matched S T k := by
  refine Matched.of_fintype (ι := I) (fun j => S.filter (key · = j.1))
    (fun j => (S.filter (key · = j.1)).image f) ⟨?_, fun e => ?_⟩ ⟨?_, fun e => ?_⟩
    (fun j => hiso j.1 j.2) (by simpa using hk)
  · intro i j hij
    exact disjoint_filter.2 fun e _ h1 h2 => hij (Subtype.ext (h1.symm.trans h2))
  · constructor
    · intro he
      exact ⟨⟨key e, hI e he⟩, mem_filter.2 ⟨he, rfl⟩⟩
    · rintro ⟨j, hj⟩
      exact (mem_filter.1 hj).1
  · intro i j hij
    rw [Function.onFun, disjoint_left]
    intro e h1 h2
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
    obtain ⟨y, hy, hxy⟩ := mem_image.1 h2
    rw [mem_filter] at hx hy
    obtain rfl := hf hy.1 hx.1 hxy
    exact hij (Subtype.ext (hx.2.symm.trans hy.2))
  · rw [← hT]
    constructor
    · intro he
      obtain ⟨x, hx, rfl⟩ := mem_image.1 he
      exact ⟨⟨key x, hI x hx⟩, mem_image_of_mem _ (mem_filter.2 ⟨hx, rfl⟩)⟩
    · rintro ⟨j, hj⟩
      exact image_subset_image (filter_subset _ _) hj

/-- A bijection between two finite sets of the same size. -/
lemma exists_injOn_image_eq {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β]
    {s : Finset α} {t : Finset β} (h : s.card = t.card) :
    ∃ f : α → β, s.image f = t ∧ Set.InjOn f s := by
  classical
  let e := Finset.equivOfCardEq h
  refine ⟨fun x => if hx : x ∈ s then (e ⟨x, hx⟩ : β) else Classical.arbitrary β, ?_, ?_⟩
  · ext y
    rw [mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [dite_eq_left hx]
      exact (e ⟨x, hx⟩).2
    · intro hy
      refine ⟨(e.symm ⟨y, hy⟩ : α), (e.symm ⟨y, hy⟩).2, ?_⟩
      rw [dite_eq_left (e.symm ⟨y, hy⟩).2, Subtype.coe_eta, e.apply_symm_apply]
  · intro a ha b hb hab
    rw [mem_coe] at ha hb
    simp only [dite_eq_left ha, dite_eq_left hb] at hab
    exact congrArg Subtype.val (e.injective (Subtype.ext hab))

/-- Equally many single edges. -/
lemma Matched.singles [Finite V] {A B : Finset (Sym2 V)} (hA : Loopless A) (hB : Loopless B)
    {k : ℕ} (h : A.card = B.card) (hk : A.card ≤ k) : Matched A B k := by
  classical
  rcases A.eq_empty_or_nonempty with h0 | ⟨e₀, -⟩
  · subst h0
    rw [card_eq_zero.1 (h.symm.trans card_empty)]
    exact Matched.empty k
  have : Nonempty (Sym2 V) := ⟨e₀⟩
  obtain ⟨f, hf, hfi⟩ := exists_injOn_image_eq h
  refine Matched.of_fibers f hfi hf id A (fun e he => he) (fun j hj => ?_) hk
  have hsj : A.filter (id · = j) = {j} := by
    ext e
    simp only [id, mem_filter, mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hj, h⟩⟩
  rw [hsj, image_singleton]
  refine matching_iso ?_ ?_ (by simp) <;> refine ⟨?_, fun a ha b hb _ _ _ => ?_⟩
  · intro z hz; rw [mem_singleton] at hz; exact hz ▸ hA j hj
  · rw [mem_singleton] at ha hb; rw [ha, hb]
  · intro z hz
    rw [mem_singleton] at hz
    exact hz ▸ hB _ (hf ▸ mem_image_of_mem _ hj)
  · rw [mem_singleton] at ha hb; rw [ha, hb]

/-- Vertex disjoint unions of isomorphic pieces are isomorphic. -/
lemma Iso.union [Finite V] {P Q P' Q' : Finset (Sym2 V)} (h : Iso P Q) (h' : Iso P' Q')
    (hP : VDisj P P') (hQ : VDisj Q Q') : Iso (P ∪ P') (Q ∪ Q') := by
  classical
  have := iso_biUnion (univ : Finset Bool) (fun b => bif b then P else P')
    (fun b => bif b then Q else Q') (by rintro (_ | _) _ <;> simpa)
    (by
      rintro (_ | _) _ (_ | _) _ hab
      exacts [absurd rfl hab, hP.symm, hP, absurd rfl hab])
    (by
      rintro (_ | _) _ (_ | _) _ hab
      exacts [absurd rfl hab, hQ.symm, hQ, absurd rfl hab])
  have e : ∀ X Y : Finset (Sym2 V), (univ : Finset Bool).biUnion (fun b => bif b then X else Y)
      = X ∪ Y := by
    intro X Y
    rw [Fintype.univ_bool, biUnion_insert, singleton_biUnion]
    rfl
  rwa [e, e] at this

end CommonDecompositions
