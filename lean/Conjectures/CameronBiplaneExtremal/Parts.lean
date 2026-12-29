import Conjectures.CameronBiplaneExtremal.Grouping
import Mathlib.Order.Interval.Finset.Nat

/-!
# Partitions without conflicts

The random partitions in the definition of the blocks of type 2. Instead of a uniformly random
partition into parts of size at most `k`, every element gets one of `M` random labels, and the set
of elements with a given `c` and a given label is cut into pieces of size at most `k`. As in the
written proof, an element that takes part in a conflict becomes a part of its own.
-/

namespace CameronBiplaneExtremal

open Finset

/-- A finite set can be cut into at most `|A| / k + 1` pieces of size at most `k`. -/
lemma exists_chunks {T : Type*} [DecidableEq T] (A : Finset T) {k : ℕ} (hk : 0 < k) :
    ∃ e : T → ℕ, (∀ j, (A.filter fun t => e t = j).card ≤ k) ∧
      k * (A.image e).card ≤ A.card + k := by
  classical
  let φ := A.equivFin
  let idx : T → ℕ := fun t => if h : t ∈ A then (φ ⟨t, h⟩ : ℕ) else 0
  have hinj : Set.InjOn idx A := by
    intro t ht t' ht' h
    rw [mem_coe] at ht ht'
    simp only [idx, ht, ht', dite_true] at h
    simpa using φ.injective (Fin.ext h)
  have hlt : ∀ t ∈ A, idx t < A.card := by
    intro t ht
    simp only [idx, ht, dite_true]; exact (φ ⟨t, ht⟩).2
  refine ⟨fun t => idx t / k, fun j => ?_, ?_⟩
  · have hsub : ((A.filter fun t => idx t / k = j).image idx) ⊆ Ico (j * k) (j * k + k) := by
      intro n hn
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hn
      have h := (mem_filter.1 ht).2
      rw [mem_Ico]
      have h1 := Nat.div_add_mod (idx t) k
      have h2 := Nat.mod_lt (idx t) hk
      rw [h, mul_comm] at h1
      omega
    have := card_le_card hsub
    rwa [card_image_of_injOn (hinj.mono (coe_subset.2 (filter_subset _ _))), Nat.card_Ico,
      Nat.add_sub_cancel_left] at this
  · have hsub : A.image (fun t => idx t / k) ⊆ range (A.card / k + 1) := by
      intro n hn
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hn
      exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (hlt t ht).le))
    calc _ ≤ k * (A.card / k + 1) := by
          have := card_le_card hsub
          rw [card_range] at this
          exact Nat.mul_le_mul_left _ this
      _ ≤ _ := by rw [mul_add, mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le _ _) _

/-- **The partitions for the blocks of type 2.** The elements `t` stand for the pairs of a plane
`W_c`, `c = co t`, and a one-dimensional subspace, which lies in the `q`-class `sl t`. The map `g`
gives the parts: a part belongs to one `c` and has at most `k` elements, there are no conflicts,
and the last inequality bounds the number of parts. -/
theorem exists_parts {T C S : Type} [Fintype T] [DecidableEq T] [DecidableEq C] [DecidableEq S]
    (co : T → C) (sl : T → S) {k M m N : ℕ} (hk : 0 < k) (hM : 0 < M)
    (hinj : ∀ t t', co t = co t' → sl t = sl t' → t = t')
    (hm : (univ.image co).card ≤ m) (hN : Fintype.card T ≤ N)
    (hcom : ∀ c c', c ≠ c' →
      ((univ.filter fun t => co t = c).image sl ∩ (univ.filter fun t => co t = c').image sl).card
        ≤ 2) :
    ∃ g : T → (C × Fin M × ℕ) ⊕ T, (∀ t t', g t = g t' → co t = co t') ∧
      (∀ γ, (univ.filter fun t => g t = γ).card ≤ k) ∧
      (∀ t₁ t₂ t₁' t₂', g t₁ = g t₂ → g t₁' = g t₂' → co t₁ ≠ co t₁' → sl t₁ = sl t₁' →
        sl t₂ = sl t₂' → t₁ = t₂) ∧
      M ^ 2 * k * (univ.image g).card ≤ M ^ 2 * (N + k * (m * M)) + k * (4 * m ^ 2) := by
  classical
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let E : Finset (T × T × T × T) := univ.filter fun e => e.1 ≠ e.2.1 ∧ co e.1 = co e.2.1 ∧
    co e.2.2.1 = co e.2.2.2 ∧ co e.1 ≠ co e.2.2.1 ∧ sl e.1 = sl e.2.2.1 ∧ sl e.2.1 = sl e.2.2.2
  obtain ⟨f, hf⟩ := exists_label (L := Fin M) (∅ : Finset (T × T)) E (by simp) (by
    rintro ⟨a, b, a', b'⟩ he
    obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := mem_filter.1 he
    simp only at h1 h2 h3 h4 h5 h6 ⊢
    exact ⟨h1, fun h => h4 (by rw [h]), fun h => h4 (by rw [h, h3]),
      fun h => h1 (hinj _ _ h2 (by rw [h5, h6, h]))⟩)
  simp only [Fintype.card_fin, filter_empty, card_empty, zero_add, mul_zero] at hf
  let bad : Finset T := (E.filter fun e => f e.1 = f e.2.1 ∧ f e.2.2.1 = f e.2.2.2).image Prod.fst
  have hbad : M ^ 2 * bad.card ≤ E.card := (Nat.mul_le_mul_left _ card_image_le).trans hf
  let A : C × Fin M → Finset T := fun p => univ.filter fun t => co t = p.1 ∧ f t = p.2
  choose e he1 he2 using fun p => exists_chunks (A p) hk
  let g : T → (C × Fin M × ℕ) ⊕ T := fun t =>
    if t ∈ bad then Sum.inr t else Sum.inl (co t, f t, e (co t, f t) t)
  have gr : ∀ t t', g t = Sum.inr t' → t = t' := by
    intro t t' h
    simp only [g] at h
    split_ifs at h with hb
    exact Sum.inr.inj h
  have gl : ∀ t c l j, g t = Sum.inl (c, l, j) → t ∉ bad ∧ co t = c ∧ f t = l ∧ e (c, l) t = j := by
    intro t c l j h
    simp only [g] at h
    split_ifs at h with hb
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    exact ⟨hb, rfl, rfl, h⟩
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro t t' h
    rcases h' : g t' with ⟨c, l, j⟩ | u
    · rw [(gl _ _ _ _ (h.trans h')).2.1, (gl _ _ _ _ h').2.1]
    · rw [gr _ _ (h.trans h'), gr _ _ h']
  · rintro (⟨c, l, j⟩ | u)
    · refine (card_le_card ?_).trans (he1 (c, l) j)
      intro t ht
      obtain ⟨_, h1, h2, h3⟩ := gl _ _ _ _ (mem_filter.1 ht).2
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h1, h2⟩, h3⟩
    · refine (card_le_card (t := {u}) ?_).trans (by rw [card_singleton]; exact hk)
      intro t ht
      rw [mem_singleton]; exact gr _ _ (mem_filter.1 ht).2
  · intro t₁ t₂ t₁' t₂' h h' hc hs hs'
    rcases h2 : g t₂ with ⟨c, l, j⟩ | u
    · rcases h2' : g t₂' with ⟨c', l', j'⟩ | u'
      · obtain ⟨b1, c1, l1, -⟩ := gl _ _ _ _ (h.trans h2)
        obtain ⟨-, c2, l2, -⟩ := gl _ _ _ _ h2
        obtain ⟨-, c1', l1', -⟩ := gl _ _ _ _ (h'.trans h2')
        obtain ⟨-, c2', l2', -⟩ := gl _ _ _ _ h2'
        by_contra hne
        refine b1 (mem_image.2 ⟨(t₁, t₂, t₁', t₂'), ?_, rfl⟩)
        exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hne, c1.trans c2.symm, c1'.trans c2'.symm, hc,
          hs, hs'⟩, l1.trans l2.symm, l1'.trans l2'.symm⟩
      · have e1 := (gr _ _ (h'.trans h2')).trans (gr _ _ h2').symm
        have hc2 : co t₁ = co t₂ := by
          obtain ⟨-, c1, -⟩ := gl _ _ _ _ (h.trans h2)
          obtain ⟨-, c2, -⟩ := gl _ _ _ _ h2
          rw [c1, c2]
        exact hinj _ _ hc2 (by rw [hs, hs', e1])
    · exact (gr _ _ (h.trans h2)).trans (gr _ _ h2).symm
  · -- the number of parts
    let I : Finset (C × Fin M) := univ.image co ×ˢ univ
    have hsub : univ.image g ⊆ (I.biUnion fun p => (A p).image fun t => (p.1, p.2, e p t)).disjSum
        bad := by
      intro γ hγ
      obtain ⟨t, _, rfl⟩ := mem_image.1 hγ
      by_cases hb : t ∈ bad
      · simp [g, hb]
      · simp only [g, hb, ite_false, inl_mem_disjSum, mem_biUnion]
        exact ⟨(co t, f t), mem_product.2 ⟨mem_image_of_mem _ (mem_univ _), mem_univ _⟩,
          mem_image.2 ⟨t, mem_filter.2 ⟨mem_univ _, rfl, rfl⟩, rfl⟩⟩
    have h1 : k * (I.biUnion fun p => (A p).image fun t => (p.1, p.2, e p t)).card
        ≤ N + k * (m * M) := by
      calc _ ≤ k * ∑ p ∈ I, ((A p).image (e p)).card := by
            refine Nat.mul_le_mul_left _ (card_biUnion_le.trans (sum_le_sum fun p _ => ?_))
            have : (A p).image (fun t => (p.1, p.2, e p t))
                = ((A p).image (e p)).image fun j => (p.1, p.2, j) := by rw [image_image]; rfl
            rw [this]; exact card_image_le
        _ = ∑ p ∈ I, k * ((A p).image (e p)).card := by rw [mul_sum]
        _ ≤ ∑ p ∈ I, ((A p).card + k) := sum_le_sum fun p _ => he2 p
        _ = (∑ p ∈ I, (A p).card) + I.card * k := by rw [sum_add_distrib, sum_const, smul_eq_mul]
        _ ≤ N + k * (m * M) := by
            refine Nat.add_le_add ?_ ?_
            · refine le_trans (le_of_eq ?_) hN
              rw [← card_univ, card_eq_sum_card_fiberwise (f := fun t => (co t, f t)) (t := I)]
              · refine sum_congr rfl fun p _ => ?_
                simp [A, Prod.ext_iff]
              · intro t _
                exact mem_product.2 ⟨mem_image_of_mem _ (mem_univ _), mem_univ _⟩
            · rw [card_product, card_univ, Fintype.card_fin, mul_comm]
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm)
    have h2 : E.card ≤ 4 * m ^ 2 := by
      let com : C × C → Finset S := fun p =>
        (univ.filter fun t => co t = p.1).image sl ∩ (univ.filter fun t => co t = p.2).image sl
      let J : Finset ((C × C) × S × S) :=
        ((univ.image co ×ˢ univ.image co).filter fun p => p.1 ≠ p.2).biUnion fun p =>
          (com p ×ˢ com p).image fun s => (p, s)
      have hJ : J.card ≤ 4 * m ^ 2 := by
        refine (card_biUnion_le_card_mul _ _ 4 fun p hp => ?_).trans ?_
        · refine card_image_le.trans ?_
          rw [card_product]
          have := hcom p.1 p.2 (mem_filter.1 hp).2
          exact Nat.mul_le_mul this this
        · rw [mul_comm, sq]
          refine Nat.mul_le_mul_left _ ((card_filter_le _ _).trans ?_)
          rw [card_product]; exact Nat.mul_le_mul hm hm
      refine le_trans (card_le_card_of_injOn
        (fun e => ((co e.1, co e.2.2.1), sl e.1, sl e.2.1)) ?_ ?_) hJ
      · rintro ⟨a, b, a', b'⟩ he
        obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := mem_filter.1 he
        simp only at h1 h2 h3 h4 h5 h6 ⊢
        refine mem_biUnion.2 ⟨(co a, co a'), mem_filter.2 ⟨mem_product.2
          ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩, h4⟩,
          mem_image.2 ⟨(sl a, sl b), mem_product.2 ⟨mem_inter.2 ⟨?_, ?_⟩, mem_inter.2 ⟨?_, ?_⟩⟩, rfl⟩⟩
        · exact mem_image.2 ⟨a, by simp, rfl⟩
        · exact mem_image.2 ⟨a', by simp, h5.symm⟩
        · exact mem_image.2 ⟨b, by simp [h2], rfl⟩
        · exact mem_image.2 ⟨b', by simp [h3], h6.symm⟩
      · rintro ⟨a, b, a', b'⟩ he ⟨a₁, b₁, a₁', b₁'⟩ he₁ h
        obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := mem_filter.1 he
        obtain ⟨_, i1, i2, i3, i4, i5, i6⟩ := mem_filter.1 he₁
        simp only [Prod.mk.injEq] at h1 h2 h3 h4 h5 h6 i1 i2 i3 i4 i5 i6 h ⊢
        obtain ⟨⟨c1, c2⟩, s1, s2⟩ := h
        exact ⟨hinj _ _ c1 s1, hinj _ _ (by rw [← h2, ← i2, c1]) s2,
          hinj _ _ c2 (by rw [← h5, ← i5, s1]), hinj _ _ (by rw [← h3, ← i3, c2])
            (by rw [← h6, ← i6, s2])⟩
    calc M ^ 2 * k * (univ.image g).card
        ≤ M ^ 2 * k * ((I.biUnion fun p => (A p).image fun t => (p.1, p.2, e p t)).card
            + bad.card) := by
          have := card_le_card hsub
          rw [card_disjSum] at this
          exact Nat.mul_le_mul_left _ this
      _ = M ^ 2 * (k * (I.biUnion fun p => (A p).image fun t => (p.1, p.2, e p t)).card)
            + k * (M ^ 2 * bad.card) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ h1)
          (Nat.mul_le_mul_left _ (hbad.trans h2))

end CameronBiplaneExtremal
