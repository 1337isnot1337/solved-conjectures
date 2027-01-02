import Conjectures.Erdos596EdgeRamsey.Basic

/-!
# Two selection lemmas

The elementary facts used in the proof of the window lemma in Section 2 of
`results/erdos-596-edge-ramsey/ordered-lifts.md`: large sets without arcs between distinct members
in digraphs of bounded outdegree, and pairwise disjoint choices.
-/

namespace Erdos596EdgeRamsey

open Cardinal Set

universe u

lemma mk_iUnion_le_of {ι K : Type u} {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) (hι : #ι ≤ τ) (f : ι → Set K)
    (hf : ∀ i, #(f i) ≤ τ) : #(⋃ i, f i) ≤ τ :=
  (mk_iUnion_le f).trans (mul_le_of_le hτ hι (ciSup_le' hf))

lemma mk_union_le_of {K : Type u} {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) {s t : Set K} (hs : #s ≤ τ)
    (ht : #t ≤ τ) : #(s ∪ t : Set K) ≤ τ :=
  (mk_union_le s t).trans (add_le_of_le hτ hs ht)

/-- A digraph of outdegree at most `ρ` on more than `ρ⁺` vertices has more than `ρ` vertices without
arcs between distinct members. -/
lemma exists_free_set {E : Type u} {ρ : Cardinal.{u}} (hρ : ℵ₀ ≤ ρ) (hE : Order.succ ρ < #E)
    (f : E → Set E) (hf : ∀ e, #(f e) ≤ ρ) :
    ∃ I : Set E, ρ < #I ∧ ∀ e ∈ I, ∀ e' ∈ I, e ≠ e' → e' ∉ f e := by
  classical
  by_contra! hcon
  have hsmall : ∀ I : Set E, (∀ e ∈ I, ∀ e' ∈ I, e ≠ e' → e' ∉ f e) → #I ≤ ρ := by
    intro I hI
    by_contra h
    obtain ⟨e, he, e', he', h1, h2⟩ := hcon I (not_le.1 h)
    exact hI e he e' he' h1 h2
  have hρ' : ℵ₀ ≤ Order.succ ρ := hρ.trans (Order.le_succ ρ)
  -- disjoint maximal independent sets
  let Ind : Set E → Prop := fun I => ∀ e ∈ I, ∀ e' ∈ I, e ≠ e' → e' ∉ f e
  have hmax : ∀ U : Set E, ∃ I, I ⊆ U ∧ Ind I ∧ ∀ e ∈ U, e ∉ I → ¬ Ind (insert e I) := by
    intro U
    obtain ⟨I, hI⟩ := zorn_subset {I | I ⊆ U ∧ Ind I} (by
      intro c hc hchain
      refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
      rintro e ⟨s, hs, hes⟩ e' ⟨t, ht, het⟩ hne
      rcases hchain.total hs ht with h | h
      · exact (hc ht).2 e (h hes) e' het hne
      · exact (hc hs).2 e hes e' (h het) hne)
    refine ⟨I, hI.prop.1, hI.prop.2, fun e he heI h => heI ?_⟩
    exact hI.le_of_ge (y := insert e I) ⟨insert_subset he hI.prop.1, h⟩ (subset_insert _ _)
      (mem_insert _ _)
  choose M hM1 hM2 hM3 using hmax
  obtain ⟨s, hs⟩ := exists_stages (I := Ini (Order.succ ρ)) (r := (· < ·)) wellFounded_lt
    (∅ : Set E) (fun _ s I => I = M (⋃ j, s j)ᶜ) fun _ _ => ⟨_, rfl⟩
  have hInd : ∀ k, Ind (s k) := fun k => by rw [hs k]; exact hM2 _
  have hlt : ∀ j k, j < k → Disjoint (s j) (s k) := by
    intro j k hjk
    rw [Set.disjoint_right]
    intro e he hej
    rw [hs k] at he
    refine hM1 _ he (mem_iUnion.2 ⟨j, ?_⟩)
    rwa [before_of hjk]
  let A : Set E := ⋃ k, (s k ∪ ⋃ a : s k, f a)
  have hA : #A ≤ Order.succ ρ := mk_iUnion_le_of hρ' (mk_ini _).le _ fun k =>
    (mk_union_le_of hρ (hsmall _ (hInd k))
      (mk_iUnion_le_of hρ (hsmall _ (hInd k)) _ fun a => hf a)).trans (Order.le_succ ρ)
  obtain ⟨e, he⟩ : ∃ e, e ∉ A := by
    by_contra! h
    have h1 : A = Set.univ := eq_univ_of_forall h
    rw [h1, mk_univ] at hA
    exact absurd hA (not_le.2 hE)
  have he1 : ∀ k, e ∉ s k := fun k h => he (mem_iUnion.2 ⟨k, Or.inl h⟩)
  have he2 : ∀ k, ∀ a ∈ s k, e ∉ f a := fun k a ha h =>
    he (mem_iUnion.2 ⟨k, Or.inr (mem_iUnion.2 ⟨⟨a, ha⟩, h⟩)⟩)
  have hhit : ∀ k, ∃ a ∈ s k, a ∈ f e := by
    intro k
    by_contra! h
    have h1 := hM3 (⋃ j, before (· < ·) ∅ s k j)ᶜ e (by
      rw [mem_compl_iff, mem_iUnion]
      rintro ⟨j, hj⟩
      unfold before at hj
      split_ifs at hj
      · exact he1 j hj
      · exact hj)
    rw [← hs k] at h1
    refine h1 (he1 k) ?_
    rintro a (rfl | ha) b (rfl | hb) hab
    · exact absurd rfl hab
    · exact h b hb
    · exact he2 k a ha
    · exact hInd k a ha b hb hab
  choose g hg1 hg2 using hhit
  have hginj : Function.Injective fun k => (⟨g k, hg2 k⟩ : f e) := by
    intro j k hjk
    have h1 : g j = g k := congrArg Subtype.val hjk
    rcases lt_trichotomy j k with h | h | h
    · exact absurd (hg1 k) (h1 ▸ Set.disjoint_left.1 (hlt j k h) (hg1 j))
    · exact h
    · exact absurd (hg1 j) (h1 ▸ Set.disjoint_left.1 (hlt k j h) (hg1 k))
  have h1 := (mk_le_of_injective hginj).trans (hf e)
  rw [mk_ini] at h1
  exact absurd h1 (not_le.2 (Order.lt_succ ρ))

/-- If for each index a good element can be found whose set avoids any given `τ` points, then there
are good elements for `τ⁺` indices whose sets are pairwise disjoint. -/
lemma exists_disjoint_choice {E Y K : Type u} {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ)
    (hE : #E ≤ Order.succ τ) (Q : E → Y → Prop) (S : Y → Set K) (hS : ∀ y, #(S y) ≤ τ)
    (h : ∀ e, ∀ N : Set K, #N ≤ τ → ∃ y, Q e y ∧ Disjoint (S y) N) :
    ∃ y : E → Y, (∀ e, Q e (y e)) ∧ ∀ e e', e ≠ e' → Disjoint (S (y e)) (S (y e')) := by
  classical
  obtain ⟨κ, φ, hκ⟩ := exists_short_order E
  rcases isEmpty_or_nonempty E with hE0 | ⟨⟨e₀⟩⟩
  · exact ⟨fun e => hE0.elim e, fun e => hE0.elim e, fun e => hE0.elim e⟩
  obtain ⟨y₀, -⟩ := h e₀ ∅ (by simp)
  obtain ⟨z, hz⟩ := exists_stages (I := Ini κ) (r := (· < ·)) wellFounded_lt y₀
    (fun k s y => Q (φ.symm k) y ∧ Disjoint (S y) (⋃ j : Iio k, S (s j))) fun k s =>
      h (φ.symm k) _ (mk_iUnion_le_of hτ (Order.lt_succ_iff.1
        (((mk_Iio_ini k).trans_le (hκ.le.trans hE)))) _ fun j => hS _)
  have h1 : ∀ j k, j < k → Disjoint (S (z k)) (S (z j)) := fun j k hjk =>
    (hz k).2.mono_right (by
      have h2 := subset_iUnion (fun i : Iio k => S (before (· < ·) y₀ z k i)) ⟨j, hjk⟩
      simpa only [before_of hjk] using h2)
  refine ⟨fun e => z (φ e), fun e => by simpa using (hz (φ e)).1, fun e e' hne => ?_⟩
  rcases lt_or_gt_of_ne (φ.injective.ne hne) with h2 | h2
  · exact (h1 _ _ h2).symm
  · exact h1 _ _ h2

end Erdos596EdgeRamsey
