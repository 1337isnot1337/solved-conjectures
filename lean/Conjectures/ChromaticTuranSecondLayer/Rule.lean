import Conjectures.ChromaticTuranSecondLayer.Pairs

/-!
# Recoloring in a saturated rule graph

A saturated graph with a forest of missing pairs is exactly a rule graph. Three recolorings then
produce vertices with prescribed missed sets.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

variable {P R : Type*} [Fintype P]

/-- A saturated rule graph that needs all its parts and exceptional vertices as colors. -/
structure RuleSys (T : SimpleGraph P) (root : R → P) (S : R → Finset (Sym2 P)) : Prop where
  acyclic : T.IsAcyclic
  sub : ∀ x, ∀ e ∈ S x, e ∈ T.edgeSet
  sat : Saturated (Fintype.card P) (ruleGraph T root S)
  chrom : ((Fintype.card P + #T.edgeFinset : ℕ) : ℕ∞) ≤ (ruleGraph T root S).chromaticNumber
  ord : ∀ i, ∃ x, root x = i ∧ ∀ e ∈ T.edgeSet, e ∈ S x ↔ i ∈ e
  common : ∀ i, ∃ x, root x = i ∧ S x = ∅

/-- The subtree of roots reached from the root of `x` without using an edge missed by `x`. -/
noncomputable def sub (T : SimpleGraph P) (root : R → P) (S : R → Finset (Sym2 P)) (x : R) :
    Finset P := univ.filter fun j => Avoid T (S x) (root x) j

section Basic

variable {T : SimpleGraph P} {root : R → P} {S : R → Finset (Sym2 P)}

lemma mem_sub {x : R} {j : P} : j ∈ sub T root S x ↔ Avoid T (S x) (root x) j := by simp [sub]

lemma root_mem_sub (x : R) : root x ∈ sub T root S x := mem_sub.2 (Avoid.refl _)

/-- A proper coloring by parts and exceptional vertices omitting a color is impossible. -/
lemma rule_no_short
    (hχ : ((Fintype.card P + #T.edgeFinset : ℕ) : ℕ∞) ≤ (ruleGraph T root S).chromaticNumber)
    (col : R ⊕ T.edgeSet → P ⊕ T.edgeSet)
    (hcol : ∀ u v, (ruleGraph T root S).Adj u v → col u ≠ col v) (a : P ⊕ T.edgeSet)
    (ha : ∀ v, col v ≠ a) : False := by
  let C : (ruleGraph T root S).Coloring {b // b ≠ a} :=
    SimpleGraph.Coloring.mk (fun v => ⟨col v, ha v⟩)
      fun {u v} h h' => hcol u v h (congrArg Subtype.val h')
  have h1 := C.colorable.chromaticNumber_le
  have h2 : Fintype.card {b : P ⊕ T.edgeSet // b ≠ a} = Fintype.card P + #T.edgeFinset - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_sum,
      SimpleGraph.edgeFinset_card]
  rw [h2] at h1
  have h3 := hχ.trans h1
  have h4 : Fintype.card P + #T.edgeFinset ≤ Fintype.card P + #T.edgeFinset - 1 := by
    exact_mod_cast h3
  have h5 : 0 < Fintype.card (P ⊕ T.edgeSet) := Fintype.card_pos_iff.2 ⟨a⟩
  rw [Fintype.card_sum, ← SimpleGraph.edgeFinset_card] at h5
  omega

/-- To verify a coloring of a rule graph it suffices to treat each kind of pair once. -/
lemma rule_proper (f : R → P ⊕ T.edgeSet) (g : T.edgeSet → P ⊕ T.edgeSet)
    (h1 : ∀ x y, f x = f y → Avoid T (S x) (root x) (root y) ∧ Avoid T (S y) (root x) (root y))
    (h2 : ∀ x e, f x = g e → e.1 ∈ S x) (h3 : Function.Injective g) (hT : T.IsAcyclic) :
    ∀ u v, (ruleGraph T root S).Adj u v → Sum.elim f g u ≠ Sum.elim f g v := by
  rintro (x | e) (y | e') hadj heq
  · exact hadj ((avoid_union hT).2 (h1 x y heq))
  · exact hadj (h2 x e' heq)
  · exact hadj (h2 y e heq.symm)
  · exact hadj (h3 heq)

/-- Two exceptional vertices take part colors and the others keep their own. -/
lemma exc_color_injective {i j : P} (hij : i ≠ j) (a g : T.edgeSet) :
    Function.Injective fun e : T.edgeSet =>
      if e = a then (Sum.inl i : P ⊕ T.edgeSet) else if e = g then Sum.inl j else Sum.inr e := by
  intro e e' hee
  by_cases h1 : e = a <;> by_cases h2 : e' = a <;> by_cases h3 : e = g <;> by_cases h4 : e' = g <;>
    simp_all

/-- Missed edges outside the boundary of the subtree can be restored, so a saturated rule graph
has none. -/
lemma sat_missed (hT : T.IsAcyclic) (hsat : Saturated (Fintype.card P) (ruleGraph T root S))
    (hsub : ∀ x, ∀ e ∈ S x, e ∈ T.edgeSet) {x : R} {e : Sym2 P} (he : e ∈ S x) :
    ∃ a ∈ e, a ∈ sub T root S x := by
  set S' : R → Finset (Sym2 P) := fun x => (S x).filter fun e => ∃ a ∈ e, a ∈ sub T root S x with hS'
  have hav : ∀ x j, Avoid T (S' x) (root x) j → Avoid T (S x) (root x) j := by
    rintro x j ⟨p⟩
    have : ∀ a b, (T.deleteEdges (S' x : Set (Sym2 P))).Walk a b → Avoid T (S x) (root x) a →
        Avoid T (S x) (root x) b := by
      intro a b p
      induction p with
      | nil => exact fun h => h
      | @cons a c b h q ih =>
        intro ha
        refine ih (ha.trans (Avoid.of_adj (SimpleGraph.deleteEdges_le _ h) fun hS => ?_))
        rw [SimpleGraph.deleteEdges_adj] at h
        refine h.2 ?_
        have : s(a, c) ∈ S' x := mem_filter.2 ⟨hS, a, Sym2.mem_mk_left _ _, mem_sub.2 ha⟩
        exact_mod_cast this
    exact this _ _ p (Avoid.refl _)
  have hle : ruleGraph T root S ≤ ruleGraph T root S' := by
    rintro (x | e) (y | e') h
    · intro h'
      rw [avoid_union hT] at h'
      exact h ((avoid_union hT).2 ⟨hav x _ h'.1, (hav y _ h'.2.symm).symm⟩)
    · exact fun h' => h (mem_filter.1 h').1
    · exact fun h' => h (mem_filter.1 h').1
    · exact h
  have heq := hsat _ hle (ruleGraph_cliqueFree hT)
  by_contra hcon
  have h1 : (ruleGraph T root S').Adj (Sum.inl x) (Sum.inr ⟨e, hsub x e he⟩) :=
    fun h' => hcon (mem_filter.1 h').2
  rw [heq] at h1
  exact h1 he

end Basic

namespace RuleSys

variable {T : SimpleGraph P} {root : R → P} {S : R → Finset (Sym2 P)} (h : RuleSys T root S)

include h

/-- At the middle of a two-edge path some vertex misses exactly the second edge. -/
theorem exists_single {i j l : P} (hi : T.Adj j i) (hl : T.Adj j l) (hil : i ≠ l) :
    ∃ x, root x = j ∧ S x = {s(j, l)} := by
  by_contra hcon
  push Not at hcon
  set a : T.edgeSet := ⟨s(j, i), hi⟩ with ha
  set g : T.edgeSet := ⟨s(j, l), hl⟩ with hg
  have hag : a ≠ g := by
    intro e
    have := congrArg Subtype.val e
    simp only [ha, hg, Sym2.eq_iff, true_and] at this
    rcases this with h1 | ⟨-, h1⟩
    · exact hil h1
    · exact hi.ne h1.symm
  have hex : ∀ x, ∃ e : T.edgeSet, root x = j → a.1 ∉ S x →
      e ≠ g ∧ (e.1 ∈ S x ∨ (e = a ∧ S x = ∅)) := by
    intro x
    by_cases h1 : root x = j ∧ a.1 ∉ S x
    · by_cases h2 : ∃ e ∈ S x, e ≠ g.1
      · obtain ⟨e, he, hne⟩ := h2
        exact ⟨⟨e, h.sub x e he⟩, fun _ _ => ⟨fun h' => hne (congrArg Subtype.val h'), Or.inl he⟩⟩
      · push Not at h2
        refine ⟨a, fun _ _ => ⟨hag, Or.inr ⟨rfl, ?_⟩⟩⟩
        by_contra hne
        obtain ⟨e, he⟩ := nonempty_iff_ne_empty.2 hne
        refine hcon x h1.1 (eq_singleton_iff_unique_mem.2 ⟨?_, h2⟩)
        have := h2 e he
        rw [this] at he; exact he
    · exact ⟨a, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
  choose c hc using hex
  let f : R → P ⊕ T.edgeSet := fun x =>
    if root x = j ∧ a.1 ∉ S x then Sum.inr (c x) else
    if root x = l ∧ g.1 ∉ S x then Sum.inr a else Sum.inl (root x)
  let q : T.edgeSet → P ⊕ T.edgeSet := fun e =>
    if e = a then Sum.inl j else if e = g then Sum.inl l else Sum.inr e
  have hjl : j ≠ l := hl.ne
  refine rule_no_short h.chrom (Sum.elim f q) (rule_proper f q ?_ ?_ ?_ h.acyclic) (Sum.inr g) ?_
  · intro x y hxy
    by_cases h1 : root x = root y
    · rw [h1]; exact ⟨Avoid.refl _, Avoid.refl _⟩
    have key : ∀ x y, root x = j → S x = ∅ → root y = l → g.1 ∉ S y →
        Avoid T (S x) (root x) (root y) ∧ Avoid T (S y) (root x) (root y) := by
      intro x y h1 h2 h3 h4
      rw [h1, h3]
      exact ⟨Avoid.of_adj hl (by simp [h2]), Avoid.of_adj hl h4⟩
    simp only [f] at hxy
    split_ifs at hxy with h2 h3 h4 h4 h5 h6 h5
    · exact absurd (h2.1.trans h3.1.symm) h1
    · obtain ⟨h5, h6⟩ := hc x h2.1 h2.2
      rw [Sum.inr.injEq] at hxy
      rcases h6 with h6 | ⟨-, h6⟩
      · rw [hxy] at h6; exact absurd h6 h2.2
      · exact key x y h2.1 h6 h4.1 h4.2
    · obtain ⟨-, h6⟩ := hc y h5.1 h5.2
      rw [Sum.inr.injEq] at hxy
      rcases h6 with h6 | ⟨-, h6⟩
      · rw [← hxy] at h6; exact absurd h6 h5.2
      · obtain ⟨k1, k2⟩ := key y x h5.1 h6 h4.1 h4.2
        exact ⟨k2.symm, k1.symm⟩
    · exact absurd (h4.1.trans h6.1.symm) h1
    · exact absurd (Sum.inl_injective hxy) h1
  · intro x e hxe
    simp only [f, q] at hxe
    by_cases h3 : e = a
    · rw [ite_eq_left h3] at hxe
      split_ifs at hxe with h2 h4
      by_contra hne
      exact h2 ⟨Sum.inl_injective hxe, h3 ▸ hne⟩
    · rw [ite_eq_right h3] at hxe
      by_cases h5 : e = g
      · rw [ite_eq_left h5] at hxe
        split_ifs at hxe with h2 h4
        by_contra hne
        exact h4 ⟨Sum.inl_injective hxe, h5 ▸ hne⟩
      · rw [ite_eq_right h5] at hxe
        split_ifs at hxe with h2 h4
        · obtain ⟨-, h6⟩ := hc x h2.1 h2.2
          rw [Sum.inr.injEq] at hxe
          rcases h6 with h6 | ⟨h6, -⟩
          · rw [← hxe]; exact h6
          · exact absurd (hxe.symm.trans h6) h3
        · exact absurd (Sum.inr_injective hxe).symm h3
  · exact exc_color_injective hjl a g
  · rintro (x | e) hx
    · simp only [Sum.elim_inl, f] at hx
      split_ifs at hx with h1 h2
      · exact (hc x h1.1 h1.2).1 (Sum.inr_injective hx)
      · exact hag (Sum.inr_injective hx)
    · simp only [Sum.elim_inr, q] at hx
      split_ifs at hx with h1 h2
      exact h2 (Sum.inr_injective hx)

/-- Of two neighbors of a root, at least one carries a vertex that sees the edge to the root and
misses another edge there. -/
theorem exists_witness {i i' j : P} (hi : T.Adj j i) (hi' : T.Adj j i') (hne : i ≠ i') :
    (∃ x, root x = i ∧ s(j, i) ∉ S x ∧ ∃ e ∈ S x, j ∈ e) ∨
      ∃ x, root x = i' ∧ s(j, i') ∉ S x ∧ ∃ e ∈ S x, j ∈ e := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hc1, hc2⟩ := hcon
  set a : T.edgeSet := ⟨s(j, i), hi⟩ with ha
  set g : T.edgeSet := ⟨s(j, i'), hi'⟩ with hg
  have hag : a ≠ g := by
    intro e
    have := congrArg Subtype.val e
    simp only [ha, hg, Sym2.eq_iff, true_and] at this
    rcases this with h1 | ⟨-, h1⟩
    · exact hne h1
    · exact hi.ne h1.symm
  let f : R → P ⊕ T.edgeSet := fun x =>
    if (root x = i ∧ a.1 ∉ S x) ∨ (root x = i' ∧ g.1 ∉ S x) then Sum.inr a else Sum.inl (root x)
  let q : T.edgeSet → P ⊕ T.edgeSet := fun e =>
    if e = a then Sum.inl i else if e = g then Sum.inl i' else Sum.inr e
  have free : ∀ x, (root x = i ∧ a.1 ∉ S x) ∨ (root x = i' ∧ g.1 ∉ S x) → ∀ e ∈ S x, j ∉ e := by
    rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hc1 x h1 h2
    · exact hc2 x h1 h2
  refine rule_no_short h.chrom (Sum.elim f q) (rule_proper f q ?_ ?_ ?_ h.acyclic) (Sum.inr g) ?_
  · intro x y hxy
    by_cases h1 : root x = root y
    · rw [h1]; exact ⟨Avoid.refl _, Avoid.refl _⟩
    simp only [f] at hxy
    split_ifs at hxy with h2 h3
    · have hj : ∀ z, (root z = i ∨ root z = i') → ∀ w, (∀ e ∈ S w, j ∉ e) →
          Avoid T (S w) (root z) j := by
        intro z hz w hw
        rcases hz with hz | hz <;> rw [hz]
        · exact (Avoid.of_adj hi fun h' => hw _ h' (Sym2.mem_mk_left _ _)).symm
        · exact (Avoid.of_adj hi' fun h' => hw _ h' (Sym2.mem_mk_left _ _)).symm
      have hx' := h2.imp And.left And.left
      have hy' := h3.imp And.left And.left
      exact ⟨(hj x hx' x (free x h2)).trans (hj y hy' x (free x h2)).symm,
        (hj x hx' y (free y h3)).trans (hj y hy' y (free y h3)).symm⟩
    · exact absurd (Sum.inl_injective hxy) h1
  · intro x e hxe
    simp only [f, q] at hxe
    split_ifs at hxe with h2 h3 h4 h4 h5
    · exact absurd (Sum.inr_injective hxe).symm h3
    · by_contra hne
      subst_vars
      exact h2 (Or.inl ⟨Sum.inl_injective hxe, hne⟩)
    · by_contra hne
      subst_vars
      exact h2 (Or.inr ⟨Sum.inl_injective hxe, hne⟩)
  · exact exc_color_injective hne a g
  · rintro (x | e) hx
    · simp only [Sum.elim_inl, f] at hx
      split_ifs at hx
      exact hag (Sum.inr_injective hx)
    · simp only [Sum.elim_inr, q] at hx
      split_ifs at hx with h1 h2
      exact h2 (Sum.inr_injective hx)

end RuleSys

end ChromaticTuranSecondLayer
