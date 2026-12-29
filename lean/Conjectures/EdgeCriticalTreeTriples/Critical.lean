import Conjectures.EdgeCriticalTreeTriples.Crosscut

/-!
# Trees with a critical edge

A critical edge gives an optimal independent set that leaves at least one edge uncovered.
-/

namespace EdgeCriticalTreeTriples

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α} [DecidableRel T.Adj] {t : ℕ}

/-- If deleting an edge lowers the crosscut number, some optimal independent set leaves an edge
uncovered. -/
theorem exists_optimal_uncovered (hτ : T.vertexCoverNum = (t + 1 : ℕ))
    (hσ : crosscutNum T = (t + 1 : ℕ)) {e : Sym2 α} (he : IsCriticalEdge T e) :
    ∃ I : Finset α, T.IsIndepSet I ∧ #I + #(outEdges T I) = t + 1 ∧ (outEdges T I).Nonempty := by
  classical
  obtain ⟨-, hlt⟩ := he
  set T' := T.deleteEdges {e}
  rw [hσ] at hlt
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← hm] at hlt
  have hmt : m < t + 1 := by exact_mod_cast hlt
  obtain ⟨-, I, hI, hIm⟩ := crosscutNum_eq_min hm.symm
  have hadj : ∀ a b, T.Adj a b → s(a, b) = e ∨ T'.Adj a b := by
    intro a b hab
    by_cases h : s(a, b) = e
    · exact .inl h
    · exact .inr (SimpleGraph.deleteEdges_adj.2 ⟨hab, by simpa using h⟩)
  have hmin := (crosscutNum_eq_min hσ).1
  have hsub : outEdges T I ⊆ insert e (outEdges T' I) := by
    intro f hf
    induction f with
    | _ a b =>
      have h := mem_outEdges.1 hf
      rcases hadj a b h.1 with h' | h'
      · rw [h']; exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_outEdges.2 ⟨h', h.2⟩)
  have hIT : T.IsIndepSet I := by
    intro a ha b hb hne hab
    rcases hadj a b hab with h | h
    swap; · exact hI ha hb hne h
    let C := I ∪ (outEdges T' I).image fun e => e.out.1
    have hC : ∀ p q, T.Adj p q → p ∈ C ∨ q ∈ C := by
      intro p q hpq
      by_contra! hcon
      simp only [C, mem_union, not_or] at hcon
      rcases hadj p q hpq with h' | h'
      · rcases Sym2.eq_iff.1 (h.trans h'.symm) with h2 | h2
        · exact hcon.1.1 (h2.1 ▸ ha)
        · exact hcon.2.1 (h2.1 ▸ ha)
      · have := mem_image_of_mem (fun e : Sym2 α => e.out.1)
          (mem_outEdges.2 ⟨h', hcon.1.1, hcon.2.1⟩)
        rcases Sym2.mem_iff.1 (Sym2.out_fst_mem s(p, q)) with h | h <;> rw [h] at this
        · exact hcon.1.2 this
        · exact hcon.2.2 this
    have h1 := vertexCoverNum_le_card hτ hC
    have h2 : #C ≤ #I + #(outEdges T' I) :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    omega
  have h1 := hmin I hIT
  have h2 := (card_le_card hsub).trans (card_insert_le _ _)
  refine ⟨I, hIT, by omega, ?_⟩
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  rw [h, card_empty] at h1
  omega

/-- The two shapes of a tree with a critical edge: a structure with a nonempty matching, or an
independent set of size `t` covering all edges except one pendant edge. -/
theorem critical_cases (hT : T.IsTree) (ht : 1 ≤ t) (hτ : T.vertexCoverNum = (t + 1 : ℕ))
    (hσ : crosscutNum T = (t + 1 : ℕ)) {e : Sym2 α} (he : IsCriticalEdge T e) :
    (∃ D : TreeData T t, 1 ≤ D.r) ∨ ∃ (I : Finset α) (x z : α), (∀ a ∈ I, ∀ b ∈ I, ¬ T.Adj a b) ∧
      #I = t ∧ x ∉ I ∧ z ∉ I ∧ T.Adj x z ∧ (∀ a ∈ I, ¬ T.Adj a x) ∧
      ∀ a b, T.Adj a b → a ∈ I ∨ b ∈ I ∨ (a = x ∧ b = z) ∨ (a = z ∧ b = x) := by
  classical
  obtain ⟨I₀, hI₀, hI₀c, hI₀n⟩ := exists_optimal_uncovered hτ hσ he
  obtain ⟨I, hIm, hImax⟩ := exists_max_image
    (univ.filter fun I : Finset α => T.IsIndepSet I ∧ #I + #(outEdges T I) = t + 1 ∧
      (outEdges T I).Nonempty) card ⟨I₀, by simp [hI₀, hI₀c, hI₀n]⟩
  simp only [mem_filter, mem_univ, true_and] at hIm hImax
  obtain ⟨hI, hIc, hIn⟩ := hIm
  have hind : ∀ a ∈ I, ∀ b ∈ I, ¬ T.Adj a b := fun a ha b hb hab => hI ha hb hab.ne hab
  by_cases hpos : ∀ x, x ∉ I → ∃ a ∈ I, T.Adj a x
  · obtain ⟨D, -, hD⟩ := treeData_of_pos hT ht hτ hind hIc hpos
    exact .inl ⟨D, by rw [hD]; exact card_pos.2 hIn⟩
  right
  push Not at hpos
  obtain ⟨x, hx, hcon⟩ := hpos
  obtain ⟨h1, h2⟩ := insert_optimal hT hτ hσ hind hIc hx hcon
  have h3 : outEdges T (insert x I) = ∅ := by
    by_contra h
    have := hImax _ ⟨h1, h2, nonempty_iff_ne_empty.2 h⟩
    rw [card_insert_of_notMem hx] at this; omega
  rw [h3, card_empty, card_insert_of_notMem hx] at h2
  have hone : #(outEdges T I) = 1 := by omega
  obtain ⟨f, hf⟩ := card_eq_one.1 hone
  have hcov : ∀ a b, T.Adj a b → a ∉ I → b ∉ I → a = x ∨ b = x := by
    intro a b hab ha hb
    by_contra! h
    have : s(a, b) ∈ outEdges T (insert x I) := mem_outEdges.2 ⟨hab, by simp [h.1, ha],
      by simp [h.2, hb]⟩
    rw [h3] at this; simp at this
  induction f with
  | _ a b =>
    have hab := mem_outEdges.1 (by rw [hf]; simp : s(a, b) ∈ outEdges T I)
    have huniq : ∀ p q, T.Adj p q → p ∉ I → q ∉ I → s(p, q) = s(a, b) := by
      intro p q hpq hp hq
      have := mem_outEdges.2 ⟨hpq, hp, hq⟩
      rwa [hf, mem_singleton] at this
    obtain ⟨z, hz, hxz⟩ : ∃ z, z ∉ I ∧ T.Adj x z := by
      rcases hcov a b hab.1 hab.2.1 hab.2.2 with rfl | rfl
      · exact ⟨b, hab.2.2, hab.1⟩
      · exact ⟨a, hab.2.1, hab.1.symm⟩
    refine ⟨I, x, z, hind, by omega, hx, hz, hxz, hcon, fun p q hpq => ?_⟩
    by_contra! h
    have := (huniq p q hpq h.1 h.2.1).trans (huniq x z hxz hx hz).symm
    rcases Sym2.eq_iff.1 this with h' | h'
    · exact h.2.2.1 h'.1 h'.2
    · exact h.2.2.2 h'.1 h'.2

end EdgeCriticalTreeTriples
