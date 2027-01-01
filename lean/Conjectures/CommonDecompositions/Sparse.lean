import Conjectures.CommonDecompositions.Matched
import Conjectures.CommonDecompositions.Steinitz
import Conjectures.CommonDecompositions.Stars
import Mathlib.Data.Nat.Sqrt

/-!
# Matchings between two graphs (Section 3)

Bijections of edge sets that respect vertex disjoint pieces, and the last step of Section 3: two
graphs of bounded degree and equal size split into a bounded number of corresponding matchings.
-/

namespace CommonDecompositions

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

set_option linter.unusedSectionVars false

/-! ### Bijections between finite sets -/

/-- A bijection that respects a labelling with equally large classes. -/
lemma exists_fiber_bij {α β ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι]
    [Nonempty β] (s : Finset α) (t : Finset β) (a : α → ι) (b : β → ι)
    (h : ∀ i, (s.filter (a · = i)).card = (t.filter (b · = i)).card) :
    ∃ f : α → β, Set.InjOn f s ∧ s.image f = t ∧ ∀ x ∈ s, b (f x) = a x := by
  choose g hg hgi using fun i => exists_injOn_image_eq (β := β) (h i)
  have hmem : ∀ x ∈ s, g (a x) x ∈ t.filter (b · = a x) := fun x hx =>
    hg (a x) ▸ mem_image_of_mem _ (mem_filter.2 ⟨hx, rfl⟩)
  refine ⟨fun x => g (a x) x, fun x hx y hy hxy => ?_, ?_, fun x hx => (mem_filter.1 (hmem x hx)).2⟩
  · have h1 := (mem_filter.1 (hmem x hx)).2
    have h2 := (mem_filter.1 (hmem y hy)).2
    have hab : a x = a y := by
      rw [← h1, ← h2]
      exact congrArg b hxy
    simp only [hab] at hxy
    exact hgi (a y) (mem_filter.2 ⟨hx, hab⟩) (mem_filter.2 ⟨hy, rfl⟩) hxy
  · ext z
    rw [mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (mem_filter.1 (hmem x hx)).1
    · intro hz
      have : z ∈ (s.filter (a · = b z)).image (g (b z)) := by
        rw [hg]
        exact mem_filter.2 ⟨hz, rfl⟩
      obtain ⟨x, hx, hxz⟩ := mem_image.1 this
      rw [mem_filter] at hx
      exact ⟨x, hx.1, by rw [hx.2]; exact hxz⟩

/-- A bijection that preserves the order of two numerical keys. -/
lemma exists_monotone_bij {α : Type*} [DecidableEq α] (s t : Finset α) (k l : α → ℕ)
    (h : s.card = t.card) :
    ∃ f : α → α, Set.InjOn f s ∧ s.image f = t ∧
      ∀ x ∈ s, ∀ y ∈ s, k x < k y → l (f x) ≤ l (f y) := by
  induction s using Finset.strongInduction generalizing t with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [card_empty, eq_comm, card_eq_zero] at h
      exact ⟨id, by simp, by simp [h], by simp⟩
    have ht : t.Nonempty := card_pos.1 (h ▸ card_pos.2 hs)
    obtain ⟨a, ha, hak⟩ := exists_min_image s k hs
    obtain ⟨b, hb, hbl⟩ := exists_min_image t l ht
    obtain ⟨f, hf, hfi, hfm⟩ := ih (s.erase a) (erase_ssubset ha) (t.erase b)
      (by rw [card_erase_of_mem ha, card_erase_of_mem hb, h])
    set F := Function.update f a b with hF
    have hFa : F a = b := Function.update_self _ _ _
    have hFo : ∀ x ∈ s.erase a, F x = f x := fun x hx =>
      Function.update_of_ne (ne_of_mem_erase hx) _ _
    have hFt : ∀ x ∈ s.erase a, F x ∈ t.erase b := fun x hx =>
      hFo x hx ▸ hfi ▸ mem_image_of_mem _ hx
    refine ⟨F, ?_, ?_, fun x hx y hy hxy => ?_⟩
    · intro x hx y hy hxy
      rcases eq_or_ne x a with h1 | h1 <;> rcases eq_or_ne y a with h2 | h2
      · rw [h1, h2]
      · rw [h1, hFa] at hxy
        exact absurd hxy.symm (ne_of_mem_erase (hFt y (mem_erase.2 ⟨h2, hy⟩)))
      · rw [h2, hFa] at hxy
        exact absurd hxy (ne_of_mem_erase (hFt x (mem_erase.2 ⟨h1, hx⟩)))
      · have hx' := mem_erase.2 ⟨h1, hx⟩
        have hy' := mem_erase.2 ⟨h2, hy⟩
        rw [hFo x hx', hFo y hy'] at hxy
        exact hf hx' hy' hxy
    · conv_lhs => rw [← insert_erase ha]
      rw [image_insert, hFa, image_congr (fun x hx => hFo x hx), hfi, insert_erase hb]
    · have hya : y ≠ a := by
        rintro rfl
        exact absurd (hak x hx) (not_le.2 hxy)
      have hy' := mem_erase.2 ⟨hya, hy⟩
      rcases eq_or_ne x a with h1 | h1
      · rw [h1, hFa]
        exact hbl _ (mem_of_mem_erase (hFt y hy'))
      · have hx' := mem_erase.2 ⟨h1, hx⟩
        rw [hFo x hx', hFo y hy']
        exact hfm x hx' y hy' hxy

/-! ### Vertices of a set of edges -/

/-- The vertices covered by `P`. -/
def verts (P : Finset (Sym2 V)) : Finset V := univ.filter fun v => ∃ e ∈ P, v ∈ e

lemma mem_verts {P : Finset (Sym2 V)} {v : V} : v ∈ verts P ↔ ∃ e ∈ P, v ∈ e := by
  simp [verts]

lemma vdisj_of_verts {P Q : Finset (Sym2 V)} (h : ∀ v ∈ verts P, v ∉ verts Q) : VDisj P Q :=
  fun e he f hf v hv hv' => h v (mem_verts.2 ⟨e, he, hv⟩) (mem_verts.2 ⟨f, hf, hv'⟩)

lemma card_verts_star {P : Finset (Sym2 V)} {c : V} (hc : ∀ e ∈ P, c ∈ e) (hP : Loopless P) :
    (verts P).card ≤ P.card + 1 := by
  obtain ⟨L, -, hL, hLP⟩ := star_eq_image hc hP
  have : verts P ⊆ insert c L := by
    intro v hv
    obtain ⟨e, he, hve⟩ := mem_verts.1 hv
    rw [← hLP] at he
    obtain ⟨x, hx, rfl⟩ := mem_image.1 he
    rcases Sym2.mem_iff.1 hve with rfl | rfl
    exacts [mem_insert_self _ _, mem_insert_of_mem hx]
  exact (card_le_card this).trans ((card_insert_le _ _).trans (by rw [hL]))

/-! ### Matchings from a greedy colouring -/

/-- Two bounded degree edge sets of equal size split into corresponding matchings. -/
lemma matched_matchings {A B : Finset (Sym2 V)} (hA : Loopless A) (hB : Loopless B) (K : ℕ)
    (hAd : ∀ v, deg A v ≤ K) (hBd : ∀ v, deg B v ≤ K) (h : A.card = B.card) :
    Matched A B (4 * K + 1) := by
  classical
  rcases A.eq_empty_or_nonempty with h0 | ⟨e₀, -⟩
  · subst h0
    rw [card_eq_zero.1 (h.symm.trans card_empty)]
    exact Matched.empty _
  have : Nonempty (Sym2 V) := ⟨e₀⟩
  obtain ⟨f, hf, hfi⟩ := exists_injOn_image_eq h
  have hfm : ∀ x ∈ A, f x ∈ B := fun x hx => hf ▸ mem_image_of_mem _ hx
  have hnb : ∀ (X : Finset (Sym2 V)), (∀ v, deg X v ≤ K) → ∀ e : Sym2 V,
      (X.filter fun x => ∃ v ∈ e, v ∈ x).card ≤ 2 * K := by
    intro X hX e
    induction e with
    | _ a b =>
      have : (X.filter fun x => ∃ v ∈ s(a, b), v ∈ x) ⊆
          X.filter (a ∈ ·) ∪ X.filter (b ∈ ·) := by
        intro x hx
        obtain ⟨hxX, v, hv, hvx⟩ := mem_filter.1 hx
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        exacts [mem_union_left _ (mem_filter.2 ⟨hxX, hvx⟩),
          mem_union_right _ (mem_filter.2 ⟨hxX, hvx⟩)]
      have h1 := hX a
      have h2 := hX b
      unfold deg at h1 h2
      have := (card_le_card this).trans (card_union_le _ _)
      omega
  set R : Sym2 V → Sym2 V → Prop := fun x y =>
    (∃ v ∈ x, v ∈ y) ∨ ∃ v ∈ f x, v ∈ f y with hR
  obtain ⟨col, hcol⟩ := exists_coloring A R
    (fun x y h => h.imp (fun ⟨v, a, b⟩ => ⟨v, b, a⟩) (fun ⟨v, a, b⟩ => ⟨v, b, a⟩))
    (fun _ => 0) (4 * K + 1) (Nat.succ_pos _) fun a ha => by
      have h1 : (A.filter fun b => b ≠ a ∧ R a b ∧ (0 : ℕ) ≤ 0) ⊆
          (A.filter fun x => ∃ v ∈ a, v ∈ x) ∪
            A.filter fun x => f x ∈ B.filter fun y => ∃ v ∈ f a, v ∈ y := by
        intro x hx
        obtain ⟨hx, -, h | h, -⟩ := mem_filter.1 hx
        · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨hx, mem_filter.2 ⟨hfm x hx, h⟩⟩)
      have h2 : (A.filter fun x => f x ∈ B.filter fun y => ∃ v ∈ f a, v ∈ y).card ≤
          (B.filter fun y => ∃ v ∈ f a, v ∈ y).card :=
        card_le_card_of_injOn f (fun x hx => (mem_filter.1 hx).2)
          (hfi.mono (coe_subset.2 (filter_subset _ _)))
      have h3 := hnb A hAd a
      have h4 := hnb B hBd (f a)
      have := (card_le_card h1).trans (card_union_le _ _)
      omega
  refine Matched.of_fibers f hfi hf col univ (fun _ _ => mem_univ _) (fun j _ => ?_) (by simp)
  refine matching_iso ⟨hA.mono (filter_subset _ _), fun x hx y hy v hvx hvy => ?_⟩
    ⟨hB.mono (hf ▸ image_subset_image (filter_subset _ _)), fun x hx y hy v hvx hvy => ?_⟩
    (card_image_of_injOn (hfi.mono (coe_subset.2 (filter_subset _ _)))).symm
  · rw [mem_filter] at hx hy
    by_contra hne
    exact hcol x hx.1 y hy.1 hne (Or.inl ⟨v, hvx, hvy⟩) (hx.2.trans hy.2.symm)
  · obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
    rw [mem_filter] at hx' hy'
    by_contra hne
    exact hcol x' hx'.1 y' hy'.1 (fun h => hne (congrArg f h)) (Or.inr ⟨v, hvx, hvy⟩)
      (hx'.2.trans hy'.2.symm)

end CommonDecompositions
