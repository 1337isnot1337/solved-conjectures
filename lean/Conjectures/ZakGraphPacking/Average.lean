import Conjectures.ZakGraphPacking.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Averaging over completions that avoid a rectangle

`average` completes a partial packing when the expected number of clashes of a uniformly chosen
completion, sending no vertex of `X` to a vertex of `Y`, is less than one.
-/

open Finset

namespace ZakGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {α β : Type*} [Fintype α] [Fintype β]
variable {G : SimpleGraph α} {H : SimpleGraph β} {P : Finset (α × β)} {X : Finset α}
  {Y : Finset β}

/-- The bijections extending `P` that send no vertex of `X` into `Y`. -/
def compl (P : Finset (α × β)) (X : Finset α) (Y : Finset β) : Finset (α ≃ β) :=
  univ.filter fun f => (∀ p ∈ P, f p.1 = p.2) ∧ ∀ x ∈ X, f x ∉ Y

lemma mem_compl' {f : α ≃ β} :
    f ∈ compl P X Y ↔ (∀ p ∈ P, f p.1 = p.2) ∧ ∀ x ∈ X, f x ∉ Y := by simp [compl]

/-- One prescribed value has probability at most `1 / r`. -/
lemma card_one {r : ℕ} (hL : r ≤ (freeL P \ X).card) (hR : r ≤ (freeR P \ Y).card) {a : α} {b : β}
    (ha : a ∈ freeL P) (hb : b ∈ freeR P) :
    ((compl P X Y).filter fun f => f a = b).card * r ≤ (compl P X Y).card := by
  rw [mem_freeL] at ha
  rw [mem_freeR] at hb
  by_cases haX : a ∈ X
  · by_cases hbY : b ∈ Y
    · have : (compl P X Y).filter (fun f => f a = b) = ∅ := by
        refine filter_eq_empty_iff.mpr fun f hf e => ?_
        exact (mem_compl'.mp hf).2 a haX (e ▸ hbY)
      rw [this]; simp
    have h1 : ∀ b' ∈ freeR P \ Y, ((compl P X Y).filter fun f => f a = b).card ≤
        ((compl P X Y).filter fun f => f a = b').card := by
      intro b' hb'
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hb'
      rw [mem_freeR] at h1
      refine card_le_card_of_injOn (fun f => f.trans (Equiv.swap b b')) (fun f hf => ?_)
        fun f _ g _ e => ?_
      · obtain ⟨h3, h4⟩ := mem_filter.mp hf
        obtain ⟨h5, h6⟩ := mem_compl'.mp h3
        refine mem_filter.mpr ⟨mem_compl'.mpr ⟨fun p hp => ?_, fun x hx => ?_⟩, ?_⟩
        · rw [Equiv.trans_apply, h5 p hp, Equiv.swap_apply_of_ne_of_ne (hb p hp) (h1 p hp)]
        · rw [Equiv.trans_apply]
          by_cases e1 : f x = b
          · rwa [e1, Equiv.swap_apply_left]
          by_cases e2 : f x = b'
          · rwa [e2, Equiv.swap_apply_right]
          rw [Equiv.swap_apply_of_ne_of_ne e1 e2]
          exact h6 x hx
        · rw [Equiv.trans_apply, h4, Equiv.swap_apply_left]
      · ext x
        have := Equiv.congr_fun e x
        exact (Equiv.swap b b').injective this
    have h2 : ∑ b' ∈ freeR P \ Y, ((compl P X Y).filter fun f => f a = b').card ≤
        (compl P X Y).card := by
      rw [← card_biUnion]
      · exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)
      · intro b1 _ b2 _ hne
        exact disjoint_filter.mpr fun f _ e e' => hne (e.symm.trans e')
    refine le_trans ?_ ((sum_le_sum h1).trans h2)
    rw [sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_right _ hR
  · have h1 : ∀ a' ∈ freeL P \ X, ((compl P X Y).filter fun f => f a = b).card ≤
        ((compl P X Y).filter fun f => f a' = b).card := by
      intro a' ha'
      obtain ⟨h1, h2⟩ := mem_sdiff.mp ha'
      rw [mem_freeL] at h1
      refine card_le_card_of_injOn (fun f => (Equiv.swap a a').trans f) (fun f hf => ?_)
        fun f _ g _ e => ?_
      · obtain ⟨h3, h4⟩ := mem_filter.mp hf
        obtain ⟨h5, h6⟩ := mem_compl'.mp h3
        refine mem_filter.mpr ⟨mem_compl'.mpr ⟨fun p hp => ?_, fun x hx => ?_⟩, ?_⟩
        · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (ha p hp) (h1 p hp), h5 p hp]
        · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (fun e => haX (by rw [← e]; exact hx))
            (fun e => h2 (by rw [← e]; exact hx))]
          exact h6 x hx
        · rw [Equiv.trans_apply, Equiv.swap_apply_right, h4]
      · ext x
        have := Equiv.congr_fun e (Equiv.swap a a' x)
        simpa using this
    have h2 : ∑ a' ∈ freeL P \ X, ((compl P X Y).filter fun f => f a' = b).card ≤
        (compl P X Y).card := by
      rw [← card_biUnion]
      · exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)
      · intro b1 _ b2 _ hne
        exact disjoint_filter.mpr fun f _ e e' => hne (f.injective (e.trans e'.symm))
    refine le_trans ?_ ((sum_le_sum h1).trans h2)
    rw [sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_right _ hL

/-- Two prescribed values have probability at most `1 / (r (r - 1))`. -/
lemma card_two {r : ℕ} (hL : r ≤ (freeL P \ X).card) (hR : r ≤ (freeR P \ Y).card) {a a' : α}
    {b b' : β} (ha : a ∈ freeL P) (hb : b ∈ freeR P) (ha' : a' ∈ freeL P) (hb' : b' ∈ freeR P)
    (hne : a' ≠ a) (hne' : b' ≠ b) :
    ((compl P X Y).filter fun f => f a = b ∧ f a' = b').card * (r * (r - 1)) ≤
      (compl P X Y).card := by
  by_cases hab : a ∈ X ∧ b ∈ Y
  · have : (compl P X Y).filter (fun f => f a = b ∧ f a' = b') = ∅ := by
      refine filter_eq_empty_iff.mpr fun f hf e => ?_
      exact (mem_compl'.mp hf).2 a hab.1 (e.1 ▸ hab.2)
    rw [this]; simp
  have e1 : (compl P X Y).filter (fun f => f a = b) =
      compl (insert (a, b) P) (X.erase a) (Y.erase b) := by
    ext f
    rw [mem_filter, mem_compl', mem_compl']
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun p hp => ?_, fun x hx h => h2 x (mem_erase.mp hx).2 (mem_erase.mp h).2⟩
      rcases mem_insert.mp hp with rfl | hp
      exacts [h3, h1 p hp]
    · rintro ⟨h1, h2⟩
      have h3 : f a = b := h1 _ (mem_insert_self _ _)
      refine ⟨⟨fun p hp => h1 p (mem_insert_of_mem hp), fun x hx h => ?_⟩, h3⟩
      by_cases hxa : x = a
      · subst hxa; exact hab ⟨hx, h3 ▸ h⟩
      · exact h2 x (mem_erase.mpr ⟨hxa, hx⟩) (mem_erase.mpr
          ⟨fun e => hxa (f.injective (e.trans h3.symm)), h⟩)
  have h1 := card_one (X := X) (Y := Y) hL hR ha hb
  have h2 := card_one (P := insert (a, b) P) (X := X.erase a) (Y := Y.erase b) (r := r - 1)
    (a := a') (b := b')
    (by
      refine le_trans (Nat.sub_le_sub_right hL 1) (pred_card_le_card_erase.trans
        (card_le_card (s := (freeL P \ X).erase a) fun x hx => ?_))
      simp only [mem_erase, mem_sdiff, mem_freeL, mem_insert, forall_eq_or_imp] at hx ⊢
      exact ⟨⟨fun e => hx.1 e.symm, hx.2.1⟩, fun h => hx.2.2 h.2⟩)
    (by
      refine le_trans (Nat.sub_le_sub_right hR 1) (pred_card_le_card_erase.trans
        (card_le_card (s := (freeR P \ Y).erase b) fun x hx => ?_))
      simp only [mem_erase, mem_sdiff, mem_freeR, mem_insert, forall_eq_or_imp] at hx ⊢
      exact ⟨⟨fun e => hx.1 e.symm, hx.2.1⟩, fun h => hx.2.2 h.2⟩)
    (by
      rw [mem_freeL] at ha' ⊢
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      exacts [hne.symm, ha' p hp])
    (by
      rw [mem_freeR] at hb' ⊢
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      exacts [hne'.symm, hb' p hp])
  rw [← e1, filter_filter] at h2
  calc _ = ((compl P X Y).filter fun f => f a = b ∧ f a' = b').card * (r - 1) * r := by ring
    _ ≤ ((compl P X Y).filter fun f => f a = b).card * r := Nat.mul_le_mul_right _ h2
    _ ≤ _ := h1

/-- Ordered adjacent pairs of free vertices of the first graph. -/
def arcsL (G : SimpleGraph α) (P : Finset (α × β)) : Finset (α × α) :=
  univ.filter fun e => e.1 ∈ freeL P ∧ e.2 ∈ freeL P ∧ G.Adj e.1 e.2

/-- Ordered adjacent pairs of free vertices of the second graph. -/
def arcsR (H : SimpleGraph β) (P : Finset (α × β)) : Finset (β × β) :=
  univ.filter fun e => e.1 ∈ freeR P ∧ e.2 ∈ freeR P ∧ H.Adj e.1 e.2

/-- The assignments of a free vertex to a free vertex which clash with a pair of `P` and are not
excluded by the rectangle. -/
def risks (G : SimpleGraph α) (H : SimpleGraph β) (P : Finset (α × β)) (X : Finset α)
    (Y : Finset β) : Finset ((α × β) × α × β) :=
  univ.filter fun t => t.1 ∈ P ∧ t.2.1 ∈ freeL P ∧ t.2.2 ∈ freeR P ∧ G.Adj t.1.1 t.2.1 ∧
    H.Adj t.1.2 t.2.2 ∧ ¬ (t.2.1 ∈ X ∧ t.2.2 ∈ Y)

/-- **Averaging.** -/
lemma average (h : IsPP G H P) (hc : Fintype.card α = Fintype.card β) (hX : X ⊆ freeL P)
    (hY : Y ⊆ freeR P) {r : ℕ} (hr : r + P.card + X.card + Y.card ≤ Fintype.card α)
    (hn : (arcsL G P).card * (arcsR H P).card + 2 * (risks G H P X Y).card * (r - 1) <
      2 * (r * (r - 1))) : Packs G H := by
  have cL := h.card_freeL
  have cR := h.card_freeR
  have cX := card_sdiff_add_card_eq_card hX
  have cY := card_sdiff_add_card_eq_card hY
  have hL : r ≤ (freeL P \ X).card := by omega
  have hR : r ≤ (freeR P \ Y).card := by omega
  have hne : 0 < (compl P X Y).card := by
    obtain ⟨f, h1, h2⟩ := exists_equiv h hc hX (B := freeR P \ Y) sdiff_subset (by omega)
    exact card_pos.mpr ⟨f, mem_compl'.mpr ⟨h1, fun x hx => (mem_sdiff.mp (h2 x hx)).2⟩⟩
  by_contra hno
  have h1 : ∀ f ∈ compl P X Y, 2 ≤
      ((arcsL G P ×ˢ arcsR H P).filter fun t => f t.1.1 = t.2.1 ∧ f t.1.2 = t.2.2).card +
        2 * ((risks G H P X Y).filter fun t => f t.2.1 = t.2.2).card := by
    intro f hf
    obtain ⟨f1, f2⟩ := mem_compl'.mp hf
    have hfree : ∀ x ∈ freeL P, f x ∈ freeR P := fun x hx => mem_freeR.mpr fun p hp e =>
      mem_freeL.mp hx p hp (f.injective ((f1 p hp).trans e))
    have key : ∀ x y, x ∉ freeL P → G.Adj x y → H.Adj (f x) (f y) →
        0 < ((risks G H P X Y).filter fun t => f t.2.1 = t.2.2).card := by
      intro x y hx hxy hadj
      obtain ⟨x', hx'⟩ := not_mem_freeL.mp hx
      have ex : f x = x' := f1 _ hx'
      by_cases hy : y ∈ freeL P
      · refine card_pos.mpr ⟨((x, x'), y, f y), mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_univ _, hx', hy, hfree y hy, hxy, ex ▸ hadj, fun h => f2 y h.1 h.2⟩, rfl⟩⟩
      · obtain ⟨y', hy'⟩ := not_mem_freeL.mp hy
        have ey : f y = y' := f1 _ hy'
        rw [ex, ey] at hadj
        exact absurd hadj (h.no_clash _ hx' _ hy' hxy)
    have : ∃ x y, G.Adj x y ∧ H.Adj (f x) (f y) := by
      by_contra hcon
      push Not at hcon
      exact hno ⟨f, hcon⟩
    obtain ⟨x, y, hxy, hadj⟩ := this
    by_cases hx : x ∈ freeL P
    · by_cases hy : y ∈ freeL P
      · have : 1 < ((arcsL G P ×ˢ arcsR H P).filter
            fun t => f t.1.1 = t.2.1 ∧ f t.1.2 = t.2.2).card := by
          refine one_lt_card.mpr ⟨((x, y), (f x, f y)), ?_, ((y, x), (f y, f x)), ?_, ?_⟩
          · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx, hy, hxy⟩,
              mem_filter.mpr ⟨mem_univ _, hfree x hx, hfree y hy, hadj⟩⟩, rfl, rfl⟩
          · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy, hx, hxy.symm⟩,
              mem_filter.mpr ⟨mem_univ _, hfree y hy, hfree x hx, hadj.symm⟩⟩, rfl, rfl⟩
          · exact fun e => hxy.ne (congrArg (fun t => t.1.1) e)
        omega
      · have := key y x hy hxy.symm hadj.symm
        omega
    · have := key x y hx hxy hadj
      omega
  have h2 := card_nsmul_le_sum _ _ _ h1
  rw [sum_add_distrib, ← mul_sum, smul_eq_mul] at h2
  have h3 : (∑ f ∈ compl P X Y, ((arcsL G P ×ˢ arcsR H P).filter
      fun t => f t.1.1 = t.2.1 ∧ f t.1.2 = t.2.2).card) * (r * (r - 1)) ≤
        (arcsL G P).card * (arcsR H P).card * (compl P X Y).card := by
    simp only [card_filter _ (arcsL G P ×ˢ arcsR H P)]
    rw [sum_comm, sum_mul, ← card_product]
    refine sum_le_card_nsmul _ _ _ fun t ht => ?_
    obtain ⟨t1, t2⟩ := mem_product.mp ht
    obtain ⟨-, a1, a2, a3⟩ := mem_filter.mp t1
    obtain ⟨-, b1, b2, b3⟩ := mem_filter.mp t2
    rw [← card_filter]
    exact card_two hL hR a1 b1 a2 b2 a3.ne' b3.ne'
  have h4 : (∑ f ∈ compl P X Y, ((risks G H P X Y).filter fun t => f t.2.1 = t.2.2).card) * r ≤
        (risks G H P X Y).card * (compl P X Y).card := by
    simp only [card_filter _ (risks G H P X Y)]
    rw [sum_comm, sum_mul]
    refine sum_le_card_nsmul _ _ _ fun t ht => ?_
    obtain ⟨-, a1, a2, a3, -⟩ := mem_filter.mp ht
    rw [← card_filter]
    exact card_one hL hR a2 a3
  set S1 := ∑ f ∈ compl P X Y, ((arcsL G P ×ˢ arcsR H P).filter
      fun t => f t.1.1 = t.2.1 ∧ f t.1.2 = t.2.2).card
  set S2 := ∑ f ∈ compl P X Y, ((risks G H P X Y).filter fun t => f t.2.1 = t.2.2).card
  set N := (compl P X Y).card
  have h5 : N * 2 * (r * (r - 1)) ≤ ((arcsL G P).card * (arcsR H P).card +
      2 * (risks G H P X Y).card * (r - 1)) * N := by
    calc N * 2 * (r * (r - 1)) ≤ (S1 + 2 * S2) * (r * (r - 1)) := Nat.mul_le_mul_right _ h2
      _ = S1 * (r * (r - 1)) + 2 * (r - 1) * (S2 * r) := by ring
      _ ≤ (arcsL G P).card * (arcsR H P).card * N +
          2 * (r - 1) * ((risks G H P X Y).card * N) :=
        Nat.add_le_add h3 (Nat.mul_le_mul_left _ h4)
      _ = _ := by ring
  have h6 := Nat.mul_lt_mul_of_pos_right hn hne
  have : N * 2 * (r * (r - 1)) = 2 * (r * (r - 1)) * N := by ring
  omega

end

end ZakGraphPacking
