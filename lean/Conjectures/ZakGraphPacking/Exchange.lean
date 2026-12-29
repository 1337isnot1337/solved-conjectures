import Conjectures.ZakGraphPacking.Round
import Mathlib.Data.Fintype.Perm

/-!
# Exchanges

A bijection extending a partial packing with the least number of clashes is a packing as soon as
every clash can be removed by exchanging two free vertices.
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
variable {G : SimpleGraph α} {H : SimpleGraph β} {P : Finset (α × β)}

/-- The ordered clashing pairs of a bijection. -/
def clashes (G : SimpleGraph α) (H : SimpleGraph β) (f : α ≃ β) : Finset (α × α) :=
  univ.filter fun e => G.Adj e.1 e.2 ∧ H.Adj (f e.1) (f e.2)

/-- Exchanging `x` and `y` is safe when neither gets a new clash with a third vertex. -/
def Safe (G : SimpleGraph α) (H : SimpleGraph β) (f : α ≃ β) (x y : α) : Prop :=
  (∀ z, z ≠ x → z ≠ y → G.Adj x z → ¬ H.Adj (f y) (f z)) ∧
    ∀ z, z ≠ x → z ≠ y → G.Adj y z → ¬ H.Adj (f x) (f z)

lemma clashes_swap {f : α ≃ β} {x x' y : α} (h : G.Adj x x') (h' : H.Adj (f x) (f x'))
    (hy : y ≠ x) (hy' : y ≠ x') (hs : Safe G H f x y) :
    (clashes G H ((Equiv.swap x y).trans f)).card < (clashes G H f).card := by
  have key : ∀ a b, G.Adj a b → H.Adj (f (Equiv.swap x y a)) (f (Equiv.swap x y b)) →
      H.Adj (f a) (f b) ∧ (a, b) ≠ (x, x') := by
    intro a b hab hf
    have hne := hab.ne
    by_cases ax : a = x
    · subst ax
      by_cases b_y : b = y
      · subst b_y
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at hf
        exact ⟨hf.symm, fun e => hy' (congrArg Prod.snd e)⟩
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne.symm b_y] at hf
        exact absurd hf (hs.1 b hne.symm b_y hab)
    · by_cases a_y : a = y
      · subst a_y
        by_cases bx : b = x
        · subst bx
          rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at hf
          exact ⟨hf.symm, fun e => ax (congrArg Prod.fst e)⟩
        · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne bx hne.symm] at hf
          exact absurd hf (hs.2 b bx hne.symm hab)
      · refine ⟨?_, fun e => ax (congrArg Prod.fst e)⟩
        rw [Equiv.swap_apply_of_ne_of_ne ax a_y] at hf
        by_cases bx : b = x
        · subst bx
          rw [Equiv.swap_apply_left] at hf
          exact absurd hf.symm (hs.1 a ax a_y hab.symm)
        · by_cases b_y : b = y
          · subst b_y
            rw [Equiv.swap_apply_right] at hf
            exact absurd hf.symm (hs.2 a ax a_y hab.symm)
          · rwa [Equiv.swap_apply_of_ne_of_ne bx b_y] at hf
  refine card_lt_card ⟨fun e he => ?_, fun hsub => ?_⟩
  · have := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _, this.1, (key e.1 e.2 this.1 this.2).1⟩
  · have := (mem_filter.mp (hsub (mem_filter.mpr
      ⟨mem_univ (x, x'), h, h'⟩ : (x, x') ∈ clashes G H f))).2
    exact (key x x' this.1 this.2).2 rfl

lemma exchange (h : IsPP G H P) (hc : Fintype.card α = Fintype.card β)
    (hs : ∀ f : α ≃ β, (∀ p ∈ P, f p.1 = p.2) → ∀ x ∈ freeL P, ∀ x', G.Adj x x' →
      H.Adj (f x) (f x') → ∃ y ∈ freeL P, y ≠ x ∧ y ≠ x' ∧ Safe G H f x y) :
    ∃ f : α ≃ β, (∀ p ∈ P, f p.1 = p.2) ∧ ∀ x y, G.Adj x y → ¬ H.Adj (f x) (f y) := by
  have hne : ((univ : Finset (α ≃ β)).filter fun f => ∀ p ∈ P, f p.1 = p.2).Nonempty := by
    obtain ⟨f, hf, -⟩ := exists_equiv h hc (A := ∅) (B := ∅) (by simp) (by simp) le_rfl
    exact ⟨f, mem_filter.mpr ⟨mem_univ _, hf⟩⟩
  obtain ⟨f, hf, hmin⟩ := exists_min_image _ (fun f => (clashes G H f).card) hne
  have hf := (mem_filter.mp hf).2
  refine ⟨f, hf, ?_⟩
  have key : ∀ x ∈ freeL P, ∀ y, G.Adj x y → ¬ H.Adj (f x) (f y) := by
    intro x hx x' hxx' hadj
    obtain ⟨y, hy, y1, y2, y3⟩ := hs f hf x hx x' hxx' hadj
    have h1 := clashes_swap hxx' hadj y1 y2 y3
    have h2 := hmin ((Equiv.swap x y).trans f) (mem_filter.mpr ⟨mem_univ _, fun p hp => by
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (mem_freeL.mp hx p hp)
        (mem_freeL.mp hy p hp)]
      exact hf p hp⟩)
    exact absurd h1 (not_lt.mpr h2)
  intro x y hxy hadj
  by_cases hx : x ∈ freeL P
  · exact key x hx y hxy hadj
  · by_cases hy : y ∈ freeL P
    · exact key y hy x hxy.symm hadj.symm
    · obtain ⟨x', hx'⟩ := not_mem_freeL.mp hx
      obtain ⟨y', hy'⟩ := not_mem_freeL.mp hy
      have e1 := hf _ hx'
      have e2 := hf _ hy'
      simp only at e1 e2
      rw [e1, e2] at hadj
      exact h.no_clash _ hx' _ hy' hxy hadj

/-- Free vertices `y` whose image clashes with a neighbour of `x`. -/
lemma card_new_clash_le {f : α ≃ β} (hf : ∀ p ∈ P, f p.1 = p.2) {x : α}
    {T : ℕ} (hG : ∀ z ∈ freeL P, G.degree z ≤ T) (hH : ∀ z ∈ freeR P, H.degree z ≤ T)
    (hx : x ∈ freeL P) :
    (univ.filter fun y => ∃ z, G.Adj x z ∧ H.Adj (f y) (f z)).card ≤ wL G H P x + T * T := by
  have h1 : (univ.filter fun y => ∃ z, G.Adj x z ∧ H.Adj (f y) (f z)) ⊆
      ((univ.filter fun y => ∃ p ∈ P, G.Adj p.1 x ∧ H.Adj p.2 y) ∪
        ((freeL P).filter (G.Adj x)).biUnion fun z => H.neighborFinset (f z)).image f.symm := by
    intro y hy
    obtain ⟨z, h1, h2⟩ := (mem_filter.mp hy).2
    refine mem_image.mpr ⟨f y, ?_, f.symm_apply_apply y⟩
    rw [mem_union]
    by_cases hz : z ∈ freeL P
    · exact Or.inr (mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨hz, h1⟩,
        (mem_neighborFinset _ _ _).mpr h2.symm⟩)
    · obtain ⟨z', hz'⟩ := not_mem_freeL.mp hz
      have e := hf _ hz'
      simp only at e
      rw [e] at h2
      exact Or.inl (mem_filter.mpr ⟨mem_univ _, _, hz', h1.symm, h2.symm⟩)
  refine (card_le_card h1).trans (card_image_le.trans ((card_union_le _ _).trans ?_))
  refine Nat.add_le_add (card_clash_le x) (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ T fun z hz => ?_).trans ?_
  · rw [card_neighborFinset_eq_degree]
    refine hH _ (mem_freeR.mpr fun p hp e => ?_)
    rw [← hf p hp] at e
    exact mem_freeL.mp (mem_filter.mp hz).1 p hp (f.injective e)
  · rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ (le_trans (card_le_card ?_) ((card_neighborFinset_eq_degree
      G x).le.trans (hG x hx)))
    intro z hz
    exact (mem_neighborFinset _ _ _).mpr (mem_filter.mp hz).2

/-- Completion when the free vertices have small degree and weight. -/
lemma complete_of_small (h : IsPP G H P) (hc : Fintype.card α = Fintype.card β) {T W : ℕ}
    (hG : ∀ z ∈ freeL P, G.degree z ≤ T) (hH : ∀ z ∈ freeR P, H.degree z ≤ T)
    (hwL : ∀ x ∈ freeL P, wL G H P x ≤ W) (hwR : ∀ x ∈ freeR P, wR G H P x ≤ W)
    (hn : 2 * W + 2 * (T * T) + 2 + P.card < Fintype.card α) :
    ∃ f : α ≃ β, (∀ p ∈ P, f p.1 = p.2) ∧ ∀ x y, G.Adj x y → ¬ H.Adj (f x) (f y) := by
  refine exchange h hc fun f hf x hx x' hxx' hadj => ?_
  have hf' : ∀ p ∈ flip P, f.symm p.1 = p.2 := fun p hp => by
    have := hf _ (mem_flip.mp hp)
    rw [Equiv.symm_apply_eq]; exact this.symm
  have hfx : f x ∈ freeR P := mem_freeR.mpr fun p hp e =>
    mem_freeL.mp hx p hp (f.injective ((hf p hp).trans e))
  have c1 := card_new_clash_le hf hG hH hx
  have c2 := card_new_clash_le hf' (x := f x) (T := T) (by simpa using hH)
    (by simpa using hG) (by simpa using hfx)
  rw [wL_flip] at c2
  set A := univ.filter fun y => ∃ z, G.Adj x z ∧ H.Adj (f y) (f z)
  set B := univ.filter fun y => ∃ z, H.Adj (f x) z ∧ G.Adj (f.symm y) (f.symm z)
  have c3 := h.card_freeL
  have hlt : (A ∪ B.image f.symm ∪ {x, x'}).card < (freeL P).card := by
    have a1 := card_union_le (A ∪ B.image f.symm) {x, x'}
    have a2 := card_union_le A (B.image f.symm)
    have a3 := card_image_le (s := B) (f := f.symm)
    have a4 : ({x, x'} : Finset α).card ≤ 2 := card_le_two
    have a5 := hwL x hx
    have a6 := hwR _ hfx
    omega
  obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_union, mem_insert, mem_singleton, not_or] at hy'
  obtain ⟨⟨y1, y2⟩, y3, y4⟩ := hy'
  refine ⟨y, hy, y3, y4, fun z _ _ h1 h2 => y1 (mem_filter.mpr ⟨mem_univ _, z, h1, h2⟩),
    fun z _ _ h1 h2 => y2 (mem_image.mpr ⟨f y, mem_filter.mpr ⟨mem_univ _, f z, h2, ?_⟩,
      f.symm_apply_apply y⟩)⟩
  simpa using h1

end

end ZakGraphPacking
