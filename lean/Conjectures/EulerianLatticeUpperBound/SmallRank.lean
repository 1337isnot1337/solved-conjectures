import Conjectures.EulerianLatticeUpperBound.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Eulerian lattices of small rank

Relations between the numbers `f_k` that are used in Proposition 3.
-/

namespace EulerianLatticeUpperBound

open Finset

universe u

namespace EulerianLattice

variable (L : EulerianLattice.{u})

/-- Euler's relation: the alternating sum over the whole lattice. -/
lemma euler (d : ℕ) (h : L.topRank = d + 1) :
    1 + (∑ i ∈ range d, sg (i + 1) * (L.f i : ℤ)) + sg (d + 1) = 0 := by
  classical
  have hlt : (⊥ : L.carrier) < ⊤ := by
    refine lt_of_le_of_ne bot_le fun h' => ?_
    have := (L.eq_top_iff_rank ⊥).1 h'
    rw [L.rank_bot] at this; omega
  have h1 := L.sum_interval hlt
  simp only [bot_le, le_top, and_self, filter_true] at h1
  have hm : ∀ x ∈ (univ : Finset L.carrier), L.rank x ∈ range (d + 1 + 1) := fun x _ => by
    have := L.rank_le_topRank x; rw [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to hm] at h1
  have hc : ∀ j ∈ range (d + 1 + 1), ∑ x with L.rank x = j, sg (L.rank x) =
      sg j * (#{x : L.carrier | L.rank x = j} : ℤ) := by
    intro j _
    rw [sum_congr rfl (g := fun _ => sg j) fun x hx => by rw [(mem_filter.1 hx).2], sum_const,
      nsmul_eq_mul, mul_comm]
  rw [sum_congr rfl hc, sum_range_succ, sum_range_succ'] at h1
  have e0 : #{x : L.carrier | L.rank x = 0} = 1 := by
    rw [card_eq_one]
    refine ⟨⊥, ext fun x => ?_⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => (L.eq_of_le_of_rank bot_le (by omega)).symm, fun h => h ▸ L.rank_bot⟩
  have e1 : #{x : L.carrier | L.rank x = d + 1} = 1 := by
    rw [card_eq_one]
    refine ⟨⊤, ext fun x => ?_⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    rw [L.eq_top_iff_rank, h]
  rw [e0, e1] at h1
  simp only [f_eq_card]
  have : sg 0 = 1 := by simp [sg]
  rw [this] at h1
  push_cast at h1
  linarith

/-- In a lattice of rank `r + 2`, elements of rank `r` lie below exactly two facets, and a facet
lies above at least `r + 1` elements of rank `r`. -/
lemma facets_ridges (r : ℕ) (h : L.topRank = r + 2) :
    (r + 1) * L.f r ≤ 2 * #{x : L.carrier | L.rank x = r} := by
  classical
  have h1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := univ.filter fun x : L.carrier => L.rank x = r)
    (t := univ.filter fun x : L.carrier => L.rank x = r + 1) (fun x y => x ≤ y)
  have h2 : ∀ x ∈ univ.filter (fun x : L.carrier => L.rank x = r),
      #(bipartiteAbove (fun x y => x ≤ y) (univ.filter fun x : L.carrier => L.rank x = r + 1) x) =
        2 := by
    intro x hx
    have hx' := (mem_filter.1 hx).2
    have := L.card_middle (x := x) (y := ⊤) le_top (by rw [hx']; exact h)
    rw [← this, bipartiteAbove, filter_filter]
    congr 1
    ext z; simp only [mem_filter, mem_univ, true_and, le_top, hx']; tauto
  have h3 : ∀ y ∈ univ.filter (fun x : L.carrier => L.rank x = r + 1),
      r + 1 ≤ #(bipartiteBelow (fun x y => x ≤ y)
        (univ.filter fun x : L.carrier => L.rank x = r) y) := by
    intro y hy
    have hy' := (mem_filter.1 hy).2
    have := L.rank_le_card_below y
    rw [hy'] at this
    refine this.trans (le_of_eq ?_)
    rw [bipartiteBelow, filter_filter]
    congr 1
    ext z; simp only [mem_filter, mem_univ, true_and, Nat.add_right_cancel_iff]; tauto
  rw [sum_congr rfl h2, sum_const, smul_eq_mul] at h1
  have h4 := card_nsmul_le_sum _ _ _ h3
  rw [← h1, smul_eq_mul, ← L.f_eq_card] at h4
  linarith

/-- Two atoms lie below at most one common element of rank two, and every element of rank two
lies above two atoms. -/
lemma edges_le : L.f 1 ≤ (L.f 0).choose 2 := by
  classical
  rw [f_eq_card, f_eq_card, ← card_powersetCard]
  refine card_le_card_of_injOn (fun x => univ.filter fun a => a ≤ x ∧ L.rank a = 1) ?_ ?_
  · intro x hx
    have hx' := (mem_filter.1 hx).2
    refine mem_powersetCard.2 ⟨fun a ha => ?_, ?_⟩
    · have := (mem_filter.1 ha).2.2
      exact mem_filter.2 ⟨mem_univ _, this⟩
    · have := L.card_middle (x := ⊥) (y := x) bot_le (by rw [L.rank_bot]; exact hx')
      rw [← this]
      congr 1
      ext z; simp [L.rank_bot]
  · intro x hx y hy hxy
    have hx' := (mem_filter.1 hx).2
    have hy' := (mem_filter.1 hy).2
    have hc := L.card_middle (x := ⊥) (y := x) bot_le (by rw [L.rank_bot]; exact hx')
    obtain ⟨a, b, hab, e⟩ := card_eq_two.1 hc
    have ha : a ∈ univ.filter fun z => ⊥ ≤ z ∧ z ≤ x ∧ L.rank z = L.rank ⊥ + 1 := by rw [e]; simp
    have hb : b ∈ univ.filter fun z => ⊥ ≤ z ∧ z ≤ x ∧ L.rank z = L.rank ⊥ + 1 := by rw [e]; simp
    simp only [mem_filter, mem_univ, true_and, bot_le, L.rank_bot, zero_add] at ha hb
    have ha2 := Finset.ext_iff.1 hxy a
    have hb2 := Finset.ext_iff.1 hxy b
    simp only [mem_filter, mem_univ, true_and, ha, hb, and_self, true_iff, and_true] at ha2 hb2
    have hlt : a < a ⊔ b := by
      refine lt_of_le_of_ne le_sup_left fun h => hab ?_
      exact (L.eq_of_le_of_rank (h ▸ le_sup_right) (by omega)).symm
    have hr := L.rank_strictMono hlt
    have e1 := L.eq_of_le_of_rank (sup_le ha.1 hb.1) (by omega)
    have e2 := L.eq_of_le_of_rank (sup_le ha2 hb2) (by omega)
    exact e1.symm.trans e2

end EulerianLattice

end EulerianLatticeUpperBound
