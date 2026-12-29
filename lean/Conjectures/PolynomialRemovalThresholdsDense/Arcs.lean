import Conjectures.PolynomialRemovalThresholdsDense.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Short arcs of `ℤ_p`

Let `2 < p/q < 3`. The hull of a set `Y` of vertices of `K_{p/q}` is here the set of all common
neighbours of the common neighbours of `Y`. If `Y` is non-empty and has a common neighbour, this is
the shortest arc that contains `Y`. Adjacency between two short arcs is described by integers.
-/

namespace PolynomialRemovalThresholdsDense

open SimpleGraph Finset

variable {p q : ℕ} [NeZero p]

theorem clique_adj_iff_emod (hq : 0 < q) (hpq : 2 * q < p) {x y : ZMod p} {w : ℤ}
    (h : (w : ZMod p) = y - x) :
    (circularClique p q).Adj x y ↔ (q : ℤ) ≤ w % p ∧ w % p ≤ p - q := by
  rw [circularClique_adj hq]
  have h1 : (((y - x).val : ℕ) : ℤ) = w % p := by rw [← h, ZMod.val_intCast]
  omega

/-- Adjacency for a difference given by an integer between `-p` and `2p`. -/
theorem clique_adj_iff (hq : 0 < q) (hpq : 2 * q < p) {x y : ZMod p} {w : ℤ}
    (h : (w : ZMod p) = y - x) (h1 : -(p : ℤ) ≤ w) (h2 : w < 2 * p) :
    (circularClique p q).Adj x y ↔ ((q : ℤ) ≤ w ∧ w ≤ p - q) ∨
      ((q : ℤ) ≤ w - p ∧ w - p ≤ p - q) ∨ ((q : ℤ) ≤ w + p ∧ w + p ≤ p - q) := by
  rw [clique_adj_iff_emod hq hpq h]
  rcases lt_or_ge w 0 with h0 | h0
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  rcases lt_or_ge w p with h3 | h3
  · rw [Int.emod_eq_of_lt h0 h3]
    omega
  · rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

/-- The common neighbours in `K_{p/q}` of a set. -/
def comNbr (q : ℕ) (Y : Set (ZMod p)) : Set (ZMod p) :=
  {c | ∀ y ∈ Y, (circularClique p q).Adj c y}

/-- The hull of a set: the common neighbours of its common neighbours. -/
def hull (q : ℕ) (Y : Set (ZMod p)) : Set (ZMod p) := comNbr q (comNbr q Y)

theorem subset_hull (Y : Set (ZMod p)) : Y ⊆ hull q Y := fun y hy _ hc => (hc y hy).symm

theorem comNbr_anti {Y Y' : Set (ZMod p)} (h : Y ⊆ Y') : comNbr q Y' ⊆ comNbr q Y :=
  fun _ hc y hy => hc y (h hy)

theorem hull_mono {Y Y' : Set (ZMod p)} (h : Y ⊆ Y') : hull q Y ⊆ hull q Y' :=
  comNbr_anti (comNbr_anti h)

theorem hull_hull_subset (Y : Set (ZMod p)) : hull q (hull q Y) ⊆ hull q Y :=
  comNbr_anti (subset_hull (comNbr q Y))

theorem exists_offset (hq : 0 < q) (hpq : 2 * q < p) {c x : ZMod p}
    (h : (circularClique p q).Adj c x) :
    ∃ i : ℕ, i ≤ p - 2 * q ∧ x = c + q + i := by
  rw [circularClique_adj hq] at h
  refine ⟨(x - c).val - q, by omega, ?_⟩
  rw [Nat.cast_sub h.1, ZMod.natCast_zmod_val]
  ring

/-- A set with a common neighbour has a hull with at most `p - 2q + 1` elements. -/
theorem card_hull_le (hq : 0 < q) (hpq : 2 * q < p) {Y : Set (ZMod p)}
    (hY : (comNbr q Y).Nonempty) : (hull q Y).ncard ≤ p - 2 * q + 1 := by
  obtain ⟨c, hc⟩ := hY
  have h : hull q Y ⊆ ((range (p - 2 * q + 1)).image fun i : ℕ => c + q + (i : ZMod p) : Finset _) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := exists_offset hq hpq (hx c hc).symm
    rw [mem_coe, mem_image]
    exact ⟨i, mem_range.2 (by omega), rfl⟩
  refine (Set.ncard_le_ncard h (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact card_image_le.trans (by rw [card_range])

/-- Such a hull contains at most `p - 2q` pairs `{x - 1, x}`. -/
theorem card_pairs_le (hq : 0 < q) (hpq : 2 * q < p) {Y : Set (ZMod p)}
    (hY : (comNbr q Y).Nonempty) :
    {x | x - 1 ∈ hull q Y ∧ x ∈ hull q Y}.ncard ≤ p - 2 * q := by
  obtain ⟨c, hc⟩ := hY
  have h : {x | x - 1 ∈ hull q Y ∧ x ∈ hull q Y} ⊆
      ((range (p - 2 * q)).image fun i : ℕ => c + q + ((i + 1 : ℕ) : ZMod p) : Finset _) := by
    rintro x ⟨hx1, hx2⟩
    obtain ⟨i, hi, hxi⟩ := exists_offset hq hpq (hx1 c hc).symm
    have hx : x = c + q + ((i + 1 : ℕ) : ZMod p) := by
      rw [← sub_add_cancel x 1, hxi]; push_cast; ring
    rw [mem_coe, mem_image]
    refine ⟨i, mem_range.2 ?_, hx.symm⟩
    by_contra hlt
    have h1 := (clique_adj_iff (w := (q : ℤ) + i + 1) hq hpq (by rw [hx]; push_cast; ring)
      (by omega) (by omega)).1 (hx2 c hc).symm
    omega
  refine (Set.ncard_le_ncard h (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact card_image_le.trans (by rw [card_range])

/-- The hull of a non-empty set with a common neighbour is a short arc. -/
theorem hull_eq_arc (hq : 0 < q) (hpq : 2 * q < p) (hpq' : p < 3 * q) {Y : Set (ZMod p)}
    (hne : Y.Nonempty) (hY : (comNbr q Y).Nonempty) :
    ∃ (l : ZMod p) (len : ℕ), 1 ≤ len ∧ len ≤ p - 2 * q + 1 ∧
      ∀ x, x ∈ hull q Y ↔ ∃ i < len, x = l + (i : ZMod p) := by
  classical
  obtain ⟨c, hc⟩ := hY
  let S : Finset ℕ := (range (p - 2 * q + 1)).filter fun i : ℕ => c + q + (i : ZMod p) ∈ Y
  have hS : S.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨i, hi, rfl⟩ := exists_offset hq hpq (hc y hy)
    exact ⟨i, mem_filter.2 ⟨mem_range.2 (by omega), hy⟩⟩
  obtain ⟨hm1, hm2⟩ := mem_filter.1 (S.min'_mem hS)
  obtain ⟨hM1, hM2⟩ := mem_filter.1 (S.max'_mem hS)
  have hmM := S.min'_le_max' hS
  have hall : ∀ y ∈ Y, ∃ i, S.min' hS ≤ i ∧ i ≤ S.max' hS ∧ y = c + q + (i : ZMod p) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := exists_offset hq hpq (hc y hy)
    have : i ∈ S := mem_filter.2 ⟨mem_range.2 (by omega), hy⟩
    exact ⟨i, S.min'_le i this, S.le_max' i this, rfl⟩
  set m := S.min' hS
  set M := S.max' hS
  rw [mem_range] at hm1 hM1
  refine ⟨c + q + m, M - m + 1, by omega, by omega, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have h1 : c + m ∈ comNbr q Y := by
      intro y hy
      obtain ⟨i, h1, h2, rfl⟩ := hall y hy
      exact (clique_adj_iff (w := (q : ℤ) + i - m) hq hpq (by push_cast; ring) (by omega)
        (by omega)).2 (by omega)
    have h2 : c + M + 2 * q ∈ comNbr q Y := by
      intro y hy
      obtain ⟨i, h1, h2, rfl⟩ := hall y hy
      exact (clique_adj_iff (w := (i : ℤ) - M - q) hq hpq (by push_cast; ring) (by omega)
        (by omega)).2 (by omega)
    have hw : (((x - c).val : ℕ) : ZMod p) = x - c := ZMod.natCast_zmod_val _
    have hwlt := ZMod.val_lt (x - c)
    set w := (x - c).val
    have a1 := (clique_adj_iff (w := (w : ℤ) - m) hq hpq (by push_cast; rw [hw]; ring) (by omega)
        (by omega)).1 (hx _ h1).symm
    have a2 := (clique_adj_iff_emod (w := (w : ℤ) - M - 2 * q + p) hq hpq
      (by push_cast; rw [hw, ZMod.natCast_self]; ring)).1 (hx _ h2).symm
    have a3 := (clique_adj_iff (w := (w : ℤ) - M - 2 * q + p) hq hpq
      (by push_cast; rw [hw, ZMod.natCast_self]; ring) (by omega) (by omega)).1 (hx _ h2).symm
    refine ⟨w - q - m, by omega, ?_⟩
    have : ((w - q - m : ℕ) : ZMod p) = w - q - m := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    rw [this, hw]
    ring
  · rintro ⟨i, hi, rfl⟩ d hd
    have hw : (((c - d).val : ℕ) : ZMod p) = c - d := ZMod.natCast_zmod_val _
    have hwlt := ZMod.val_lt (c - d)
    set w := (c - d).val
    have a1 := (clique_adj_iff (w := (w : ℤ) + q + m) hq hpq (by push_cast; rw [hw]; ring)
      (by omega) (by omega)).1 (hd _ hm2)
    have a2 := (clique_adj_iff (w := (w : ℤ) + q + M) hq hpq (by push_cast; rw [hw]; ring)
      (by omega) (by omega)).1 (hd _ hM2)
    exact ((clique_adj_iff (w := (w : ℤ) + q + m + i) hq hpq (by push_cast; rw [hw]; ring)
      (by omega) (by omega)).2 (by omega)).symm

/-- The offset between the first elements of two arcs with an adjacent pair. -/
theorem offset_bounds (hq : 0 < q) (hpq : 2 * q < p) {l l' : ZMod p} {i j : ℕ}
    (hi : i ≤ p - 2 * q) (hj : j ≤ p - 2 * q)
    (h : (circularClique p q).Adj (l + i) (l' + j)) :
    3 * q ≤ (l' - l).val + p ∧ (l' - l).val + 3 * q ≤ 2 * p := by
  have hw : (((l' - l).val : ℕ) : ZMod p) = l' - l := ZMod.natCast_zmod_val _
  have hwlt := ZMod.val_lt (l' - l)
  have := (clique_adj_iff (w := ((l' - l).val : ℤ) + j - i) hq hpq (by push_cast; rw [hw]; ring)
    (by omega) (by omega)).1 h
  omega

/-- The rule (1) of the written proof: adjacency between two short arcs. The representative of the
offset `l' - l` in `[0, p)` gives the correct lift. -/
theorem arc_adj_iff (hq : 0 < q) (hpq : 2 * q < p) (hpq' : p < 3 * q) {l l' : ZMod p}
    {i j : ℕ} (hi : i ≤ p - 2 * q) (hj : j ≤ p - 2 * q) :
    (circularClique p q).Adj (l + i) (l' + j) ↔
      (q : ℤ) ≤ (l' - l).val + j - i ∧ ((l' - l).val : ℤ) + j - i ≤ p - q := by
  have hw : (((l' - l).val : ℕ) : ZMod p) = l' - l := ZMod.natCast_zmod_val _
  have hwlt := ZMod.val_lt (l' - l)
  rw [clique_adj_iff (w := ((l' - l).val : ℤ) + j - i) hq hpq (by push_cast; rw [hw]; ring)
    (by omega) (by omega)]
  omega

theorem offset_symm {l l' : ZMod p} (h : 0 < (l' - l).val) :
    (l - l').val = p - (l' - l).val := by
  have hne : l' - l ≠ 0 := fun h' => by rw [h', ZMod.val_zero] at h; exact lt_irrefl _ h
  rw [← neg_sub l' l, ZMod.neg_val, ite_eq_right hne]

end PolynomialRemovalThresholdsDense
