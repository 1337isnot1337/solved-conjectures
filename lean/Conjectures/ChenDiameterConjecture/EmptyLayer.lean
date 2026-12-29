import Conjectures.ChenDiameterConjecture.Basic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# The empty layer

The cycle of length `2s-1` has diameter `s-1`, so no pair of vertices is at distance `s` and the
condition on `c` holds for every `c`. This shows why the main theorem needs `c ≤ k`.
-/

namespace ChenDiameterConjecture

open Finset SimpleGraph
open scoped Classical

theorem fin_sub_val {n : ℕ} (u v : Fin n) :
    (u - v).val = if v.val ≤ u.val then u.val - v.val else n + u.val - v.val := by
  have hu := u.isLt
  have hv := v.isLt
  rw [Fin.val_sub]
  split_ifs with h
  · rw [show n - v.val + u.val = (u.val - v.val) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem cycle_adj {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) : (cycleGraph n).Adj u v ↔
    (u.val + 1 = v.val ∨ v.val + 1 = u.val ∨ u.val + (n - 1) = v.val ∨ v.val + (n - 1) = u.val) := by
  have hu := u.isLt
  have hv := v.isLt
  rw [cycleGraph_adj', fin_sub_val, fin_sub_val]
  split_ifs <;> omega

theorem cycle_connected {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact connected_cycleGraph_add_one

/-- Distances in a cycle. -/
theorem cycle_dist {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) : (cycleGraph n).dist u v =
    min ((u.val - v.val) + (v.val - u.val)) (n - ((u.val - v.val) + (v.val - u.val))) := by
  have hc := cycle_connected hn
  apply le_antisymm
  · induction hm : min ((u.val - v.val) + (v.val - u.val))
        (n - ((u.val - v.val) + (v.val - u.val))) generalizing v with
    | zero =>
      have hu := u.isLt
      have hv := v.isLt
      have : u = v := Fin.ext (by omega)
      rw [this, SimpleGraph.dist_self]
    | succ m ih =>
      have hu := u.isLt
      have hv := v.isLt
      have : ∃ w : Fin n, (cycleGraph n).Adj w v ∧ min ((u.val - w.val) + (w.val - u.val))
          (n - ((u.val - w.val) + (w.val - u.val))) = m := by
        by_cases h1 : (u.val < v.val ∧ v.val - u.val ≤ n - (v.val - u.val)) ∨
            (v.val < u.val ∧ n - (u.val - v.val) < u.val - v.val)
        · by_cases h2 : v.val = 0
          · refine ⟨⟨n - 1, by omega⟩, (cycle_adj hn _ _).mpr ?_, ?_⟩ <;> simp only <;> omega
          · refine ⟨⟨v.val - 1, by omega⟩, (cycle_adj hn _ _).mpr ?_, ?_⟩ <;> simp only <;> omega
        · by_cases h2 : v.val + 1 = n
          · refine ⟨⟨0, by omega⟩, (cycle_adj hn _ _).mpr ?_, ?_⟩ <;> simp only <;> omega
          · refine ⟨⟨v.val + 1, by omega⟩, (cycle_adj hn _ _).mpr (Or.inr (Or.inl rfl)), ?_⟩
            simp only
            rcases lt_or_ge u.val v.val with h | h
            · obtain ⟨d, hd⟩ : ∃ d, v.val = u.val + d := ⟨v.val - u.val, by omega⟩
              rw [show u.val - v.val + (v.val - u.val) = d by omega] at hm
              rw [show u.val - (v.val + 1) + (v.val + 1 - u.val) = d + 1 by omega]
              omega
            · omega
      obtain ⟨w, hw, hwm⟩ := this
      exact (dist_adj_le hc hw u).trans (Nat.succ_le_succ (ih w hwm))
  · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
    rw [← hp]
    clear hp
    induction p with
    | nil => simp
    | @cons x y z h p ih =>
      rw [cycle_adj hn] at h
      have hx := x.isLt
      have hy := y.isLt
      have hz := z.isLt
      rw [Walk.length_cons]
      omega

theorem cycle_degree {n : ℕ} (hn : 3 ≤ n) (v : Fin n) : (cycleGraph n).degree v = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  convert cycleGraph_degree_three_le (v := v)

/-- A cycle graph contains no shorter cycle. -/
theorem cycle_girth {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).girth = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hC := cycleGraph.isCycle_cycle (n := m)
  have hle := hC.girth_le_length
  rw [cycleGraph.length_cycle] at hle
  refine le_antisymm hle ?_
  obtain ⟨u, w, hw, hl⟩ := exists_girth_eq_length.mpr fun h => h _ hC
  have h3 := hw.three_le_length
  obtain ⟨f⟩ := (cycleGraph_isContained_iff (G := cycleGraph (m + 3)) (n := w.length)
    (by omega)).mpr ⟨u, w, hw, rfl⟩
  -- the image of the copy is closed under neighbours
  have hf : Function.Injective f := f.injective
  have hclosed : ∀ i, ∀ y, (cycleGraph (m + 3)).Adj (f i) y → y ∈ Set.range f := by
    intro i y hy
    have h1 : ((cycleGraph w.length).neighborFinset i).image f ⊆
        (cycleGraph (m + 3)).neighborFinset (f i) := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
      rw [mem_neighborFinset] at hj ⊢
      exact f.toHom.map_adj hj
    have h2 := eq_of_subset_of_card_le h1 (by
      rw [card_image_of_injective _ hf, card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree, cycle_degree h3, cycle_degree hn])
    have h4 : y ∈ ((cycleGraph w.length).neighborFinset i).image f := by
      rw [h2]; simpa using hy
    obtain ⟨j, _, hj⟩ := mem_image.mp h4
    exact ⟨j, hj⟩
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨p⟩ := (cycle_connected hn).preconnected (f ⟨0, by omega⟩) y
    have : ∀ {a b : Fin (m + 3)}, (cycleGraph (m + 3)).Walk a b → a ∈ Set.range f →
        b ∈ Set.range f := by
      intro a b p
      induction p with
      | nil => exact id
      | cons h _ ih => rintro ⟨i, rfl⟩; exact ih (hclosed i _ h)
    exact this p ⟨_, rfl⟩
  have := Fintype.card_le_of_surjective f hsurj
  rw [Fintype.card_fin, Fintype.card_fin] at this
  omega

/-- The cycle of length `2s-1` satisfies the hypotheses with `a = 1`, `k = 2` and **every** `c`. -/
theorem cycle_isLocalGraph {s : ℕ} (hs : 2 ≤ s) (c : ℕ) :
    IsLocalGraph (cycleGraph (2 * s - 1)) s c 1 2 where
  connected := cycle_connected (by omega)
  degree_le v := (cycle_degree (by omega) v).le
  exists_degree := ⟨⟨0, by omega⟩, cycle_degree (by omega) _⟩
  girth_eq := Or.inl (cycle_girth (by omega))
  count_c x y h := by
    rw [cycle_dist (by omega)] at h; omega
  count_a x y h := by
    have hn : 3 ≤ 2 * s - 1 := by omega
    have hx := x.isLt
    have hy := y.isLt
    rw [cycle_dist hn] at h
    rw [card_eq_one]
    have : ∃ w : Fin (2 * s - 1), ∀ z : Fin (2 * s - 1),
        ((cycleGraph (2 * s - 1)).Adj x z ∧ (cycleGraph (2 * s - 1)).dist z y = s - 1) ↔ z = w := by
      by_cases h1 : (x.val < y.val ∧ y.val - x.val = s) ∨ (y.val < x.val ∧ x.val - y.val = s - 1)
      · by_cases h2 : x.val + 1 = 2 * s - 1
        · refine ⟨⟨0, by omega⟩, fun z => ?_⟩
          have hz := z.isLt
          rw [cycle_adj hn, cycle_dist hn, Fin.ext_iff]; simp only; omega
        · refine ⟨⟨x.val + 1, by omega⟩, fun z => ?_⟩
          have hz := z.isLt
          rw [cycle_adj hn, cycle_dist hn, Fin.ext_iff]; simp only; omega
      · by_cases h2 : x.val = 0
        · refine ⟨⟨2 * s - 2, by omega⟩, fun z => ?_⟩
          have hz := z.isLt
          rw [cycle_adj hn, cycle_dist hn, Fin.ext_iff]; simp only; omega
        · refine ⟨⟨x.val - 1, by omega⟩, fun z => ?_⟩
          have hz := z.isLt
          rw [cycle_adj hn, cycle_dist hn, Fin.ext_iff]; simp only; omega
    obtain ⟨w, hw⟩ := this
    refine ⟨w, ?_⟩
    ext z
    rw [mem_filter, mem_neighborFinset, mem_singleton]
    exact hw z

/-- The diameter of the cycle of length `2s-1` is `s-1`. -/
theorem cycle_diam {s : ℕ} (hs : 2 ≤ s) : (cycleGraph (2 * s - 1)).diam = s - 1 := by
  have hn : 3 ≤ 2 * s - 1 := by omega
  have : Nonempty (Fin (2 * s - 1)) := ⟨⟨0, by omega⟩⟩
  apply le_antisymm
  · obtain ⟨u, v, h⟩ := (cycleGraph (2 * s - 1)).exists_dist_eq_diam
    rw [← h, cycle_dist hn]; omega
  · have h1 := dist_le_diam (connected_iff_ediam_ne_top.mp (cycle_connected hn))
      (u := ⟨0, by omega⟩) (v := ⟨s - 1, by omega⟩)
    rw [cycle_dist hn] at h1
    simp only at h1; omega

/-- **Empty layer.** Without `c ≤ k` no bound `C k/c` holds at any scale `s ≥ 2`, already for
finite graphs. -/
theorem no_linear_bound_without_le {s : ℕ} (hs : 2 ≤ s) :
    ¬ ∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (c a k : ℕ),
      IsLocalGraph G s c a k → 2 ≤ c → a ≤ c → (G.diam : ℝ) ≤ C * (k / c) := by
  rintro ⟨C, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * C)
  have h1 := h (Fin (2 * s - 1)) (cycleGraph (2 * s - 1)) (m + 2) 1 2 (cycle_isLocalGraph hs _)
    (by omega) (by omega)
  rw [cycle_diam hs] at h1
  have h2 : (1 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ s - 1)
  have h3 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have h4 := h2.trans h1
  rw [mul_div_assoc', le_div_iff₀ h3] at h4
  push_cast at h4; linarith

end ChenDiameterConjecture
