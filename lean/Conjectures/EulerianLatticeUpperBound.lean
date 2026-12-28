import Conjectures.EulerianLatticeUpperBound.K3
import Conjectures.EulerianLatticeUpperBound.FreeSum
import Conjectures.EulerianLatticeUpperBound.SmallFaces
import Conjectures.EulerianLatticeUpperBound.SmallRank

/-!
# Kalai's generalized upper bound conjecture fails for Eulerian lattices

An `EulerianLattice` is a finite graded lattice in which every interval with more than one element
has as many elements of even rank as of odd rank, and `L.f k` is the number of its elements of rank
`k + 1`.  `cyclicF d n k` is the number of `k`-dimensional faces of the cyclic polytope `C(d, n)`,
the convex hull of `n` points of the moment curve in `ℝ^d`.

* `theorem_1`: an Eulerian lattice of rank 6 with face numbers `784, 5880, 27440, 35280, 12938`,
  which violates the generalized upper bound property for `C(5, 117)`.
* `theorem_2`: for `d = 5`, `d = 7` and `d ≥ 9` the property fails by an arbitrarily large factor.
* `proposition_3`: the property holds for `d ≤ 4`.

The files in the folder of the same name contain Lemmas 4, 5, 6 and 8; Lemma 7 is below.
-/

namespace EulerianLatticeUpperBound

open Finset

universe u

/-- The generalized upper bound property (GUB) for Eulerian lattices of rank `d + 1`: if `L` has at
least as many facets as `C(d, n)`, `n ≥ d + 1`, then `f_k(L) ≥ f_k(C(d, n))` for `0 ≤ k ≤ d - 1`. -/
def GUB (d : ℕ) : Prop :=
  ∀ L : EulerianLattice.{u}, L.topRank = d + 1 → ∀ n : ℕ, d + 1 ≤ n →
    cyclicF d n (d - 1) ≤ L.f (d - 1) → ∀ k < d, cyclicF d n k ≤ L.f k

/-- **Theorem 1.** An Eulerian lattice of rank 6 with
`(f₀, f₁, f₂, f₃, f₄) = (784, 5880, 27440, 35280, 12938)`, while `C(5, 117)` has `f₄ = 12882`
and `f₁ = 6786`. -/
theorem theorem_1 :
    (∃ L : EulerianLattice.{0}, L.topRank = 6 ∧
      L.f 0 = 784 ∧ L.f 1 = 5880 ∧ L.f 2 = 27440 ∧ L.f 3 = 35280 ∧ L.f 4 = 12938) ∧
    cyclicF 5 117 4 = 12882 ∧ cyclicF 5 117 1 = 6786 := by
  refine ⟨?_, by rw [facets5 117 (by omega)], by rw [cyclicF_small 5 117 1 (by omega)]; rfl⟩
  obtain ⟨h0, h1, h2, h3, h4⟩ := K3.K_f
  obtain ⟨L, hL, hf, hf4⟩ := lemma_4 K3.K (by rw [K3.K_chi]; norm_num)
    (by rw [K3.K_chi, h4]; norm_num)
  have g0 := hf 0 (by omega)
  have g1 := hf 1 (by omega)
  have g2 := hf 2 (by omega)
  have g3 := hf 3 (by omega)
  rw [K3.K_chi] at g0 g1 g2 g3 hf4
  rw [h0] at g0; rw [h1] at g1; rw [h2] at g2; rw [h3] at g3; rw [h4] at hf4
  norm_num at g0 g1 g2 g3 hf4
  exact ⟨L, hL, by exact_mod_cast g0, by exact_mod_cast g1, by exact_mod_cast g2,
    by exact_mod_cast g3, by exact_mod_cast hf4⟩

/-- Consequence of Theorem 1: (GUB) fails for `d = 5`. -/
theorem not_GUB_five : ¬GUB.{0} 5 := by
  intro h
  obtain ⟨⟨L, hL, -, h1, -, -, h4⟩, c4, c1⟩ := theorem_1
  have := h L hL 117 (by omega) (by simp only [Nat.add_one_sub_one]; omega) 1 (by omega)
  omega

/-- Section 7: no inequality `f₁ ≥ c f₄` with `c > 0` holds for all Eulerian lattices of rank 6. -/
theorem no_linear_bound (c : ℝ) (hc : 0 < c) :
    ∃ L : EulerianLattice.{0}, L.topRank = 6 ∧ (L.f 1 : ℝ) < c * L.f 4 := by
  obtain ⟨L, hL, h1, -, h2, -⟩ := lemma_5 (c / 2) (by positivity)
  exact ⟨L, hL, by linarith⟩

/-- **Lemma 7**, with an explicit constant. Let `L` be an Eulerian lattice of rank `d + 1`,
`d ≥ 2`, and `s = ⌊d / 2⌋`.  If `f_{s-1}(L) ≤ δ f_{d-1}(L)`, then some `n ≥ d + 1` satisfies
`f_{d-1}(L) ≥ f_{d-1}(C(d, n))` and `f_{s-1}(L) ≤ 4 δ f_{s-1}(C(d, n))`. -/
theorem lemma_7 (d : ℕ) (hd : 2 ≤ d) (L : EulerianLattice.{u}) (hL : L.topRank = d + 1) (δ : ℝ)
    (hδ : 0 ≤ δ) (hf : (L.f (d / 2 - 1) : ℝ) ≤ δ * L.f (d - 1)) :
    ∃ n : ℕ, d + 1 ≤ n ∧ cyclicF d n (d - 1) ≤ L.f (d - 1) ∧
      (L.f (d / 2 - 1) : ℝ) ≤ 4 * δ * cyclicF d n (d / 2 - 1) := by
  -- it is enough to bound `f_{d-1}(L)` by `4 (n choose s)`
  suffices hs : ∃ n, d + 1 ≤ n ∧ cyclicF d n (d - 1) ≤ L.f (d - 1) ∧
      L.f (d - 1) ≤ 4 * n.choose (d / 2) by
    obtain ⟨n, hn, h1, h2⟩ := hs
    refine ⟨n, hn, h1, ?_⟩
    rw [cyclicF_small d n _ (by omega), show d / 2 - 1 + 1 = d / 2 by omega]
    have h3 : (L.f (d - 1) : ℝ) ≤ 4 * n.choose (d / 2) := by exact_mod_cast h2
    calc (L.f (d / 2 - 1) : ℝ) ≤ δ * L.f (d - 1) := hf
      _ ≤ δ * (4 * n.choose (d / 2)) := by gcongr
      _ = 4 * δ * n.choose (d / 2) := by ring
  by_cases hN : 2 * (d + 1).choose (d / 2) ≤ L.f (d - 1)
  · -- the largest `n` with `2 (n choose s) ≤ f_{d-1}(L)`
    have hex : ∃ n, d + 1 ≤ n ∧ 2 * n.choose (d / 2) ≤ L.f (d - 1) ∧
        L.f (d - 1) < 2 * (n + 1).choose (d / 2) := by
      by_contra hcon
      push Not at hcon
      have hall : ∀ m, 2 * (d + 1 + m).choose (d / 2) ≤ L.f (d - 1) := by
        intro m
        induction m with
        | zero => exact hN
        | succ m ih => exact hcon (d + 1 + m) (by omega) ih
      have h1 := hall (L.f (d - 1))
      have h2 : ∀ m, m + 1 ≤ (d + 1 + m).choose (d / 2) := by
        intro m
        induction m with
        | zero => exact Nat.choose_pos (by omega)
        | succ m ih =>
          obtain ⟨t, ht⟩ : ∃ t, d / 2 = t + 1 := ⟨d / 2 - 1, by omega⟩
          rw [ht] at ih ⊢
          rw [← add_assoc, Nat.choose_succ_succ']
          have := Nat.choose_pos (n := d + 1 + m) (k := t) (by omega)
          omega
      have := h2 (L.f (d - 1))
      omega
    obtain ⟨n, hn, h1, h2⟩ := hex
    refine ⟨n, hn, (cyclicF_facets_le d n (by omega)).trans h1, ?_⟩
    have h3 : (n + 1).choose (d / 2) ≤ 2 * n.choose (d / 2) := by
      obtain ⟨t, ht⟩ : ∃ t, d / 2 = t + 1 := ⟨d / 2 - 1, by omega⟩
      rw [ht, Nat.choose_succ_succ']
      have := Nat.choose_le_succ_of_lt_half_left (r := t) (n := n) (by omega)
      omega
    omega
  · -- few facets: compare with the simplex `C(d, d + 1)`, using Lemma 8
    refine ⟨d + 1, le_rfl, ?_, by omega⟩
    have h1 := cyclicF_le_choose d (d + 1) (d - 1) (by omega)
    rw [show d - 1 + 1 = d by omega, Nat.choose_succ_self_right] at h1
    have h2 := L.lemma_8 (d + 1) (by omega) hL
    have h3 : L.f (d - 1) = Nat.card {x : L.carrier // L.rank x = d + 1 - 1} := by
      rw [EulerianLattice.f, show d - 1 + 1 = d + 1 - 1 by omega]
    omega

/-- **Theorem 2.** For `d = 5`, `d = 7` or `d ≥ 9` and `s = ⌊d / 2⌋`, for every `ε > 0` some
Eulerian lattice `L` of rank `d + 1` and some `n ≥ d + 1` satisfy
`f_{d-1}(L) ≥ f_{d-1}(C(d, n))` and `f_{s-1}(L) ≤ ε f_{s-1}(C(d, n))`. -/
theorem theorem_2 (d : ℕ) (hd : d = 5 ∨ d = 7 ∨ 9 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ (L : EulerianLattice.{0}) (n : ℕ), L.topRank = d + 1 ∧ d + 1 ≤ n ∧
      cyclicF d n (d - 1) ≤ L.f (d - 1) ∧
      (L.f (d / 2 - 1) : ℝ) ≤ ε * cyclicF d n (d / 2 - 1) := by
  obtain ⟨a, b, ha, rfl⟩ : ∃ a b, 1 ≤ a ∧ d = 5 * a + 2 * b := by
    rcases Nat.even_or_odd d with h | h
    · obtain ⟨c, hc⟩ := h; exact ⟨2, c - 5, by omega, by omega⟩
    · obtain ⟨c, hc⟩ := h; exact ⟨1, c - 2, by omega, by omega⟩
  obtain ⟨L, hL, hf⟩ := exists_small a b ha (ε / 4) (by positivity)
  obtain ⟨n, hn, h1, h2⟩ := lemma_7 (5 * a + 2 * b) (by omega) L hL (ε / 4) (by positivity) hf
  exact ⟨L, n, hL, hn, h1, by rwa [mul_div_cancel₀ ε (by norm_num : (4 : ℝ) ≠ 0)] at h2⟩

/-- Consequence of Theorem 2: (GUB) fails for `d = 5`, `d = 7` and `d ≥ 9`. -/
theorem not_GUB (d : ℕ) (hd : d = 5 ∨ d = 7 ∨ 9 ≤ d) : ¬GUB.{0} d := by
  intro h
  obtain ⟨L, n, hL, hn, h1, h2⟩ := theorem_2 d hd (1 / 2) (by norm_num)
  have h3 := h L hL n hn h1 (d / 2 - 1) (by omega)
  have h4 : 0 < cyclicF d n (d / 2 - 1) := by
    rw [cyclicF_small d n _ (by omega)]; exact Nat.choose_pos (by omega)
  have h5 : (cyclicF d n (d / 2 - 1) : ℝ) ≤ L.f (d / 2 - 1) := by exact_mod_cast h3
  have h6 : (0 : ℝ) < cyclicF d n (d / 2 - 1) := by exact_mod_cast h4
  linarith

/-- **Proposition 3.** For `d ≤ 4`, (GUB) holds for all Eulerian lattices of rank `d + 1`. -/
theorem proposition_3 (d : ℕ) (hd : d ≤ 4) : GUB.{u} d := by
  intro L hL n hn hf k hk
  have hle := cyclicF_le_choose d n k hk
  have hsg : sg 1 = -1 ∧ sg 2 = 1 ∧ sg 3 = -1 ∧ sg 4 = 1 ∧ sg 5 = -1 := by simp [sg]
  obtain ⟨s1, s2, s3, s4, s5⟩ := hsg
  have he := L.euler d hL
  have hc : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · obtain rfl : k = 0 := by omega
    exact hf
  · have := facets2 n (by omega)
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceAdd, s1, s2, s3] at he
    simp only [Nat.reduceSub] at hf
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · rw [zero_add, Nat.choose_one_right] at hle
      omega
    · exact hf
  · have h1 := facets3 n (by omega)
    have h2 := edges3 n (by omega)
    have h3 := L.facets_ridges 2 hL
    have h4 := L.f_eq_card 1
    simp only [Nat.reduceAdd] at h3 h4
    rw [← h4] at h3
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceAdd, s1, s2, s3, s4] at he
    simp only [Nat.reduceSub] at hf
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl | rfl
    · rw [zero_add, Nat.choose_one_right] at hle
      omega
    · omega
    · exact hf
  · have h1 := facets4 n (by omega)
    have h2 := ridges4 n (by omega)
    have h3 := L.facets_ridges 3 hL
    have h4 := L.f_eq_card 2
    simp only [Nat.reduceAdd] at h3 h4
    rw [← h4] at h3
    have h5 := L.edges_le
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceAdd, s1, s2, s3, s4,
      s5] at he
    simp only [Nat.reduceSub] at hf
    -- `f₀ ≥ n`
    have h6 : 2 * (L.f 0).choose 2 + L.f 0 = L.f 0 * L.f 0 := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
      rcases L.f 0 with _ | m
      · rfl
      · simp only [Nat.add_one_sub_one]; ring
    have h7 : n * (n - 3) + 3 * n = n * n := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    have h8 : n * n + 3 * L.f 0 ≤ L.f 0 * L.f 0 + 3 * n := by omega
    have h0 : n ≤ L.f 0 := by
      by_contra h9
      push Not at h9
      obtain ⟨t, ht⟩ : ∃ t, n = L.f 0 + t + 1 := ⟨n - L.f 0 - 1, by omega⟩
      have : 3 * (t + 1) < (t + 1) * (n + L.f 0) := by
        rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have e : n * n = L.f 0 * L.f 0 + (t + 1) * (n + L.f 0) := by rw [ht]; ring
      omega
    have h10 : 2 * n.choose 2 + n = n * n := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_one_sub_one]; ring
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk' with rfl | rfl | rfl | rfl
    · rw [zero_add, Nat.choose_one_right] at hle
      omega
    · simp only [Nat.reduceAdd] at hle
      omega
    · omega
    · exact hf

/-! ### Supplementary statements -/

universe v

/-- Section 7: Hinman's inequality `f₁ ≥ f₄ / 2` fails for Eulerian lattices of rank 6. -/
theorem hinman_inequality_fails :
    ∃ L : EulerianLattice.{0}, L.topRank = 6 ∧ 2 * L.f 1 < L.f 4 := by
  obtain ⟨⟨L, hL, -, h1, -, -, h4⟩, -⟩ := theorem_1
  exact ⟨L, hL, by omega⟩

/-- Rank 6 is the smallest rank in which (GUB) fails. -/
theorem isLeast_not_GUB : IsLeast {d | ¬GUB.{0} d} 5 := by
  refine ⟨not_GUB_five, fun d hd => ?_⟩
  by_contra h
  exact hd (proposition_3 d (by omega))

/-- The copy of an Eulerian lattice in a larger universe. -/
def EulerianLattice.lift (L : EulerianLattice.{0}) : EulerianLattice.{v} where
  carrier := ULift.{v} L.carrier
  lattice := inferInstance
  boundedOrder := inferInstance
  fintype := inferInstance
  rank x := L.rank x.down
  rank_bot := L.rank_bot
  rank_covBy x y h := L.rank_covBy _ _
    ⟨h.1, fun c h1 h2 => h.2 (c := ULift.up c) h1 h2⟩
  eulerian x y h := by
    have e := L.eulerian x.down y.down h
    refine (Nat.card_congr ?_).trans (e.trans (Nat.card_congr ?_))
    · exact Equiv.ulift.subtypeEquiv fun _ => Iff.rfl
    · exact (Equiv.ulift.subtypeEquiv fun _ => Iff.rfl).symm

lemma EulerianLattice.lift_topRank (L : EulerianLattice.{0}) :
    (EulerianLattice.lift.{v} L).topRank = L.topRank := rfl

lemma EulerianLattice.lift_f (L : EulerianLattice.{0}) (k : ℕ) :
    (EulerianLattice.lift.{v} L).f k = L.f k :=
  Nat.card_congr (Equiv.ulift.subtypeEquiv fun _ => Iff.rfl)

/-- (GUB) fails for `d = 5`, `d = 7` and `d ≥ 9` in every universe. -/
theorem not_GUB_universe (d : ℕ) (hd : d = 5 ∨ d = 7 ∨ 9 ≤ d) : ¬GUB.{v} d := by
  refine fun h => not_GUB d hd fun L hL n hn hf k hk => ?_
  have := h L.lift (by rw [L.lift_topRank, hL]) n hn (by rwa [L.lift_f]) k hk
  rwa [L.lift_f] at this

end EulerianLatticeUpperBound
