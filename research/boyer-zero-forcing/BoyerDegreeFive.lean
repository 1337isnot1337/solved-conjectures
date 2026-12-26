import FortFiveHigh
import FortFiveLow
import FortForcing
import FortPath

/-!
# The path-extremal inequality for minimum degree at least five

Boyer et al., Conjecture 2 in *The Zero Forcing Polynomial of a Graph*
(https://arxiv.org/pdf/1801.08910#page=20), restricted to nonempty finite
simple graphs with minimum degree at least five. We prove a coefficient gap.
-/

namespace Boyer

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- At least as many nonforcing sets as independent sets in a path on n−1 vertices. -/
theorem degree_five_count (hd : ∀ v, 5 ≤ G.degree v) (k : ℕ) :
    (Fintype.card V - k).choose k ≤ (blockedSets G k).card := by
  have hn := Fintype.card_pos (α := V)
  by_cases h : 2*k ≤ Fintype.card V
  · by_cases hlarge : 2 * Fintype.card V ≤ 5*k
    · exact five_high_strong G rfl hd hlarge h hn
    · exact five_low G rfl hd (by omega) (by omega)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

/-- The requested coefficient comparison, including the empty and full starting sets. -/
theorem degree_five_path (hd : ∀ v, 5 ≤ G.degree v) (k : ℕ) :
    z G k ≤ z (pathGraph (Fintype.card V)) k := by
  have h := degree_five_count G hd k
  have g := z_add_blocked G k
  have p := z_add_blocked (pathGraph (Fintype.card V)) k
  rw [Fintype.card_fin, path_count Fintype.card_pos] at p
  have hmono := Nat.choose_le_choose k (Nat.sub_le (Fintype.card V - k) 1)
  omega

/-- For positive k through half the order, Pascal's identity gives an explicit gap. -/
theorem degree_five_gap (hd : ∀ v, 5 ≤ G.degree v) {k : ℕ} (hk : 0 < k)
    (hle : 2*k ≤ Fintype.card V) :
    z G k + (Fintype.card V - k - 1).choose (k-1) ≤ z (pathGraph (Fintype.card V)) k := by
  have h := degree_five_count G hd k
  have g := z_add_blocked G k
  have p := z_add_blocked (pathGraph (Fintype.card V)) k
  rw [Fintype.card_fin, path_count Fintype.card_pos] at p
  have pascal := Nat.choose_succ_succ' (Fintype.card V - k - 1) (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card V - k),
    Nat.sub_add_cancel (by omega : 1 ≤ k)] at pascal
  omega

theorem degree_five_strict (hd : ∀ v, 5 ≤ G.degree v) {k : ℕ} (hk : 0 < k)
    (hle : 2*k ≤ Fintype.card V) :
    z G k < z (pathGraph (Fintype.card V)) k := by
  have h := degree_five_gap G hd hk hle
  have hp := Nat.choose_pos (show k-1 ≤ Fintype.card V - k - 1 by omega)
  omega

end Boyer
