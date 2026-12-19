import Conjectures.RohrbachBasis

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


theorem g_pos (n : ℕ) : 0 < g n := by rw [zero_counted];omega

theorem g_mono : Monotone g := by
  intro n m h
  rw [zero_counted,zero_counted]
  exact Nat.add_le_add_right (Postage.monotone true (by decide : 0 < 2) h) _

theorem g_sq (n : ℕ) : n+1 ≤ g n ^ 2 := by
  rw [zero_counted]
  exact F_lower true (by decide) n

def targets (k : ℕ) := {n : ℕ | ∃ A, BasisAt n A ∧ A.card ≤ k}

theorem mem_targets : n ∈ targets k ↔ g n ≤ k := by
  constructor
  · rintro ⟨A,ha,h⟩
    exact ha.g_le.trans h
  intro h
  obtain ⟨A,ha,he⟩ := optimal n
  exact ⟨A,ha,he.le.trans h⟩

theorem bounded (k : ℕ) : BddAbove (targets k) :=
  ⟨k^2,fun n h => (Nat.le_succ n).trans ((g_sq n).trans
    (Nat.pow_le_pow_left (mem_targets.mp h) 2))⟩

theorem zero_target (hk : 0 < k) : 0 ∈ targets k := by
  refine ⟨{0},⟨by simp,fun i hi => ?_⟩,by rw [card_singleton];exact hk⟩
  exact ⟨0,mem_singleton_self _,0,mem_singleton_self _,by omega⟩

theorem range_mem (hk : 0 < k) : reach k ∈ targets k :=
  Nat.sSup_mem (show (targets k).Nonempty from ⟨0,zero_target hk⟩) (bounded k)

theorem inverse (hk : 0 < k) : g n ≤ k ↔ n ≤ reach k := by
  constructor
  · exact fun h => le_csSup (bounded k) (mem_targets.mpr h)
  exact fun h => (g_mono h).trans (mem_targets.mp (range_mem hk))

theorem range_large : Tendsto reach atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (g n)] with k hk
  exact (inverse ((g_pos n).trans_le hk)).mp hk

end
end Rohrbach
