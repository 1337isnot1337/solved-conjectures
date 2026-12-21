import Conjectures.CageGraphBasic

namespace MooreGap.Cage.Graph
open Finset SimpleGraph EvenWalk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d m : ℕ}

theorem slack_le (hd : 3 ≤ d) (hm : 8 ≤ m) {n : ℕ} (hn : m ≤ 2 * (n+1)) :
    slack d m ≤ (↑((d-1)^n : ℕ) : ℝ) := by
  have cast : (3:ℝ) ≤ d := by exact_mod_cast hd
  have len : m + 1 ≤ 2048*n := by omega
  have le : (m:ℝ) + 1 ≤ 2048*n := by exact_mod_cast len
  rw [slack, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

theorem grow_girth (hd : 3 ≤ d) (hm : 2 ≤ m) (mind : ∀ v, d ≤ G.degree v)
    {u : V} (h : d < G.degree u) :
    T d m + (d-1)^(m-1) ≤ volume G m u := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hm
  have one : 1 ≤ d := by omega
  rw [T_two one,vstep]
  have b := lower one mind j u
  have c := (Nat.mul_le_mul_right _ h).trans (count_min mind (j+1) u)
  rw [Nat.succ_mul] at c
  rw [show j+1+1 = j+2 by omega] at c
  change T d j + d*(d-1)^(j+1) + (d-1)^(j+1) ≤ _
  omega

theorem shrink_diam (hd : 3 ≤ d) (hm : 2 ≤ m) (maxd : ∀ v, G.degree v ≤ d)
    {u : V} (h : G.degree u < d) :
    volume G m u + (d-1)^(m-1) ≤ T d m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hm
  have one : 1 ≤ d := by omega
  rw [T_two one,vstep]
  have b := upper one maxd j u
  have c := Nat.mul_le_mul_right ((d-1)^(j+1)) h
  rw [Nat.succ_mul] at c
  have low := count_max maxd (j+1) u
  rw [show j+1+1 = j+2 by omega] at low
  change volume G j u + _ + (d-1)^(j+1) ≤ _
  omega


end
end MooreGap.Cage.Graph
