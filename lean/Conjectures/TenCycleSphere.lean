import Conjectures.TenCycleSlope

/-! The pigeonhole count for a sphere of prescribed cardinality. -/

namespace DukeErdosRodlTenCycles.Sample

open Finset

private lemma volume {k r s : ℕ} (hk : 16 ≤ k) (hr : 2*k ≤ r)
    (hs : s = r^(k*(k-2)-1)) :
    (k*(r^k)^2 + 1) * s ≤ (r^k)^k := by
  have pos : 0 < r := by omega
  have e : 0 < k * (k-2) := Nat.mul_pos (by omega) (by omega)
  have eq : 1 + k*2 + (k*(k-2)-1) = k*k := by
    have := Nat.mul_sub k k 2
    omega
  calc
    _ ≤ r*(r^k)^2 * s := Nat.mul_le_mul_right s
      (Nat.mul_lt_mul_of_pos_right (show k < r by omega) (pow_pos (pow_pos pos _) _))
    _ = r^1*(r^k)^2 * s := by rw [pow_one]
    _ = (r^k)^k := by
      rw [hs, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, eq]

/-- Choose an exact power of `r` many vectors with the same squared norm. -/
theorem sphere {k r s : ℕ} (hk : 16 ≤ k) (hr : 2*k ≤ r)
    (hs : s = r^(k*(k-2)-1)) :
    ∃ S : Finset (Vec k (r^k)), S.card = s ∧ ∀ x ∈ S, ∀ y ∈ S, energy x = energy y := by
  obtain ⟨d, -, hd⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := univ) (t := range (k*(r^k)^2 + 1)) (f := @energy k (r^k)) (n := s)
      (fun x _ => mem_range.mpr (Nat.lt_succ_of_le (by
        calc
          energy x ≤ ∑ _i : Fin k, (r^k)^2 :=
            sum_le_sum fun i _ => Nat.pow_le_pow_left (x i).isLt.le _
          _ = k*(r^k)^2 := by simp)))
      (nonempty_range_iff.mpr (by omega))
      (by rw [card_range, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
          exact volume hk hr hs)
  obtain ⟨S, sub, size⟩ := exists_subset_card_eq hd
  exact ⟨S, size, fun _ hx _ hy =>
    (mem_filter.mp (sub hx)).2.trans (mem_filter.mp (sub hy)).2.symm⟩

end DukeErdosRodlTenCycles.Sample
