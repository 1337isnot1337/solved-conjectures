import StarMaxima
import SuffixBounds

/-! # The polynomial suffix constructions as lower bounds for the relation maximum -/

namespace Stars.Smaller
open Finset

variable {r n a : ℕ} {d : ℕ → ℕ}

/-- Each active split gives a lower bound on the relation maximum. -/
theorem suffix_maximum_lower (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (lo : 1 ≤ a) (hi : a < r) (split : 1 < d a) (small : blockProduct d a r ≤ n) :
    n^a * blockProduct d a r ^ (r-a) ≤ (2*r)^a * relationMaximum r n d := by
  obtain ⟨R, obs, lower⟩ := suffix_lower_bound d lo hi split (blockProduct_pos pos lo le_rfl) small
  have best := relationMaximum_isGreatest r n d ⟨a, mem_Ico.mpr ⟨lo, hi⟩, split⟩
  exact lower.trans (Nat.mul_le_mul_left _ (best.2 ⟨R, obs, rfl⟩))

/-- With a field of the required size the construction attains the
entire rectangular volume of this suffix. -/
theorem suffix_field_lower (lo : 1 ≤ a) (hi : a < r) (split : 1 < d a)
    (K : Type*) [Field K] [Fintype K] (enough : r ≤ Fintype.card K)
    (eq : n = Fintype.card K * blockProduct d a r) :
    n^a * blockProduct d a r ^ (r-a) ≤ relationMaximum r n d := by
  obtain ⟨R, obs, size⟩ := field_relation K d lo hi split enough (ge_of_eq eq)
  have best := relationMaximum_isGreatest r n d ⟨a, mem_Ico.mpr ⟨lo, hi⟩, split⟩
  apply best.2
  refine ⟨R, obs, size.trans ?_⟩
  rw [eq, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hi.le]

/-- Any upper bound by one complete suffix gives both Turán inequalities. -/
theorem suffix_stars_of_upper (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (lo : 1 ≤ a) (hi : a < r) (split : 1 < d a) (small : blockProduct d a r ≤ n)
    (room : r ≤ n) (upper : relationMaximum r n d ≤ n^a * blockProduct d a r ^ (r-a)) :
    n^a * blockProduct d a r ^ (r-a) ≤
      (2*r)^a * (realizationFactor r * starMaximum r n d) ∧
    starMaximum r n d ≤ upperFactor r * (n^a * blockProduct d a r ^ (r-a)) :=
  let transfer := maxima_reduction r n d room pos ⟨a, mem_Ico.mpr ⟨lo, hi⟩, split⟩
  let lower := suffix_maximum_lower pos lo hi split small
  ⟨lower.trans (Nat.mul_le_mul_left _ transfer.2),
    transfer.1.trans (Nat.mul_le_mul_left _ upper)⟩

end Stars.Smaller
