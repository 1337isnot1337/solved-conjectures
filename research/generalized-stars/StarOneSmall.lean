import StarResidue

/-!
# Counting full parts at equality

For a remainder of at least p, each point in a short part contributes
strictly fewer p-subsets on average than a point in a full part. For a
smaller remainder the singleton parts contribute no p-subsets.
-/

namespace Stars

/-- Count incidences with one distinguished point to compare the two
averages, then use a strict Pascal increment. -/
private theorem short_average {s d p : ℕ} (gap : 3 ≤ p) (large : p ≤ s) (lt : s < d) :
    d * s.choose p < s * d.choose p := by
  have step : (s-1).choose (p-1) < (d-1).choose (p-1) := by
    have pascal := Nat.choose_succ_succ (d-2) (p-2)
    rw [show (d-2).succ = d-1 by omega, show (p-2).succ = p-1 by omega] at pascal
    rw [pascal]
    exact (Nat.choose_le_choose _ (by omega : s-1 ≤ d-2)).trans_lt
      (Nat.lt_add_of_pos_left (Nat.choose_pos (by omega)))
  have mark (x : ℕ) : x.choose p * p = x * (x-1).choose (p-1) := by
    simpa using Nat.choose_mul (n := x) (show 1 ≤ p by omega)
  apply Nat.lt_of_mul_lt_mul_right (a := p)
  rw [Nat.mul_assoc, Nat.mul_assoc s, mark, mark, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm d s]
  exact Nat.mul_lt_mul_of_pos_left step (Nat.mul_pos (by omega) (by omega))

/-- The rounded count is attained precisely when the number of full
parts is the quotient of the total size by the full width. -/
theorem full_parts_iff {a b n d p : ℕ} (gap : 3 ≤ p) (fit : p ≤ d)
    (size : a*d + b*shortWidth n d p = n) :
    a*d.choose p + b*(shortWidth n d p).choose p = rounded n d p ↔ a = n/d := by
  unfold rounded shortWidth at *
  by_cases small : n % d < p
  · rw [ite_eq_left small, Nat.choose_eq_zero_of_lt (show 1 < p by omega),
      Nat.choose_eq_zero_of_lt small, Nat.mul_zero, Nat.add_zero, Nat.add_zero]
    exact Nat.mul_right_cancel_iff (Nat.choose_pos fit)
  rw [ite_eq_right small] at size ⊢
  have split := size.trans (Nat.div_add_mod' n d).symm
  have lt := Nat.mod_lt n (by omega : 0 < d)
  have large := le_of_not_gt small
  constructor
  · intro count
    have strict := short_average gap large lt
    obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le strict.le
    have pos : 0 < z := by omega
    have h₁ := congrArg (fun x => x * (n%d).choose p) split
    have h₂ := congrArg (fun x => x * (n%d)) count
    have h₃ := congrArg (fun x => a*x) hz
    have h₄ := congrArg (fun x => (n/d)*x) hz
    apply Nat.mul_right_cancel pos
    nlinarith only [h₁, h₂, h₃, h₄]
  intro full
  rw [full] at split ⊢
  have one : b = 1 := Nat.mul_right_cancel (by omega : 0 < n%d)
    ((Nat.add_left_cancel split).trans (Nat.one_mul _).symm)
  rw [one, Nat.one_mul]

end Stars
