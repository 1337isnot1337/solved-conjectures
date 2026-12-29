import StarGreedyDefs

/-!
# How many greedy steps can have the lower cost?

For a free set of size h, more than b-h cheap steps would supply the
b-h+1 replacements needed by the two-endpoint interpolation bound.
Any remaining cheap steps can be charged at the larger cost.
-/

namespace Stars.Extras

/-- Under a strict violation of the target, at most b-h of the h
steps can have cost A when the free set is larger than a. -/
theorem cheap_limit {r n a b A B h x : ℕ} (ab : a < b) (br : b < r)
    (gap : b-a ≤ a) (ah : a < h) (hb : h ≤ b) (xh : x ≤ h) (pb : 0 < B)
    (large : target r n a b A B < n^(r-h) * (A*B)^(h-x) * A^x) : h+x ≤ b := by
  by_contra! excess
  let k := b-h+1
  have kx : k ≤ x := by unfold k; omega
  have down := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right A pb) (x-k)
  have budget := interpolate (n := n) (A := A) (B := B) (q := b-h)
    ab br (by omega) ah (by omega)
  apply large.not_ge
  calc
    _ = n^(r-h) * (A*B)^(h-x) * (A^(x-k) * A^k) := by
      rw [← pow_add, Nat.sub_add_cancel kx]
    _ ≤ n^(r-h) * (A*B)^(h-x) * ((A*B)^(x-k) * A^k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ down)
    _ = n^(r-h) * (A*B)^(h-k) * A^k := by
      rw [← mul_assoc, mul_assoc (n^(r-h)), ← pow_add, show h-x+(x-k) = h-k by omega]
    _ ≤ _ := budget

end Stars.Extras
