module

public import Conjectures.SobolewskiUlasExceptionBlockDefs

@[expose] public section
namespace SobolewskiUlasException

/-- A common base-four cutoff for the endpoints of all the blocks. -/
private theorem gapStart_lt_power (m b L k : ℕ) (hm : m ≤ 4^L)
    (hb : 8*b+6 ≤ 4^L) : gapStart b (m^k) < 4^(L*(k+1)) := by
  have hp : 0 < (4^L : ℕ)^k := by positivity
  have hq := Nat.pow_le_pow_left hm k
  unfold gapStart
  refine lt_of_le_of_lt (nthException_le_linear _) ?_
  rw [pow_mul, pow_succ]
  calc
    8*(m^k*b)+5 = m^k*(8*b)+5 := by ring
    _ ≤ (4^L)^k*(8*b)+5 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hq) _
    _ < (4^L)^k*(8*b+6) := by
      rw [Nat.mul_add]
      omega
    _ ≤ (4^L)^k*4^L := Nat.mul_le_mul_left _ hb

/-- The distance between two block starts differs from six times the
index difference by at most a linear function of the exponent. -/
theorem block_length_estimate (m a b : ℕ) (hab : a < b) :
    ∃ C : ℕ, ∀ k : ℕ,
      6*(b-a)*m^k ≤ gapDist a b (m^k) + C*(k+1) ∧
      gapDist a b (m^k) ≤ 6*(b-a)*m^k + C*(k+1) := by
  let L := m + 8*b + 6
  have hL : L < (4 : ℕ)^L :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) L)
  have hm : m ≤ 4^L := by omega
  have hb : 8*b+6 ≤ 4^L := by omega
  refine ⟨12*L, ?_⟩
  intro k
  have hy := gapStart_lt_power m b L k hm hb
  have hi := Nat.mul_le_mul_left (m^k) hab.le
  have hxy : gapStart a (m^k) ≤ gapStart b (m^k) :=
    nthException_strictMono.monotone (Nat.add_le_add_right hi 1)
  have hx := lt_of_le_of_lt hxy hy
  have he := countError_same_high_prefix (gapStart b (m^k)) (gapStart a (m^k))
    (L*(k+1)) ((Nat.div_eq_of_lt hy).trans (Nat.div_eq_of_lt hx).symm)
  have ca : countExceptions (gapStart a (m^k)) = m^k*a+1 := countExceptions_nth _
  have cb : countExceptions (gapStart b (m^k)) = m^k*b+1 := countExceptions_nth _
  unfold countError at he
  rw [ca, cb] at he
  have hd : (b-a)*m^k = m^k*b - m^k*a := by
    rw [Nat.mul_comm (b-a), Nat.mul_sub]
  unfold gapDist
  rw [Nat.mul_assoc 6, hd, Nat.mul_assoc 12]
  omega

end SobolewskiUlasException
