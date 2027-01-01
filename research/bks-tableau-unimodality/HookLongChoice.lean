import HookLongCoprime
import HookLongResidue

/-!
# Choosing a divisor or a complementary divisor

At small indices the residue moduli are complementary divisors.
At large indices they are the divisors themselves.
-/

namespace HookAudit.Long
open Finset

def scale (m i : ℕ) := if 64*i ≤ m*m then i/m else m/64
def chosen (m i x r : ℕ) := if 64*i ≤ m*m then x/r else r

variable {m i x r s : ℕ}

theorem scale_bounds (big : 500 ≤ m) (high : m ≤ i) :
    1 ≤ scale m i ∧ 64*(scale m i * scale m i) ≤ i := by
  unfold scale
  split
  next h =>
    have lo : 1 ≤ i/m := Nat.div_pos high (by omega)
    refine ⟨lo,?_⟩
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m by omega)
    have d := Nat.mul_div_le i m
    have u : 64*(i/m) ≤ m := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < m by omega)
      nlinarith only [d,h]
    nlinarith only [Nat.mul_le_mul_right (m*(i/m)) u,Nat.mul_le_mul_left m d]
  next h =>
    have b : 64*(m/64) ≤ m := by omega
    refine ⟨by omega,?_⟩
    nlinarith only [Nat.mul_le_mul b b,h]

theorem choice_bounds (big : 500 ≤ m) (high : m ≤ i)
    (mid : i/4 ≤ x) (endpt : x ≤ i) (inrange : r ∈ Ioc (scale m i) (4*scale m i))
    (dv : r ∣ x) :
    2 ≤ chosen m i x r ∧ chosen m i x r ≤ m ∧
      m ≤ 64*chosen m i x r ∧ chosen m i x r ∣ x := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp inrange
  have e : 0 < r := by omega
  unfold scale at lo hi
  unfold chosen
  split
  next h =>
    rw [ite_eq_left h] at lo hi
    have charge : r*(x/r) = x := Nat.mul_div_cancel' dv
    have loss : m ≤ 64*(x/r) := by
      have l : r*m ≤ 4*i := by
        nlinarith only [Nat.mul_le_mul_right m hi,Nat.div_mul_le_self i m]
      apply Nat.le_of_mul_le_mul_left _ e
      nlinarith only [l,charge,show i ≤ 5*x by omega]
    have upper : x/r ≤ m := by
      by_contra! no
      have large := (Nat.div_lt_iff_lt_mul (show 0 < m by omega)).mp lo
      nlinarith only [Nat.mul_le_mul_left r no.le,large,charge,endpt]
    exact ⟨by omega,upper,loss,⟨r,(Nat.div_mul_cancel dv).symm⟩⟩
  next h =>
    rw [ite_eq_right h] at lo hi
    exact ⟨by omega,by omega,by omega,dv⟩

theorem choice_injective (pos : 0 < x) (rdiv : r ∣ x) (sdiv : s ∣ x)
    (eq : chosen m i x r = chosen m i x s) : r = s := by
  unfold chosen at eq
  split at eq
  · have f := Nat.mul_div_cancel' rdiv
    have g := Nat.mul_div_cancel' sdiv
    apply Nat.eq_of_mul_eq_mul_right (Nat.div_pos (Nat.le_of_dvd pos rdiv)
      (Nat.pos_of_dvd_of_pos rdiv pos))
    rw [f,eq,g]
  exact eq

theorem slices_many (big : 500 ≤ m) (high : m ≤ i) :
    i ≤ 64*(∑ y ∈ pairs (scale m i), (slices i y.1 y.2).card) := by
  let t := scale m i
  have lb (y : ℕ × ℕ) (mem : y ∈ pairs t) :
      i ≤ 64*(t*t)*(slices i y.1 y.2).card := by
    obtain ⟨g,cop⟩ := mem_filter.mp mem
    obtain ⟨a,b⟩ := mem_product.mp g
    obtain ⟨lo,hi⟩ := mem_Ioc.mp a
    obtain ⟨lu,hu⟩ := mem_Ioc.mp b
    have le : 4*(y.1*y.2) ≤ 64*(t*t) := by nlinarith only [Nat.mul_le_mul hi hu]
    exact (slice_count (by omega) (by omega) cop (le.trans (scale_bounds big high).2)).trans
      (Nat.mul_le_mul_right _ le)
  have h := sum_le_sum lb
  rw [sum_const,smul_eq_mul,← mul_sum] at h
  have pos : 0 < t := (scale_bounds big high).1
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pos pos)
  have v := (Nat.mul_le_mul_right i (pairs_many t)).trans h
  rw [mul_assoc 64,mul_left_comm 64] at v
  exact v

end HookAudit.Long
