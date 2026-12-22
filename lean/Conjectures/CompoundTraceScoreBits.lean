import Conjectures.CompoundTraceOutputBits

namespace CompoundTrace
open Finset
noncomputable section

variable {x y : ℚ} {n b t B C : ℕ} {z : Grid n b t → ℚ}

/-- Magnitudes of the numerator and denominator of a signed rational. -/
private def MagnitudeBound (x : ℚ) (B : ℕ) := x.num.natAbs ≤ 2^B ∧ x.den ≤ 2^B

private theorem MagnitudeBound.div (hx : MagnitudeBound x B) (hy : MagnitudeBound y C) : MagnitudeBound (x/y) (B+C) := by
  have hi : MagnitudeBound y⁻¹ C := by
    unfold MagnitudeBound
    rw [Rat.num_inv,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_sign,Rat.den_inv]
    split
    · exact ⟨by simp,Nat.succ_le_of_lt (by positivity : (0:ℕ) < 2 ^ C)⟩
    · exact ⟨by simpa using hy.2,hy.1⟩
  rw [div_eq_mul_inv]
  have h := Rat.num_mul_num_eq_num_mul_gcd x y⁻¹
  have hn := congrArg Int.natAbs h
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hn
  have hp := Nat.gcd_pos_of_pos_right (x.num.natAbs*y⁻¹.num.natAbs) (Nat.mul_pos x.den_pos y⁻¹.den_pos)
  unfold MagnitudeBound
  rw [pow_add]
  refine ⟨?_,?_⟩
  · exact (Nat.le_mul_of_pos_right _ hp).trans (hn.ge.trans (Nat.mul_le_mul hx.1 hi.1))
  · rw [Rat.mul_den]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul hx.2 hi.2)

private theorem MagnitudeBound.pow (hx : MagnitudeBound x B) (k : ℕ) : MagnitudeBound (x^k) (B*k) := by
  unfold MagnitudeBound
  rw [Rat.num_pow,Rat.den_pow,Int.natAbs_pow,pow_mul]
  exact ⟨Nat.pow_le_pow_left hx.1 _,Nat.pow_le_pow_left hx.2 _⟩

private theorem ratio_fits (ht : 0 < t) : MagnitudeBound (1 + 1 / (t:ℚ)) (t+1).size := by
  have cp : Nat.Coprime (t+1) t := (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right t)).symm
  have hc : Nat.Coprime ((t+1:ℕ):ℤ).natAbs (t:ℤ).natAbs := by simpa only [Int.natAbs_natCast] using cp
  have he : 1 + 1 / (t:ℚ) = (((t+1:ℕ):ℤ):ℚ) / (t:ℤ) := by
    push_cast
    rw [add_div,div_self (by positivity : (t:ℚ) ≠ 0)]
  have h := (Nat.lt_size_self (t+1)).le
  have hd := Rat.den_div_eq_of_coprime (Int.natCast_pos.mpr ht) hc
  unfold MagnitudeBound
  rw [he,Rat.num_div_eq_of_coprime (Int.natCast_pos.mpr ht) hc,Int.natAbs_natCast]
  exact ⟨h,(Int.natCast_inj.mp hd).le.trans ((Nat.le_succ t).trans h)⟩

/-- Oracle replies may be negative or zero. The bound assumes only their
encoded length and does not use the accuracy event. -/
def ReplyBits (z : Grid n b t → ℚ) (B : ℕ) :=
  ∀ i, (z i).num.natAbs.size ≤ B ∧ (z i).den.size ≤ B

def scoreBits (n b t k B : ℕ) := B + 3 * steps n b t * (t+1).size * k * t + 1

theorem normalized_digits (ht : 0 < t) (hz : ReplyBits z B) (k : ℕ) (i : Grid n b t) :
    let q := normalized n b t k z i
    q.num.natAbs.size ≤ scoreBits n b t k B ∧ q.den.size ≤ scoreBits n b t k B := by
  have hi : MagnitudeBound (z i) B :=
    ⟨(Nat.size_le.mp (hz i).1).le,(Nat.size_le.mp (hz i).2).le⟩
  have hs : MagnitudeBound (scalar n b t i) (3 * steps n b t * (t+1).size) := by
    have hr := ratio_fits ht
    have hp := (hr.pow i.val).div (hr.pow (steps n b t))
    have hle : (t+1).size*i.val + (t+1).size*steps n b t ≤ 3 * steps n b t * (t+1).size := by
      rw [← mul_add,mul_comm (3 * steps n b t)]
      exact Nat.mul_le_mul_left _ (by have := i.isLt; omega)
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    exact ⟨hp.1.trans h,hp.2.trans h⟩
  have hm := hi.div ((hs.pow k).pow t)
  unfold scoreBits
  rw [← Nat.size_pow]
  exact ⟨Nat.size_le_size hm.1,Nat.size_le_size hm.2⟩

theorem least_digits (ht : 0 < t) (hz : ReplyBits z B) (k : ℕ) :
    let q := least n b t k z
    q.num.natAbs.size ≤ scoreBits n b t k B ∧ q.den.size ≤ scoreBits n b t k B := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty (normalized n b t k z)
  unfold least
  rw [hi]
  exact normalized_digits ht hz k i

/-- Comparing two rationals by cross multiplication uses two signed
integers with at most L magnitude bits. -/
def Comparison (x y : ℚ) (L : ℕ) :=
  (x ≤ y ↔ x.num * y.den ≤ y.num * x.den) ∧
  (x.num * y.den).natAbs.size ≤ L ∧ (y.num * x.den).natAbs.size ≤ L

private theorem compare_bits (hx : x.num.natAbs.size ≤ B ∧ x.den.size ≤ B)
    (hy : y.num.natAbs.size ≤ C ∧ y.den.size ≤ C) : Comparison x y (B+C) := by
  refine ⟨Rat.le_iff x y,?_,?_⟩
  · rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.size_le,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp hx.1) (Nat.size_le.mp hy.2)
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.size_le,add_comm,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp hy.1) (Nat.size_le.mp hx.2)

theorem normalized_comparison (ht : 0 < t) (hz : ReplyBits z B) (k : ℕ) (i j : Grid n b t) :
    Comparison (normalized n b t k z i) (normalized n b t k z j) (2 * scoreBits n b t k B) := by
  rw [two_mul]
  exact compare_bits (normalized_digits ht hz k i) (normalized_digits ht hz k j)

/-- At depth m in the bisection of the least normalized score, both
integer products for the next comparison have an explicit bit bound. -/
theorem bisect_comparison (ht : 0 < t) (hz : ReplyBits z B) (k m : ℕ) :
    let w := least n b t k z
    let N := height n b + 1
    ∃ l u : ℚ, (∀ r, bisect t w (m+r) 0 (2^N) = bisect t w r l u) ∧
      u-l = 2^N / 2^m ∧ Comparison w (((l+u)/2)^t) (scoreBits n b t k B + ((N+m+1)*t+1)) := by
  let N := height n b + 1
  obtain ⟨l,u,hc,hw,_,_,_,_,hn,hd⟩ := bisect_power_digits t N (least n b t k z) m
  have h := Nat.mul_le_mul_right t (show m+1 ≤ N+m+1 by omega)
  exact ⟨l,u,hc,hw,compare_bits (least_digits ht hz k) ⟨hn,hd.trans (Nat.succ_le_succ h)⟩⟩

end
end CompoundTrace
