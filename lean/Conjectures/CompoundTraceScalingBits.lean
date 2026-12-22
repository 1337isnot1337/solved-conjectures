import Conjectures.CompoundTraceQueryBits
import Conjectures.CompoundTraceScoreBits

namespace CompoundTrace
open Finset
noncomputable section

variable {I Ω : Type} [Fintype I] [Fintype Ω] {p : Ω → ℝ}
  {Q : I → I → ℚ} {ε : ℚ} {δ : ℝ} {M r B : ℕ}

/-- Request failure probability at most 2^(-confidenceExponent M δ)
per permanent call. Here M is the number of calls. -/
def confidenceExponent (M : ℕ) (δ : ℝ) := (⌈1/δ⌉₊).size + M.size

theorem confidence_budget (hM : 0 < M) (hd : 0 < δ) :
    1 / (2:ℝ) ^ confidenceExponent M δ ≤ δ / M := by
  have hx : 1 / δ ≤ (2:ℝ) ^ (⌈1/δ⌉₊).size :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_size_self ⌈1/δ⌉₊).le)
  have hy : (M:ℝ) ≤ 2 ^ M.size := by exact_mod_cast (Nat.lt_size_self M).le
  have h := mul_le_mul hx hy (by positivity) (by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ hd] at h
  rw [confidenceExponent,pow_add,div_le_div_iff₀ (by positivity) (by positivity),mul_comm δ]
  exact h

/-- A dyadic lower bound for δ bounds the requested exponent additively
in the number of bits of the call count. -/
theorem confidence_bits (M : ℕ) (hr : 1 / (2:ℝ)^r ≤ δ) :
    confidenceExponent M δ ≤ r+1+M.size := by
  have hd : 0 < δ := lt_of_lt_of_le (by positivity) hr
  have h : 1 / δ ≤ (2:ℝ)^r := by
    rw [div_le_iff₀ hd,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hr
  have hc : ⌈1/δ⌉₊ ≤ 2^r := Nat.ceil_le.mpr (by exact_mod_cast h)
  exact Nat.add_le_add_right ((Nat.size_le_size hc).trans_eq Nat.size_pow) _

/-- This changes the oracle interface only. The permanent sampler and
the optimal assignment are still inputs to the reduction. -/
theorem dyadic_reduction [DecidableEq I] (hQ : ∀ i j, 0 ≤ Q i j) (k : Degree I)
    (he : 0 < ε) (h1 : ε < 1) (hd : 0 < δ)
    (e : Equiv.Perm I) (hm : Optimal Q e) (hp : Law p) (z : Ω → Schedule Q ε → ℚ)
    (hz : ∀ a : Schedule Q ε,
      1 - 1 / (2:ℝ)^confidenceExponent (Fintype.card (Schedule Q ε)) δ ≤
        chance p (fun ω => Succeeds (request Q ε a) (z ω a))) :
    (∀ ω, 0 ≤ approximation Q ε k e (z ω)) ∧
    (rho (lift Q) k = 0 → ∀ ω, approximation Q ε k e (z ω) = 0) ∧
    1-δ ≤ chance p (fun ω => Close ε (rho (lift Q) k) (approximation Q ε k e (z ω))) := by
  have hM : 0 < Fintype.card (Schedule Q ε) := Fintype.card_pos
  exact reduction_bound hQ k he h1 e hm hp z
    (fun a => (sub_le_sub_left (confidence_budget hM hd) 1).trans (hz a))

private theorem duration_ceiling (n : ℕ) (ε : ℚ) :
    duration n ε ≤ 16*n*⌈1/ε⌉₊+1 := by
  apply Nat.succ_le_succ
  apply Nat.ceil_le.mpr
  have h := mul_le_mul_of_nonneg_left (Nat.le_ceil (1/ε)) (by positivity : 0 ≤ 16*(n:ℚ))
  rw [← mul_div_assoc,mul_one] at h
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using h

/-- Fixed-width matrix data, counting numerator magnitude, one sign bit,
and denominator for every entry of every permanent request. -/
def matrixDataBits [DecidableEq I] (Q : I → I → ℚ) (ε : ℚ) :=
  ∑ a : Schedule Q ε, (Fintype.card (request Q ε a).V)^2 *
    (2 * digits (closed (request Q ε a)) + 1)

/-- Explicit bounds in the matrix order, input bit length, reciprocal
accuracy and confidence. No size bound on oracle replies is needed here. -/
theorem request_scaling [DecidableEq I] (hQ : ∀ i j, 0 ≤ Q i j) (ε : ℚ)
    (hr : 1 / (2:ℝ)^r ≤ δ) :
    let n := Fintype.card I
    let b := digits Q
    let T := 16*n*⌈1/ε⌉₊+1
    let M := 4*n*(b+n+1)*T+1
    let W := b + 3 * steps n b T * (T+1) + 2
    Fintype.card (Schedule Q ε) ≤ M ∧
    confidenceExponent (Fintype.card (Schedule Q ε)) δ ≤ r+1+M.size ∧
    (∀ a, Fintype.card (request Q ε a).V ≤ T*n ∧ digits (closed (request Q ε a)) ≤ W) ∧
    matrixDataBits Q ε ≤ M*((T*n)^2*(2*W+1)) := by
  let n := Fintype.card I
  let b := digits Q
  let t := duration n ε
  let T := 16*n*⌈1/ε⌉₊+1
  let M := 4*n*(b+n+1)*T+1
  let W := b + 3 * steps n b T * (T+1) + 2
  have ht : t ≤ T := duration_ceiling n ε
  have hM : Fintype.card (Schedule Q ε) ≤ M :=
    (call_count n b t).le.trans (Nat.succ_le_succ (Nat.mul_le_mul_left _ ht))
  have hs : steps n b t ≤ steps n b T := Nat.mul_le_mul_left _ ht
  have hd : (t+1).size ≤ T+1 :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.succ_le_succ ht)
  have hA (a : Schedule Q ε) :
      Fintype.card (request Q ε a).V ≤ T*n ∧ digits (closed (request Q ε a)) ≤ W := by
    refine ⟨(requests hQ ε a).1.le.trans (Nat.mul_le_mul_right _ ht),?_⟩
    exact (request_digits hQ ε a).trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hs) hd) b) 2)
  refine ⟨hM,(confidence_bits _ hr).trans (Nat.add_le_add_left (Nat.size_le_size hM) _),hA,?_⟩
  calc
    matrixDataBits Q ε ≤ ∑ _ : Schedule Q ε, ((T*n)^2*(2*W+1)) := by
      apply sum_le_sum
      intro a _
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (hA a).1 _)
        (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (hA a).2))
    _ ≤ _ := by
      rw [sum_const,card_univ,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hM

private theorem Comparison.weaken {x y : ℚ} {a b : ℕ} (h : Comparison x y a)
    (hab : a ≤ b) : Comparison x y b :=
  ⟨h.1,h.2.1.trans hab,h.2.2.trans hab⟩

/-- With B-bit oracle replies, the minimum, both types of comparison,
the number of bisection steps and the final output have polynomial bounds.
The replies need not be accurate, and B is an input to the estimate. -/
theorem reply_scaling (Q : I → I → ℚ) (ε : ℚ) (k : Degree I) (e : Equiv.Perm I)
    (z : Schedule Q ε → ℚ) (hz : ReplyBits z B) :
    let n := Fintype.card I
    let b := digits Q
    let t := duration n ε
    let T := 16*n*⌈1/ε⌉₊+1
    let N := height n b+1
    let L := B + 3 * steps n b T * (T+1) * n * T + 1
    let w := least n b t k.val z
    let x := approximation Q ε k e z
    2*N+t ≤ 2*N+T ∧
    w.num.natAbs.size ≤ L ∧ w.den.size ≤ L ∧
    (∀ i j, Comparison (normalized n b t k.val z i) (normalized n b t k.val z j) (2*L)) ∧
    (∀ m < 2*N+t, ∃ l u : ℚ, (∀ s, bisect t w (m+s) 0 (2^N) = bisect t w s l u) ∧
      u-l = 2^N / 2^m ∧ Comparison w (((l+u)/2)^t) (L + ((3*N+T)*T+1))) ∧
    x.num.natAbs.size ≤ 3*N+T+1 ∧ x.den.size ≤ 2*N+T+1 := by
  let n := Fintype.card I
  let b := digits Q
  let t := duration n ε
  let T := 16*n*⌈1/ε⌉₊+1
  let N := height n b+1
  let L := B + 3 * steps n b T * (T+1) * n * T + 1
  have hp : 0 < t := duration_pos n ε
  have ht : t ≤ T := duration_ceiling n ε
  have hs : steps n b t ≤ steps n b T := Nat.mul_le_mul_left _ ht
  have hd : (t+1).size ≤ T+1 :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.succ_le_succ ht)
  have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  have hL : scoreBits n b t k.val B ≤ L := by
    unfold scoreBits L
    gcongr
  obtain ⟨hn,hd'⟩ := least_digits hp hz k.val
  obtain ⟨hnum,hden⟩ := approximation_digits Q ε k e z
  refine ⟨Nat.add_le_add_left ht _,hn.trans hL,hd'.trans hL,?_,?_,
    hnum.trans (Nat.succ_le_succ (Nat.add_le_add_left ht _)),
    hden.trans (Nat.succ_le_succ (Nat.add_le_add_left ht _))⟩
  · exact fun i j => (normalized_comparison hp hz k.val i j).weaken (Nat.mul_le_mul_left 2 hL)
  intro m hm
  obtain ⟨l,u,h,hw,hc⟩ := bisect_comparison hp hz k.val m
  have hm' : N+m+1 ≤ 3*N+T := by
    change m < 2*N+t at hm
    omega
  exact ⟨l,u,h,hw,hc.weaken (Nat.add_le_add hL (Nat.succ_le_succ (Nat.mul_le_mul hm' ht)))⟩

end
end CompoundTrace
