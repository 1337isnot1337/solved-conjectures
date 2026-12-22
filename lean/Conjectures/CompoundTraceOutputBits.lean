import Conjectures.CompoundTraceMain
import Mathlib.Data.Rat.Lemmas

namespace CompoundTrace
noncomputable section

/-- At depth m the interval is a single cell in the dyadic subdivision.
The same cell works for every number of remaining steps. -/
private theorem bisect_cell (t N : ℕ) (w : ℚ) (m : ℕ) :
    ∃ i : ℕ, i < 2^m ∧ ∀ k, bisect t w (m+k) 0 (2^N) =
      bisect t w k (2^N * i / 2^m) (2^N * ((i:ℚ)+1) / 2^m) := by
  induction m with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨i,hi,h⟩ := ih
    let l : ℚ := 2^N * i / 2^m
    let u : ℚ := 2^N * ((i:ℚ)+1) / 2^m
    have hm : (l+u)/2 = 2^N * ((2*i:ℕ)+1:ℚ) / 2^(m+1) := by
      dsimp [l,u]
      push_cast
      rw [pow_succ]
      ring
    by_cases hw : w ≤ ((l+u)/2)^t
    · refine ⟨2*i,by rw [pow_succ]; omega,fun k => ?_⟩
      have hl : l = 2^N * (2*i:ℕ) / 2^(m+1) := by
        dsimp [l]
        push_cast
        rw [pow_succ]
        ring
      rw [show m+1+k = m+(k+1) by omega,h (k+1),bisect,ite_eq_left hw,← hl,← hm]
    refine ⟨2*i+1,by rw [pow_succ]; omega,fun k => ?_⟩
    have hu : u = 2^N * (((2*i+1:ℕ):ℚ)+1) / 2^(m+1) := by
      dsimp [u]
      push_cast
      rw [pow_succ]
      ring
    rw [show m+1+k = m+(k+1) by omega,h (k+1),bisect,ite_eq_right hw,← hu,Nat.cast_add,Nat.cast_one,← hm]

private theorem dyadic_digits {m j : ℕ} (N t : ℕ) (hj : 0 < j) (hb : j ≤ 2^m) :
    let x : ℚ := (2^N * j / 2^m)^t
    x.num.natAbs.size ≤ (N+m)*t+1 ∧ x.den.size ≤ m*t+1 := by
  let a : ℕ := (2^N * j)^t
  let b : ℕ := 2^(m*t)
  have ha : 0 < a := by unfold a; positivity
  have hb' : 0 < b := by unfold b; positivity
  have he : ((2:ℚ)^N * j / 2^m)^t = Rat.divInt (a:ℤ) (b:ℤ) := by
    rw [← Rat.natCast_div_eq_divInt,div_pow]
    simp only [a,b,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,pow_mul]
  have hn := Rat.num_dvd (a:ℤ) (by positivity : (b:ℤ) ≠ 0)
  have hd := Rat.den_dvd (a:ℤ) (b:ℤ)
  have hnum := Nat.le_of_dvd ha (Int.natCast_dvd_natCast.mp (Int.natAbs_dvd.mpr hn))
  have hden := Nat.le_of_dvd hb' (Int.natCast_dvd_natCast.mp hd)
  have hua : a ≤ 2^((N+m)*t) := by
    rw [pow_mul,pow_add]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hb) _
  dsimp only
  rw [he,← Nat.size_pow,← Nat.size_pow]
  exact ⟨Nat.size_le_size (hnum.trans hua),Nat.size_le_size hden⟩

/-- Sizes of both endpoints and the next power comparison at each step,
regardless of the oracle estimates used to choose the interval. -/
theorem bisect_power_digits (t N : ℕ) (w : ℚ) (m : ℕ) :
    ∃ l u : ℚ, (∀ k, bisect t w (m+k) 0 (2^N) = bisect t w k l u) ∧
      u-l = 2^N / 2^m ∧
      l.num.natAbs.size ≤ N+m+1 ∧ l.den.size ≤ m+1 ∧
      u.num.natAbs.size ≤ N+m+1 ∧ u.den.size ≤ m+1 ∧
      (((l+u)/2)^t).num.natAbs.size ≤ (N+m+1)*t+1 ∧ (((l+u)/2)^t).den.size ≤ (m+1)*t+1 := by
  obtain ⟨i,hi,h⟩ := bisect_cell t N w m
  refine ⟨_,_,h,by ring,?_⟩
  have hl : let x : ℚ := 2^N * i / 2^m
            x.num.natAbs.size ≤ N+m+1 ∧ x.den.size ≤ m+1 := by
    rcases Nat.eq_zero_or_pos i with hz | hp
    · simp [hz]
    simpa only [pow_one,mul_one] using dyadic_digits N 1 hp hi.le
  have hu := dyadic_digits (m:=m) (j:=i+1) N 1 (by omega) hi
  have hp := dyadic_digits (m:=m+1) (j:=2*i+1) N t (by omega) (by rw [pow_succ]; omega)
  have hm : ((2:ℚ)^N * i / 2^m + 2^N * ((i:ℚ)+1) / 2^m)/2 = 2^N * (2*i+1:ℕ) / 2^(m+1) := by
    push_cast
    rw [pow_succ]
    ring
  rw [hm]
  simp only [Nat.cast_add,Nat.cast_one,pow_one,mul_one] at hu
  exact ⟨hl.1,hl.2,hu.1,hu.2,by simpa only [← Nat.add_assoc] using hp⟩

/-- Every return branch, including a failed permanent estimate, has a
polynomial bound on both parts of the reduced rational answer. -/
theorem approximation_digits {I : Type} [Fintype I] (Q : I → I → ℚ) (ε : ℚ)
    (k : Degree I) (e : Equiv.Perm I) (z : Schedule Q ε → ℚ) :
    let n := Fintype.card I
    let t := duration n ε
    let N := height n (digits Q)+1
    let x := approximation Q ε k e z
    x.num.natAbs.size ≤ 3*N+t+1 ∧ x.den.size ≤ 2*N+t+1 := by
  let n := Fintype.card I
  let t := duration n ε
  let N := height n (digits Q)+1
  let small (x : ℚ) := x.num.natAbs.size ≤ 3*N+t+1 ∧ x.den.size ≤ 2*N+t+1
  have hz : small 0 := by simp [small]
  have ho : small 1 := by simp [small]
  have hr (w : ℚ) : small (rounded n (digits Q) t w) := by
    obtain ⟨l,u,h,_,_,_,hu,hd,_⟩ := bisect_power_digits t N w (2*N+t)
    have he := h 0
    rw [Nat.add_zero,bisect] at he
    change small (bisect t w (2*N+t) 0 (2^N))
    rw [he]
    exact ⟨by omega,hd⟩
  change small (answer Q (digits Q) t k e z)
  unfold answer
  split
  · exact ho
  split
  · exact hz
  dsimp only [result]
  split
  · exact hr _
  exact hz

end
end CompoundTrace
