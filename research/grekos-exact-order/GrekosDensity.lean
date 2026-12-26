import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! Counting and parameter estimates in density.md.
The full deletion bounds are in GrekosDensityBound and GrekosDensityNat. -/

namespace GrekosDensity
open Finset

/-- Class sizes f, usable ordered pairs per candidate g, and at most b
discarded pairs. Q and R bound the numbers of classes and candidates. -/
theorem pair_selection {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → ℕ) (g : β → ℕ) {b Q R : ℕ}
    (hs : s.card ≤ Q) (ht : t.card ≤ R) (hne : t.Nonempty)
    (hdrop : ∑ a ∈ s, f a ^ 2 ≤ b + ∑ c ∈ t, g c)
    (hsmall : 2 * Q * b ≤ (∑ a ∈ s, f a) ^ 2) :
    ∃ c ∈ t, (∑ a ∈ s, f a) ^ 2 ≤ 2 * Q * R * g c := by
  have cs : (∑ a ∈ s, f a) ^ 2 ≤ s.card * ∑ a ∈ s, f a ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => 1) f
  have h := cs.trans (Nat.mul_le_mul hs hdrop)
  have hk : (∑ a ∈ s, f a) ^ 2 ≤ 2 * Q * ∑ c ∈ t, g c := by
    nlinarith only [h, hsmall]
  apply exists_le_of_sum_le (f := fun _ => (∑ a ∈ s, f a) ^ 2)
    (g := fun c => 2 * Q * R * g c) hne
  simp only [sum_const, ← mul_sum, nsmul_eq_mul, Nat.cast_id]
  exact (Nat.mul_le_mul ht hk).trans_eq (by ring)

/-- One step need only avoid selected labels in the second tuple.
Pairing identical label sets makes the losses additive. -/
theorem cumulative_loss (M : ℕ → ℕ) {P m K L : ℕ} (hzero : M 0 = 0)
    (hstep : ∀ j < L, P * M (j + 1) ≤ P * M j + (m - 1) * K) :
    P * M L ≤ L * (m - 1) * K := by
  induction L with
  | zero => simp [hzero]
  | succ j ih =>
    have hprev := ih (fun i hi => hstep i (by omega))
    exact (hstep j (by omega)).trans
      ((Nat.add_le_add_right hprev _).trans_eq (by ring))

/-- More lines than can be spoiled, once missing labels M satisfy the
accumulated loss bound. K is the number of grid points. -/
theorem line_count {m K M : ℕ} (hm : 2 ≤ m) (hK : 0 < K)
    (hloss : (4*m^5)*M ≤ (m*(2*m^2))*(m-1)*K) :
    (m+1) * ((2*m^2)*M + (m-1)*K) < (2*m^2)*K := by
  have hp : 0 < m*(2*m^2) := by positivity
  have hm' : 2*m^2*M ≤ (m-1)*K := by
    apply (Nat.mul_le_mul_left_iff hp).mp
    convert hloss using 1 <;> ring
  have subt : m - 1 + 1 = m := by omega
  nlinarith only [Nat.mul_le_mul_left (m+1) hm',
    congrArg (fun x => 2*(m+1)*x*K) subt, hK]

def d (m : ℕ) := 2*m^2
def P (m : ℕ) := 4*m^5
def G (m : ℕ) := (m+1) ^ d m
def J (m : ℕ) := P m + 1 + m * d m
def B (m : ℕ) := 2^(4 * G m)
def N (m : ℕ) := B m ^ 2^(J m+1)
def D (m j : ℕ) := B m ^ (2^(j+1)-1)

theorem density_step (m j : ℕ) :
    D m (j+1) = B m * D m j ^ 2 := by
  unfold D
  rw [← Nat.pow_mul, ← pow_succ']
  congr 1
  have hp : 0 < (2:ℕ)^(j+1) := Nat.pow_pos (by decide)
  rw [pow_succ (2:ℕ) (j+1)]
  omega

theorem density_margin {m j : ℕ} (hj : j < J m) :
    B m ^ 2 * D m j ^ 2 ≤ N m := by
  unfold D N
  rw [← Nat.pow_mul, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (show 0 < B m from Nat.pow_pos (by decide))
  have hi : (2:ℕ)^(j+1) ≤ 2^(J m) := Nat.pow_le_pow_right (by decide) hj
  have hp : 0 < (2:ℕ)^(j+1) := Nat.pow_pos (by decide)
  rw [pow_succ (2:ℕ) (J m)]
  omega

private theorem twice (n : ℕ) : 2*n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have : n < 2^n := Nat.lt_two_pow_self
    omega

theorem sizes {m : ℕ} (hm : 2 ≤ m) : m ≤ P m ∧ P m ≤ G m := by
  have lo := Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 1 ≤ 5)
  have hi : (8:ℕ) ≤ 2*m^2 := by nlinarith
  constructor
  · unfold P
    rw [pow_one] at lo
    omega
  · calc
      P m ≤ m^5 * m^3 := by
        have : 4 ≤ m^3 := le_trans (by decide : 4 ≤ 2^3) (Nat.pow_le_pow_left hm _)
        unfold P
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ this
      _ = m^8 := (Nat.pow_add m 5 3).symm
      _ ≤ G m := (Nat.pow_le_pow_left (Nat.le_succ m) 8).trans
        (Nat.pow_le_pow_right (by omega) hi)

/-- B covers both the loss in the pair count and the density denominator. -/
theorem costs {m : ℕ} (hm : 2 ≤ m) :
    2*P m*2^(G m)*(1+m*G m) ≤ B m ∧ 4*(P m)^2*2^(G m) ≤ B m := by
  obtain ⟨h₁,h₂⟩ := sizes hm
  have h₃ := h₁.trans h₂
  have h₄ : 1 ≤ G m := by omega
  have h₅ : 1 + m*G m ≤ 2*(G m)^2 := by
    nlinarith only [Nat.mul_le_mul_right (G m) h₃, Nat.pow_le_pow_left h₄ 2]
  have h₆ : 4*(G m)^3 * 2^(G m) ≤ B m := by
    unfold B
    calc
      _ ≤ (2*G m)^3 * 2^(G m) := by gcongr; nlinarith
      _ ≤ (2^(G m))^3 * 2^(G m) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (twice _) _)
      _ = 2^(4*G m) := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
  constructor
  · calc
      _ ≤ 2*G m*2^(G m)*(2*(G m)^2) := by gcongr
      _ = 4*(G m)^3*2^(G m) := by ring
      _ ≤ B m := h₆
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4
      ((Nat.pow_le_pow_left h₂ 2).trans
       (Nat.pow_le_pow_right h₄ (by decide : 2 ≤ 3))))) h₆

/-- Initial two reflections and the size of the pool used in each reflection. -/
theorem reflection_capacity {m : ℕ} (hm : 2 ≤ m) :
    4 ≤ D m 0 ∧ 2*m*G m ≤ N m := by
  obtain ⟨h₁,h₂⟩ := sizes hm
  have h₃ := h₁.trans h₂
  have hb : 2*P m*2^(G m)*(1+m*G m) ≤ B m := (costs hm).1
  have hp : 2 ≤ P m := hm.trans h₁
  have hh : 1 ≤ 2^(G m) := Nat.pow_pos (by decide)
  constructor
  · rw [show D m 0 = B m by simp [D]]
    exact le_trans (show 4 ≤ 2*P m*2^(G m)*(1+m*G m) by
      have h : 2*2*1*1 ≤ 2*P m*2^(G m)*(1+m*G m) := by gcongr; omega
      exact h) hb
  · calc
      _ ≤ 2*P m*2^(G m)*(1+m*G m) := by
        have hg : G m ≤ 2^(G m) := Nat.le_of_lt Nat.lt_two_pow_self
        exact (show 2*m*G m ≤ 2*P m*2^(G m) by gcongr).trans
          (Nat.le_mul_of_pos_right _ (by omega))
      _ ≤ B m := hb
      _ ≤ N m := Nat.le_self_pow (show (2:ℕ)^(J m+1) ≠ 0 by positivity) (B m)

/-- The number of deletions required in the finite pool fits the advertised bound. -/
theorem pool_size {m : ℕ} (hm : 2 ≤ m) :
    (P m + m) * N m ≤ 2^2^(6*m^5) := by
  obtain ⟨h₁,h₂⟩ := sizes hm
  have h₃ : P m + m ≤ 2^G m := by
    apply le_trans _ (twice (G m))
    omega
  have h₄ : G m ≤ 2^(2*m^3) := by
    unfold G d
    calc
      _ ≤ (2^m)^(2*m^2) := Nat.pow_le_pow_left Nat.lt_two_pow_self _
      _ = 2^(2*m^3) := by rw [← Nat.pow_mul]; congr 1; ring
  have h₅ : J m + 4 + 2*m^3 ≤ 6*m^5 := by
    unfold J d P
    have hc : 2^3 ≤ m^3 := Nat.pow_le_pow_left hm 3
    have he : 2^2 ≤ m^2 := Nat.pow_le_pow_left hm 2
    nlinarith only [hc, Nat.mul_le_mul_right (m^3) he]
  calc
    _ ≤ 2^G m * N m := Nat.mul_le_mul_right _ h₃
    _ = 2^(G m + 4*G m*2^(J m+1)) := by unfold N B; rw [← Nat.pow_mul, ← Nat.pow_add]
    _ ≤ 2^(2^(J m+4)*G m) := by
      apply Nat.pow_le_pow_right (by decide)
      have hu := Nat.mul_le_mul_right (G m)
        (show 1 ≤ 2^(J m) from Nat.pow_pos (by decide))
      rw [Nat.pow_add 2 (J m) 4, Nat.pow_add 2 (J m) 1]
      nlinarith only [hu]
    _ ≤ 2^(2^(J m+4)*2^(2*m^3)) := by gcongr
    _ ≤ 2^2^(6*m^5) := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h₅)

end GrekosDensity
