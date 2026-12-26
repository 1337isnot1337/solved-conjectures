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

def d (m : ℕ) := (2*m+1)*(m-1)
def P (m : ℕ) := 3*d m
def G (m : ℕ) := (m+1) ^ d m
def L (m : ℕ) := m+1
def cycles (m : ℕ) := 2 * L m
def warm (m : ℕ) := P m + (P m - m)
def J (m : ℕ) := warm m + 5 * L m
def B (m : ℕ) := 2^(7 * G m)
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
  have hd : 5*(m-1) ≤ d m := Nat.mul_le_mul_right _ (by omega : 5 ≤ 2*m+1)
  have h₁ : 5 ≤ d m := by omega
  have h₂ : d m ≤ 2 * (m+1)^2 := by
    unfold d
    nlinarith only [Nat.mul_le_mul_left (2*m+1) (Nat.sub_le m 1)]
  constructor
  · unfold P
    omega
  calc
    P m ≤ 3 * (2 * (m+1)^2) := Nat.mul_le_mul_left 3 h₂
    _ = 6 * (m+1)^2 := by ring
    _ ≤ (m+1)^3 * (m+1)^2 := Nat.mul_le_mul_right _
      ((by decide : 6 ≤ 3^3).trans (Nat.pow_le_pow_left (by omega) _))
    _ = (m+1)^5 := (Nat.pow_add _ 3 2).symm
    _ ≤ G m := Nat.pow_le_pow_right (by omega) h₁

/-- The basic costs cover both the loss in the pair count and the density denominator. -/
theorem costs {m : ℕ} (hm : 2 ≤ m) :
    2*P m*2^(G m)*(1+m*G m) ≤ 2^(4 * G m) ∧ 4*(P m)^2*2^(G m) ≤ 2^(4 * G m) := by
  obtain ⟨h₁,h₂⟩ := sizes hm
  have h₃ := h₁.trans h₂
  have h₄ : 1 ≤ G m := by omega
  have h₅ : 1 + m*G m ≤ 2*(G m)^2 := by
    nlinarith only [Nat.mul_le_mul_right (G m) h₃, Nat.pow_le_pow_left h₄ 2]
  have h₆ : 4*(G m)^3 * 2^(G m) ≤ 2^(4 * G m) := by
    calc
      _ ≤ (2*G m)^3 * 2^(G m) := by gcongr; nlinarith
      _ ≤ (2^(G m))^3 * 2^(G m) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (twice _) _)
      _ = 2^(4*G m) := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
  constructor
  · calc
      _ ≤ 2*G m*2^(G m)*(2*(G m)^2) := by gcongr
      _ = 4*(G m)^3*2^(G m) := by ring
      _ ≤ 2^(4 * G m) := h₆
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4
      ((Nat.pow_le_pow_left h₂ 2).trans
       (Nat.pow_le_pow_right h₄ (by decide : 2 ≤ 3))))) h₆

/-- The common label set before pairing and the optional reflection after
pairing cost at most two factors of 2^G and a factor of two, respectively. -/
theorem cost_bump {m c : ℕ} (hm : 2 ≤ m) (h : c ≤ 2^(4 * G m)) :
    2 * c * (2^G m)^2 ≤ B m := by
  have hG := hm.trans ((sizes hm).1.trans (sizes hm).2)
  calc
    _ ≤ 2^1 * 2^(4 * G m) * (2^G m)^2 := by rw [pow_one]; gcongr
    _ ≤ B m := by
      rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (show 1+4*G m+G m*2 ≤ 7*G m by omega)

/-- Initial two reflections and the size of the pool used in each reflection. -/
theorem reflection_capacity {m : ℕ} (hm : 2 ≤ m) :
    4 ≤ D m 0 ∧ 2*m*G m ≤ N m := by
  obtain ⟨h₁,h₂⟩ := sizes hm
  have h₃ := h₁.trans h₂
  have hb : 2*P m*2^(G m)*(1+m*G m) ≤ B m :=
    (costs hm).1.trans (Nat.pow_le_pow_right (by decide) (show 4*G m ≤ 7*G m by omega))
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

private theorem steps_le {m : ℕ} (hm : 2 ≤ m) : J m+4 ≤ 12*m^2 := by
  have hp := (sizes hm).1
  unfold J warm L
  have h : 2*P m + 5*(m+1) + 4 ≤ 12*m^2 + m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    unfold P d
    rw [show 2+k-1 = k+1 by omega]
    calc
      _ ≤ _ + (2*k+1) := Nat.le_add_right _ _
      _ = _ := by ring
  omega

/-- Any finite offset table costs m+1 shifts. The logarithm of the pool
size is at most (64(m+1)) raised to 2m². -/
theorem pool_rate {m : ℕ} (hm : 2 ≤ m) :
    (2 * P m) * N m ≤ 2^((64*(m+1))^(2*m^2)) := by
  have h₃ : 2 * P m ≤ 2^G m :=
    (Nat.mul_le_mul_left _ (sizes hm).2).trans (twice _)
  have hd : d m ≤ 2*m^2 := by
    unfold d
    nlinarith only [Nat.sub_add_cancel (by omega : 1 ≤ m),
      congrArg (m * ·) (Nat.sub_add_cancel (by omega : 1 ≤ m))]
  calc
    _ ≤ 2^G m * N m := Nat.mul_le_mul_right _ h₃
    _ = 2^(G m + 7*G m*2^(J m+1)) := by unfold N B; rw [← Nat.pow_mul, ← Nat.pow_add]
    _ ≤ 2^(2^(J m+4)*G m) := by
      apply Nat.pow_le_pow_right (by decide)
      have hu := Nat.mul_le_mul_right (G m)
        (show 1 ≤ 2^(J m) from Nat.pow_pos (by decide))
      rw [Nat.pow_add 2 (J m) 4, Nat.pow_add 2 (J m) 1]
      nlinarith only [hu]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.mul_pow, show (64:ℕ) = 2^6 by decide, ← Nat.pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
        ((steps_le hm).trans_eq (by ring))) (Nat.pow_le_pow_right (by omega) hd)

/-- In particular this retains the earlier uniform estimate at all orders. -/
theorem pool_size {m : ℕ} (hm : 2 ≤ m) :
    (2 * P m) * N m ≤ 2^2^(10*m^3) := by
  refine (pool_rate hm).trans (Nat.pow_le_pow_right (by decide) ?_)
  calc
    _ ≤ (2^6 * 2^m)^(2*m^2) := Nat.pow_le_pow_left
      (Nat.mul_le_mul_left 64 Nat.lt_two_pow_self) _
    _ ≤ _ := by
      rw [← Nat.pow_add, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide)
        (by nlinarith only [Nat.mul_le_mul_right (m^2) hm, Nat.zero_le (m^2)])

end GrekosDensity
