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

/-- Use the full grid below 32. Otherwise approximate the minimizer of
the next-order cost 4b²m² + m³/(2b). -/
def b (m : ℕ) := max (if 32 ≤ m then 2 else 1) (Nat.findGreatest (fun j => 16*j^3 ≤ m) m)
def width (m : ℕ) := (m+b m-1) / b m
def d (m : ℕ) := (m+width m+1)*(m-1)
def P (m : ℕ) := b m * (2*b m+3) * d m
def G (m : ℕ) := (m+1) ^ d m
def halfLen (m : ℕ) := ((m+19)*d m+7)/8
def L (m : ℕ) := if 2 ≤ b m then 2 * halfLen m else m * d m
def Z (m : ℕ) := if 2 ≤ b m then P m else 0
def cycles (m : ℕ) := (L m+Z m+2*b m-1)/(2*b m)
def warm (m : ℕ) := P m + (P m - m)
def J (m : ℕ) := warm m + L m + 2 * cycles m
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

theorem b_pos (m : ℕ) : 0 < b m := by
  unfold b
  split <;> omega

theorem b_large {m : ℕ} (hb : 2 ≤ b m) : 4*(b m)^3 ≤ m := by
  have spec := Nat.findGreatest_spec (P := fun j => 16*j^3 ≤ m) (Nat.zero_le m) (by simp)
  unfold b at hb ⊢
  rcases max_choice (if 32 ≤ m then 2 else 1) (Nat.findGreatest (fun j => 16*j^3 ≤ m) m)
    with h | h
  · rw [h] at hb ⊢
    split at hb <;> split <;> omega
  · rw [h]
    omega

theorem b_growth (m : ℕ) : m < 16*(b m+1)^3 := by
  by_contra! hm
  have le : b m+1 ≤ m :=
    (Nat.le_self_pow (by decide : 3 ≠ 0) (b m+1)).trans (by omega)
  have h := Nat.le_findGreatest (P := fun j => 16*j^3 ≤ m) le hm
  exact Nat.not_succ_le_self _ (h.trans (le_max_right _ _))

/-- The width is the ceiling of m/b. -/
theorem width_bounds (m : ℕ) : m ≤ b m * width m ∧ b m * width m < m+b m := by
  have hb := b_pos m
  have h := Nat.lt_div_mul_add (a := m+b m-1) hb
  rw [Nat.mul_comm] at h
  unfold width
  have upper := Nat.mul_div_le (m+b m-1) (b m)
  omega

private theorem width_old {m : ℕ} (hb : ¬ 2 ≤ b m) : width m = m := by
  have h := b_pos m
  simp [width, show b m = 1 by omega]

theorem d_ge_sq {m : ℕ} (hm : 2 ≤ m) : m^2 ≤ d m := by
  have hw : 1 ≤ width m := by
    by_contra! h
    have hlo := (width_bounds m).1
    rw [show width m = 0 by omega, mul_zero] at hlo
    omega
  have := Nat.mul_le_mul_right (m-1) (show m+2 ≤ m+width m+1 by omega)
  unfold d
  nlinarith only [this, hm, Nat.sub_add_cancel (by omega : 1 ≤ m),
    congrArg (m * ·) (Nat.sub_add_cancel (by omega : 1 ≤ m))]

private theorem d_upper {m : ℕ} (hm : 2 ≤ m) : d m ≤ 2*m^2 := by
  have hw : width m ≤ m := by
    apply (Nat.div_le_iff_le_mul (b_pos m)).mpr
    have := Nat.le_mul_of_pos_right m (b_pos m)
    omega
  have := Nat.mul_le_mul_right (m-1) (show m+width m+1 ≤ 2*m+1 by omega)
  unfold d
  nlinarith only [this, Nat.sub_add_cancel (by omega : 1 ≤ m),
    congrArg (m * ·) (Nat.sub_add_cancel (by omega : 1 ≤ m))]

theorem L_eq {m : ℕ} (hb : 2 ≤ b m) : L m = 2*halfLen m := by simp [L, hb]

theorem L_old {m : ℕ} (hb : ¬ 2 ≤ b m) : L m = m*d m := by simp [L, hb]

private theorem side_factor {m : ℕ} (hb : 2 ≤ b m) :
    2*(b m*(2*b m+3)) ≤ m := by
  have h := b_large hb
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hb
  rw [hk] at h ⊢
  nlinarith only [h, Nat.zero_le k, Nat.zero_le (k^2), Nat.zero_le (k^3)]

theorem d_le_P (m : ℕ) : d m ≤ P m :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (b_pos _) (by omega))

theorem sizes {m : ℕ} (hm : 2 ≤ m) : m ≤ P m ∧ P m ≤ G m := by
  have hd := d_ge_sq hm
  have h₁ : 5 ≤ d m := by
    by_cases eq : m = 2
    · subst m
      decide
    exact (by decide : 5 ≤ 3^2).trans ((Nat.pow_le_pow_left (by omega : 3 ≤ m) 2).trans hd)
  have h₂ : d m ≤ 2 * (m+1)^2 :=
    (d_upper hm).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) _))
  have hb : b m * (2*b m + 3) ≤ 3*(m+1) := by
    by_cases h : 2 ≤ b m
    · have := side_factor h
      omega
    have := b_pos m
    rw [show b m = 1 by omega]
    omega
  constructor
  · exact (Nat.le_self_pow (by decide : 2 ≠ 0) m).trans (hd.trans (d_le_P m))
  calc
    P m ≤ 3 * (m+1) * (2 * (m+1)^2) := Nat.mul_le_mul hb h₂
    _ = 6 * (m+1)^3 := by ring
    _ ≤ (m+1)^2 * (m+1)^3 := Nat.mul_le_mul_right _
      ((by decide : 6 ≤ 3^2).trans (Nat.pow_le_pow_left (by omega) _))
    _ = (m+1)^5 := (Nat.pow_add _ 2 3).symm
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

/-- The iteration covers all actual and virtual initial losses. -/
theorem cycle_budget (m : ℕ) : L m + Z m ≤ 2*b m*cycles m := by
  have hb := b_pos m
  have h := Nat.lt_div_mul_add (a := L m+Z m+2*b m-1) (by omega : 0 < 2*b m)
  rw [Nat.mul_comm _ (2*b m)] at h
  unfold cycles
  omega

private theorem width_grid {m : ℕ} (hb : 2 ≤ b m) : G m ≤ 2^(width m*d m) := by
  have hw : 2*b m ≤ width m := by
    apply Nat.le_of_mul_le_mul_left _ (b_pos m)
    refine le_trans ?_ (width_bounds m).1
    nlinarith only [b_large hb, Nat.mul_le_mul_left ((b m)^2) hb, Nat.zero_le ((b m)^2)]
  rw [Nat.pow_mul]
  apply Nat.pow_le_pow_left
  have split : 2 ^ width m = 2^(b m) * 2^(width m - b m) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  rw [split]
  calc
    m < 2*b m * 2^(width m-b m) := by
      have lo := (width_bounds m).1
      refine lo.trans_lt ((Nat.mul_le_mul_left (b m)
        (show width m ≤ 2*(width m-b m) by omega)).trans_lt ?_)
      rw [← mul_assoc, mul_comm (b m) 2]
      exact Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ (twice _)

private theorem fine_steps {m : ℕ} (hb : 2 ≤ b m) :
    4*b m*(J m+4+width m*d m) ≤ (b m+32)*m^3 := by
  have hs := b_large hb
  have scale : 16*b m ≤ m :=
    (show 16*b m ≤ 4*b m^3 by
      nlinarith only [Nat.mul_le_mul_right (b m) (Nat.pow_le_pow_left hb 2)]).trans hs
  have hm : 2 ≤ m := by omega
  have hd := d_ge_sq hm
  have md := Nat.mul_le_mul_right (d m) scale
  have hw := (width_bounds m).2
  have side : b m * P m ≤ m*d m := by
    rw [P, ← mul_assoc]
    apply Nat.mul_le_mul_right
    nlinarith only [hs, Nat.mul_le_mul_left (b m^2) hb, Nat.zero_le (b m^2)]
  have step : 4*L m ≤ m*d m+19*d m+7 := by
    rw [L_eq hb, halfLen, Nat.add_mul]
    omega
  have small : 2*L m ≤ m*d m := by
    have hd' := (Nat.pow_le_pow_left hm 2).trans hd
    have := Nat.mul_le_mul_right (d m) (show 32 ≤ m by omega)
    omega
  have count : 2*b m*cycles m ≤ L m + P m + 2*b m := by
    have : 2*b m*cycles m ≤ L m+Z m+2*b m-1 := Nat.mul_div_le _ _
    simp only [Z, hb, ↓reduceIte] at this
    omega
  have subtotal : 4*b m*(J m+4+width m*d m) ≤ (b m+20)*(m*d m) := by
    have warm_eq : warm m + m = 2*P m := by
      unfold warm
      have := (sizes hm).1
      omega
    have bound := Nat.mul_le_mul_right (d m) (show 2*(b m*width m) ≤ 3*m by omega)
    unfold J
    nlinarith only [side, md, small, count, bound, Nat.mul_le_mul_left (b m) step,
      Nat.mul_le_mul_right (P m) hb, Nat.mul_le_mul_left (b m) (show 8 ≤ m by omega),
      congrArg (b m * ·) warm_eq, Nat.zero_le (b m), Nat.zero_le (m*d m)]
  have upper : d m ≤ m^2 + width m*m := by
    unfold d
    have eq := congrArg (m * ·) (Nat.sub_add_cancel (by omega : 1 ≤ m))
    nlinarith only [eq, Nat.sub_le m 1, Nat.mul_le_mul_left (width m) (Nat.sub_le m 1)]
  have half : 2*d m ≤ 3*m^2 := by
    have hw' : 2*width m ≤ m+1 := by
      by_cases h : width m = 0
      · omega
      nlinarith only [hw, Nat.mul_le_mul_right (width m-1) hb,
        congrArg (b m * ·) (Nat.sub_add_cancel (by omega : 1 ≤ width m)),
        Nat.sub_add_cancel (by omega : 1 ≤ width m)]
    unfold d
    nlinarith only [Nat.mul_le_mul_right (m-1) hw',
      congrArg (m * ·) (Nat.sub_add_cancel (by omega : 1 ≤ m)), Nat.sub_le m 1]
  refine subtotal.trans ?_
  nlinarith only [Nat.mul_le_mul_left (b m*m) upper, Nat.mul_le_mul_left m half,
    Nat.mul_le_mul_right (m^2) (show b m*width m ≤ 2*m by omega)]

private theorem pool_estimate {m : ℕ} (hm : 2 ≤ m) :
    (2 * P m) * N m ≤ 2^(2^(J m+4)*G m) := by
  obtain ⟨h₁,h₂⟩ := sizes hm
  have h₃ : 2 * P m ≤ 2^G m := by
    apply le_trans _ (twice (G m))
    omega
  calc
    _ ≤ 2^G m * N m := Nat.mul_le_mul_right _ h₃
    _ = 2^(G m + 7*G m*2^(J m+1)) := by unfold N B; rw [← Nat.pow_mul, ← Nat.pow_add]
    _ ≤ 2^(2^(J m+4)*G m) := by
      apply Nat.pow_le_pow_right (by decide)
      have hu := Nat.mul_le_mul_right (G m)
        (show 1 ≤ 2^(J m) from Nat.pow_pos (by decide))
      rw [Nat.pow_add 2 (J m) 4, Nat.pow_add 2 (J m) 1]
      nlinarith only [hu]

/-- The explicit coefficient is 1/4 + 8/b, with m < 16(b+1)³ by b_growth. -/
theorem pool_rate {m : ℕ} (hm : 32 ≤ m) :
    (2 * P m) * N m ≤ 2^2^(((b m + 32)*m^3)/(4*b m)) := by
  have hb : 2 ≤ b m := by simp [b, hm]
  refine (pool_estimate (by omega : 2 ≤ m)).trans (Nat.pow_le_pow_right (by decide) ?_)
  apply (Nat.mul_le_mul_left _ (width_grid hb)).trans
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 4*b m)).mpr
  rw [Nat.mul_comm]
  exact fine_steps hb

private theorem count_steps {m : ℕ} (hm : 3 ≤ m) (hb : ¬ 2 ≤ b m) :
    J m+4+m*d m ≤ 10*m^3 := by
  have hp := (sizes (show 2 ≤ m by omega)).1
  have h₁ : b m = 1 := by have := b_pos m; omega
  have hcycle : 2*b m*cycles m ≤ L m+Z m+2*b m-1 := Nat.mul_div_le _ _
  simp [Z, h₁] at hcycle
  unfold J warm
  have hs : 2*P m + 3*(m*d m) + 5 ≤ 10*m^3 + m := by
    have := b_pos m
    unfold P d
    rw [width_old hb, show b m = 1 by omega]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show 3+k-1 = k+2 by omega]
    calc
      _ ≤ _ + (4*k^3 + 19*k^2 + 20*k + 2) := Nat.le_add_right _ _
      _ = _ := by ring
  rw [L_old hb] at hcycle ⊢
  omega


/-- The uniform bound remains valid at all orders. -/
theorem pool_size {m : ℕ} (hm : 2 ≤ m) :
    (2 * P m) * N m ≤ 2^2^(10*m^3) := by
  by_cases hb : 2 ≤ b m
  · have large := (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hb 3)).trans (b_large hb)
    refine (pool_rate (show 32 ≤ m by omega)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) ?_))
    apply (Nat.div_le_iff_le_mul (by omega : 0 < 4*b m)).mpr
    have h : (b m+32)*m^3 ≤ 10*m^3*(4*b m) := by
      nlinarith only [Nat.mul_le_mul_right (m^3) (show b m+32 ≤ 10*(4*b m) by omega)]
    omega
  refine (pool_estimate hm).trans (Nat.pow_le_pow_right (by decide) ?_)
  by_cases h : m = 2
  · subst m
    change 2^72 * 3^5 ≤ (2:ℕ)^80
    decide
  have hG : G m ≤ 2^(m*d m) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self _
  apply (Nat.mul_le_mul_left _ hG).trans
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (count_steps (by omega) hb)

end GrekosDensity
