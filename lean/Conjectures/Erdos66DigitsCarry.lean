module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsCarry.lean
-- Import paths adapted for the shared package.

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators

/-! Carry arithmetic in §§4.2 and 6. The low overflow at a position may
depend on the entire prescribed carry string. -/

@[expose] public section

open Finset
namespace Erdos66
namespace Digit

theorem bit_bound (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

/-- Target minus the input bit, reduced to the canonical representative. -/
def adjusted (q t : ℕ) (h : Bool) :=
  if h.toNat > t then q - 1 else t - h.toNat

theorem adjusted_lt {q t : ℕ} (ht : t < q) (h : Bool) : adjusted q t h < q := by
  unfold adjusted
  split <;> omega

/-- Carry from an entry of the list with no incoming bit. -/
theorem adjusted_carry {q t x y : ℕ} {h e : Bool}
    (hx : x < q) (hy : y < q)
    (hs : x + y = adjusted q t h + q * e.toNat) :
    x + y + h.toNat = t + q * (e.toNat + (if h.toNat > t then 1 else 0)) ∧
      e.toNat + (if h.toNat > t then 1 else 0) ≤ 1 := by
  by_cases ht : h.toNat > t
  · have hh := bit_bound h
    cases e <;> simp [adjusted, ht] at hs ⊢ <;> omega
  · simp only [adjusted, ite_eq_right ht, Nat.add_zero] at hs ⊢
    exact ⟨by omega, bit_bound e⟩

/-- The bit marking which half contains each summand fixes the carry.
This also works for odd radices. -/
theorem carry_of_halves {q t x y z w : ℕ} {h e e' : Bool}
    (hx : x < q) (hy : y < q) (hz : z < q) (hw : w < q)
    (h₁ : 2*x < q ↔ 2*z < q) (h₂ : 2*y < q ↔ 2*w < q)
    (hs : x + y + h.toNat = t + q * e.toNat)
    (hs' : z + w + h.toNat = t + q * e'.toNat) : e = e' := by
  cases e <;> cases e' <;> first | rfl | (simp at hs hs'; omega)

/-- A recorded free digit, the target and the input bit determine
the opposite digit and output bit together. -/
theorem free_unique {q t x y z : ℕ} {h e e' : Bool}
    (hy : y < q) (hz : z < q)
    (hs : x + y + h.toNat = t + q * e.toNat)
    (hs' : x + z + h.toNat = t + q * e'.toNat) : y = z ∧ e = e' := by
  cases e <;> cases e' <;> simp at hs hs' ⊢ <;> omega

theorem free_exists {q t x : ℕ} (hx : x < q) (ht : t < q) (h : Bool) :
    ∃ y < q, ∃ e : Bool, x + y + h.toNat = t + q * e.toNat := by
  have hh := bit_bound h
  by_cases H : x + h.toNat ≤ t
  · refine ⟨t - (x + h.toNat), by omega, false, ?_⟩
    simp
    omega
  · refine ⟨t + q - (x + h.toNat), by omega, true, ?_⟩
    simp
    omega

/-- Fixed fillers determine both the low overflow and the full carry. -/
theorem filler_bits_unique {f j x y : ℕ} {d e d' e' : Bool}
    (hf : 2 ≤ f)
    (hs : x + y + d.toNat = j + f * e.toNat)
    (hs' : x + y + d'.toNat = j + f * e'.toNat) : d = d' ∧ e = e' := by
  have hd := bit_bound d
  have hd' := bit_bound d'
  have ee : e = e' := by
    cases e <;> cases e' <;> first | rfl | (simp at hs hs'; omega)
  subst e'
  cases d <;> cases d' <;> simp at hs hs' ⊢ <;> omega

/-- Ordered choices of fillers, including the buffer case. -/
def fillers (f j : ℕ) (d e : Bool) :=
  ((range f ×ˢ range f).filter fun p ↦
    p.1 + p.2 + d.toNat = j + f * e.toNat).card

theorem fillers_eq {f j : ℕ} (hj : j < f) (d e : Bool) :
    fillers f j d e =
      if e then f - j - 1 + d.toNat else j + 1 - d.toNat := by
  let s := j + f * e.toNat
  have hd := bit_bound d
  have H : fillers f j d e =
      #(Ico (s + 1 - (d.toNat + f)) (min f (s + 1 - d.toNat))) := by
    refine card_bij' (fun p _ ↦ p.1) (fun a _ ↦ (a, s - (a + d.toNat))) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product, mem_range] at hp
      simp only [mem_Ico, lt_min_iff]
      unfold s
      omega
    · intro a ha
      simp only [mem_Ico, lt_min_iff] at ha
      simp only [mem_filter, mem_product, mem_range]
      unfold s at ha ⊢
      omega
    · rintro ⟨x, y⟩ hp
      simp only [mem_filter, mem_product, mem_range] at hp
      apply Prod.ext
      · rfl
      · change s - (x + d.toNat) = y
        unfold s
        omega
    · intro a _
      rfl
  rw [H, Nat.card_Ico]
  cases e <;> simp [s] <;> omega

def lower (f j : ℕ) (e : Bool) := if e then f - j - 1 else j

theorem fillers_between {f j : ℕ} (hj : j < f) (d e : Bool) :
    lower f j e ≤ fillers f j d e ∧ fillers f j d e ≤ lower f j e + 1 := by
  rw [fillers_eq hj]
  have hd := bit_bound d
  cases e <;> simp [lower] <;> omega

/-- Sum the separate bounds over all strings of carries. -/
theorem sum_filler_bounds {n f : ℕ} (j : Fin n → ℕ) (hj : ∀ i, j i < f) (a : ℕ) :
    (∑ e : Fin n → Bool, ∏ i, (lower f (j i) (e i) + a)) = (f - 1 + 2*a)^n := by
  rw [← Fintype.prod_sum (fun i b ↦ lower f (j i) b + a)]
  have H (i : Fin n) : (∑ b, (lower f (j i) b + a)) = f - 1 + 2*a := by
    rw [Fintype.sum_bool]
    have hi := hj i
    simp [lower]
    omega
  simp_rw [H]
  simp

/-- The lower and upper product bounds hold for arbitrary dependence
of every low overflow on all n bits. In the manuscript n = 33. -/
theorem filler_sum_between {n f : ℕ} (hf : 0 < f)
    (j : Fin n → ℕ) (hj : ∀ i, j i < f)
    (d : (Fin n → Bool) → Fin n → Bool) :
    (f-1)^n ≤ ∑ e : Fin n → Bool, ∏ i, fillers f (j i) (d e i) (e i) ∧
      (∑ e : Fin n → Bool, ∏ i, fillers f (j i) (d e i) (e i)) ≤ (f+1)^n := by
  have h₀ := sum_filler_bounds j hj 0
  have h₁ := sum_filler_bounds j hj 1
  rw [show f - 1 + 2*1 = f+1 by omega] at h₁
  simp only [Nat.mul_zero, Nat.add_zero] at h₀
  rw [← h₀, ← h₁]
  constructor
  · exact sum_le_sum fun e _ ↦ prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _)
      fun i _ ↦ (fillers_between (hj i) (d e i) (e i)).1
  · exact sum_le_sum fun e _ ↦ prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _)
      fun i _ ↦ (fillers_between (hj i) (d e i) (e i)).2

/-- The set of complete low-part solutions may vary with the prescribed
carry string. Each solution may have a different vector of low overflows. -/
theorem filler_branches {n f a b : ℕ} {α : Type*} (hf : 0 < f)
    (j : Fin n → ℕ) (hj : ∀ i, j i < f) (S : (Fin n → Bool) → Finset α)
    (hs : ∀ e, a ≤ #(S e) ∧ #(S e) ≤ b)
    (d : (Fin n → Bool) → α → Fin n → Bool) :
    let N := ∑ e : Fin n → Bool, ∑ x ∈ S e, ∏ i, fillers f (j i) (d e x i) (e i)
    a * (f-1)^n ≤ N ∧ N ≤ b * (f+1)^n := by
  dsimp only
  have h₀ := sum_filler_bounds j hj 0
  have h₁ := sum_filler_bounds j hj 1
  rw [show f - 1 + 2*1 = f+1 by omega] at h₁
  simp only [Nat.mul_zero, Nat.add_zero] at h₀
  rw [← h₀, ← h₁, mul_sum, mul_sum]
  constructor
  · refine sum_le_sum fun e _ ↦ ?_
    refine (Nat.mul_le_mul_right _ (hs e).1).trans ?_
    rw [← sum_const_nat (s := S e) (f := fun _ ↦ ∏ i, lower f (j i) (e i))
      (fun _ _ ↦ rfl)]
    exact sum_le_sum fun x _ ↦ prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _)
      fun i _ ↦ (fillers_between (hj i) (d e x i) (e i)).1
  · refine sum_le_sum fun e _ ↦ ?_
    refine le_trans ?_ (Nat.mul_le_mul_right _ (hs e).2)
    rw [← sum_const_nat (s := S e) (f := fun _ ↦ ∏ i, (lower f (j i) (e i) + 1))
      (fun _ _ ↦ rfl)]
    exact sum_le_sum fun x _ ↦ prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _)
      fun i _ ↦ (fillers_between (hj i) (d e x i) (e i)).2

end Digit
end Erdos66
