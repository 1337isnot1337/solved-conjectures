import Conjectures.ErdosTuranReflectedPatterns
import Mathlib.Combinatorics.Pigeonhole

/-!
# Fixed radix and reflection centers

Use radix 2^24. The low 19 bits of each digit are available for payloads.
Grouping the high five bits of each digit gives at most 32^h centers.
-/

namespace ErdosTuranReflectedPatterns.Quantitative
open Finset

def radix : ℕ := 16777216
def width : ℕ := 524288

/-- Keep the digits in base m, moving them to positions with radix 2^24. -/
def spread (m x : ℕ) : ℕ :=
  if x = 0 ∨ m ≤ 1 then 0 else x % m + radix * spread m (x / m)
termination_by x
decreasing_by
  apply Nat.div_lt_self <;> omega

@[simp] theorem spread_zero (m : ℕ) : spread m 0 = 0 := by rw [spread]; simp

theorem spread_step {m : ℕ} (hm : 1 < m) (x : ℕ) :
    spread m x = x % m + radix * spread m (x / m) := by
  by_cases h : x = 0
  · simp [h]
  rw [spread]
  simp [h,hm.not_ge]

theorem spread_digit {m : ℕ} (hm : 1 < m) (x d : ℕ) (hd : d < m) :
    spread m (d + m*x) = d + radix * spread m x := by
  rw [spread_step hm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd,
    Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hd,zero_add]

theorem spread_lt {m : ℕ} (hm : 1 < m) (hu : m ≤ radix)
    {h x : ℕ} (hx : x < m^h) : spread m x < radix^h := by
  induction h generalizing x with
  | zero =>
    rw [pow_zero] at hx
    simp [show x = 0 by omega]
  | succ h ih =>
    rw [pow_succ'] at hx
    have t := ih (Nat.div_lt_of_lt_mul hx)
    have d := Nat.mod_lt x (show 0 < m by omega)
    rw [spread_step hm,pow_succ']
    unfold radix at *
    omega

def center : ℕ → ℕ → ℕ
  | 0,_ => 0
  | h+1,c => width-1 + width*(c % 32) + radix * center h (c/32)

theorem center_lt (h c : ℕ) : center h c < radix^h := by
  induction h generalizing c with
  | zero => simp [center]
  | succ h ih =>
    have t := ih (c/32)
    rw [center,pow_succ']
    unfold radix width at *
    omega

/-- Every input has a center about which its reflection is a payload. -/
theorem cover (h : ℕ) {x : ℕ} (hx : x < radix^h) :
    ∃ c < 32^h, ∃ u, center h c = x + spread width u := by
  induction h generalizing x with
  | zero =>
    rw [pow_zero] at hx
    exact ⟨0,by decide,0,by simp [center,show x = 0 by omega]⟩
  | succ h ih =>
    rw [pow_succ'] at hx
    obtain ⟨c,hc,u,eq⟩ := ih (Nat.div_lt_of_lt_mul hx)
    let d := x % radix
    let j := d / width
    let v := width - 1 - (d % width)
    have dv : v < width := by dsimp [v,width]; omega
    have dj : j < 32 := by dsimp [j,d,radix,width]; omega
    refine ⟨j + 32*c,by rw [pow_succ']; omega,v + width*u,?_⟩
    rw [center,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt dj,
      Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt dj,zero_add,eq,
      spread_digit (by decide) u v dv]
    dsimp [v,j,d,width,radix]
    omega

theorem large_fiber {h a : ℕ} {A : Finset ℕ}
    (loc : ∀ x ∈ A, a ≤ x ∧ x < a + radix^h) (size : 2048^h < A.card) :
    ∃ c < radix^h, ∃ W ⊆ A, 64^h < W.card ∧
      ∀ x ∈ W, ∃ u, a + c = x + spread width u := by
  classical
  have section_exists (x : ℕ) : ∃ i, x ∈ A →
      i < 32^h ∧ ∃ u, a + center h i = x + spread width u := by
    by_cases hx : x ∈ A
    · obtain ⟨lo,hi⟩ := loc x hx
      obtain ⟨i,hi,u,he⟩ := cover h (x := x-a) (by omega)
      exact ⟨i,fun _ => ⟨hi,u,by omega⟩⟩
    exact ⟨0,by simp [hx]⟩
  choose f hf using section_exists
  have map : ∀ x ∈ A, f x ∈ range (32^h) := fun x hx => mem_range.mpr (hf x hx).1
  have many : (range (32^h)).card * 64^h < A.card := by
    rw [card_range,← mul_pow]
    exact size
  obtain ⟨i,_,hi⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to map many
  refine ⟨center h i,center_lt h i,_,filter_subset _ _,hi,?_⟩
  intro x hx
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  rw [← h2]
  exact (hf x h1).2

/-- A weighted binomial expansion gives a uniform bound without asymptotics. -/
theorem pascal_bound (h : ℕ) : F (24*h) h ≤ 64^h := by
  let d := 24*h
  have step (i : ℕ) (hi : i ∈ range h) :
      d.choose i * 24^d ≤ (1^i * 24^(d-i) * d.choose i) * 24^h := by
    have ij := mem_range.mp hi
    rw [one_pow,one_mul,mul_comm (24^_),mul_assoc,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have bound : F d h * 24^d ≤ 25^d * 24^h := by
    rw [F,sum_mul,show (25 : ℕ) = 1+24 by decide,add_pow,sum_mul]
    exact (sum_le_sum step).trans (sum_le_sum_of_subset (range_mono (by dsimp [d]; omega)))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 24^d by positivity)
  refine bound.trans ?_
  dsimp [d]
  rw [pow_mul,pow_mul,← mul_pow,← mul_pow]
  exact Nat.pow_le_pow_left (by decide +kernel : (25 : ℕ)^24 * 24 ≤ 64 * 24^24) h

end ErdosTuranReflectedPatterns.Quantitative
