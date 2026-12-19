import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Basic.Real.Basic

set_option linter.unusedSectionVars false

namespace DobbertinExcludeMultiplicities

open Finset

section Trace

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

/-- The absolute trace `x + x^2 + ... + x^(2^(n-1))`, an element of `K`. -/
def T (n : ℕ) (x : K) : K := ∑ i ∈ range n, x ^ 2 ^ i

theorem T_add (n : ℕ) (x y : K) : T n (x + y) = T n x + T n y := by
  simp [T, add_pow_char_pow, sum_add_distrib]

theorem T_sq_eq {n : ℕ} (hq : Fintype.card K = 2 ^ n) (x : K) : T n x ^ 2 = T n x := by
  unfold T
  rw [sum_pow_char]
  have h1 := sum_range_succ (fun i => x ^ 2 ^ i) n
  have h2 := sum_range_succ' (fun i => x ^ 2 ^ i) n
  have hx : x ^ 2 ^ n = x := by rw [← hq]; exact FiniteField.pow_card x
  simp only [pow_zero, pow_one, hx] at h1 h2
  have : ∑ i ∈ range n, (x ^ 2 ^ i) ^ 2 = ∑ i ∈ range n, x ^ 2 ^ (i + 1) := by
    refine sum_congr rfl fun i _ => ?_
    rw [← pow_mul, pow_succ]
  rw [this]
  exact add_right_cancel (h2.symm.trans h1)

theorem T_eq_zero_or_one {n : ℕ} (hq : Fintype.card K = 2 ^ n) (x : K) :
    T n x = 0 ∨ T n x = 1 := by
  have h := T_sq_eq hq x
  have : T n x * (T n x - 1) = 0 := by rw [mul_sub, mul_one, ← sq, h, sub_self]
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

theorem T_sq_arg {n : ℕ} (hq : Fintype.card K = 2 ^ n) (x : K) : T n (x ^ 2) = T n x := by
  have : T n (x ^ 2) = T n x ^ 2 := by
    unfold T; rw [sum_pow_char]
    refine sum_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [this, T_sq_eq hq]

theorem T_ne_zero {n : ℕ} (hn : 1 ≤ n) (hq : Fintype.card K = 2 ^ n) : ∃ x : K, T n x ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  set P : Polynomial K := ∑ i ∈ range n, Polynomial.X ^ 2 ^ i with hP
  have heval : ∀ x : K, P.eval x = 0 := by
    intro x; rw [hP, Polynomial.eval_finsetSum]; simpa [T] using hall x
  have hdeg : P.natDegree ≤ 2 ^ (n - 1) := by
    rw [hP]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    rw [Polynomial.natDegree_X_pow]
    exact Nat.pow_le_pow_right (by norm_num) (by simp at hi; omega)
  have hlt : P.natDegree < Fintype.card K := by
    rw [hq]
    refine lt_of_le_of_lt hdeg (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hP0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (f := id) Function.injective_id heval hlt
  have hc : P.coeff (2 ^ (n - 1)) = 1 := by
    rw [hP, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow]
    rw [sum_eq_single (n - 1)]
    · simp
    · intro b hb hne
      have : 2 ^ (n - 1) ≠ 2 ^ b := fun h =>
        hne (Nat.pow_right_injective (le_refl 2) h).symm
      simp [this]
    · intro h; simp at h; omega
  rw [hP0] at hc; simp at hc

/-- The canonical additive character `x ↦ (-1)^Tr(x)` with values in `ℤ`. -/
def psi (n : ℕ) (hq : Fintype.card K = 2 ^ n) : AddChar K ℤ where
  toFun x := if T n x = 0 then 1 else -1
  map_zero_eq_one' := by simp [T]
  map_add_eq_mul' x y := by
    rw [T_add]
    rcases T_eq_zero_or_one hq x with hx | hx <;> rcases T_eq_zero_or_one hq y with hy | hy <;>
      simp [hx, hy, CharTwo.add_self_eq_zero]

end Trace

section Char

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
variable {n : ℕ} (hq : Fintype.card K = 2 ^ n)

theorem two_eq : (2 : K) = 0 := CharTwo.two_eq_zero

theorem psi_apply (x : K) : psi n hq x = if T n x = 0 then 1 else -1 := rfl

theorem psi_sq (x : K) : psi n hq (x ^ 2) = psi n hq x := by
  simp [psi_apply, T_sq_arg hq]

theorem sum_psi_mul (hn : 1 ≤ n) (c : K) :
    ∑ x, psi n hq (c * x) = if c = 0 then (Fintype.card K : ℤ) else 0 := by
  split_ifs with hc
  · simp [hc]
  · obtain ⟨x0, hx0⟩ := T_ne_zero hn hq
    have hT : T n x0 = 1 := (T_eq_zero_or_one hq x0).resolve_left hx0
    have hcy : c * (x0 / c) = x0 := mul_div_cancel₀ x0 hc
    have hshift : ∑ x, psi n hq (c * (x + x0 / c)) = ∑ x, psi n hq (c * x) :=
      Fintype.sum_equiv (Equiv.addRight (x0 / c)) _ _ (fun x => rfl)
    have hneg : ∀ x, psi n hq (c * (x + x0 / c)) = - psi n hq (c * x) := by
      intro x
      rw [mul_add, hcy, AddChar.map_add_eq_mul, psi_apply hq x0]
      simp [hT]
    simp only [hneg, sum_neg_distrib] at hshift
    linarith

theorem sum_psi_mul' (hn : 1 ≤ n) (c : K) :
    ∑ x, psi n hq (x * c) = if c = 0 then (Fintype.card K : ℤ) else 0 := by
  simp_rw [mul_comm _ c]; exact sum_psi_mul hq hn c

theorem sum_psi_erase (hn : 1 ≤ n) (c : K) :
    ∑ x ∈ univ.erase 0, psi n hq (c * x) = (if c = 0 then (Fintype.card K : ℤ) else 0) - 1 := by
  rw [sum_erase_eq_sub (mem_univ _), sum_psi_mul hq hn]; simp

/-- Counting via characters: `q * #{x | g x = 0} = ∑_x ∑_b ψ(b g(x))`. -/
theorem card_mul_eq_sum_psi (hn : 1 ≤ n) {α : Type*} [Fintype α] (g : α → K) :
    (Fintype.card K : ℤ) * ∑ x, (if g x = 0 then (1 : ℤ) else 0) =
      ∑ x, ∑ b, psi n hq (b * g x) := by
  rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
  rw [sum_psi_mul' hq hn]; split_ifs <;> simp

end Char

/-! ## APN maps and the Sidon property -/

section APN

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

/-- `f` is almost perfect nonlinear: each derivative equation has at most two solutions. -/
def IsAPN (f : K → K) : Prop :=
  ∀ h : K, h ≠ 0 → ∀ c : K, (univ.filter fun x => f (x + h) + f x = c).card ≤ 2

theorem eq_of_add_eq_zero' {x y : K} (h : x + y = 0) : x = y := by
  linear_combination h + (-y) * (two_eq : (2 : K) = 0)

theorem add_eq_zero_iff' {x y : K} : x + y = 0 ↔ x = y :=
  ⟨eq_of_add_eq_zero', fun h => by rw [h]; exact CharTwo.add_self_eq_zero y⟩

theorem not_three_le_of_APN {f : K → K} (hf : IsAPN f) {h c x y z : K} (hh : h ≠ 0)
    (hx : f (x + h) + f x = c) (hy : f (y + h) + f y = c) (hz : f (z + h) + f z = c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  have hsub : ({x, y, z} : Finset K) ⊆ univ.filter fun w => f (w + h) + f w = c := by
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp [*]
  have h3 : ({x, y, z} : Finset K).card = 3 := by
    rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
  have := card_le_card hsub
  have := hf h hh c
  omega

/-- APN maps have the binary Sidon property on their graph. -/
theorem quad_of_APN {f : K → K} (hf : IsAPN f) {x1 x2 x3 x4 : K}
    (hs : x1 + x2 + x3 + x4 = 0) (hF : f x1 + f x2 + f x3 + f x4 = 0) :
    (x1 = x2 ∧ x3 = x4) ∨ (x1 = x3 ∧ x2 = x4) ∨ (x1 = x4 ∧ x2 = x3) := by
  have two : (2 : K) = 0 := two_eq
  by_cases hh : x1 + x2 = 0
  · left
    refine ⟨eq_of_add_eq_zero' hh, eq_of_add_eq_zero' ?_⟩
    linear_combination hs - hh
  · set h := x1 + x2 with hhdef
    have e2 : x2 = x1 + h := by linear_combination (-x1) * two
    have e4 : x4 = x3 + h := by linear_combination hs + (-x3 - x1 - x2) * two
    have hc1 : f (x1 + h) + f x1 = f x1 + f x2 := by rw [← e2]; ring
    have hc2 : f (x1 + h + h) + f (x1 + h) = f x1 + f x2 := by
      rw [show x1 + h + h = x1 by linear_combination h * two, ← e2, add_comm]
    have hc3 : f (x3 + h) + f x3 = f x1 + f x2 := by
      rw [← e4]; linear_combination hF + (- f x1 - f x2) * two
    have hne : x1 ≠ x1 + h := by
      intro e; apply hh; linear_combination -e
    by_cases h31 : x3 = x1
    · right; left; refine ⟨h31.symm, ?_⟩
      rw [e2, e4, h31]
    · by_cases h32 : x3 = x1 + h
      · right; right; refine ⟨?_, by rw [e2, h32]⟩
        rw [e4, h32]; linear_combination (-h) * two
      · exact (not_three_le_of_APN hf hh hc1 hc2 hc3 hne (Ne.symm h31) (Ne.symm h32)).elim

end APN

/-! ## Counting helpers -/

section Helpers

theorem sum_eq_and {α : Type*} [Fintype α] [DecidableEq α] (a : α) (Q : α → Prop)
    [DecidablePred Q] : ∑ w, (if a = w ∧ Q w then (1 : ℤ) else 0) = if Q a then 1 else 0 := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem sum_split_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K] (g : K → ℤ) (c : ℤ)
    (hg : ∀ x, x ≠ 0 → g x = c) : ∑ x, g x = g 0 + (Fintype.card K - 1) * c := by
  rw [← add_sum_erase _ _ (mem_univ (0 : K))]
  congr 1
  rw [sum_congr rfl fun x hx => hg x (ne_of_mem_erase hx), sum_const, card_erase_of_mem (mem_univ _),
    card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos]
  simp

theorem sum_scale3 {K : Type*} [Field K] [Fintype K] (c : K) (hc : c ≠ 0) (φ : K → K → K → ℤ) :
    ∑ x, ∑ y, ∑ w, φ (c * x) (c * y) (c * w) = ∑ x, ∑ y, ∑ w, φ x y w := by
  rw [Fintype.sum_equiv (Equiv.mulLeft₀ c hc) (fun x => ∑ y, ∑ w, φ (c * x) (c * y) (c * w))
    (fun x => ∑ y, ∑ w, φ x (c * y) (c * w)) (fun x => rfl)]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_equiv (Equiv.mulLeft₀ c hc) (fun y => ∑ w, φ x (c * y) (c * w))
    (fun y => ∑ w, φ x y (c * w)) (fun y => rfl)]
  refine sum_congr rfl fun y _ => ?_
  exact Fintype.sum_equiv (Equiv.mulLeft₀ c hc) _ _ (fun w => rfl)

end Helpers

/-! ## Representation counts and the character identities -/

section Moments

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

/-- Ordered representation count `C(a,b)`: triples `(x,y,z)`, repetitions allowed, with
`x+y+z = a` and `f x + f y + f z = b`. -/
def Cnt (f : K → K) (a b : K) : ℤ :=
  ∑ x, ∑ y, ∑ z, if x + y + z = a ∧ f x + f y + f z = b then 1 else 0

/-- Fourth-moment count with output multipliers `s1, ..., s4`. -/
def M4 (f : K → K) (s1 s2 s3 s4 : K) : ℤ :=
  ∑ p : K × K × K × K, if p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0 ∧
    s1 * f p.1 + s2 * f p.2.1 + s3 * f p.2.2.1 + s4 * f p.2.2.2 = 0 then 1 else 0

/-- Second-moment count with output multipliers `s1, s2`. -/
def M2 (f : K → K) (s1 s2 : K) : ℤ :=
  ∑ p : K × K, if p.1 + p.2 = 0 ∧ s1 * f p.1 + s2 * f p.2 = 0 then 1 else 0

variable {n : ℕ} (hq : Fintype.card K = 2 ^ n) (f : K → K)

/-- Walsh-type sum `∑_x ψ(a x + c f(x))`. -/
def W (a c : K) : ℤ := ∑ x, psi n hq (a * x + c * f x)

theorem W4_expand (a b s1 s2 s3 s4 : K) :
    W hq f a (b * s4) * W hq f a (b * s3) * W hq f a (b * s2) * W hq f a (b * s1) =
      ∑ p : K × K × K × K, psi n hq ((p.1 + p.2.1 + p.2.2.1 + p.2.2.2) * a) *
        psi n hq ((s1 * f p.1 + s2 * f p.2.1 + s3 * f p.2.2.1 + s4 * f p.2.2.2) * b) := by
  simp only [W, Fintype.sum_prod_type, sum_mul, mul_sum]
  refine sum_congr rfl fun x1 _ => sum_congr rfl fun x2 _ => sum_congr rfl fun x3 _ =>
    sum_congr rfl fun x4 _ => ?_
  simp only [← AddChar.map_add_eq_mul]
  congr 1; ring

theorem W2_expand (a b s1 s2 : K) :
    W hq f a (b * s2) * W hq f a (b * s1) =
      ∑ p : K × K, psi n hq ((p.1 + p.2) * a) * psi n hq ((s1 * f p.1 + s2 * f p.2) * b) := by
  simp only [W, Fintype.sum_prod_type, sum_mul, mul_sum]
  refine sum_congr rfl fun x1 _ => sum_congr rfl fun x2 _ => ?_
  simp only [← AddChar.map_add_eq_mul]
  congr 1; ring

theorem Z4_eq : ∑ p : K × K × K × K,
    (if p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0 then (1 : ℤ) else 0) = (Fintype.card K : ℤ) ^ 3 := by
  simp only [Fintype.sum_prod_type]
  have : ∀ x1 x2 x3 x4 : K, (x1 + x2 + x3 + x4 = 0) ↔ (x1 + x2 + x3 = x4) :=
    fun _ _ _ _ => add_eq_zero_iff'
  simp only [this, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ]
  simp; ring

theorem Z2_eq : ∑ p : K × K, (if p.1 + p.2 = 0 then (1 : ℤ) else 0) = (Fintype.card K : ℤ) := by
  simp only [Fintype.sum_prod_type]
  have : ∀ x1 x2 : K, (x1 + x2 = 0) ↔ (x1 = x2) := fun _ _ => add_eq_zero_iff'
  simp only [this, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ]
  simp

theorem sum_W4 (hn : 1 ≤ n) (s1 s2 s3 s4 : K) :
    ∑ a, ∑ b ∈ univ.erase 0,
      W hq f a (b * s1) * W hq f a (b * s2) * W hq f a (b * s3) * W hq f a (b * s4) =
      (Fintype.card K : ℤ) * ((Fintype.card K : ℤ) * M4 f s1 s2 s3 s4 -
        (Fintype.card K : ℤ) ^ 3) := by
  have hr : ∀ a b, W hq f a (b * s1) * W hq f a (b * s2) * W hq f a (b * s3) *
      W hq f a (b * s4) = W hq f a (b * s4) * W hq f a (b * s3) * W hq f a (b * s2) *
      W hq f a (b * s1) := fun _ _ => by ring
  simp only [hr, W4_expand]
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
  simp only [← sum_mul_sum, sum_psi_mul hq hn, sum_psi_erase hq hn]
  have hM : (Fintype.card K : ℤ) * ((Fintype.card K : ℤ) * M4 f s1 s2 s3 s4 -
      (Fintype.card K : ℤ) ^ 3) = ∑ p : K × K × K × K, (Fintype.card K : ℤ) *
      ((Fintype.card K : ℤ) * (if p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0 ∧
        s1 * f p.1 + s2 * f p.2.1 + s3 * f p.2.2.1 + s4 * f p.2.2.2 = 0 then 1 else 0) -
        (if p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0 then 1 else 0)) := by
    rw [M4, ← Z4_eq, mul_sum, ← sum_sub_distrib, mul_sum]
  rw [hM]
  refine sum_congr rfl fun p _ => ?_
  split_ifs <;> simp_all

theorem sum_W2 (hn : 1 ≤ n) (s1 s2 : K) :
    ∑ a, ∑ b ∈ univ.erase 0, W hq f a (b * s1) * W hq f a (b * s2) =
      (Fintype.card K : ℤ) * ((Fintype.card K : ℤ) * M2 f s1 s2 - (Fintype.card K : ℤ)) := by
  have hr : ∀ a b, W hq f a (b * s1) * W hq f a (b * s2) =
      W hq f a (b * s2) * W hq f a (b * s1) := fun _ _ => by ring
  simp only [hr, W2_expand]
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
  simp only [← sum_mul_sum, sum_psi_mul hq hn, sum_psi_erase hq hn]
  have hM : (Fintype.card K : ℤ) * ((Fintype.card K : ℤ) * M2 f s1 s2 -
      (Fintype.card K : ℤ)) = ∑ p : K × K, (Fintype.card K : ℤ) *
      ((Fintype.card K : ℤ) * (if p.1 + p.2 = 0 ∧ s1 * f p.1 + s2 * f p.2 = 0 then 1 else 0) -
        (if p.1 + p.2 = 0 then 1 else 0)) := by
    have h2 := (Z2_eq (K := K)).symm
    conv_lhs => rw [M2]; arg 2; arg 2; rw [h2]
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
  rw [hM]
  refine sum_congr rfl fun p _ => ?_
  split_ifs <;> simp_all

end Moments

/-! ## Evaluating the counts for a power map -/

section Counts

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

theorem sq_injective : Function.Injective (fun x : K => x ^ 2) := by
  intro x y hxy
  simp only at hxy
  have : (x + y) ^ 2 = 0 := by
    rw [add_pow_char, hxy, CharTwo.add_self_eq_zero]
  exact add_eq_zero_iff'.mp (pow_eq_zero_iff (by norm_num) |>.mp this)

/-- Squaring as a bijection of `K`. -/
noncomputable def sqEquiv : K ≃ K :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (sq_injective (K := K)))

theorem sqEquiv_apply (x : K) : sqEquiv x = x ^ 2 := rfl

theorem M4_scale (f : K → K) {c : K} (hc : c ≠ 0) (s1 s2 s3 s4 : K) :
    M4 f (c * s1) (c * s2) (c * s3) (c * s4) = M4 f s1 s2 s3 s4 := by
  have : ∀ A B C D : K, c * s1 * A + c * s2 * B + c * s3 * C + c * s4 * D = 0 ↔
      s1 * A + s2 * B + s3 * C + s4 * D = 0 := by
    intro A B C D
    rw [show c * s1 * A + c * s2 * B + c * s3 * C + c * s4 * D =
      c * (s1 * A + s2 * B + s3 * C + s4 * D) by ring]
    exact mul_eq_zero.trans (or_iff_right hc)
  simp only [M4, this]

theorem M4_frob (f : K → K) (hsq : ∀ x, f (x ^ 2) = f x ^ 2) (s1 s2 s3 s4 : K) :
    M4 f (s1 ^ 2) (s2 ^ 2) (s3 ^ 2) (s4 ^ 2) = M4 f s1 s2 s3 s4 := by
  have two : (2 : K) = 0 := two_eq
  symm
  refine Fintype.sum_equiv ((sqEquiv (K := K)).prodCongr ((sqEquiv (K := K)).prodCongr
    ((sqEquiv (K := K)).prodCongr (sqEquiv (K := K))))) _ _ (fun p => ?_)
  simp only [Equiv.prodCongr_apply, Prod.map, sqEquiv_apply, hsq]
  have e1 : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 =
      (p.1 + p.2.1 + p.2.2.1 + p.2.2.2) ^ 2 := by
    linear_combination (-(p.1 * p.2.1 + p.1 * p.2.2.1 + p.1 * p.2.2.2 + p.2.1 * p.2.2.1 +
      p.2.1 * p.2.2.2 + p.2.2.1 * p.2.2.2)) * two
  set A := s1 * f p.1; set B := s2 * f p.2.1; set C := s3 * f p.2.2.1; set D := s4 * f p.2.2.2
  have e2 : s1 ^ 2 * f p.1 ^ 2 + s2 ^ 2 * f p.2.1 ^ 2 + s3 ^ 2 * f p.2.2.1 ^ 2 +
      s4 ^ 2 * f p.2.2.2 ^ 2 = (A + B + C + D) ^ 2 := by
    simp only [A, B, C, D]
    linear_combination (-(A * B + A * C + A * D + B * C + B * D + C * D)) * two
  rw [e1, e2]
  simp only [pow_eq_zero_iff two_ne_zero]

variable (d : ℕ)

theorem pow_mul_pow' (x y : K) : (x * y) ^ d = x ^ d * y ^ d := mul_pow x y d

theorem Cnt_scale {c : K} (hc : c ≠ 0) (a b : K) :
    Cnt (fun x : K => x ^ d) (c * a) (c ^ d * b) = Cnt (fun x : K => x ^ d) a b := by
  have hcd : c ^ d ≠ 0 := pow_ne_zero _ hc
  unfold Cnt
  rw [← sum_scale3 c hc]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  have h1 : c * x + c * y + c * z = c * a ↔ x + y + z = a := by
    rw [show c * x + c * y + c * z = c * (x + y + z) by ring]
    exact mul_right_inj' hc
  have h2 : (c * x) ^ d + (c * y) ^ d + (c * z) ^ d = c ^ d * b ↔ x ^ d + y ^ d + z ^ d = b := by
    rw [show (c * x) ^ d + (c * y) ^ d + (c * z) ^ d = c ^ d * (x ^ d + y ^ d + z ^ d) by
      simp only [mul_pow]; ring]
    exact mul_right_inj' hcd
  simp only [h1, h2]

variable {d}

theorem Cnt00 {f : K → K} (hf : IsAPN f) (hf0 : f 0 = 0) :
    Cnt f 0 0 = 3 * (Fintype.card K : ℤ) - 2 := by
  have two : (2 : K) = 0 := two_eq
  unfold Cnt
  have hw : ∀ x y w : K, (x + y + w = 0 ∧ f x + f y + f w = 0) ↔
      (x + y = w ∧ f x + f y + f w = 0) := by
    intro x y w; rw [add_eq_zero_iff']
  simp only [hw, sum_eq_and]
  have hc : ∀ x y : K, (f x + f y + f (x + y) = 0) ↔ (x = 0 ∨ y = 0 ∨ x = y) := by
    intro x y
    constructor
    · intro h
      have := quad_of_APN hf (x1 := x) (x2 := y) (x3 := x + y) (x4 := 0)
        (by linear_combination (x + y) * two) (by rw [hf0, add_zero, h])
      rcases this with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl h2)
      · exact Or.inl h1
    · rintro (rfl | rfl | rfl)
      · simp [hf0, CharTwo.add_self_eq_zero]
      · simp [hf0, CharTwo.add_self_eq_zero]
      · simp [hf0, CharTwo.add_self_eq_zero]
  simp only [hc]
  rw [sum_split_zero _ 2]
  · simp; ring
  · intro x hx
    rw [sum_boole]
    have : (univ.filter fun y : K => x = 0 ∨ y = 0 ∨ x = y) = {0, x} := by
      ext y; simp [hx, eq_comm]
    rw [this, card_pair (Ne.symm hx)]; simp

theorem M4_1111 {f : K → K} (hf : IsAPN f) :
    M4 f 1 1 1 1 = (Fintype.card K : ℤ) * (3 * (Fintype.card K : ℤ) - 2) := by
  have two : (2 : K) = 0 := two_eq
  unfold M4
  simp only [Fintype.sum_prod_type, one_mul]
  have hw : ∀ x1 x2 x3 x4 : K, (x1 + x2 + x3 + x4 = 0 ∧ f x1 + f x2 + f x3 + f x4 = 0) ↔
      (x1 + x2 + x3 = x4 ∧ f x1 + f x2 + f x3 + f x4 = 0) := by
    intro _ _ _ _; rw [add_eq_zero_iff']
  simp only [hw, sum_eq_and]
  have hc : ∀ x y z : K, (f x + f y + f z + f (x + y + z) = 0) ↔ (x = y ∨ x = z ∨ y = z) := by
    intro x y z
    constructor
    · intro h
      have := quad_of_APN hf (x1 := x) (x2 := y) (x3 := z) (x4 := x + y + z)
        (by linear_combination (x + y + z) * two) h
      rcases this with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    · rintro (rfl | rfl | rfl)
      · rw [CharTwo.add_self_eq_zero, zero_add, CharTwo.add_self_eq_zero, zero_add,
          CharTwo.add_self_eq_zero]
      · rw [show x + y + x = y by linear_combination x * two]
        linear_combination (f x + f y) * two
      · rw [show x + y + y = x by linear_combination y * two]
        linear_combination (f x + f y) * two
  simp only [hc]
  have inner : ∀ x : K, ∑ y : K, ∑ z : K, (if x = y ∨ x = z ∨ y = z then (1 : ℤ) else 0) =
      3 * (Fintype.card K : ℤ) - 2 := by
    intro x
    rw [← add_sum_erase _ _ (mem_univ x)]
    have hy : ∀ y ∈ univ.erase x,
        ∑ z : K, (if x = y ∨ x = z ∨ y = z then (1 : ℤ) else 0) = 2 := by
      intro y hy
      rw [sum_boole]
      have hyx := ne_of_mem_erase hy
      have : (univ.filter fun z : K => x = y ∨ x = z ∨ y = z) = {x, y} := by
        ext z; simp [Ne.symm hyx, eq_comm]
      rw [this, card_pair (Ne.symm hyx)]; simp
    rw [sum_congr rfl hy]
    simp [card_erase_of_mem, Nat.cast_sub Fintype.card_pos]
    ring
  simp only [inner, sum_const, card_univ, nsmul_eq_mul]

theorem sum_comm4 (g : K → K → K → K → ℤ) :
    ∑ a, ∑ b, ∑ c, ∑ e, g a b c e = ∑ e, ∑ a, ∑ b, ∑ c, g a b c e := by
  calc ∑ a, ∑ b, ∑ c, ∑ e, g a b c e = ∑ a, ∑ b, ∑ e, ∑ c, g a b c e :=
        sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm
    _ = ∑ a, ∑ e, ∑ b, ∑ c, g a b c e := sum_congr rfl fun a _ => sum_comm
    _ = ∑ e, ∑ a, ∑ b, ∑ c, g a b c e := sum_comm

theorem M4_111t (hd : 0 < d) (t : K) :
    M4 (fun x : K => x ^ d) 1 1 1 t = Cnt (fun x : K => x ^ d) 0 0 +
      ((Fintype.card K : ℤ) - 1) * Cnt (fun x : K => x ^ d) 1 t := by
  unfold M4
  simp only [Fintype.sum_prod_type, one_mul]
  rw [sum_comm4]
  have hc : ∀ x4 : K, ∑ x1 : K, ∑ x2 : K, ∑ x3 : K,
      (if x1 + x2 + x3 + x4 = 0 ∧ x1 ^ d + x2 ^ d + x3 ^ d + t * x4 ^ d = 0 then (1 : ℤ) else 0)
      = Cnt (fun x : K => x ^ d) x4 (x4 ^ d * t) := by
    intro x4
    unfold Cnt
    refine sum_congr rfl fun x1 _ => sum_congr rfl fun x2 _ => sum_congr rfl fun x3 _ => ?_
    simp only [add_eq_zero_iff', mul_comm t]
  simp only [hc]
  rw [sum_split_zero _ (Cnt (fun x : K => x ^ d) 1 t)]
  · simp [zero_pow hd.ne']
  · intro x hx
    have := Cnt_scale d hx 1 t
    rwa [mul_one] at this

theorem M2_same (f : K → K) (s : K) : M2 f s s = (Fintype.card K : ℤ) := by
  unfold M2
  simp only [Fintype.sum_prod_type]
  have : ∀ x y : K, (x + y = 0 ∧ s * f x + s * f y = 0) ↔ (x = y ∧ s * f x + s * f y = 0) :=
    fun x y => by rw [add_eq_zero_iff']
  simp only [this, sum_eq_and, CharTwo.add_self_eq_zero]
  simp

theorem M2_diff (f : K → K) (hf0 : ∀ x, f x = 0 ↔ x = 0) {s1 s2 : K} (hs : s1 ≠ s2) :
    M2 f s1 s2 = 1 := by
  unfold M2
  simp only [Fintype.sum_prod_type]
  have : ∀ x y : K, (x + y = 0 ∧ s1 * f x + s2 * f y = 0) ↔ (x = y ∧ s1 * f x + s2 * f y = 0) :=
    fun x y => by rw [add_eq_zero_iff']
  simp only [this, sum_eq_and]
  have h2 : ∀ x : K, (s1 * f x + s2 * f x = 0) ↔ x = 0 := by
    intro x
    rw [← add_mul, mul_eq_zero, hf0]
    constructor
    · rintro (h | h)
      · exact absurd (add_eq_zero_iff'.mp h) hs
      · exact h
    · exact Or.inr
  simp only [h2, sum_ite_eq', mem_univ, ite_true]

end Counts

/-! ## The two-square certificate -/

section Certificate

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
variable {n : ℕ} {d : ℕ}

theorem pow_d_eq_zero (hd : 0 < d) (x : K) : x ^ d = 0 ↔ x = 0 :=
  pow_eq_zero_iff hd.ne'

/-- **Directed mixed-moment bound** (ALL-POWERS.md, Section 2): for every APN power map and
every `t ∉ {0, 1}`, `44 C(1,t) ≥ 3q - 88`. -/
theorem moment_bound (hq : Fintype.card K = 2 ^ n) (hn : 1 ≤ n) (hd : 0 < d) (hf : IsAPN (fun x : K => x ^ d)) {t : K}
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    3 * (Fintype.card K : ℤ) - 88 ≤ 44 * Cnt (fun x : K => x ^ d) 1 t := by
  set F : K → K := fun x => x ^ d with hF
  set q : ℤ := (Fintype.card K : ℤ) with hqdef
  have two : (2 : K) = 0 := two_eq
  have hsq : ∀ x : K, F (x ^ 2) = F x ^ 2 := fun x => by simp only [hF]; ring
  have hF0 : ∀ x : K, F x = 0 ↔ x = 0 := pow_d_eq_zero hd
  have ht2 : t ^ 2 ≠ 1 := by
    intro h; apply ht1
    have : (t + 1) ^ 2 = 0 := by linear_combination h + (t + 1) * two
    exact add_eq_zero_iff'.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  have htt : t ≠ t ^ 2 := by
    intro h; apply ht1
    have : t * (t - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h0 | h1
    · exact absurd h0 ht0
    · exact sub_eq_zero.mp h1
  -- the sum of squares
  let U1 : K → K → ℤ := fun a b => 2 * W hq F a (b * 1) ^ 2 - 2 * q +
    W hq F a (b * 1) * W hq F a (b * t) + W hq F a (b * 1) * W hq F a (b * t ^ 2)
  let U2 : K → K → ℤ := fun a b => -2 * W hq F a (b * 1) ^ 2 + 3 * W hq F a (b * t) ^ 2 - q +
    2 * W hq F a (b * t) * W hq F a (b * t ^ 2)
  have hnn : 0 ≤ ∑ a, ∑ b ∈ univ.erase 0, (4 * U1 a b ^ 2 + U2 a b ^ 2) :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => by positivity
  set A1 := W hq F
  have hexp : ∀ a b, 4 * U1 a b ^ 2 + U2 a b ^ 2 =
      20 * (A1 a (b * 1) * A1 a (b * 1) * A1 a (b * 1) * A1 a (b * 1)) +
      9 * (A1 a (b * t) * A1 a (b * t) * A1 a (b * t) * A1 a (b * t)) -
      8 * (A1 a (b * 1) * A1 a (b * 1) * A1 a (b * t) * A1 a (b * t)) +
      4 * (A1 a (b * 1) * A1 a (b * 1) * A1 a (b * t ^ 2) * A1 a (b * t ^ 2)) +
      4 * (A1 a (b * t) * A1 a (b * t) * A1 a (b * t ^ 2) * A1 a (b * t ^ 2)) +
      16 * (A1 a (b * 1) * A1 a (b * 1) * A1 a (b * 1) * A1 a (b * t)) +
      16 * (A1 a (b * 1) * A1 a (b * 1) * A1 a (b * 1) * A1 a (b * t ^ 2)) +
      12 * (A1 a (b * t) * A1 a (b * t) * A1 a (b * t) * A1 a (b * t ^ 2)) -
      28 * q * (A1 a (b * 1) * A1 a (b * 1)) - 6 * q * (A1 a (b * t) * A1 a (b * t)) -
      16 * q * (A1 a (b * 1) * A1 a (b * t)) - 16 * q * (A1 a (b * 1) * A1 a (b * t ^ 2)) -
      4 * q * (A1 a (b * t) * A1 a (b * t ^ 2)) + 17 * q ^ 2 := by
    intro a b; simp only [U1, U2]; ring
  simp only [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum] at hnn
  simp only [A1, sum_W4 hq F hn, sum_W2 hq F hn] at hnn
  -- evaluate the counts
  have e1 : M4 F t t t t = M4 F 1 1 1 1 := by
    have := M4_scale F ht0 1 1 1 1; simpa using this
  have e2 : M4 F 1 1 (t ^ 2) (t ^ 2) = M4 F 1 1 t t := by
    have := M4_frob F hsq 1 1 t t; simpa using this
  have e3 : M4 F t t (t ^ 2) (t ^ 2) = M4 F 1 1 t t := by
    have := M4_scale F ht0 1 1 t t; simpa [sq] using this
  have e4 : M4 F 1 1 1 (t ^ 2) = M4 F 1 1 1 t := by
    have := M4_frob F hsq 1 1 1 t; simpa using this
  have e5 : M4 F t t t (t ^ 2) = M4 F 1 1 1 t := by
    have := M4_scale F ht0 1 1 1 t; simpa [sq] using this
  rw [e1, e2, e3, e4, e5, M4_1111 hf, M4_111t hd, Cnt00 hf (by simp [hF, zero_pow hd.ne']),
    M2_same, M2_same, M2_diff F hF0 (Ne.symm ht1), M2_diff F hF0 (Ne.symm ht2),
    M2_diff F hF0 htt] at hnn
  simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul] at hnn
  rw [Nat.cast_sub Fintype.card_pos] at hnn
  push_cast at hnn
  rw [← hqdef] at hnn
  have hq1 : (2 : ℤ) ≤ q := by
    rw [hqdef, hq]; push_cast
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have key : 0 ≤ q ^ 2 * (q - 1) * (41 * q + 44 * (Cnt F 1 t - q + 2)) := by
    linear_combination hnn
  have hpos : 0 < q ^ 2 * (q - 1) := mul_pos (by positivity) (by linarith)
  have := nonneg_of_mul_nonneg_right key hpos
  linarith

end Certificate

/-! ## The kernel of the power map -/

section Kernel

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
variable {d : ℕ}

/-- The kernel `{x | x^d = 1}` of the power map on `Kˣ`. -/
def Gk (d : ℕ) : Finset K := univ.filter fun x : K => x ^ d = 1

theorem mem_Gk {x : K} : x ∈ (Gk d : Finset K) ↔ x ^ d = 1 := by simp [Gk]

theorem one_mem_Gk : (1 : K) ∈ (Gk d : Finset K) := by simp [Gk]

theorem ne_zero_of_mem_Gk (hd : 0 < d) {x : K} (hx : x ∈ (Gk d : Finset K)) : x ≠ 0 := by
  rintro rfl; simp [Gk, zero_pow hd.ne'] at hx

theorem card_filter_pow_le {k : ℕ} (hk : 0 < k) (a : K) :
    (univ.filter fun x : K => x ^ k = a).card ≤ k := by
  classical
  calc (univ.filter fun x : K => x ^ k = a).card ≤ (Polynomial.nthRoots k a).toFinset.card := by
        refine card_le_card fun x hx => ?_
        simp only [mem_filter, mem_univ, true_and] at hx
        rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hk]; exact hx
    _ ≤ Multiset.card (Polynomial.nthRoots k a) := Multiset.toFinset_card_le _
    _ ≤ k := Polynomial.card_nthRoots k a

theorem kernel_root (hd : 0 < d) {g : K} (hg : g ^ d = 1) (hg1 : g ≠ 1) :
    ((g + 1)⁻¹ + 1) ^ d + ((g + 1)⁻¹) ^ d = 0 ∧ (g + 1)⁻¹ ≠ 0 ∧ (g + 1)⁻¹ ≠ 1 := by
  have two : (2 : K) = 0 := two_eq
  have hg0 : g + 1 ≠ 0 := fun h => hg1 (add_eq_zero_iff'.mp h)
  have hx : (g + 1)⁻¹ + 1 = g * (g + 1)⁻¹ := by
    have : (g + 1)⁻¹ * (g + 1) = 1 := inv_mul_cancel₀ hg0
    linear_combination (-1 : K) * this + (g + 1)⁻¹ * two
  refine ⟨?_, inv_ne_zero hg0, ?_⟩
  · rw [hx, mul_pow, hg, one_mul, CharTwo.add_self_eq_zero]
  · intro h
    have h' : g + 1 = 1 := by rw [← inv_inv (g + 1), h, inv_one]
    have : g = 0 := by linear_combination h'
    rw [this, zero_pow hd.ne'] at hg; exact zero_ne_one hg

theorem card_Gk_le (hd : 0 < d) (hf : IsAPN (fun x : K => x ^ d)) :
    (Gk d : Finset K).card ≤ 3 := by
  have hZ := hf 1 one_ne_zero 0
  simp only at hZ
  have hinj : ((Gk d : Finset K).erase 1).card ≤
      (univ.filter fun x : K => (x + 1) ^ d + x ^ d = 0).card := by
    refine card_le_card_of_injOn (fun g => (g + 1)⁻¹) ?_ ?_
    · intro g hg
      simp only [coe_erase, Set.mem_sdiff, mem_coe, mem_Gk, Set.mem_singleton_iff] at hg
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact (kernel_root hd hg.1 hg.2).1
    · intro g1 _ g2 _ h
      simpa using h
  have := card_erase_of_mem (one_mem_Gk (d := d) (K := K))
  omega

theorem sq_ne_one {g : K} (hg1 : g ≠ 1) : g ^ 2 ≠ 1 := by
  have two : (2 : K) = 0 := two_eq
  intro h; apply hg1
  have : (g + 1) ^ 2 = 0 := by linear_combination h + (g + 1) * two
  exact add_eq_zero_iff'.mp (pow_eq_zero_iff two_ne_zero |>.mp this)

theorem sq_ne_self {g : K} (hg0 : g ≠ 0) (hg1 : g ≠ 1) : g ^ 2 ≠ g := by
  intro h
  have : g * (g - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h0 | h1
  · exact hg0 h0
  · exact hg1 (sub_eq_zero.mp h1)

theorem three_le_card_Gk (hd : 0 < d) {g : K} (hg : g ∈ (Gk d : Finset K)) (hg1 : g ≠ 1) :
    3 ≤ (Gk d : Finset K).card := by
  have hg0 := ne_zero_of_mem_Gk hd hg
  rw [mem_Gk] at hg
  have hsub : ({1, g, g ^ 2} : Finset K) ⊆ Gk d := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_Gk]
    rcases hx with rfl | rfl | rfl
    · exact one_pow _
    · exact hg
    · rw [← pow_mul, mul_comm, pow_mul, hg, one_pow]
  have h3 : ({1, g, g ^ 2} : Finset K).card = 3 := by
    rw [card_insert_of_notMem (by simp [Ne.symm hg1, Ne.symm (sq_ne_one hg1)]),
      card_pair (Ne.symm (sq_ne_self hg0 hg1))]
  exact h3 ▸ card_le_card hsub

theorem cube_eq_one_of_mem (hd : 0 < d) (hf : IsAPN (fun x : K => x ^ d)) {g : K}
    (hg : g ∈ (Gk d : Finset K)) : g ^ 3 = 1 := by
  by_cases hg1 : g = 1
  · rw [hg1, one_pow]
  by_contra h3
  have hg0 := ne_zero_of_mem_Gk hd hg
  have hgd := hg
  rw [mem_Gk] at hgd
  have hsub : ({1, g, g ^ 2, g ^ 3} : Finset K) ⊆ Gk d := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_Gk]
    rcases hx with rfl | rfl | rfl | rfl
    · exact one_pow _
    · exact hgd
    · rw [← pow_mul, mul_comm, pow_mul, hgd, one_pow]
    · rw [← pow_mul, mul_comm, pow_mul, hgd, one_pow]
  have h31 : g ^ 3 ≠ g := by
    intro h; apply sq_ne_one hg1
    have : g * (g ^ 2 - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h1
    · exact absurd h0 hg0
    · exact sub_eq_zero.mp h1
  have h32 : g ^ 3 ≠ g ^ 2 := by
    intro h; apply hg1
    have : g ^ 2 * (g - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h1
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h0) hg0
    · exact sub_eq_zero.mp h1
  have h4 : ({1, g, g ^ 2, g ^ 3} : Finset K).card = 4 := by
    rw [card_insert_of_notMem (by simp [Ne.symm hg1, Ne.symm (sq_ne_one hg1), Ne.symm h3]),
      card_insert_of_notMem (by simp [Ne.symm (sq_ne_self hg0 hg1), Ne.symm h31]),
      card_pair (Ne.symm h32)]
  have := card_le_card hsub
  have := card_Gk_le hd hf
  omega

theorem card_Gk_cases (hd : 0 < d) (hf : IsAPN (fun x : K => x ^ d)) :
    (Gk d : Finset K).card = 1 ∨ (Gk d : Finset K).card = 3 := by
  have h1 : 1 ≤ (Gk d : Finset K).card := card_pos.mpr ⟨1, one_mem_Gk⟩
  have h3 := card_Gk_le hd hf
  by_cases h : 2 ≤ (Gk d : Finset K).card
  · obtain ⟨g, hg, hg1⟩ := exists_mem_ne (s := (Gk d : Finset K)) (by omega) (1 : K)
    have := three_le_card_Gk hd hg hg1
    omega
  · omega

theorem injective_of_card_Gk_one (hd : 0 < d) (h1 : (Gk d : Finset K).card = 1) :
    Function.Injective (fun x : K => x ^ d) := by
  obtain ⟨a, ha⟩ := card_eq_one.mp h1
  have hall : ∀ g : K, g ^ d = 1 → g = 1 := by
    intro g hg
    have hg' : g ∈ (Gk d : Finset K) := mem_Gk.mpr hg
    have h1' : (1 : K) ∈ (Gk d : Finset K) := one_mem_Gk
    rw [ha, mem_singleton] at hg' h1'
    rw [hg', h1']
  intro x y hxy
  simp only at hxy
  by_cases hy : y = 0
  · subst hy
    rw [zero_pow hd.ne'] at hxy
    exact pow_eq_zero_iff hd.ne' |>.mp hxy
  · have : (x / y) ^ d = 1 := by rw [div_pow, hxy, div_self (pow_ne_zero _ hy)]
    have := hall _ this
    rwa [div_eq_one_iff_eq hy] at this

theorem three_dvd_of_cube {g : K} (hg0 : g ≠ 0) (hg1 : g ≠ 1)
    (hg3 : g ^ 3 = 1) : 3 ∣ Fintype.card K - 1 := by
  have hpow := FiniteField.pow_card_sub_one_eq_one g hg0
  have hdecomp : Fintype.card K - 1 = 3 * ((Fintype.card K - 1) / 3) + (Fintype.card K - 1) % 3 :=
    (Nat.div_add_mod _ _).symm
  rw [hdecomp, pow_add, pow_mul, hg3, one_pow, one_mul] at hpow
  have hr : (Fintype.card K - 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases hrr : (Fintype.card K - 1) % 3
  · exact Nat.dvd_of_mod_eq_zero hrr
  · exact absurd (by simpa using hpow) hg1
  · exact absurd hpow (sq_ne_one hg1)

end Kernel

/-! ## Image of a power map with kernel of order three -/

section Image

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

theorem pow_k_eq_one_of_image {e k : ℕ} (hG : (Gk e : Finset K) = Gk 3)
    (hk : 3 * k = Fintype.card K - 1) {x : K} (hx : x ≠ 0) : (x ^ e) ^ k = 1 := by
  have h3 : (x ^ k) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, hk, FiniteField.pow_card_sub_one_eq_one x hx]
  have : x ^ k ∈ (Gk e : Finset K) := by rw [hG, mem_Gk]; exact h3
  rw [mem_Gk] at this
  rw [← pow_mul, mul_comm, pow_mul, this]

theorem fiber_subset {e : ℕ} {x0 : K} (hx0 : x0 ≠ 0) :
    (univ.filter fun x : K => x ^ e = x0 ^ e) ⊆ (Gk e : Finset K).image (x0 * ·) := by
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx
  rw [mem_image]
  refine ⟨x / x0, ?_, ?_⟩
  · rw [mem_Gk, div_pow, hx, div_self (pow_ne_zero _ hx0)]
  · field_simp

theorem image_iff {e k : ℕ} (he : 0 < e) (hG : (Gk e : Finset K) = Gk 3)
    (h3 : (Gk 3 : Finset K).card = 3) (hk : 3 * k = Fintype.card K - 1) (hk0 : 0 < k)
    {y : K} (hy : y ≠ 0) : (∃ x, x ^ e = y) ↔ y ^ k = 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    have hx : x ≠ 0 := by rintro rfl; exact hy (zero_pow he.ne')
    exact pow_k_eq_one_of_image hG hk hx
  · intro hyk
    set I := (univ.erase (0 : K)).image (fun x => x ^ e) with hI
    set R := univ.filter (fun y : K => y ^ k = 1) with hRdef
    have hIR : I ⊆ R := by
      intro y hy
      simp only [hI, mem_image, mem_erase, mem_univ, and_true] at hy
      obtain ⟨x, hx0, rfl⟩ := hy
      simp only [hRdef, mem_filter, mem_univ, true_and]
      exact pow_k_eq_one_of_image hG hk hx0
    have hR : R.card ≤ k := card_filter_pow_le hk0 1
    have hIc : Fintype.card K - 1 ≤ 3 * I.card := by
      have := card_le_mul_card_image (univ.erase (0 : K)) 3 (f := fun x => x ^ e) ?_
      · simpa [card_erase_of_mem] using this
      · intro c hc
        simp only [mem_image, mem_erase, mem_univ, and_true] at hc
        obtain ⟨x0, hx00, rfl⟩ := hc
        calc #{x ∈ univ.erase 0 | x ^ e = x0 ^ e}
            ≤ ((Gk e : Finset K).image (x0 * ·)).card := by
              refine card_le_card fun x hx => fiber_subset hx00 ?_
              simp only [mem_filter, mem_erase, mem_univ, and_true] at hx
              simp [hx.2]
          _ ≤ (Gk e : Finset K).card := card_image_le
          _ = 3 := hG ▸ h3
    have hIeq : I = R := eq_of_subset_of_card_le hIR (by omega)
    have : y ∈ R := by simp [hRdef, hyk]
    rw [← hIeq] at this
    simp only [hI, mem_image, mem_erase, mem_univ, and_true] at this
    obtain ⟨x, _, hx⟩ := this
    exact ⟨x, hx⟩

theorem fiber_card {e k : ℕ} (he : 0 < e) (hG : (Gk e : Finset K) = Gk 3)
    (h3 : (Gk 3 : Finset K).card = 3) (hk : 3 * k = Fintype.card K - 1) (hk0 : 0 < k) (c : K) :
    (univ.filter fun x : K => x ^ e = c).card =
      if c = 0 then 1 else if c ^ k = 1 then 3 else 0 := by
  split_ifs with hc hck
  · subst hc
    have : (univ.filter fun x : K => x ^ e = 0) = {0} := by
      ext x; simp [pow_eq_zero_iff he.ne']
    rw [this, card_singleton]
  · obtain ⟨x0, rfl⟩ := (image_iff he hG h3 hk hk0 hc).mpr hck
    have hx00 : x0 ≠ 0 := by rintro rfl; exact hc (zero_pow he.ne')
    have : (univ.filter fun x : K => x ^ e = x0 ^ e) = (Gk e : Finset K).image (x0 * ·) := by
      refine Subset.antisymm (fiber_subset hx00) ?_
      intro x hx
      simp only [mem_image, mem_Gk] at hx
      obtain ⟨g, hg, rfl⟩ := hx
      simp [mul_pow, hg]
    rw [this, card_image_of_injective _ (mul_right_injective₀ hx00), hG, h3]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro x _ hx
    exact hck ((image_iff he hG h3 hk hk0 hc).mp ⟨x, hx⟩)

theorem sum_comp_fiber (f : K → K) (φ : K → ℤ) :
    ∑ x, φ (f x) = ∑ c, ((univ.filter fun x => f x = c).card : ℤ) * φ c := by
  calc ∑ x, φ (f x) = ∑ x, ∑ c, (if f x = c then φ c else 0) := by simp
    _ = ∑ c, ∑ x, (if f x = c then φ c else 0) := sum_comm
    _ = _ := by
      refine sum_congr rfl fun c _ => ?_
      rw [← sum_filter]; simp

theorem sum_comp_eq_of_fibers (f g : K → K)
    (hfg : ∀ c, (univ.filter fun x => f x = c).card = (univ.filter fun x => g x = c).card)
    (φ : K → ℤ) : ∑ x, φ (f x) = ∑ x, φ (g x) := by
  rw [sum_comp_fiber, sum_comp_fiber]; simp [hfg]

theorem N0_eq_of_fibers (f g : K → K)
    (hfg : ∀ c, (univ.filter fun x => f x = c).card = (univ.filter fun x => g x = c).card) :
    ∑ x, ∑ y, ∑ z, (if f x + f y + f z = 0 then (1 : ℤ) else 0) =
      ∑ x, ∑ y, ∑ z, (if g x + g y + g z = 0 then (1 : ℤ) else 0) := by
  have h1 : ∀ x y, ∑ z, (if f x + f y + f z = 0 then (1 : ℤ) else 0) =
      ∑ z, (if f x + f y + g z = 0 then (1 : ℤ) else 0) := fun x y =>
    sum_comp_eq_of_fibers f g hfg (fun c => if f x + f y + c = 0 then 1 else 0)
  have h2 : ∀ x, ∑ y, ∑ z, (if f x + f y + g z = 0 then (1 : ℤ) else 0) =
      ∑ y, ∑ z, (if f x + g y + g z = 0 then (1 : ℤ) else 0) := fun x =>
    sum_comp_eq_of_fibers f g hfg (fun c => ∑ z, if f x + c + g z = 0 then 1 else 0)
  have h3 : ∑ x, ∑ y, ∑ z, (if f x + g y + g z = 0 then (1 : ℤ) else 0) =
      ∑ x, ∑ y, ∑ z, (if g x + g y + g z = 0 then (1 : ℤ) else 0) :=
    sum_comp_eq_of_fibers f g hfg (fun c => ∑ y, ∑ z, if c + g y + g z = 0 then 1 else 0)
  simp only [h1, h2, h3]

end Image

/-! ## The horizontal axis -/

section Horizontal

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
variable {n : ℕ} {d : ℕ}

theorem psi_cases (hq : Fintype.card K = 2 ^ n) (x : K) : psi n hq x = 1 ∨ psi n hq x = -1 := by
  rw [psi_apply]; split_ifs <;> simp

theorem sum_Cnt_a0 (f : K → K) :
    ∑ a, Cnt f a 0 = ∑ x, ∑ y, ∑ z, (if f x + f y + f z = 0 then (1 : ℤ) else 0) := by
  unfold Cnt
  rw [← sum_comm4 (fun x y z a => if x + y + z = a ∧ f x + f y + f z = 0 then (1 : ℤ) else 0)]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  exact sum_eq_and (x + y + z) (fun _ => f x + f y + f z = 0)

theorem N0_relation (hd : 0 < d) (hf : IsAPN (fun x : K => x ^ d)) :
    ∑ x : K, ∑ y : K, ∑ z : K, (if x ^ d + y ^ d + z ^ d = 0 then (1 : ℤ) else 0) =
      (3 * (Fintype.card K : ℤ) - 2) + ((Fintype.card K : ℤ) - 1) *
        Cnt (fun x : K => x ^ d) 1 0 := by
  have := sum_Cnt_a0 (fun x : K => x ^ d)
  rw [← this, sum_split_zero _ (Cnt (fun x : K => x ^ d) 1 0),
    Cnt00 hf (by simp [zero_pow hd.ne'])]
  intro a ha
  have := Cnt_scale d ha 1 0
  rwa [mul_one, mul_zero] at this

theorem cube_APN : IsAPN (fun x : K => x ^ 3) := by
  have two : (2 : K) = 0 := two_eq
  intro h hh c
  by_contra hcon
  push Not at hcon
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.mp hcon
  simp only [mem_filter, mem_univ, true_and] at hx hy hz
  have key : ∀ {a b : K}, (a + h) ^ 3 + a ^ 3 = c → (b + h) ^ 3 + b ^ 3 = c → a ≠ b →
      b = a + h := by
    intro a b ha hb hab
    have : h * (a + b) * (a + b + h) = 0 := by
      linear_combination ha - hb + (-h ^ 2 * a + 2 * h ^ 2 * b - h * a ^ 2 + h * a * b +
        2 * h * b ^ 2 - a ^ 3 + b ^ 3) * two
    rcases mul_eq_zero.mp this with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hh
      · exact absurd (add_eq_zero_iff'.mp h2) hab
    · have := add_eq_zero_iff'.mp h1
      linear_combination this + (-a) * two
  exact hyz ((key hx hy hxy).trans (key hx hz hxz).symm)

theorem Cnt_cube_10 :
    Cnt (fun x : K => x ^ 3) 1 0 =
      ∑ u : K, ∑ v : K, (if u * v * (u + v) = 1 then (1 : ℤ) else 0) := by
  have two : (2 : K) = 0 := two_eq
  unfold Cnt
  have hz : ∀ x y z : K, (x + y + z = 1 ∧ x ^ 3 + y ^ 3 + z ^ 3 = 0) ↔
      (x + y + 1 = z ∧ x ^ 3 + y ^ 3 + z ^ 3 = 0) := by
    intro x y z
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linear_combination h1 + (1 - z) * two, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linear_combination h1 + (z - 1) * two, h2⟩
  simp only [hz, sum_eq_and]
  rw [← Fintype.sum_equiv (Equiv.addRight (1 : K)) (fun u => ∑ y : K,
    if (u + 1) ^ 3 + y ^ 3 + ((u + 1) + y + 1) ^ 3 = 0 then (1 : ℤ) else 0) _ (fun u => rfl)]
  refine sum_congr rfl fun u _ => ?_
  rw [← Fintype.sum_equiv (Equiv.addRight (1 : K)) (fun v =>
    if (u + 1) ^ 3 + (v + 1) ^ 3 + ((u + 1) + (v + 1) + 1) ^ 3 = 0 then (1 : ℤ) else 0) _
    (fun v => rfl)]
  refine sum_congr rfl fun v _ => ?_
  have hid : (u + 1) ^ 3 + (v + 1) ^ 3 + ((u + 1) + (v + 1) + 1) ^ 3 = 1 + u * v * (u + v) := by
    linear_combination (u ^ 3 + u ^ 2 * v + 6 * u ^ 2 + u * v ^ 2 + 9 * u * v + 15 * u + v ^ 3 +
      6 * v ^ 2 + 15 * v + 14) * two
  simp only [hid]
  exact if_congr (add_eq_zero_iff'.trans eq_comm) rfl rfl

theorem sum_uv_eq :
    ∑ u : K, ∑ v : K, (if u * v * (u + v) = 1 then (1 : ℤ) else 0) =
      ∑ u : K, (if u = 0 then 0 else ∑ s : K, (if s ^ 2 + s = (u ^ 3)⁻¹ then (1 : ℤ) else 0)) := by
  refine sum_congr rfl fun u _ => ?_
  split_ifs with hu
  · subst hu; simp
  · rw [← Fintype.sum_equiv (Equiv.mulLeft₀ u hu) (fun s =>
      if u * (u * s) * (u + u * s) = 1 then (1 : ℤ) else 0) _ (fun s => rfl)]
    refine sum_congr rfl fun s _ => ?_
    have hu3 : u ^ 3 ≠ 0 := pow_ne_zero _ hu
    have : u * (u * s) * (u + u * s) = 1 ↔ s ^ 2 + s = (u ^ 3)⁻¹ := by
      rw [show u * (u * s) * (u + u * s) = u ^ 3 * (s ^ 2 + s) by ring]
      constructor
      · intro h; exact eq_inv_of_mul_eq_one_right h
      · intro h; rw [h, mul_inv_cancel₀ hu3]
    simp only [this]

/-- Square roots in `K` (Frobenius is bijective). -/
theorem sqrt_sq (b : K) : (sqEquiv.symm b) ^ 2 = b := by
  have := Equiv.apply_symm_apply (sqEquiv (K := K)) b
  rwa [sqEquiv_apply] at this

theorem sum_psi_quad (hq : Fintype.card K = 2 ^ n) (hn : 1 ≤ n) (b c : K) :
    ∑ s, psi n hq (b * s ^ 2 + c * s) =
      if sqEquiv.symm b + c = 0 then (Fintype.card K : ℤ) else 0 := by
  rw [← sum_psi_mul hq hn]
  refine sum_congr rfl fun s _ => ?_
  rw [AddChar.map_add_eq_mul, add_mul, AddChar.map_add_eq_mul,
    show b * s ^ 2 = (sqEquiv.symm b * s) ^ 2 by rw [mul_pow, sqrt_sq], psi_sq]

theorem sqrt_add_self_eq_zero_iff (b : K) : sqEquiv.symm b + b = 0 ↔ (b = 0 ∨ b = 1) := by
  rw [add_eq_zero_iff']
  constructor
  · intro h
    have hb : b ^ 2 = b := by
      calc b ^ 2 = (sqEquiv.symm b) ^ 2 := by rw [h]
        _ = b := sqrt_sq b
    by_contra hcon
    push Not at hcon
    exact sq_ne_self hcon.1 hcon.2 hb
  · rintro (rfl | rfl)
    · apply sq_injective; show (sqEquiv.symm (0 : K)) ^ 2 = 0 ^ 2; rw [sqrt_sq]; ring
    · apply sq_injective; show (sqEquiv.symm (1 : K)) ^ 2 = 1 ^ 2; rw [sqrt_sq]; ring

/-- Artin–Schreier count: `#{s | s^2 + s = e} = 1 + ψ(e)`. -/
theorem AS_count (hq : Fintype.card K = 2 ^ n) (hn : 1 ≤ n) (e : K) :
    ∑ s : K, (if s ^ 2 + s = e then (1 : ℤ) else 0) = 1 + psi n hq e := by
  have hq0 : (Fintype.card K : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hq0
  have h1 : ∀ s : K, (s ^ 2 + s = e) ↔ (s ^ 2 + s + e = 0) := fun s => add_eq_zero_iff'.symm
  simp only [h1]
  rw [card_mul_eq_sum_psi hq hn (fun s => s ^ 2 + s + e), sum_comm]
  have h2 : ∀ b : K, ∑ s : K, psi n hq (b * (s ^ 2 + s + e)) =
      psi n hq (b * e) * (if b = 0 ∨ b = 1 then (Fintype.card K : ℤ) else 0) := by
    intro b
    have : ∀ s : K, psi n hq (b * (s ^ 2 + s + e)) =
        psi n hq (b * e) * psi n hq (b * s ^ 2 + b * s) := by
      intro s; rw [← AddChar.map_add_eq_mul]; congr 1; ring
    rw [sum_congr rfl fun s _ => this s, ← mul_sum, sum_psi_quad hq hn]
    simp only [sqrt_add_self_eq_zero_iff]
  rw [sum_congr rfl fun b _ => h2 b, Fintype.sum_eq_add 0 1 zero_ne_one]
  · simp; ring
  · intro b hb; simp [hb.1, hb.2]

theorem W3_sq_le (hq : Fintype.card K = 2 ^ n) (hn : 1 ≤ n) :
    (∑ w : K, psi n hq (w ^ 3)) ^ 2 ≤ 4 * (Fintype.card K : ℤ) := by
  have two : (2 : K) = 0 := two_eq
  rw [sq, sum_mul_sum]
  have step1 : ∀ x : K, ∑ y : K, psi n hq (x ^ 3) * psi n hq (y ^ 3) =
      psi n hq 0 * ∑ h : K, psi n hq (h ^ 3) * psi n hq (h * x ^ 2 + h ^ 2 * x) := by
    intro x
    rw [← Fintype.sum_equiv (Equiv.addLeft x) (fun h => psi n hq (x ^ 3) * psi n hq ((x + h) ^ 3))
      _ (fun h => rfl), mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, zero_add]
    congr 1
    linear_combination (h ^ 2 * x + h * x ^ 2 + x ^ 3) * two
  simp only [step1, AddChar.map_zero_eq_one, one_mul]
  rw [sum_comm]
  simp only [← mul_sum, sum_psi_quad hq hn]
  calc ∑ h : K, psi n hq (h ^ 3) *
        (if sqEquiv.symm h + h ^ 2 = 0 then (Fintype.card K : ℤ) else 0)
      ≤ ∑ h : K, (if h ^ 4 = h then (Fintype.card K : ℤ) else 0) := by
        refine sum_le_sum fun h _ => ?_
        split_ifs with h1 h2
        · rcases psi_cases hq (h ^ 3) with h3 | h3 <;> rw [h3] <;> linarith
        · exfalso; apply h2
          have := add_eq_zero_iff'.mp h1
          rw [show h ^ 4 = (h ^ 2) ^ 2 by ring, ← this, sqrt_sq]
        · simp only [mul_zero]; positivity
        · simp
    _ = (Fintype.card K : ℤ) * ((univ.filter fun h : K => h ^ 4 = h).card : ℤ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ (Fintype.card K : ℤ) * 4 := by
        have hle : (univ.filter fun h : K => h ^ 4 = h).card ≤ 4 := by
          calc (univ.filter fun h : K => h ^ 4 = h).card
              ≤ (insert 0 (univ.filter fun h : K => h ^ 3 = 1)).card := by
                refine card_le_card fun h hh => ?_
                simp only [mem_filter, mem_univ, true_and] at hh
                simp only [mem_insert, mem_filter, mem_univ, true_and]
                by_cases h0 : h = 0
                · exact Or.inl h0
                · right
                  have : h * (h ^ 3 - 1) = 0 := by linear_combination hh
                  rcases mul_eq_zero.mp this with h1 | h1
                  · exact absurd h1 h0
                  · exact sub_eq_zero.mp h1
            _ ≤ (univ.filter fun h : K => h ^ 3 = 1).card + 1 := card_insert_le _ _
            _ ≤ 3 + 1 := by gcongr; exact card_filter_pow_le (by norm_num) 1
        have : (0 : ℤ) ≤ Fintype.card K := by positivity
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) this
    _ = 4 * (Fintype.card K : ℤ) := by ring

theorem Cnt_cube_10_eq (hq : Fintype.card K = 2 ^ n) (hn : 1 ≤ n) :
    Cnt (fun x : K => x ^ 3) 1 0 = (Fintype.card K : ℤ) - 2 + ∑ w : K, psi n hq (w ^ 3) := by
  rw [Cnt_cube_10, sum_uv_eq]
  simp only [AS_count hq hn]
  have : ∀ u : K, (if u = 0 then (0 : ℤ) else 1 + psi n hq ((u ^ 3)⁻¹)) =
      (1 + psi n hq ((u⁻¹) ^ 3)) - (if u = 0 then 2 else 0) := by
    intro u; split_ifs with hu
    · subst hu; simp
    · rw [inv_pow]; ring
  rw [sum_congr rfl fun u _ => this u, sum_sub_distrib, sum_add_distrib,
    Fintype.sum_equiv (Equiv.inv K) (fun u => psi n hq ((u⁻¹) ^ 3)) (fun w => psi n hq (w ^ 3))
      (fun u => rfl)]
  simp; ring

theorem Gk_eq_Gk3 (hd : 0 < d) (hf : IsAPN (fun x : K => x ^ d))
    (h3 : (Gk d : Finset K).card = 3) : (Gk d : Finset K) = Gk 3 :=
  eq_of_subset_of_card_le (fun _ hg => mem_Gk.mpr (cube_eq_one_of_mem hd hf hg))
    (by rw [h3]; exact card_filter_pow_le (by norm_num) 1)

/-- Data attached to a kernel of order three: `3 ∣ q - 1` and `Gk d = Gk 3`. -/
theorem kernel3_data (hq8 : 8 ≤ Fintype.card K) (hd : 0 < d) (hf : IsAPN (fun x : K => x ^ d))
    (h3 : (Gk d : Finset K).card = 3) :
    (Gk d : Finset K) = Gk 3 ∧ (Gk 3 : Finset K).card = 3 ∧
      3 * ((Fintype.card K - 1) / 3) = Fintype.card K - 1 ∧ 0 < (Fintype.card K - 1) / 3 := by
  have hG := Gk_eq_Gk3 hd hf h3
  obtain ⟨g, hg, hg1⟩ := exists_mem_ne (s := (Gk d : Finset K)) (by omega) (1 : K)
  have hg0 := ne_zero_of_mem_Gk hd hg
  have hg3 := cube_eq_one_of_mem hd hf hg
  have hdvd := three_dvd_of_cube hg0 hg1 hg3
  refine ⟨hG, hG ▸ h3, Nat.mul_div_cancel' hdvd, ?_⟩
  omega

theorem fibers_eq_cube (hq8 : 8 ≤ Fintype.card K) (hd : 0 < d) (hf : IsAPN (fun x : K => x ^ d))
    (h3 : (Gk d : Finset K).card = 3) (c : K) :
    (univ.filter fun x : K => x ^ d = c).card = (univ.filter fun x : K => x ^ 3 = c).card := by
  obtain ⟨hG, hG3, hk, hk0⟩ := kernel3_data hq8 hd hf h3
  rw [fiber_card hd hG hG3 hk hk0, fiber_card (by norm_num) rfl hG3 hk hk0]

/-- **Horizontal axis** (ALL-POWERS.md, Section 3): `44 C(1,0) ≥ 3q - 88`. -/
theorem horizontal_bound (hq : Fintype.card K = 2 ^ n) (hn : 3 ≤ n) (hd : 0 < d)
    (hf : IsAPN (fun x : K => x ^ d)) :
    3 * (Fintype.card K : ℤ) - 88 ≤ 44 * Cnt (fun x : K => x ^ d) 1 0 := by
  have hq8 : 8 ≤ Fintype.card K := by
    rw [hq]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hq8' : (8 : ℤ) ≤ Fintype.card K := by exact_mod_cast hq8
  set C := Cnt (fun x : K => x ^ d) 1 0 with hC
  rcases card_Gk_cases hd hf with h1 | h3
  · have hinj := injective_of_card_Gk_one hd h1
    have hbij : Function.Bijective (fun x : K => x ^ d) := Finite.injective_iff_bijective.mp hinj
    have hN : ∑ x : K, ∑ y : K, ∑ z : K, (if x ^ d + y ^ d + z ^ d = 0 then (1 : ℤ) else 0) =
        (Fintype.card K : ℤ) ^ 2 := by
      have : ∀ x y : K, ∑ z : K, (if x ^ d + y ^ d + z ^ d = 0 then (1 : ℤ) else 0) = 1 := by
        intro x y
        simp only [add_eq_zero_iff']
        rw [Fintype.sum_bijective _ hbij (fun z => if x ^ d + y ^ d = z ^ d then (1 : ℤ) else 0)
          (fun w => if x ^ d + y ^ d = w then (1 : ℤ) else 0) (fun z => rfl)]
        simp
      simp only [this, sum_const, card_univ, nsmul_eq_mul]; ring
    rw [N0_relation hd hf] at hN
    have : ((Fintype.card K : ℤ) - 1) * (C - ((Fintype.card K : ℤ) - 2)) = 0 := by
      linear_combination hN
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  · have hN := N0_eq_of_fibers (fun x : K => x ^ d) (fun x : K => x ^ 3)
      (fibers_eq_cube hq8 hd hf h3)
    rw [N0_relation hd hf, N0_relation (by norm_num) cube_APN,
      Cnt_cube_10_eq hq (by omega)] at hN
    have hW := W3_sq_le hq (by omega)
    set W3 := ∑ w : K, psi n hq (w ^ 3)
    have hCe : C = (Fintype.card K : ℤ) - 2 + W3 := by
      have : ((Fintype.card K : ℤ) - 1) * (C - ((Fintype.card K : ℤ) - 2 + W3)) = 0 := by
        linear_combination hN
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    rw [hCe]
    nlinarith [sq_nonneg (44 * W3 + 41 * (Fintype.card K : ℤ))]

end Horizontal

/-! ## Positivity: covering the cosets of the image -/

section Cover

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

theorem coset_cover {k : ℕ} (hk : 3 * k = Fintype.card K - 1) {c : K} (hc0 : c ≠ 0)
    (hck : c ^ k ≠ 1) {e : K} (he : e ≠ 0) :
    e ^ k = 1 ∨ (e / c) ^ k = 1 ∨ (e / c ^ 2) ^ k = 1 := by
  set ω := c ^ k with hω
  set η := e ^ k with hη
  have hω3 : ω ^ 3 = 1 := by
    rw [hω, ← pow_mul, mul_comm, hk, FiniteField.pow_card_sub_one_eq_one c hc0]
  have hη3 : η ^ 3 = 1 := by
    rw [hη, ← pow_mul, mul_comm, hk, FiniteField.pow_card_sub_one_eq_one e he]
  have hs : ω ^ 2 + ω + 1 = 0 := by
    have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hck
    · exact h
  have hprod : (η - 1) * (η - ω) * (η - ω ^ 2) = 0 := by
    linear_combination hη3 + (-η ^ 2 + η) * hs + (η - 1) * hω3
  have hc' : c ^ k ≠ 0 := pow_ne_zero _ hc0
  rcases mul_eq_zero.mp hprod with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · right; left
      rw [div_pow, ← hη, sub_eq_zero.mp h, hω, div_self hc']
  · right; right
    rw [div_pow, ← hη, sub_eq_zero.mp h, ← pow_mul, mul_comm, pow_mul]
    exact div_self (pow_ne_zero _ (pow_ne_zero _ hc0))

theorem exists_ne01 (hq : 3 ≤ Fintype.card K) : ∃ x : K, x ≠ 0 ∧ x ≠ 1 := by
  by_contra h
  push Not at h
  have : (univ : Finset K) ⊆ {0, 1} := fun x _ => by
    by_cases hx : x = 0
    · simp [hx]
    · simp [h x hx]
  have := card_le_card this
  rw [card_univ] at this
  have := card_le_two (a := (0 : K)) (b := 1)
  omega

/-- Abstract covering lemma: a set of values closed under squaring, containing `1` and too
large to lie in the image of the power map, meets every coset. -/
theorem value_cover {e k : ℕ} (he : 0 < e) (hG : (Gk e : Finset K) = Gk 3)
    (h3 : (Gk 3 : Finset K).card = 3) (hk : 3 * k = Fintype.card K - 1) (hk0 : 0 < k)
    (hq8 : 8 ≤ Fintype.card K) (φ : K → K) (hφ0 : ∀ x, x ≠ 0 → x ≠ 1 → φ x ≠ 0)
    (hφfib : ∀ c, (univ.filter fun x : K => x ≠ 0 ∧ x ≠ 1 ∧ φ x = c).card ≤ 2)
    (hφsq : ∀ x, φ x ^ 2 = φ (x ^ 2)) (hφ1 : ∃ x, x ≠ 0 ∧ x ≠ 1 ∧ φ x = 1) {b : K}
    (hb : b ≠ 0) : ∃ x u : K, x ≠ 0 ∧ x ≠ 1 ∧ u ^ e * φ x = b := by
  set S := univ.filter fun x : K => x ≠ 0 ∧ x ≠ 1 with hS
  set V := S.image φ with hV
  have hS2 : Fintype.card K - 2 ≤ S.card := by
    have : S = (univ.erase (0 : K)).erase 1 := by
      ext x; simp [hS, and_comm]
    rw [this]
    have h1 := card_erase_of_mem (s := univ.erase (0 : K)) (a := 1) (by simp)
    have h2 := card_erase_of_mem (s := (univ : Finset K)) (a := 0) (by simp)
    rw [card_univ] at h2
    omega
  -- some value is outside the image subgroup
  have hout : ∃ x, x ≠ 0 ∧ x ≠ 1 ∧ (φ x) ^ k ≠ 1 := by
    by_contra hcon
    push Not at hcon
    have hVR : V ⊆ univ.filter fun y : K => y ^ k = 1 := by
      intro y hy
      simp only [hV, hS, mem_image, mem_filter, mem_univ, true_and] at hy
      obtain ⟨x, ⟨hx0, hx1⟩, rfl⟩ := hy
      simp [hcon x hx0 hx1]
    have hVk : V.card ≤ k := (card_le_card hVR).trans (card_filter_pow_le hk0 1)
    have hSV : S.card ≤ 2 * V.card := by
      refine card_le_mul_card_image S 2 fun c _ => ?_
      refine le_trans (card_le_card fun x hx => ?_) (hφfib c)
      simp only [hS, mem_filter, mem_univ, true_and] at hx ⊢
      exact ⟨hx.1.1, hx.1.2, hx.2⟩
    omega
  obtain ⟨x1, hx10, hx11, hx1k⟩ := hout
  obtain ⟨x0, hx00, hx01, hx0φ⟩ := hφ1
  have hc0 := hφ0 x1 hx10 hx11
  have hsq0 : x1 ^ 2 ≠ 0 := pow_ne_zero _ hx10
  have hsq1 : x1 ^ 2 ≠ 1 := sq_ne_one hx11
  rcases coset_cover hk hc0 hx1k hb with h | h | h
  · obtain ⟨u, hu⟩ := (image_iff he hG h3 hk hk0 hb).mpr h
    exact ⟨x0, u, hx00, hx01, by rw [hu, hx0φ, mul_one]⟩
  · have hne : b / φ x1 ≠ 0 := div_ne_zero hb hc0
    obtain ⟨u, hu⟩ := (image_iff he hG h3 hk hk0 hne).mpr h
    exact ⟨x1, u, hx10, hx11, by rw [hu, div_mul_cancel₀ _ hc0]⟩
  · have hc2 : φ x1 ^ 2 ≠ 0 := pow_ne_zero _ hc0
    have hne : b / φ x1 ^ 2 ≠ 0 := div_ne_zero hb hc2
    obtain ⟨u, hu⟩ := (image_iff he hG h3 hk hk0 hne).mpr h
    refine ⟨x1 ^ 2, u, hsq0, hsq1, ?_⟩
    rw [hu, ← hφsq, div_mul_cancel₀ _ hc2]

end Cover

/-! ## Positivity of the exclude multiplicity -/

section Positivity

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
variable {n d : ℕ}

/-- `Rep f a b`: the point `(a,b)` is a sum of three graph points with distinct inputs. -/
def Rep (f : K → K) (a b : K) : Prop :=
  ∃ x y z : K, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x + y + z = a ∧ f x + f y + f z = b

theorem D_ne_one (hd : 0 < d) (hf : IsAPN (fun x : K => x ^ d)) {x : K} (hx0 : x ≠ 0)
    (hx1 : x ≠ 1) : (x + 1) ^ d + x ^ d ≠ 1 := by
  intro h
  refine not_three_le_of_APN hf one_ne_zero (c := 1) (x := 0) (y := 1) (z := x) ?_ ?_ h
    zero_ne_one (Ne.symm hx0) (Ne.symm hx1)
  · simp [zero_pow hd.ne']
  · simp only [CharTwo.add_self_eq_zero, zero_pow hd.ne', one_pow, zero_add]

theorem vertical_triple {u x0 : K} (hu : u ≠ 0) (hx0 : x0 ≠ 0) (hx1 : x0 ≠ 1) :
    Rep (fun x : K => x ^ d) 0 (u ^ d * (1 + ((x0 + 1) ^ d + x0 ^ d))) := by
  have two : (2 : K) = 0 := two_eq
  refine ⟨u, u * x0, u * (x0 + 1), ?_, ?_, ?_, ?_, ?_⟩
  · intro h; apply hx1
    have := mul_left_cancel₀ hu (h.symm.trans (mul_one u).symm); exact this
  · intro h; apply hx0
    have : u * (x0 + 1) = u * 1 := by rw [← h, mul_one]
    have := mul_left_cancel₀ hu this
    linear_combination this
  · intro h
    have := mul_left_cancel₀ hu h
    have : (1 : K) = 0 := by linear_combination -this
    exact one_ne_zero this
  · linear_combination (u + u * x0) * two
  · simp only [mul_pow]; ring

theorem vertical_pos (hq : Fintype.card K = 2 ^ n) (hn : 3 ≤ n) (hd : 0 < d)
    (hf : IsAPN (fun x : K => x ^ d)) {b : K} (hb : b ≠ 0) : Rep (fun x : K => x ^ d) 0 b := by
  have two : (2 : K) = 0 := two_eq
  have hq8 : 8 ≤ Fintype.card K := by
    rw [hq]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hφ0 : ∀ x : K, x ≠ 0 → x ≠ 1 → 1 + ((x + 1) ^ d + x ^ d) ≠ 0 := by
    intro x hx0 hx1 h
    exact D_ne_one hd hf hx0 hx1 (add_eq_zero_iff'.mp h).symm
  rcases card_Gk_cases hd hf with h1 | h3
  · have hbij : Function.Bijective (fun x : K => x ^ d) :=
      Finite.injective_iff_bijective.mp (injective_of_card_Gk_one hd h1)
    obtain ⟨x0, hx0, hx1⟩ := exists_ne01 (K := K) (by omega)
    obtain ⟨u, hu⟩ := hbij.2 (b / (1 + ((x0 + 1) ^ d + x0 ^ d)))
    simp only at hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [zero_pow hd.ne'] at hu
      exact div_ne_zero hb (hφ0 x0 hx0 hx1) hu.symm
    have := vertical_triple (d := d) hu0 hx0 hx1
    rwa [hu, div_mul_cancel₀ _ (hφ0 x0 hx0 hx1)] at this
  · obtain ⟨hG, hG3, hk, hk0⟩ := kernel3_data hq8 hd hf h3
    have hfib : ∀ c : K, (univ.filter fun x : K => x ≠ 0 ∧ x ≠ 1 ∧
        1 + ((x + 1) ^ d + x ^ d) = c).card ≤ 2 := by
      intro c
      refine le_trans (card_le_card fun x hx => ?_) (hf 1 one_ne_zero (c + 1))
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      linear_combination hx.2.2 + (-1 : K) * two
    have hsq : ∀ x : K, (1 + ((x + 1) ^ d + x ^ d)) ^ 2 = 1 + ((x ^ 2 + 1) ^ d + (x ^ 2) ^ d) := by
      intro x
      have e1 : ((x + 1) ^ d) ^ 2 = (x ^ 2 + 1) ^ d := by
        rw [← pow_mul, mul_comm, pow_mul, show (x + 1) ^ 2 = x ^ 2 + 1 by
          linear_combination x * two]
      have e2 : (x ^ d) ^ 2 = (x ^ 2) ^ d := by rw [← pow_mul, mul_comm, pow_mul]
      rw [← e1, ← e2]
      linear_combination ((x + 1) ^ d + x ^ d + (x + 1) ^ d * x ^ d) * two
    have hone : ∃ x : K, x ≠ 0 ∧ x ≠ 1 ∧ 1 + ((x + 1) ^ d + x ^ d) = 1 := by
      obtain ⟨g, hg, hg1⟩ := exists_mem_ne (s := (Gk d : Finset K)) (by omega) (1 : K)
      obtain ⟨hD, hx0, hx1⟩ := kernel_root hd (mem_Gk.mp hg) hg1
      exact ⟨_, hx0, hx1, by rw [hD, add_zero]⟩
    obtain ⟨x0, u, hx0, hx1, hu⟩ := value_cover hd hG hG3 hk hk0 hq8
      (fun x => 1 + ((x + 1) ^ d + x ^ d)) hφ0 hfib hsq hone hb
    have hu0 : u ≠ 0 := by
      rintro rfl; rw [zero_pow hd.ne', zero_mul] at hu; exact hb hu.symm
    have := vertical_triple (d := d) hu0 hx0 hx1
    rwa [hu] at this

theorem cube_cover (hq : Fintype.card K = 2 ^ n) (hn : 3 ≤ n) {e : K} (he : e ≠ 0) :
    ∃ u s : K, s ≠ 0 ∧ s ≠ 1 ∧ u ^ 3 * (s ^ 2 + s) = e := by
  have two : (2 : K) = 0 := two_eq
  have hq8 : 8 ≤ Fintype.card K := by
    rw [hq]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hφ0 : ∀ s : K, s ≠ 0 → s ≠ 1 → s ^ 2 + s ≠ 0 := by
    intro s hs0 hs1 h
    have : s * (s + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · exact hs0 h
    · exact hs1 (add_eq_zero_iff'.mp h)
  rcases card_Gk_cases (by norm_num) (cube_APN (K := K)) with h1 | h3
  · have hbij : Function.Bijective (fun x : K => x ^ 3) :=
      Finite.injective_iff_bijective.mp (injective_of_card_Gk_one (by norm_num) h1)
    obtain ⟨s, hs0, hs1⟩ := exists_ne01 (K := K) (by omega)
    obtain ⟨u, hu⟩ := hbij.2 (e / (s ^ 2 + s))
    simp only at hu
    exact ⟨u, s, hs0, hs1, by rw [hu, div_mul_cancel₀ _ (hφ0 s hs0 hs1)]⟩
  · obtain ⟨hG, hG3, hk, hk0⟩ := kernel3_data hq8 (by norm_num) cube_APN h3
    have hfib : ∀ c : K, (univ.filter fun s : K => s ≠ 0 ∧ s ≠ 1 ∧ s ^ 2 + s = c).card ≤ 2 := by
      intro c
      by_cases hne : (univ.filter fun s : K => s ≠ 0 ∧ s ≠ 1 ∧ s ^ 2 + s = c).Nonempty
      · obtain ⟨s0, hs0⟩ := hne
        simp only [mem_filter, mem_univ, true_and] at hs0
        refine le_trans (card_le_card (t := {s0, s0 + 1}) fun t ht => ?_) card_le_two
        simp only [mem_filter, mem_univ, true_and] at ht
        have : (t + s0) * (t + s0 + 1) = 0 := by
          linear_combination ht.2.2 - hs0.2.2 + (t * s0 + s0 ^ 2 + s0) * two
        simp only [mem_insert, mem_singleton]
        rcases mul_eq_zero.mp this with h | h
        · exact Or.inl (add_eq_zero_iff'.mp h)
        · right; linear_combination h + (-s0 - 1) * two
      · rw [not_nonempty_iff_eq_empty.mp hne]; simp
    have hsq : ∀ s : K, (s ^ 2 + s) ^ 2 = (s ^ 2) ^ 2 + s ^ 2 := by
      intro s; linear_combination (s ^ 3) * two
    have hone : ∃ s : K, s ≠ 0 ∧ s ≠ 1 ∧ s ^ 2 + s = 1 := by
      obtain ⟨g, hg, hg1⟩ := exists_mem_ne (s := (Gk 3 : Finset K)) (by omega) (1 : K)
      have hg3 := mem_Gk.mp hg
      have : (g - 1) * (g ^ 2 + g + 1) = 0 := by linear_combination hg3
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sub_eq_zero.mp h) hg1
      · exact ⟨g, ne_zero_of_mem_Gk (by norm_num) hg, hg1, by
          linear_combination h + (-1 : K) * two⟩
    obtain ⟨s, u, hs0, hs1, hu⟩ := value_cover (by norm_num) rfl hG3 hk hk0 hq8
      (fun s => s ^ 2 + s) hφ0 hfib hsq hone he
    exact ⟨u, s, hs0, hs1, hu⟩

theorem cube_rep (hq : Fintype.card K = 2 ^ n) (hn : 3 ≤ n) {a b : K} (hab : b ≠ a ^ 3) :
    Rep (fun x : K => x ^ 3) a b := by
  have two : (2 : K) = 0 := two_eq
  have he : b + a ^ 3 ≠ 0 := fun h => hab (add_eq_zero_iff'.mp h)
  obtain ⟨u, s, hs0, hs1, hu⟩ := cube_cover hq hn he
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu; exact he hu.symm
  refine ⟨a + u, a + u * s, a + u + u * s, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; apply hs1
    have : u * s = u * 1 := by rw [mul_one]; exact (add_left_cancel h).symm
    exact mul_left_cancel₀ hu0 this
  · intro h; apply hs0
    have : u * s = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hu0
    · exact h'
  · intro h; apply hu0; linear_combination -h
  · linear_combination (a + u + u * s) * two
  · simp only
    have hid : (a + u) ^ 3 + (a + u * s) ^ 3 + (a + u + u * s) ^ 3 =
        a ^ 3 + u ^ 3 * (s ^ 2 + s) := by
      linear_combination (a ^ 3 + 3 * a ^ 2 * u + 3 * a ^ 2 * (u * s) + 3 * a * u ^ 2 +
        3 * a * u * (u * s) + 3 * a * (u * s) ^ 2 + u ^ 3 + u ^ 2 * (u * s) + u * (u * s) ^ 2 +
        (u * s) ^ 3) * two
    rw [hid, hu]; linear_combination (a ^ 3) * two

theorem frob_injective (j : ℕ) : Function.Injective (fun x : K => x ^ 2 ^ j) := by
  intro x y h
  simp only at h
  have : (x - y) ^ 2 ^ j = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero _ two_ne_zero) |>.mp this)

theorem twisted_rep (hq : Fintype.card K = 2 ^ n) (hn : 3 ≤ n) (j : ℕ) {f : K → K}
    (hfj : ∀ x, f x = (x ^ 3) ^ 2 ^ j) {a b : K} (hab : b ≠ f a) : Rep f a b := by
  obtain ⟨b', hb'⟩ := (Finite.injective_iff_bijective.mp (frob_injective (K := K) j)).2 b
  simp only at hb'
  have hab' : b' ≠ a ^ 3 := by rintro rfl; exact hab (by rw [hfj, hb'])
  obtain ⟨x, y, z, hxy, hxz, hyz, hs, hc⟩ := cube_rep hq hn hab'
  refine ⟨x, y, z, hxy, hxz, hyz, hs, ?_⟩
  simp only at hc
  rw [hfj, hfj, hfj, ← add_pow_char_pow, ← add_pow_char_pow, hc, hb']

end Positivity

/-! ## Dimensions three and four: reduction to the cube -/

section Small

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
variable {d : ℕ}

theorem pow_eq_pow_mod {x : K} (hx : x ≠ 0) (d : ℕ) :
    x ^ d = x ^ (d % (Fintype.card K - 1)) := by
  conv_lhs => rw [← Nat.div_add_mod d (Fintype.card K - 1)]
  rw [pow_add, pow_mul, FiniteField.pow_card_sub_one_eq_one x hx, one_pow, one_mul]

theorem not_APN_frob (hq4 : 4 ≤ Fintype.card K) (i : ℕ)
    (hfi : ∀ x : K, x ^ d = x ^ 2 ^ i) : ¬ IsAPN (fun x : K => x ^ d) := by
  intro hf
  have h := hf 1 one_ne_zero 1
  have : (univ.filter fun x : K => (x + 1) ^ d + x ^ d = 1) = univ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, iff_true]
    rw [hfi, hfi, add_pow_char_pow, one_pow, add_assoc, add_comm 1, ← add_assoc,
      CharTwo.add_self_eq_zero, zero_add]
  simp only at h
  rw [this, card_univ] at h
  omega

/-- Over the field of order eight every APN power is a Frobenius twist of the cube. -/
theorem classify3 (hq : Fintype.card K = 2 ^ 3) (hd : 0 < d) (hf : IsAPN (fun x : K => x ^ d)) :
    ∃ j : ℕ, ∀ x : K, x ^ d = (x ^ 3) ^ 2 ^ j := by
  have hN : Fintype.card K - 1 = 7 := by rw [hq]; norm_num
  have hmod : ∀ x : K, x ≠ 0 → x ^ d = x ^ (d % 7) := fun x hx => by
    rw [pow_eq_pow_mod hx, hN]
  have hlt : d % 7 < 7 := Nat.mod_lt _ (by norm_num)
  have hq4 : 4 ≤ Fintype.card K := by rw [hq]; norm_num
  -- a helper turning a formula on units into a formula everywhere
  have extend : ∀ g : K → K, g 0 = 0 → (∀ x, x ≠ 0 → x ^ d = g x) → ∀ x, x ^ d = g x := by
    intro g hg0 h x
    by_cases hx : x = 0
    · rw [hx, zero_pow hd.ne', hg0]
    · exact h x hx
  interval_cases hr : d % 7
  · exfalso
    have hsub : univ.erase (0 : K) ⊆ Gk d := fun x hx => by
      rw [mem_Gk, hmod x (ne_of_mem_erase hx), pow_zero]
    have := card_le_card hsub
    rw [card_erase_of_mem (mem_univ _), card_univ, hq] at this
    have := card_Gk_le hd hf
    omega
  · exact absurd hf (not_APN_frob hq4 0 (extend _ (by simp) fun x hx => by rw [hmod x hx]; simp))
  · exact absurd hf (not_APN_frob hq4 1 (extend _ (by simp) fun x hx => by rw [hmod x hx]; simp))
  · exact ⟨0, extend _ (by simp) fun x hx => by rw [hmod x hx]; simp⟩
  · exact absurd hf (not_APN_frob hq4 2 (extend _ (by simp) fun x hx => by rw [hmod x hx]; simp))
  · refine ⟨2, extend _ (by simp) fun x hx => ?_⟩
    rw [hmod x hx, ← pow_mul]
    norm_num
    have := FiniteField.pow_card_sub_one_eq_one x hx
    rw [hN] at this
    rw [show 12 = 5 + 7 by norm_num, pow_add, this, mul_one]
  · exact ⟨1, extend _ (by simp) fun x hx => by rw [hmod x hx, ← pow_mul]; norm_num⟩

/-- Over the field of order sixteen every APN power is a Frobenius twist of the cube. -/
theorem classify4 (hq : Fintype.card K = 2 ^ 4) (hd : 0 < d) (hf : IsAPN (fun x : K => x ^ d)) :
    ∃ j : ℕ, ∀ x : K, x ^ d = (x ^ 3) ^ 2 ^ j := by
  have two : (2 : K) = 0 := two_eq
  have hN : Fintype.card K - 1 = 15 := by rw [hq]; norm_num
  have hq8 : 8 ≤ Fintype.card K := by rw [hq]; norm_num
  have h15 : ∀ x : K, x ≠ 0 → x ^ 15 = 1 := fun x hx => by
    rw [← hN]; exact FiniteField.pow_card_sub_one_eq_one x hx
  have hcard15 : (univ.erase (0 : K)).card = 15 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, hq]; norm_num
  -- the cube has a kernel of order three
  have hG3 : (Gk 3 : Finset K).card = 3 := by
    rcases card_Gk_cases (by norm_num) (cube_APN (K := K)) with h1 | h3
    · exfalso
      obtain ⟨a, ha⟩ := card_eq_one.mp h1
      have h1a : (1 : K) = a := by
        have : (1 : K) ∈ (Gk 3 : Finset K) := one_mem_Gk
        rwa [ha, mem_singleton] at this
      have hsub : univ.erase (0 : K) ⊆ univ.filter fun x : K => x ^ 5 = 1 := by
        intro x hx
        have hx0 := ne_of_mem_erase hx
        have : x ^ 5 ∈ (Gk 3 : Finset K) := by
          rw [mem_Gk, ← pow_mul]; exact h15 x hx0
        rw [ha, mem_singleton, ← h1a] at this
        simpa using this
      have := (card_le_card hsub).trans (card_filter_pow_le (by norm_num) 1)
      omega
    · exact h3
  obtain ⟨ω, hω, hω1⟩ := exists_mem_ne (s := (Gk 3 : Finset K)) (by omega) (1 : K)
  have hω3 := mem_Gk.mp hω
  have hω0 := ne_zero_of_mem_Gk (by norm_num) hω
  have hωs : ω ^ 2 + ω + 1 = 0 := by
    have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hω1
    · exact h
  have hωd : ω ^ d = ω ^ (d % 3) := by
    conv_lhs => rw [← Nat.div_add_mod d 3]
    rw [pow_add, pow_mul, hω3, one_pow, one_mul]
  -- an element of order five
  obtain ⟨ζ, hζ5, hζ1⟩ : ∃ ζ : K, ζ ^ 5 = 1 ∧ ζ ^ 3 ≠ 1 := by
    by_contra hcon
    push Not at hcon
    have hsub : univ.erase (0 : K) ⊆ Gk 3 := by
      intro x hx
      have hx0 := ne_of_mem_erase hx
      rw [mem_Gk]
      by_contra hx3
      have h5 : (x ^ 3) ^ 5 = 1 := by rw [← pow_mul]; exact h15 x hx0
      have h33 := hcon _ h5
      -- (x^3)^3 = 1 and (x^3)^5 = 1 give x^3 = 1
      apply hx3
      have e : ((x ^ 3) ^ 3) ^ 2 = (x ^ 3) ^ 5 * x ^ 3 := by ring
      rw [h33, h5, one_pow, one_mul] at e
      exact e.symm
    have := card_le_card hsub
    omega
  have hω2 : ω ^ 2 ≠ 1 := sq_ne_one hω1
  rcases card_Gk_cases hd hf with h1 | h3
  · exfalso
    have hinj := injective_of_card_Gk_one hd h1
    have hmod3 : d % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have quadω : ∀ {A B : K}, ({A, B} : Finset K) = {ω, ω ^ 2} → ω ^ d = A →
        (ω ^ 2) ^ d = B → False := by
      intro A B hAB hA hB
      have hsum : A + B = ω + ω ^ 2 := by
        have h1 := congrArg (fun s : Finset K => ∑ x ∈ s, x) hAB
        have hAB' : A ≠ B := by
          intro h; rw [h, pair_eq_singleton] at hAB
          have := congrArg Finset.card hAB
          rw [card_singleton, card_pair (Ne.symm (sq_ne_self hω0 hω1))] at this
          omega
        rwa [sum_pair hAB', sum_pair (Ne.symm (sq_ne_self hω0 hω1))] at h1
      have := quad_of_APN hf (x1 := 0) (x2 := 1) (x3 := ω) (x4 := ω ^ 2)
        (by linear_combination hωs) (by
          simp only [zero_pow hd.ne', one_pow, hA, hB]
          linear_combination hsum + hωs)
      rcases this with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact zero_ne_one h
      · exact hω0 h.symm
      · exact pow_ne_zero 2 hω0 h.symm
    interval_cases hr : d % 3
    · apply hω1; apply hinj; simp only; rw [hωd, pow_zero, one_pow]
    · refine quadω rfl (by rw [hωd, pow_one]) ?_
      rw [← pow_mul, mul_comm, pow_mul, hωd, pow_one]
    · refine quadω (pair_comm _ _) (by rw [hωd]) ?_
      rw [← pow_mul, mul_comm, pow_mul, hωd, ← pow_mul]
      rw [show 2 * 2 = 3 + 1 by norm_num, pow_add, hω3, one_mul, pow_one]
  · have hG := Gk_eq_Gk3 hd hf h3
    have hωGd : ω ^ d = 1 := by
      have : ω ∈ (Gk d : Finset K) := hG ▸ hω
      exact mem_Gk.mp this
    have hd3 : d % 3 = 0 := by
      have hmod3 : d % 3 < 3 := Nat.mod_lt _ (by norm_num)
      interval_cases hr : d % 3
      · rfl
      · exfalso; apply hω1; rw [← hωGd, hωd, pow_one]
      · exfalso; exact hω2 (by rw [← hωGd, hωd])
    have hd5 : d % 5 ≠ 0 := by
      intro h5
      apply hζ1
      have : ζ ^ d = 1 := by
        rw [← Nat.div_add_mod d 5, h5, add_zero, pow_mul, hζ5, one_pow]
      have : ζ ∈ (Gk 3 : Finset K) := hG ▸ mem_Gk.mpr this
      exact mem_Gk.mp this
    have hmod : ∀ x : K, x ≠ 0 → x ^ d = x ^ (d % 15) := fun x hx => by
      rw [pow_eq_pow_mod hx, hN]
    have extend : ∀ g : K → K, g 0 = 0 → (∀ x, x ≠ 0 → x ^ d = g x) → ∀ x, x ^ d = g x := by
      intro g hg0 h x
      by_cases hx : x = 0
      · rw [hx, zero_pow hd.ne', hg0]
      · exact h x hx
    have hr15 : d % 15 = 3 ∨ d % 15 = 6 ∨ d % 15 = 9 ∨ d % 15 = 12 := by omega
    rcases hr15 with h | h | h | h
    · exact ⟨0, extend _ (by simp) fun x hx => by rw [hmod x hx, h]; simp⟩
    · exact ⟨1, extend _ (by simp) fun x hx => by rw [hmod x hx, h, ← pow_mul]; norm_num⟩
    · refine ⟨3, extend _ (by simp) fun x hx => ?_⟩
      rw [hmod x hx, h, ← pow_mul]
      norm_num
      rw [show 24 = 9 + 15 by norm_num, pow_add, h15 x hx, mul_one]
    · exact ⟨2, extend _ (by simp) fun x hx => by rw [hmod x hx, h, ← pow_mul]; norm_num⟩

end Small

/-! ## Graphs, exclude multiplicities and maximal Sidon sets -/

section Graph

/-- A finite subset of an abelian group is (binary) Sidon if the sum of two distinct elements
determines the unordered pair. -/
def IsBinarySidon {G : Type*} [AddCommGroup G] (S : Finset G) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ e ∈ S, a ≠ b → c ≠ e → a + b = c + e →
    (a = c ∧ b = e) ∨ (a = e ∧ b = c)

/-- A Sidon set is maximal if no point outside it can be adjoined. -/
def IsMaximalBinarySidon {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G) : Prop :=
  IsBinarySidon S ∧ ∀ p, p ∉ S → ¬ IsBinarySidon (insert p S)

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

/-- The graph `S = {(x, f x)}` in `K × K`. -/
def graph (f : K → K) : Finset (K × K) := univ.image fun x => (x, f x)

/-- The exclude multiplicity `m(p)`: the number of unordered triples of distinct graph points
(three-element subsets of the graph) whose sum is `p`. -/
def exclMult (f : K → K) (p : K × K) : ℕ :=
  (((graph f).powersetCard 3).filter fun T => ∑ r ∈ T, r = p).card

theorem mem_graph {f : K → K} {p : K × K} : p ∈ graph f ↔ p.2 = f p.1 := by
  simp only [graph, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩; rfl
  · intro h; exact ⟨p.1, by rw [← h]⟩

theorem graph_isBinarySidon {f : K → K} (hf : IsAPN f) : IsBinarySidon (graph f) := by
  have two : (2 : K) = 0 := two_eq
  intro A hA B hB C hC E hE hAB hCE hsum
  rw [mem_graph] at hA hB hC hE
  obtain ⟨x, fx⟩ := A; obtain ⟨y, fy⟩ := B; obtain ⟨u, fu⟩ := C; obtain ⟨w, fw⟩ := E
  simp only at hA hB hC hE
  subst hA hB hC hE
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at hsum
  have h1 : x + y + u + w = 0 := by linear_combination hsum.1 + (u + w) * two
  have h2 : f x + f y + f u + f w = 0 := by linear_combination hsum.2 + (f u + f w) * two
  rcases quad_of_APN hf h1 h2 with ⟨h, _⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact absurd (by rw [h]) hAB
  · left; constructor <;> simp [h, h']
  · right; constructor <;> simp [h, h']

theorem triple_mem {f : K → K} {x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({(x, f x), (y, f y), (z, f z)} : Finset (K × K)) ∈ (graph f).powersetCard 3 ∧
      ∑ r ∈ ({(x, f x), (y, f y), (z, f z)} : Finset (K × K)), r =
        (x + y + z, f x + f y + f z) := by
  have hn1 : (x, f x) ∉ ({(y, f y), (z, f z)} : Finset (K × K)) := by
    simp [hxy, hxz]
  have hn2 : (y, f y) ≠ (z, f z) := by simp [hyz]
  refine ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
  · intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rw [mem_graph]; rcases hr with rfl | rfl | rfl <;> rfl
  · rw [card_insert_of_notMem hn1, card_pair hn2]
  · rw [sum_insert hn1, sum_pair hn2]
    simp only [Prod.mk_add_mk, Prod.mk.injEq]; constructor <;> ring

theorem one_le_exclMult_of_rep {f : K → K} {a b : K} (h : Rep f a b) :
    1 ≤ exclMult f (a, b) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hs, hc⟩ := h
  obtain ⟨hmem, hsum⟩ := triple_mem (f := f) hxy hxz hyz
  refine card_pos.mpr ⟨_, mem_filter.mpr ⟨hmem, ?_⟩⟩
  rw [hsum, hs, hc]

theorem distinct_of_off_graph {f : K → K} {a b x y z : K} (hab : b ≠ f a)
    (hs : x + y + z = a) (hc : f x + f y + f z = b) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have two : (2 : K) = 0 := two_eq
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; apply hab
    have h1 : z = a := by linear_combination hs + (-x) * two
    rw [← h1]; linear_combination -hc + (f x) * two
  · rintro rfl; apply hab
    have h1 : y = a := by linear_combination hs + (-x) * two
    rw [← h1]; linear_combination -hc + (f x) * two
  · rintro rfl; apply hab
    have h1 : x = a := by linear_combination hs + (-y) * two
    rw [← h1]; linear_combination -hc + (f y) * two

theorem rep_of_Cnt_pos {f : K → K} {a b : K} (hab : b ≠ f a) (h : 0 < Cnt f a b) :
    Rep f a b := by
  by_contra hR
  have : Cnt f a b = 0 := by
    unfold Cnt
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun z _ => ?_
    rw [ite_eq_right_iff]
    rintro ⟨hs, hc⟩
    obtain ⟨h1, h2, h3⟩ := distinct_of_off_graph hab hs hc
    exact absurd ⟨x, y, z, h1, h2, h3, hs, hc⟩ hR
  omega

theorem Cnt_le_six_mul {f : K → K} {a b : K} (hab : b ≠ f a) :
    Cnt f a b ≤ 6 * (exclMult f (a, b) : ℤ) := by
  set O := (univ : Finset (K × K × K)).filter
    (fun t => t.1 + t.2.1 + t.2.2 = a ∧ f t.1 + f t.2.1 + f t.2.2 = b) with hO
  have hC : Cnt f a b = (O.card : ℤ) := by
    rw [hO, natCast_card_filter]
    simp only [Cnt, Fintype.sum_prod_type]
  rw [hC]
  set φ : K × K × K → Finset (K × K) := fun t =>
    {(t.1, f t.1), (t.2.1, f t.2.1), (t.2.2, f t.2.2)} with hφ
  have hmaps : ∀ t ∈ O, φ t ∈ ((graph f).powersetCard 3).filter fun T => ∑ r ∈ T, r = (a, b) := by
    intro t ht
    simp only [hO, mem_filter, mem_univ, true_and] at ht
    obtain ⟨h1, h2, h3⟩ := distinct_of_off_graph hab ht.1 ht.2
    obtain ⟨hmem, hsum⟩ := triple_mem (f := f) h1 h2 h3
    exact mem_filter.mpr ⟨hmem, by rw [hφ]; simp only; rw [hsum, ht.1, ht.2]⟩
  have hle := card_le_mul_card_image_of_maps_to hmaps 6 ?_
  · unfold exclMult; exact_mod_cast hle
  intro T _
  by_cases hne : (O.filter fun t => φ t = T).Nonempty
  · obtain ⟨⟨x0, y0, z0⟩, ht0⟩ := hne
    simp only [mem_filter] at ht0
    refine le_trans (card_le_card (t := {(x0, y0, z0), (x0, z0, y0), (y0, x0, z0), (y0, z0, x0),
      (z0, x0, y0), (z0, y0, x0)}) ?_) card_le_six
    rintro ⟨x, y, z⟩ ht
    simp only [mem_filter, hO, mem_univ, true_and] at ht
    obtain ⟨⟨hs, hc⟩, hT⟩ := ht
    obtain ⟨hxy, hxz, hyz⟩ := distinct_of_off_graph hab hs hc
    have hTT : φ (x, y, z) = φ (x0, y0, z0) := hT.trans ht0.2.symm
    have mx : x = x0 ∨ x = y0 ∨ x = z0 := by
      have : (x, f x) ∈ φ (x0, y0, z0) := by rw [← hTT]; simp [hφ]
      simp only [hφ, mem_insert, mem_singleton, Prod.mk.injEq] at this
      rcases this with h | h | h
      · exact Or.inl h.1
      · exact Or.inr (Or.inl h.1)
      · exact Or.inr (Or.inr h.1)
    have my : y = x0 ∨ y = y0 ∨ y = z0 := by
      have : (y, f y) ∈ φ (x0, y0, z0) := by rw [← hTT]; simp [hφ]
      simp only [hφ, mem_insert, mem_singleton, Prod.mk.injEq] at this
      rcases this with h | h | h
      · exact Or.inl h.1
      · exact Or.inr (Or.inl h.1)
      · exact Or.inr (Or.inr h.1)
    have mz : z = x0 ∨ z = y0 ∨ z = z0 := by
      have : (z, f z) ∈ φ (x0, y0, z0) := by rw [← hTT]; simp [hφ]
      simp only [hφ, mem_insert, mem_singleton, Prod.mk.injEq] at this
      rcases this with h | h | h
      · exact Or.inl h.1
      · exact Or.inr (Or.inl h.1)
      · exact Or.inr (Or.inr h.1)
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    rcases mx with h1 | h1 | h1 <;> rcases my with h2 | h2 | h2 <;>
      rcases mz with h3 | h3 | h3 <;>
      first
        | exact absurd (h1.trans h2.symm) hxy
        | exact absurd (h1.trans h3.symm) hxz
        | exact absurd (h2.trans h3.symm) hyz
        | simp only [h1, h2, h3, true_and, and_true, or_true, true_or]
  · rw [not_nonempty_iff_eq_empty.mp hne]; simp

theorem not_sidon_insert {f : K → K} {a b : K} (hab : b ≠ f a) (h : Rep f a b) :
    ¬ IsBinarySidon (insert (a, b) (graph f)) := by
  have two : (2 : K) = 0 := two_eq
  obtain ⟨x, y, z, hxy, hxz, hyz, hs, hc⟩ := h
  have hp : (a, b) ∉ graph f := by rw [mem_graph]; exact hab
  intro hS
  have hmem : ∀ w, (w, f w) ∈ insert (a, b) (graph f) := fun w =>
    mem_insert_of_mem (mem_graph.mpr rfl)
  have hne : ∀ w, (a, b) ≠ (w, f w) := fun w h => hp (h ▸ mem_graph.mpr rfl)
  have := hS (a, b) (mem_insert_self _ _) (x, f x) (hmem x) (y, f y) (hmem y) (z, f z) (hmem z)
    (hne x) (by simp [hyz]) (by
      simp only [Prod.mk_add_mk, Prod.mk.injEq]
      constructor
      · linear_combination -hs + x * two
      · linear_combination -hc + f x * two)
  rcases this with ⟨h, _⟩ | ⟨h, _⟩
  · exact hne y h
  · exact hne z h

end Graph

/-! ## Main theorems for an arbitrary field of order `2^n` -/

section Main

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
variable {n d : ℕ}

theorem card_ge_of_three_le (hq : Fintype.card K = 2 ^ n) {m : ℕ} (hm : m ≤ n) :
    2 ^ m ≤ Fintype.card K := by
  rw [hq]; exact Nat.pow_le_pow_right (by norm_num) hm

/-- For a nonzero first coordinate the ordered count satisfies `44 C(p) ≥ 3q - 88`. -/
theorem Cnt_bound (hq : Fintype.card K = 2 ^ n) (hn : 3 ≤ n) (hd : 0 < d)
    (hf : IsAPN (fun x : K => x ^ d)) {a b : K} (ha : a ≠ 0) (hab : b ≠ a ^ d) :
    3 * (Fintype.card K : ℤ) - 88 ≤ 44 * Cnt (fun x : K => x ^ d) a b := by
  have had : a ^ d ≠ 0 := pow_ne_zero _ ha
  by_cases hb : b = 0
  · have := Cnt_scale d ha 1 0
    rw [mul_one, mul_zero, ← hb] at this
    rw [this]; rw [hb]; exact horizontal_bound hq hn hd hf
  · set t := b / a ^ d with ht
    have hbt : b = a ^ d * t := by rw [ht, mul_div_cancel₀ _ had]
    have := Cnt_scale d ha 1 t
    rw [mul_one, ← hbt] at this
    rw [this]
    refine moment_bound hq (by omega) hd hf ?_ ?_
    · exact div_ne_zero hb had
    · intro h1; apply hab; rw [hbt, h1, mul_one]

/-- Every point off the graph of an APN power is a sum of three distinct graph points. -/
theorem rep_all (hq : Fintype.card K = 2 ^ n) (hn : 3 ≤ n) (hd : 0 < d)
    (hf : IsAPN (fun x : K => x ^ d)) {a b : K} (hab : b ≠ a ^ d) :
    Rep (fun x : K => x ^ d) a b := by
  rcases (show n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with h3 | h4 | h5
  · subst h3
    obtain ⟨j, hj⟩ := classify3 hq hd hf
    exact twisted_rep hq le_rfl j hj hab
  · subst h4
    obtain ⟨j, hj⟩ := classify4 hq hd hf
    exact twisted_rep hq (by norm_num) j hj hab
  · have hq32 : (32 : ℤ) ≤ Fintype.card K := by
      have := card_ge_of_three_le hq h5
      exact_mod_cast (show 32 ≤ Fintype.card K by simpa using this)
    by_cases ha : a = 0
    · subst ha
      rw [zero_pow hd.ne'] at hab
      exact vertical_pos hq hn hd hf hab
    · refine rep_of_Cnt_pos hab ?_
      have := Cnt_bound hq hn hd hf ha hab
      omega

/-- The graph of an APN power function is a maximal binary Sidon set. -/
theorem maximal_sidon (hq : Fintype.card K = 2 ^ n) (hn : 3 ≤ n) (hd : 0 < d)
    (hf : IsAPN (fun x : K => x ^ d)) :
    IsMaximalBinarySidon (graph (fun x : K => x ^ d)) := by
  refine ⟨graph_isBinarySidon hf, fun p hp => ?_⟩
  obtain ⟨a, b⟩ := p
  have hab : b ≠ a ^ d := fun h => hp (mem_graph.mpr h)
  exact not_sidon_insert hab (rep_all hq hn hd hf hab)

theorem exclMult_pos (hq : Fintype.card K = 2 ^ n) (hn : 3 ≤ n) (hd : 0 < d)
    (hf : IsAPN (fun x : K => x ^ d)) {p : K × K} (hp : p ∉ graph (fun x : K => x ^ d)) :
    1 ≤ exclMult (fun x : K => x ^ d) p := by
  obtain ⟨a, b⟩ := p
  have hab : b ≠ a ^ d := fun h => hp (mem_graph.mpr h)
  exact one_le_exclMult_of_rep (rep_all hq hn hd hf hab)

theorem exclMult_bound (hq : Fintype.card K = 2 ^ n) (hn : 3 ≤ n) (hd : 0 < d)
    (hf : IsAPN (fun x : K => x ^ d)) {p : K × K} (hp : p ∉ graph (fun x : K => x ^ d))
    (hp1 : p.1 ≠ 0) :
    ((2 : ℝ) ^ n) / 88 - 1 / 3 ≤ exclMult (fun x : K => x ^ d) p := by
  obtain ⟨a, b⟩ := p
  have hab : b ≠ a ^ d := fun h => hp (mem_graph.mpr h)
  have h1 := Cnt_bound hq hn hd hf hp1 hab
  have h2 := Cnt_le_six_mul (f := fun x : K => x ^ d) hab
  have h3 : 3 * (2 : ℤ) ^ n - 88 ≤ 264 * (exclMult (fun x : K => x ^ d) (a, b) : ℤ) := by
    have : (Fintype.card K : ℤ) = 2 ^ n := by rw [hq]; push_cast; ring
    rw [this] at h1; linarith
  have h4 : 3 * (2 : ℝ) ^ n - 88 ≤ 264 * (exclMult (fun x : K => x ^ d) (a, b) : ℝ) := by
    exact_mod_cast h3
  linarith

/-! ### The vertical axis -/

theorem Cnt_eq_card (f : K → K) (a b : K) :
    Cnt f a b = (((univ : Finset (K × K × K)).filter
      (fun t => t.1 + t.2.1 + t.2.2 = a ∧ f t.1 + f t.2.1 + f t.2.2 = b)).card : ℤ) := by
  rw [natCast_card_filter]
  simp only [Cnt, Fintype.sum_prod_type]

theorem Cnt_ge_pairs (hd : 0 < d) {b : K} (hb : b ≠ 0) (S : Finset (K × K))
    (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ^ d * (1 + ((p.1 + 1) ^ d + p.1 ^ d)) = b) :
    (S.card : ℤ) ≤ Cnt (fun x : K => x ^ d) 0 b := by
  have two : (2 : K) = 0 := two_eq
  rw [Cnt_eq_card]
  have hu0 : ∀ p ∈ S, p.2 ≠ 0 := by
    intro p hp h
    have := (hS p hp).2.2
    rw [h, zero_pow hd.ne', zero_mul] at this
    exact hb this.symm
  have := card_le_card_of_injOn (s := S)
    (t := (univ : Finset (K × K × K)).filter
      (fun t => t.1 + t.2.1 + t.2.2 = 0 ∧ t.1 ^ d + t.2.1 ^ d + t.2.2 ^ d = b))
    (fun p => (p.2, p.2 * p.1, p.2 * (p.1 + 1))) ?_ ?_
  · exact_mod_cast this
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    obtain ⟨_, _, h3⟩ := hS p hp
    refine ⟨by linear_combination (p.2 + p.2 * p.1) * two, ?_⟩
    rw [← h3]; simp only [mul_pow]; ring
  · intro p hp p' hp' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, _⟩ := h
    have hx : p.1 = p'.1 := by
      rw [h1] at h2
      exact mul_left_cancel₀ (hu0 p' hp') h2
    exact Prod.ext hx h1

theorem not_three_dvd_of_odd (hq : Fintype.card K = 2 ^ n) (hodd : Odd n) :
    ¬ 3 ∣ Fintype.card K - 1 := by
  obtain ⟨m, rfl⟩ := hodd
  rw [hq, pow_succ, pow_mul]
  have h4 : (2 ^ 2) ^ m % 3 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have hpos : 0 < (2 ^ 2) ^ m := by positivity
  omega

/-- **Vertical axis** (ALL-POWERS.md, Section 3): at `(0,b)`, `b ≠ 0`, the bound
`m ≥ 2^n/88 - 1/3` holds in odd dimension and, in every dimension, when `b` is not a cube. -/
theorem vertical_bound (hq : Fintype.card K = 2 ^ n) (hn : 3 ≤ n) (hd : 0 < d)
    (hf : IsAPN (fun x : K => x ^ d)) {b : K} (hb : b ≠ 0)
    (hcase : Odd n ∨ ¬ ∃ y : K, y ^ 3 = b) :
    3 * (Fintype.card K : ℤ) - 88 ≤ 264 * (exclMult (fun x : K => x ^ d) (0, b) : ℤ) := by
  have two : (2 : K) = 0 := two_eq
  have hq8 : 8 ≤ Fintype.card K := by
    have := card_ge_of_three_le hq hn; simpa using this
  have hoff : b ≠ (0 : K) ^ d := by rw [zero_pow hd.ne']; exact hb
  have h6 := Cnt_le_six_mul (f := fun x : K => x ^ d) hoff
  set φ : K → K := fun x => 1 + ((x + 1) ^ d + x ^ d) with hφ
  have hφ0 : ∀ x : K, x ≠ 0 → x ≠ 1 → φ x ≠ 0 := by
    intro x hx0 hx1 h
    exact D_ne_one hd hf hx0 hx1 (add_eq_zero_iff'.mp h).symm
  set Y := univ.filter fun x : K => x ≠ 0 ∧ x ≠ 1 with hY
  have hY2 : Fintype.card K - 2 ≤ Y.card := by
    have : Y = (univ.erase (0 : K)).erase 1 := by
      ext x; simp [hY, and_comm]
    rw [this]
    have h1 := card_erase_of_mem (s := univ.erase (0 : K)) (a := 1) (by simp)
    have h2 := card_erase_of_mem (s := (univ : Finset K)) (a := 0) (by simp)
    rw [card_univ] at h2
    omega
  rcases card_Gk_cases hd hf with h1 | h3
  · -- bijective power map: one representation for each `x ∉ {0,1}`
    have hbij : Function.Bijective (fun x : K => x ^ d) :=
      Finite.injective_iff_bijective.mp (injective_of_card_Gk_one hd h1)
    choose u hu using fun x : K => hbij.2 (b / φ x)
    set S := Y.image fun x => (x, u x) with hS
    have hSc : S.card = Y.card := card_image_of_injective _ (fun x y h => by
      simp only [Prod.mk.injEq] at h; exact h.1)
    have hC := Cnt_ge_pairs hd hb S (by
      intro p hp
      simp only [hS, mem_image, hY, mem_filter, mem_univ, true_and] at hp
      obtain ⟨x, ⟨hx0, hx1⟩, rfl⟩ := hp
      refine ⟨hx0, hx1, ?_⟩
      simp only at hu ⊢
      rw [hu x, div_mul_cancel₀ _ (hφ0 x hx0 hx1)])
    rw [hSc] at hC
    have : ((Fintype.card K - 2 : ℕ) : ℤ) ≤ Y.card := by exact_mod_cast hY2
    rw [Nat.cast_sub (by omega)] at this
    push_cast at this
    linarith
  · obtain ⟨hG, hG3, hk, hk0⟩ := kernel3_data hq8 hd hf h3
    set k := (Fintype.card K - 1) / 3 with hkdef
    set ω := b ^ k with hω
    have hω1 : ω ≠ 1 := by
      intro h
      rcases hcase with hodd | hnc
      · exact not_three_dvd_of_odd hq hodd ⟨k, hk.symm⟩
      · exact hnc ((image_iff (by norm_num) rfl hG3 hk hk0 hb).mpr h)
    have hω3 : ω ^ 3 = 1 := by
      rw [hω, ← pow_mul, mul_comm, hk, FiniteField.pow_card_sub_one_eq_one b hb]
    have hs : ω ^ 2 + ω + 1 = 0 := by
      have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sub_eq_zero.mp h) hω1
      · exact h
    set A1 := Y.filter fun x => φ x ^ k = 1 with hA1
    set Aw := Y.filter fun x => φ x ^ k = ω with hAw
    set Aw2 := Y.filter fun x => φ x ^ k = ω ^ 2 with hAw2
    have hcover : Y ⊆ A1 ∪ Aw ∪ Aw2 := by
      intro x hx
      have hx' := hx
      simp only [hY, mem_filter, mem_univ, true_and] at hx'
      set η := φ x ^ k
      have hη3 : η ^ 3 = 1 := by
        rw [← pow_mul, mul_comm, hk, FiniteField.pow_card_sub_one_eq_one _ (hφ0 x hx'.1 hx'.2)]
      have hprod : (η - 1) * (η - ω) * (η - ω ^ 2) = 0 := by
        linear_combination hη3 + (-η ^ 2 + η) * hs + (η - 1) * hω3
      simp only [mem_union, hA1, hAw, hAw2, mem_filter]
      rcases mul_eq_zero.mp hprod with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact Or.inl (Or.inl ⟨hx, sub_eq_zero.mp h⟩)
        · exact Or.inl (Or.inr ⟨hx, sub_eq_zero.mp h⟩)
      · exact Or.inr ⟨hx, sub_eq_zero.mp h⟩
    have hYle : Y.card ≤ A1.card + Aw.card + Aw2.card :=
      (card_le_card hcover).trans ((card_union_le _ _).trans (by
        have := card_union_le A1 Aw; omega))
    have hA1le : A1.card ≤ 2 * k := by
      have himg : A1.image φ ⊆ univ.filter fun y : K => y ^ k = 1 := by
        intro y hy
        simp only [mem_image, hA1, mem_filter] at hy
        obtain ⟨x, ⟨_, hx⟩, rfl⟩ := hy
        simp [hx]
      have h1 : (A1.image φ).card ≤ k := (card_le_card himg).trans (card_filter_pow_le hk0 1)
      have h2 : A1.card ≤ 2 * (A1.image φ).card := by
        refine card_le_mul_card_image A1 2 fun c _ => ?_
        refine le_trans (card_le_card fun x hx => ?_) (hf 1 one_ne_zero (c + 1))
        simp only [mem_filter, mem_univ, true_and, hφ] at hx ⊢
        linear_combination hx.2 + (-1 : K) * two
      omega
    have hAw2le : Aw2.card ≤ Aw.card := by
      refine card_le_card_of_injOn (fun x => x ^ 2) (fun x hx => ?_) ?_
      · simp only [coe_filter, hAw2, hAw, hY, mem_filter, mem_univ, true_and,
          Set.mem_ofPred_eq] at hx ⊢
        obtain ⟨⟨hx0, hx1⟩, hxk⟩ := hx
        refine ⟨⟨pow_ne_zero _ hx0, sq_ne_one hx1⟩, ?_⟩
        have hsq : φ (x ^ 2) = φ x ^ 2 := by
          simp only [hφ]
          have e1 : ((x + 1) ^ d) ^ 2 = (x ^ 2 + 1) ^ d := by
            rw [← pow_mul, mul_comm, pow_mul, show (x + 1) ^ 2 = x ^ 2 + 1 by
              linear_combination x * two]
          have e2 : (x ^ d) ^ 2 = (x ^ 2) ^ d := by rw [← pow_mul, mul_comm, pow_mul]
          rw [← e1, ← e2]
          linear_combination (-((x + 1) ^ d + x ^ d + (x + 1) ^ d * x ^ d)) * two
        rw [hsq, ← pow_mul, mul_comm, pow_mul, hxk, ← pow_mul]
        rw [show 2 * 2 = 3 + 1 by norm_num, pow_add, hω3, one_mul, pow_one]
      · intro x _ y _ h; exact sq_injective h
    -- three representations for each `x ∈ Aw`
    set S := (Aw ×ˢ (univ : Finset K)).filter fun p => p.2 ^ d * φ p.1 = b with hS
    have hSge : 3 * Aw.card ≤ S.card := by
      refine mul_card_image_le_card_of_maps_to (f := Prod.fst) (fun p hp => ?_) 3 fun x hx => ?_
      · simp only [hS, mem_filter, mem_product] at hp; exact hp.1.1
      · have hx' := hx
        simp only [hAw, hY, mem_filter, mem_univ, true_and] at hx'
        obtain ⟨⟨hx0, hx1⟩, hxk⟩ := hx'
        have hc0 : b / φ x ≠ 0 := div_ne_zero hb (hφ0 x hx0 hx1)
        have hck : (b / φ x) ^ k = 1 := by
          rw [div_pow, hxk, div_self (pow_ne_zero _ hb)]
        have hfc := fiber_card hd hG hG3 hk hk0 (b / φ x)
        simp only [hc0, hck, ↓reduceIte] at hfc
        have hinj : Function.Injective (fun u : K => (x, u)) := fun u v h => (Prod.mk.inj h).2
        have himg : ((univ.filter fun u : K => u ^ d = b / φ x).image fun u => (x, u)) ⊆
            S.filter fun p => p.1 = x := by
          intro p hp
          simp only [mem_image, mem_filter, mem_univ, true_and] at hp
          obtain ⟨u, hu, rfl⟩ := hp
          simp only [hS, mem_filter, mem_product, mem_univ, and_true, hx, hu,
            div_mul_cancel₀ _ (hφ0 x hx0 hx1)]
        calc 3 = (univ.filter fun u : K => u ^ d = b / φ x).card := hfc.symm
          _ = ((univ.filter fun u : K => u ^ d = b / φ x).image fun u => (x, u)).card :=
              (card_image_of_injective _ hinj).symm
          _ ≤ _ := card_le_card himg
    have hC := Cnt_ge_pairs hd hb S (by
      intro p hp
      simp only [hS, hAw, hY, mem_filter, mem_product, mem_univ, and_true, true_and] at hp
      exact ⟨hp.1.1.1, hp.1.1.2, hp.2⟩)
    have hk' : ((3 * k : ℕ) : ℤ) = ((Fintype.card K - 1 : ℕ) : ℤ) := by rw [hk]
    rw [Nat.cast_sub (by omega)] at hk'
    push_cast at hk'
    have hY2' : ((Fintype.card K - 2 : ℕ) : ℤ) ≤ Y.card := by exact_mod_cast hY2
    rw [Nat.cast_sub (by omega)] at hY2'
    push_cast at hY2'
    have e1 : (Y.card : ℤ) ≤ A1.card + Aw.card + Aw2.card := by exact_mod_cast hYle
    have e2 : (A1.card : ℤ) ≤ 2 * k := by exact_mod_cast hA1le
    have e3 : (Aw2.card : ℤ) ≤ Aw.card := by exact_mod_cast hAw2le
    have e4 : (3 * Aw.card : ℤ) ≤ S.card := by exact_mod_cast hSge
    linarith

theorem exclMult_vertical_bound (hq : Fintype.card K = 2 ^ n) (hn : 3 ≤ n) (hd : 0 < d)
    (hf : IsAPN (fun x : K => x ^ d)) {b : K} (hb : b ≠ 0)
    (hcase : Odd n ∨ ¬ ∃ y : K, y ^ 3 = b) :
    ((2 : ℝ) ^ n) / 88 - 1 / 3 ≤ exclMult (fun x : K => x ^ d) (0, b) := by
  have h := vertical_bound hq hn hd hf hb hcase
  have : (Fintype.card K : ℤ) = 2 ^ n := by rw [hq]; push_cast; ring
  rw [this] at h
  have h4 : 3 * (2 : ℝ) ^ n - 88 ≤ 264 * (exclMult (fun x : K => x ^ d) (0, b) : ℝ) := by
    exact_mod_cast h
  linarith

/-! ### Distance to other APN maps (Mihaila–Thornburgh, Lemma 3.1) -/

theorem good_eq_of_common {f : K → K} (hf : IsAPN f) {p : K × K} {T1 T2 : Finset (K × K)}
    (h1 : T1 ∈ (graph f).powersetCard 3) (h2 : T2 ∈ (graph f).powersetCard 3)
    (s1 : ∑ r ∈ T1, r = p) (s2 : ∑ r ∈ T2, r = p) {r : K × K} (hr1 : r ∈ T1) (hr2 : r ∈ T2) :
    T1 = T2 := by
  rw [mem_powersetCard] at h1 h2
  have c1 : (T1.erase r).card = 2 := by rw [card_erase_of_mem hr1, h1.2]
  have c2 : (T2.erase r).card = 2 := by rw [card_erase_of_mem hr2, h2.2]
  obtain ⟨Q1, R1, hQR1, e1⟩ := card_eq_two.mp c1
  obtain ⟨Q2, R2, hQR2, e2⟩ := card_eq_two.mp c2
  have hsum1 : r + (Q1 + R1) = p := by
    rw [← s1, ← insert_erase hr1, sum_insert (notMem_erase r T1), e1, sum_pair hQR1]
  have hsum2 : r + (Q2 + R2) = p := by
    rw [← s2, ← insert_erase hr2, sum_insert (notMem_erase r T2), e2, sum_pair hQR2]
  have hS := graph_isBinarySidon hf
  have mem1 : ∀ x ∈ T1.erase r, x ∈ graph f := fun x hx => h1.1 (mem_of_mem_erase hx)
  have mem2 : ∀ x ∈ T2.erase r, x ∈ graph f := fun x hx => h2.1 (mem_of_mem_erase hx)
  have hQ1 := mem1 Q1 (by rw [e1]; simp); have hR1 := mem1 R1 (by rw [e1]; simp)
  have hQ2 := mem2 Q2 (by rw [e2]; simp); have hR2 := mem2 R2 (by rw [e2]; simp)
  have heq : T1.erase r = T2.erase r := by
    rcases hS Q1 hQ1 R1 hR1 Q2 hQ2 R2 hR2 hQR1 hQR2
        (add_left_cancel (hsum1.trans hsum2.symm)) with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rw [e1, e2, a1, a2]
    · rw [e1, e2, a1, a2, pair_comm]
  rw [← insert_erase hr1, ← insert_erase hr2, heq]

theorem changed_ge (hf : IsAPN (fun x : K => x ^ d))
    {G : K → K} (hG : IsAPN G) {a : K} (ha : G a ≠ a ^ d) :
    1 + exclMult (fun x : K => x ^ d) (a, G a) ≤ (univ.filter fun x : K => G x ≠ x ^ d).card := by
  have two : (2 : K) = 0 := two_eq
  set F : K → K := fun x => x ^ d with hF
  set Ch := univ.filter fun x : K => G x ≠ x ^ d with hCh
  set Good := ((graph F).powersetCard 3).filter fun T => ∑ r ∈ T, r = (a, G a) with hGood
  have hex : ∀ T ∈ Good, ∃ r ∈ T, r.1 ∈ Ch.erase a := by
    intro T hT
    rw [hGood, mem_filter, mem_powersetCard] at hT
    obtain ⟨⟨hsub, hcard⟩, hsum⟩ := hT
    obtain ⟨P, Q, R, hPQ, hPR, hQR, rfl⟩ := card_eq_three.mp hcard
    have hP := hsub (by simp : P ∈ ({P, Q, R} : Finset (K × K)))
    have hQ := hsub (by simp : Q ∈ ({P, Q, R} : Finset (K × K)))
    have hR := hsub (by simp : R ∈ ({P, Q, R} : Finset (K × K)))
    rw [mem_graph] at hP hQ hR
    obtain ⟨x, fx⟩ := P; obtain ⟨y, fy⟩ := Q; obtain ⟨z, fz⟩ := R
    simp only at hP hQ hR
    subst hP hQ hR
    have hxy : x ≠ y := fun h => hPQ (by rw [h])
    have hxz : x ≠ z := fun h => hPR (by rw [h])
    have hyz : y ≠ z := fun h => hQR (by rw [h])
    obtain ⟨_, hs⟩ := triple_mem (f := F) hxy hxz hyz
    rw [hs, Prod.mk.injEq] at hsum
    obtain ⟨hs1, hs2⟩ := hsum
    have hxa : x ≠ a := by
      intro h; apply hyz
      exact add_eq_zero_iff'.mp (by linear_combination hs1 - h)
    have hya : y ≠ a := by
      intro h; apply hxz
      exact add_eq_zero_iff'.mp (by linear_combination hs1 - h)
    have hza : z ≠ a := by
      intro h; apply hxy
      exact add_eq_zero_iff'.mp (by linear_combination hs1 - h)
    by_contra hnone
    push Not at hnone
    have gx : G x = F x := by
      by_contra h
      exact hnone (x, F x) (by simp) (mem_erase.mpr ⟨hxa, by
        simp only [hCh, mem_filter, mem_univ, true_and]; exact h⟩)
    have gy : G y = F y := by
      by_contra h
      exact hnone (y, F y) (by simp) (mem_erase.mpr ⟨hya, by
        simp only [hCh, mem_filter, mem_univ, true_and]; exact h⟩)
    have gz : G z = F z := by
      by_contra h
      exact hnone (z, F z) (by simp) (mem_erase.mpr ⟨hza, by
        simp only [hCh, mem_filter, mem_univ, true_and]; exact h⟩)
    rcases quad_of_APN hG (x1 := x) (x2 := y) (x3 := z) (x4 := a)
        (by linear_combination hs1 + a * two)
        (by rw [gx, gy, gz]; linear_combination hs2 + G a * two) with
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hxy h
    · exact hxz h
    · exact hxa h
  choose! χ hχT hχCh using hex
  have hinj : Set.InjOn (fun T => (χ T).1) Good := by
    intro T1 hT1 T2 hT2 h
    have hT1' := hT1; have hT2' := hT2
    rw [mem_coe, hGood, mem_filter] at hT1' hT2'
    have hr1 := hχT T1 hT1
    have hm1 : χ T1 ∈ graph F := (mem_powersetCard.mp hT1'.1).1 hr1
    have hm2 : χ T2 ∈ graph F := (mem_powersetCard.mp hT2'.1).1 (hχT T2 hT2)
    have heq : χ T1 = χ T2 := by
      rw [mem_graph] at hm1 hm2
      simp only at h
      exact Prod.ext h (by rw [hm1, hm2, h])
    exact good_eq_of_common hf hT1'.1 hT2'.1 hT1'.2 hT2'.2 hr1 (heq ▸ hχT T2 hT2)
  have hle : Good.card ≤ (Ch.erase a).card :=
    card_le_card_of_injOn (fun T => (χ T).1) (fun T hT => hχCh T hT) hinj
  have haCh : a ∈ Ch := by simp [hCh, ha]
  rw [card_erase_of_mem haCh] at hle
  have : 1 ≤ Ch.card := card_pos.mpr ⟨a, haCh⟩
  have hm : exclMult F (a, G a) = Good.card := rfl
  omega

/-- Every APN map `G ≠ F` differs from the APN power `F` in at least two positions, and in at
least `2^n/88 + 2/3` positions; i.e. in at least `max{2, ⌈2^n/88 + 2/3⌉}` positions. -/
theorem distance_bound (hq : Fintype.card K = 2 ^ n) (hn : 3 ≤ n) (hd : 0 < d)
    (hf : IsAPN (fun x : K => x ^ d)) {G : K → K} (hG : IsAPN G)
    (hne : G ≠ fun x : K => x ^ d) :
    2 ≤ (univ.filter fun x : K => G x ≠ x ^ d).card ∧
      ((2 : ℝ) ^ n) / 88 + 2 / 3 ≤ (univ.filter fun x : K => G x ≠ x ^ d).card := by
  obtain ⟨a, ha⟩ : ∃ a, G a ≠ a ^ d := by
    by_contra h; push Not at h; exact hne (funext h)
  have hp : ∀ a, G a ≠ a ^ d → (a, G a) ∉ graph (fun x : K => x ^ d) :=
    fun a ha h => ha (mem_graph.mp h)
  have h2 : 2 ≤ (univ.filter fun x : K => G x ≠ x ^ d).card := by
    have := changed_ge hf hG ha
    have := exclMult_pos hq hn hd hf (hp a ha)
    omega
  refine ⟨h2, ?_⟩
  obtain ⟨a', ha'mem, ha'0⟩ := exists_mem_ne
    (s := univ.filter fun x : K => G x ≠ x ^ d) (by omega) (0 : K)
  have ha' : G a' ≠ a' ^ d := (mem_filter.mp ha'mem).2
  have h1 := changed_ge hf hG ha'
  have hb := exclMult_bound hq hn hd hf (hp a' ha') ha'0
  have h1' : (1 : ℝ) + exclMult (fun x : K => x ^ d) (a', G a') ≤
      (univ.filter fun x : K => G x ≠ x ^ d).card := by exact_mod_cast h1
  linarith

end Main

/-! ## The statement over `GaloisField 2 n` -/

section GF

theorem card_galoisField (n : ℕ) (hn : n ≠ 0) [Fintype (GaloisField 2 n)] :
    Fintype.card (GaloisField 2 n) = 2 ^ n := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn]

/-- **Main theorem** (ALL-POWERS.md). Let `n ≥ 3` and let `F(x) = x^d`, `d > 0`, be almost
perfect nonlinear on `GF(2^n)`. Then the graph of `F` is a maximal binary Sidon set, every
point off the graph has exclude multiplicity at least one, and every point off the graph with
nonzero first coordinate has exclude multiplicity at least `2^n/88 - 1/3`. -/
theorem apn_power_exclude_multiplicity (n : ℕ) (hn : 3 ≤ n) [Fintype (GaloisField 2 n)]
    [DecidableEq (GaloisField 2 n)] (d : ℕ) (hd : 0 < d)
    (hf : IsAPN (fun x : GaloisField 2 n => x ^ d)) :
    IsMaximalBinarySidon (graph (fun x : GaloisField 2 n => x ^ d)) ∧
      (∀ p ∉ graph (fun x : GaloisField 2 n => x ^ d),
        1 ≤ exclMult (fun x : GaloisField 2 n => x ^ d) p) ∧
      (∀ p ∉ graph (fun x : GaloisField 2 n => x ^ d), p.1 ≠ 0 →
        ((2 : ℝ) ^ n) / 88 - 1 / 3 ≤ exclMult (fun x : GaloisField 2 n => x ^ d) p) := by
  have hq := card_galoisField n (by omega)
  exact ⟨maximal_sidon hq hn hd hf, fun p hp => exclMult_pos hq hn hd hf hp,
    fun p hp hp1 => exclMult_bound hq hn hd hf hp hp1⟩

/-- **Vertical axis** (ALL-POWERS.md, Section 3): at an off-graph point `(0, b)` the same
quantitative bound holds whenever `n` is odd or `b` is not a cube; the only possible
exceptions are the nonzero cubes in even dimension. -/
theorem apn_power_vertical (n : ℕ) (hn : 3 ≤ n) [Fintype (GaloisField 2 n)]
    [DecidableEq (GaloisField 2 n)] (d : ℕ) (hd : 0 < d)
    (hf : IsAPN (fun x : GaloisField 2 n => x ^ d)) (b : GaloisField 2 n) (hb : b ≠ 0)
    (hcase : Odd n ∨ ¬ ∃ y : GaloisField 2 n, y ^ 3 = b) :
    ((2 : ℝ) ^ n) / 88 - 1 / 3 ≤ exclMult (fun x : GaloisField 2 n => x ^ d) (0, b) :=
  exclMult_vertical_bound (card_galoisField n (by omega)) hn hd hf hb hcase

/-- **Distance consequence** (ALL-POWERS.md, Section 5): every APN map `G` on `GF(2^n)` other
than the APN power `x ↦ x^d` differs from it in at least `max{2, ⌈2^n/88 + 2/3⌉}` inputs. -/
theorem apn_power_distance (n : ℕ) (hn : 3 ≤ n) [Fintype (GaloisField 2 n)]
    [DecidableEq (GaloisField 2 n)] (d : ℕ) (hd : 0 < d)
    (hf : IsAPN (fun x : GaloisField 2 n => x ^ d)) (G : GaloisField 2 n → GaloisField 2 n)
    (hG : IsAPN G) (hne : G ≠ fun x => x ^ d) :
    2 ≤ (univ.filter fun x => G x ≠ x ^ d).card ∧
      ((2 : ℝ) ^ n) / 88 + 2 / 3 ≤ (univ.filter fun x => G x ≠ x ^ d).card :=
  distance_bound (card_galoisField n (by omega)) hn hd hf hG hne

end GF

end DobbertinExcludeMultiplicities

