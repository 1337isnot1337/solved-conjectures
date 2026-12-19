import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Fintype.Pigeonhole

/-!
# APN switches of the inverse function

Formalization of `results/inverse-apn-switching` (Theorem 1 of `PROOF.md`).

Let `K = GF(2^n)` (`GaloisField 2 n`) with `n ≥ 3` odd, `I(x) = x⁻¹` (Lean's `0⁻¹ = 0`),
`u ≠ 0` and `f : K → ZMod 2`. Then `I + u f` is APN if and only if
`f(x) = c + Tr(A x + B I(x))` with `c ∈ 𝔽₂`, `A, B ∈ K` and `Tr(B u) = 0`
(`inverse_switch_isAPN_iff`). Consequences: every such switch is EA-equivalent to inversion
(`inverse_switch_EA`) and there are exactly `2^(2n)` such `f` (`inverse_switch_card`).

The proof follows the repository argument: the Edel–Pott four-point test, the common-parameter
pair identity (1), coefficient extraction from the Laurent polynomial `P_k` with the binary
weight bound (Lucas' theorem), the doubling-orbit argument on power-sum moments, inversion of the
moments, and the separate quadruples fixing `Tr(B) = 0` and `f(0) = c`.
-/

set_option linter.unusedSectionVars false

namespace InverseAPNSwitching

open Finset

/-- `F : K → K` is almost perfect nonlinear (APN): for every `a ≠ 0` and every `b`, the
equation `F (x + a) + F x = b` has at most two solutions `x`. -/
def IsAPN {K : Type*} [Field K] (F : K → K) : Prop :=
  ∀ a : K, a ≠ 0 → ∀ b : K, {x : K | F (x + a) + F x = b}.ncard ≤ 2

section Defs
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]


/-- Finset form of the APN condition. -/
def IsAPNFin (F : K → K) : Prop :=
  ∀ a : K, a ≠ 0 → ∀ b : K, (univ.filter (fun x => F (x + a) + F x = b)).card ≤ 2

/-- No four distinct inputs with sum zero have output sum zero. -/
def No4 (F : K → K) : Prop :=
  ∀ x₁ x₂ x₃ x₄ : K, x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₂ ≠ x₃ → x₂ ≠ x₄ → x₃ ≠ x₄ →
    x₁ + x₂ + x₃ + x₄ = 0 → F x₁ + F x₂ + F x₃ + F x₄ ≠ 0

theorem isAPN_iff_fin (F : K → K) : IsAPN F ↔ IsAPNFin F := by
  unfold IsAPN IsAPNFin
  have : ∀ a b : K, {x : K | F (x + a) + F x = b}.ncard =
      (univ.filter (fun x => F (x + a) + F x = b)).card := by
    intro a b
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  simp only [this]

end Defs

section CharTwo
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

omit [Fintype K] [DecidableEq K] in
theorem two_eq_zero' : (2 : K) = 0 := CharTwo.two_eq_zero

theorem isAPN_iff_no4 (F : K → K) : IsAPN F ↔ No4 F := by
  have h2 : (2 : K) = 0 := two_eq_zero'
  rw [isAPN_iff_fin]
  constructor
  · intro h x₁ x₂ x₃ x₄ h12 h13 h14 h23 h24 h34 hs hF
    have ha : x₁ + x₂ ≠ 0 := by
      intro h0; exact h12 (CharTwo.add_eq_zero.mp h0)
    have hx4 : x₄ = x₁ + x₂ + x₃ := by linear_combination hs - (x₁ + x₂ + x₃) * h2
    have hsub : ({x₁, x₂, x₃, x₄} : Finset K) ⊆
        univ.filter (fun x => F (x + (x₁ + x₂)) + F x = F x₂ + F x₁) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      simp only [mem_filter, mem_univ, true_and]
      rcases hx with h' | h' | h' | h' <;> rw [h']
      · rw [show x₁ + (x₁ + x₂) = x₂ by linear_combination x₁ * h2]
      · rw [show x₂ + (x₁ + x₂) = x₁ by linear_combination x₂ * h2, add_comm]
      · rw [show x₃ + (x₁ + x₂) = x₄ by rw [hx4]; ring]
        linear_combination hF - (F x₁ + F x₂) * h2
      · rw [show x₄ + (x₁ + x₂) = x₃ by rw [hx4]; linear_combination (x₁ + x₂) * h2]
        linear_combination hF - (F x₁ + F x₂) * h2
    have hc : ({x₁, x₂, x₃, x₄} : Finset K).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair h34]
      · simp [h23, h24]
      · simp [h12, h13, h14]
    have := card_le_card hsub
    have := h _ ha (F x₂ + F x₁)
    omega
  · intro h a ha b
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨x, hx, y, hy, w, hw, hxy, hxw, hyw⟩ := two_lt_card.mp hlt
    simp only [mem_filter, mem_univ, true_and] at hx hy hw
    have key : ∀ z, z ≠ x → z ≠ x + a → F (z + a) + F z = b → False := by
      intro z hzx hza hz
      refine h x (x + a) z (z + a) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro e; apply ha; linear_combination -e
      · exact fun e => hzx e.symm
      · intro e; apply hza; linear_combination -e - a * h2
      · exact fun e => hza e.symm
      · intro e; apply hzx; linear_combination -e
      · intro e; apply ha; linear_combination -e
      · linear_combination (x + z + a) * h2
      · linear_combination hx + hz + b * h2
    by_cases hya : y = x + a
    · exact key w (Ne.symm hxw) (by rw [← hya]; exact Ne.symm hyw) hw
    · exact key y (Ne.symm hxy) hya hy

end CharTwo

section Trace
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

/-- The absolute trace written as the sum of the Frobenius powers `x ^ (2 ^ i)`, `i < n`. -/
def T (n : ℕ) (x : K) : K := ∑ i ∈ range n, x ^ (2 ^ i)

omit [Fintype K] [DecidableEq K] in
theorem frob_add (x y : K) (i : ℕ) : (x + y) ^ (2 ^ i) = x ^ (2 ^ i) + y ^ (2 ^ i) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact add_pow_char_pow x y 2 i

omit [Fintype K] [DecidableEq K] in
theorem T_add (n : ℕ) (x y : K) : T n (x + y) = T n x + T n y := by
  simp only [T, frob_add, sum_add_distrib]

omit [Fintype K] [DecidableEq K] [CharP K 2] in
theorem T_zero (n : ℕ) : T n (0 : K) = 0 := by
  simp [T]

variable {n : ℕ}

omit [DecidableEq K] [CharP K 2] in
theorem pow_two_pow_n (hq : Fintype.card K = 2 ^ n) (x : K) : x ^ (2 ^ n) = x := by
  rw [← hq]; exact FiniteField.pow_card x

omit [DecidableEq K] [CharP K 2] in
theorem T_sq (hq : Fintype.card K = 2 ^ n) (x : K) : T n (x ^ 2) = T n x := by
  have h1 : ∑ i ∈ range (n + 1), x ^ (2 ^ i) = T n x + x ^ (2 ^ n) := by
    rw [sum_range_succ]; rfl
  rw [sum_range_succ', pow_zero, pow_one, pow_two_pow_n hq] at h1
  have h2 : T n (x ^ 2) = ∑ i ∈ range n, x ^ (2 ^ (i + 1)) := by
    unfold T; refine sum_congr rfl (fun i _ => ?_)
    rw [← pow_mul, pow_succ']
  rw [h2]; exact add_right_cancel h1

omit [DecidableEq K] in
theorem T_idem (hq : Fintype.card K = 2 ^ n) (x : K) : T n x ^ 2 = T n x := by
  conv_rhs => rw [← T_sq hq x]
  unfold T
  rw [CharTwo.sum_sq]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← pow_mul, ← pow_mul, mul_comm]

omit [DecidableEq K] in
theorem T_cases (hq : Fintype.card K = 2 ^ n) (x : K) : T n x = 0 ∨ T n x = 1 := by
  have h := T_idem hq x
  have : T n x * (T n x - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h' | h'
  · exact Or.inl h'
  · exact Or.inr (sub_eq_zero.mp h')

omit [Fintype K] [DecidableEq K] in
theorem T_one (hn : Odd n) : T n (1 : K) = 1 := by
  simp only [T, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  have : ¬ Even n := Nat.not_even_iff_odd.mpr hn
  rw [CharTwo.natCast_eq_ite]; simp [this]

omit [DecidableEq K] in
theorem T_artin (hq : Fintype.card K = 2 ^ n) (t : K) : T n (t ^ 2 + t) = 0 := by
  rw [T_add, T_sq hq, CharTwo.add_self_eq_zero]

omit [Fintype K] [DecidableEq K] in
theorem T_add_one (hn : Odd n) (x : K) :
    T n (x + 1) = T n x + 1 := by
  rw [T_add, T_one hn]

/-- Additive Hilbert 90 in characteristic two: trace-zero elements are of the form `t^2+t`. -/
theorem exists_of_T_eq_zero (hq : Fintype.card K = 2 ^ n) (hn : Odd n) {c : K}
    (hc : T n c = 0) : ∃ t : K, t ^ 2 + t = c := by
  have h2 : (2 : K) = 0 := two_eq_zero'
  set S0 := univ.filter (fun x : K => T n x = 0) with hS0
  set S1 := univ.filter (fun x : K => ¬ T n x = 0) with hS1
  have hcard : S0.card + S1.card = 2 ^ n := by
    rw [hS0, hS1, card_filter_add_card_filter_not, card_univ, hq]
  have h01 : S1.card = S0.card := by
    refine card_bij' (fun x _ => x + 1) (fun x _ => x + 1) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [hS1, hS0, mem_filter, mem_univ, true_and] at hx ⊢
      rw [T_add_one hn]
      rcases T_cases hq x with h | h
      · exact absurd h hx
      · rw [h]; exact h2.symm ▸ (by norm_num : (1:K) + 1 = 2)
    · intro x hx
      simp only [hS1, hS0, mem_filter, mem_univ, true_and] at hx ⊢
      rw [T_add_one hn, hx, zero_add]; exact one_ne_zero
    · intro x _; linear_combination h2
    · intro x _; linear_combination h2
  set R := univ.image (fun t : K => t ^ 2 + t) with hR
  have hRS : R ⊆ S0 := by
    intro c hc
    simp only [hR, mem_image, mem_univ, true_and] at hc
    obtain ⟨t, rfl⟩ := hc
    simp only [hS0, mem_filter, mem_univ, true_and]
    exact T_artin hq t
  have hRcard : 2 * R.card = 2 ^ n := by
    have := card_eq_sum_card_image (fun t : K => t ^ 2 + t) (univ : Finset K)
    rw [card_univ, hq] at this
    rw [this, ← hR, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl (fun c hc => ?_)
    simp only [hR, mem_image, mem_univ, true_and] at hc
    obtain ⟨t0, rfl⟩ := hc
    have : univ.filter (fun t : K => t ^ 2 + t = t0 ^ 2 + t0) = {t0, t0 + 1} := by
      ext t
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro ht
        have : (t + t0) * (t + t0 + 1) = 0 := by
          linear_combination ht + (t * t0 + t0 ^ 2 + t0) * h2
        rcases mul_eq_zero.mp this with h | h
        · left; linear_combination h - t0 * h2
        · right; linear_combination h - (t0 + 1) * h2
      · rintro (rfl | rfl)
        · rfl
        · linear_combination (t0 + 1) * h2
    rw [this, card_pair]
    intro h; have : (1 : K) = 0 := by linear_combination -h
    exact one_ne_zero this
  have hRS' : R = S0 := eq_of_subset_of_card_le hRS (by omega)
  have : c ∈ S0 := by simp [hS0, hc]
  rw [← hRS'] at this
  simpa [hR] using this

/-- Exactly half of the field has trace zero. -/
theorem card_T_zero (hq : Fintype.card K = 2 ^ n) (hn : Odd n) :
    2 * (univ.filter (fun x : K => T n x = 0)).card = 2 ^ n := by
  have h2 : (2 : K) = 0 := two_eq_zero'
  set S0 := univ.filter (fun x : K => T n x = 0) with hS0
  set S1 := univ.filter (fun x : K => ¬ T n x = 0) with hS1
  have hcard : S0.card + S1.card = 2 ^ n := by
    rw [hS0, hS1, card_filter_add_card_filter_not, card_univ, hq]
  have h01 : S1.card = S0.card := by
    refine card_bij' (fun x _ => x + 1) (fun x _ => x + 1) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [hS1, hS0, mem_filter, mem_univ, true_and] at hx ⊢
      rw [T_add_one hn]
      rcases T_cases hq x with h | h
      · exact absurd h hx
      · rw [h]; linear_combination h2
    · intro x hx
      simp only [hS1, hS0, mem_filter, mem_univ, true_and] at hx ⊢
      rw [T_add_one hn, hx, zero_add]; exact one_ne_zero
    · intro x _; linear_combination h2
    · intro x _; linear_combination h2
  omega

/-- Two trace-linear conditions have a common nonzero solution once `|K| > 4`. -/
theorem exists_common_zero (hq : Fintype.card K = 2 ^ n) (h3 : 3 ≤ n) (c₁ c₂ : K) :
    ∃ p : K, p ≠ 0 ∧ T n (c₁ * p) = 0 ∧ T n (c₂ * p) = 0 := by
  have h2 : (2 : K) = 0 := two_eq_zero'
  let φ : K → Bool × Bool := fun p => (decide (T n (c₁ * p) = 0), decide (T n (c₂ * p) = 0))
  have hlt : Fintype.card (Bool × Bool) < Fintype.card K := by
    rw [hq]; simp only [Fintype.card_prod, Fintype.card_bool]
    calc 2 * 2 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h3
  obtain ⟨x, y, hxy, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hlt
  simp only [φ, Prod.mk.injEq, decide_eq_decide] at hφ
  have key : ∀ c : K, (T n (c * x) = 0 ↔ T n (c * y) = 0) → T n (c * (x + y)) = 0 := by
    intro c hc
    rw [mul_add, T_add]
    rcases T_cases hq (c * x) with h | h
    · rw [h, hc.mp h, add_zero]
    · have hy : T n (c * y) = 1 := by
        rcases T_cases hq (c * y) with h' | h'
        · exact absurd (hc.mpr h') (by rw [h]; exact one_ne_zero)
        · exact h'
      rw [h, hy]; linear_combination h2
  refine ⟨x + y, ?_, key c₁ hφ.1, key c₂ hφ.2⟩
  intro h; exact hxy (CharTwo.add_eq_zero.mp h)

end Trace

section Inverse
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {n : ℕ}

omit [Fintype K] [DecidableEq K] in
theorem inv_pair_val {a x : K} (hx0 : x ≠ 0) (hxa : x + a ≠ 0) :
    x⁻¹ + (x + a)⁻¹ = a * (x * (x + a))⁻¹ := by
  have h2 : (2 : K) = 0 := two_eq_zero'
  field_simp
  linear_combination x * h2

omit [DecidableEq K] in
theorem inv_special_contra (hq : Fintype.card K = 2 ^ n) (hn : Odd n) {a y : K} (ha : a ≠ 0)
    (hy0 : y ≠ 0) (hya : y + a ≠ 0) (h : a⁻¹ = y⁻¹ + (y + a)⁻¹) : False := by
  have h2 : (2 : K) = 0 := two_eq_zero'
  rw [inv_pair_val hy0 hya] at h
  have e : y * (y + a) = a ^ 2 := by
    have hyy : y * (y + a) ≠ 0 := mul_ne_zero hy0 hya
    field_simp at h
    linear_combination h
  have ht : (y * a⁻¹) ^ 2 + y * a⁻¹ = 1 := by
    field_simp
    linear_combination e
  have := T_artin hq (y * a⁻¹)
  rw [ht, T_one hn] at this
  exact one_ne_zero this

omit [DecidableEq K] in
/-- Two derivative pairs of inversion with the same value coincide. -/
theorem inv_pair (hq : Fintype.card K = 2 ^ n) (hn : Odd n) {a x y : K} (ha : a ≠ 0)
    (h : x⁻¹ + (x + a)⁻¹ = y⁻¹ + (y + a)⁻¹) : y = x ∨ y = x + a := by
  have h2 : (2 : K) = 0 := two_eq_zero'
  have spec : ∀ z : K, z = 0 ∨ z + a = 0 → z⁻¹ + (z + a)⁻¹ = a⁻¹ := by
    rintro z (hz | hz)
    · rw [hz]; simp
    · rw [hz, CharTwo.add_eq_zero.mp hz]; simp
  by_cases hx : x = 0 ∨ x + a = 0 <;> by_cases hy : y = 0 ∨ y + a = 0
  · rcases hx with hx | hx <;> rcases hy with hy | hy
    · left; rw [hx, hy]
    · right; rw [hx, CharTwo.add_eq_zero.mp hy, zero_add]
    · right; rw [hy, CharTwo.add_eq_zero.mp hx, CharTwo.add_self_eq_zero]
    · left; rw [CharTwo.add_eq_zero.mp hx, CharTwo.add_eq_zero.mp hy]
  · push Not at hy
    rw [spec x hx] at h
    exact (inv_special_contra hq hn ha hy.1 hy.2 h).elim
  · push Not at hx
    rw [spec y hy] at h
    exact (inv_special_contra hq hn ha hx.1 hx.2 h.symm).elim
  · push Not at hx hy
    rw [inv_pair_val hx.1 hx.2, inv_pair_val hy.1 hy.2] at h
    have h' := mul_left_cancel₀ ha h
    rw [inv_inj] at h'
    have : (y + x) * (y + x + a) = 0 := by linear_combination h' + (y ^ 2 + x * y + a * y) * h2
    rcases mul_eq_zero.mp this with h'' | h''
    · left; linear_combination h'' - x * h2
    · right; linear_combination h'' - (x + a) * h2

omit [DecidableEq K] in
/-- Inversion is APN in odd dimension (four-point form). -/
theorem inv_no4 (hq : Fintype.card K = 2 ^ n) (hn : Odd n) : No4 (fun x : K => x⁻¹) := by
  have h2 : (2 : K) = 0 := two_eq_zero'
  intro x₁ x₂ x₃ x₄ h12 h13 h14 h23 h24 h34 hs hF
  have ha : x₁ + x₂ ≠ 0 := fun h0 => h12 (CharTwo.add_eq_zero.mp h0)
  have e2 : x₂ = x₁ + (x₁ + x₂) := by linear_combination -x₁ * h2
  have e4 : x₄ = x₃ + (x₁ + x₂) := by linear_combination hs - (x₁ + x₂ + x₃) * h2
  have hp : x₁⁻¹ + (x₁ + (x₁ + x₂))⁻¹ = x₃⁻¹ + (x₃ + (x₁ + x₂))⁻¹ := by
    rw [← e2, ← e4]; linear_combination hF - (x₃⁻¹ + x₄⁻¹) * h2
  rcases inv_pair hq hn ha hp with h | h
  · exact h13 h.symm
  · exact h23 (h.trans e2.symm).symm

theorem zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

omit [DecidableEq K] in
/-- Edel–Pott switching test for the inverse. -/
theorem switch_no4_iff (hq : Fintype.card K = 2 ^ n) (hn : Odd n) (ι : ZMod 2 →+* K) (u : K)
    (f : K → ZMod 2) :
    No4 (fun x => x⁻¹ + u * ι (f x)) ↔
      ∀ x₁ x₂ x₃ x₄ : K, x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₂ ≠ x₃ → x₂ ≠ x₄ → x₃ ≠ x₄ →
        x₁ + x₂ + x₃ + x₄ = 0 → x₁⁻¹ + x₂⁻¹ + x₃⁻¹ + x₄⁻¹ = u →
          f x₁ + f x₂ + f x₃ + f x₄ = 0 := by
  have h2 : (2 : K) = 0 := two_eq_zero'
  have hsum : ∀ x₁ x₂ x₃ x₄ : K,
      (x₁⁻¹ + u * ι (f x₁)) + (x₂⁻¹ + u * ι (f x₂)) + (x₃⁻¹ + u * ι (f x₃)) +
        (x₄⁻¹ + u * ι (f x₄)) =
      (x₁⁻¹ + x₂⁻¹ + x₃⁻¹ + x₄⁻¹) + u * ι (f x₁ + f x₂ + f x₃ + f x₄) := by
    intro x₁ x₂ x₃ x₄; simp only [map_add]; ring
  constructor
  · intro h x₁ x₂ x₃ x₄ h12 h13 h14 h23 h24 h34 hs hI
    rcases zmod2_cases (f x₁ + f x₂ + f x₃ + f x₄) with hf | hf
    · exact hf
    · exfalso
      apply h x₁ x₂ x₃ x₄ h12 h13 h14 h23 h24 h34 hs
      simp only
      rw [hsum, hI, hf, map_one]; linear_combination u * h2
  · intro h x₁ x₂ x₃ x₄ h12 h13 h14 h23 h24 h34 hs hF
    simp only at hF
    rw [hsum] at hF
    rcases zmod2_cases (f x₁ + f x₂ + f x₃ + f x₄) with hf | hf
    · rw [hf, map_zero, mul_zero, add_zero] at hF
      exact inv_no4 hq hn x₁ x₂ x₃ x₄ h12 h13 h14 h23 h24 h34 hs hF
    · rw [hf, map_one, mul_one] at hF
      have hI : x₁⁻¹ + x₂⁻¹ + x₃⁻¹ + x₄⁻¹ = u := by linear_combination hF - u * h2
      have := h x₁ x₂ x₃ x₄ h12 h13 h14 h23 h24 h34 hs hI
      rw [hf] at this
      exact one_ne_zero this

end Inverse

section PairSums
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {n : ℕ}

/-- `L a y = y + y^2/a`; the pair with sum `a` and product `a p` is the fiber of `L a` over `p`. -/
def L (a y : K) : K := y + y ^ 2 * a⁻¹

/-- The four-point hypothesis on nonzero points, in reciprocal coordinates. -/
def QuadHyp (G : K → K) : Prop :=
  ∀ y₁ y₂ y₃ y₄ : K, y₁ ≠ 0 → y₂ ≠ 0 → y₃ ≠ 0 → y₄ ≠ 0 →
    y₁ ≠ y₂ → y₁ ≠ y₃ → y₁ ≠ y₄ → y₂ ≠ y₃ → y₂ ≠ y₄ → y₃ ≠ y₄ →
      y₁ + y₂ + y₃ + y₄ = 1 → y₁⁻¹ + y₂⁻¹ + y₃⁻¹ + y₄⁻¹ = 0 →
        G y₁ + G y₂ + G y₃ + G y₄ = 0

omit [Fintype K] [DecidableEq K] in
theorem L_zero (a : K) : L a 0 = 0 := by simp [L]

omit [Fintype K] [DecidableEq K] in
theorem L_eq_iff {a y y' : K} (ha : a ≠ 0) : L a y = L a y' ↔ y = y' ∨ y = y' + a := by
  have h2 : (2 : K) = 0 := two_eq_zero'
  unfold L
  constructor
  · intro h
    have : (y + y') * (y + y' + a) = 0 := by
      have h' : (y + y ^ 2 * a⁻¹) * a = (y' + y' ^ 2 * a⁻¹) * a := by rw [h]
      field_simp at h'
      linear_combination h' + (y' * a + y' ^ 2 + y * y') * h2
    rcases mul_eq_zero.mp this with h' | h'
    · left; linear_combination h' - y' * h2
    · right; linear_combination h' - (y' + a) * h2
  · rintro (rfl | rfl)
    · rfl
    · field_simp
      linear_combination (y' * a + a ^ 2) * h2

omit [DecidableEq K] in
theorem L_T (hq : Fintype.card K = 2 ^ n) {a y : K} (ha : a ≠ 0) : T n (L a y * a⁻¹) = 0 := by
  have : L a y * a⁻¹ = (y * a⁻¹) ^ 2 + y * a⁻¹ := by unfold L; field_simp; ring
  rw [this]; exact T_artin hq _

omit [Fintype K] [DecidableEq K] in
theorem L_prod {a y p : K} (ha : a ≠ 0) (h : L a y = p) : y * (y + a) = a * p := by
  rw [← h]; unfold L; field_simp; ring

omit [Fintype K] [DecidableEq K] in
theorem L_cross {a b y p : K} (hab : a + b = 1) (hp : p ≠ 0)
    (h1 : L a y = p) (h2' : L b y = p) : False := by
  have h2 : (2 : K) = 0 := two_eq_zero'
  have hy : y ≠ 0 := by rintro rfl; rw [L_zero] at h1; exact hp h1.symm
  have e : y ^ 2 * a⁻¹ = y ^ 2 * b⁻¹ := by
    unfold L at h1 h2'; exact add_left_cancel (h1.trans h2'.symm)
  have : a = b := by
    have := mul_left_cancel₀ (pow_ne_zero 2 hy) e
    exact inv_injective this
  rw [this] at hab
  have : (1 : K) = 0 := by rw [← hab]; linear_combination b * h2
  exact one_ne_zero this

theorem L_fiber_empty (hq : Fintype.card K = 2 ^ n) {a p : K} (ha : a ≠ 0)
    (hT : T n (p * a⁻¹) ≠ 0) : univ.filter (fun y => L a y = p) = ∅ := by
  ext y
  simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
  intro h; apply hT; rw [← h]; exact L_T hq ha

theorem L_exists (hq : Fintype.card K = 2 ^ n) (hn : Odd n) {a p : K} (ha : a ≠ 0)
    (hT : T n (p * a⁻¹) = 0) : ∃ y, L a y = p := by
  obtain ⟨t, ht⟩ := exists_of_T_eq_zero hq hn hT
  refine ⟨a * t, ?_⟩
  unfold L
  have : p = a * (t ^ 2 + t) := by rw [ht]; field_simp
  rw [this]; field_simp; ring

theorem L_fiber {a y₀ : K} (ha : a ≠ 0) :
    univ.filter (fun y => L a y = L a y₀) = {y₀, y₀ + a} := by
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  exact L_eq_iff ha

theorem sum_fib (G : K → K) (k : ℕ) (a c : K) :
    ∑ y, G y * L a y ^ k * (1 + T n (L a y * c)) =
      ∑ p, p ^ k * (1 + T n (p * c)) * ∑ y ∈ univ.filter (fun y => L a y = p), G y := by
  rw [← sum_fiberwise univ (L a)]
  refine sum_congr rfl (fun p _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun y hy => ?_)
  rw [(mem_filter.mp hy).2]; ring

/-- The common-parameter identity (1). -/
theorem stepA (hq : Fintype.card K = 2 ^ n) (hn : Odd n) (G : K → K) (hG : QuadHyp G)
    {k : ℕ} (hk : 1 ≤ k) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b = 1) :
    ∑ y, G y * L a y ^ k * (1 + T n (L a y * b⁻¹)) +
      ∑ y, G y * L b y ^ k * (1 + T n (L b y * a⁻¹)) = 0 := by
  have h2 : (2 : K) = 0 := two_eq_zero'
  rw [sum_fib, sum_fib, ← sum_add_distrib]
  refine sum_eq_zero (fun p _ => ?_)
  by_cases hp : p = 0
  · rw [hp, zero_pow (by omega)]; ring
  by_cases hTa : T n (p * a⁻¹) = 0
  · by_cases hTb : T n (p * b⁻¹) = 0
    · simp only [hTa, hTb, add_zero, mul_one]; rw [← mul_add]
      obtain ⟨y₁, hy₁⟩ := L_exists hq hn ha hTa
      obtain ⟨y₃, hy₃⟩ := L_exists hq hn hb hTb
      have hy₂ : L a (y₁ + a) = p := by rw [← hy₁, L_eq_iff ha]; exact Or.inr rfl
      have hy₄ : L b (y₃ + b) = p := by rw [← hy₃, L_eq_iff hb]; exact Or.inr rfl
      have fa : univ.filter (fun y => L a y = p) = {y₁, y₁ + a} := by rw [← hy₁]; exact L_fiber ha
      have fb : univ.filter (fun y => L b y = p) = {y₃, y₃ + b} := by rw [← hy₃]; exact L_fiber hb
      rw [fa, fb]
      have n12 : y₁ ≠ y₁ + a := by intro e; apply ha; linear_combination -e
      have n34 : y₃ ≠ y₃ + b := by intro e; apply hb; linear_combination -e
      rw [sum_pair n12, sum_pair n34]
      have nz : ∀ {c y : K}, L c y = p → y ≠ 0 := by
        intro c y h e; rw [e, L_zero] at h; exact hp h.symm
      have cross : ∀ {y y' : K}, L a y = p → L b y' = p → y ≠ y' := by
        intro y y' h h' e; rw [e] at h; exact L_cross hab hp h h'
      have inva : y₁⁻¹ + (y₁ + a)⁻¹ = p⁻¹ := by
        rw [inv_pair_val (nz hy₁) (nz hy₂), L_prod ha hy₁]; field_simp
      have invb : y₃⁻¹ + (y₃ + b)⁻¹ = p⁻¹ := by
        rw [inv_pair_val (nz hy₃) (nz hy₄), L_prod hb hy₃]; field_simp
      have := hG y₁ (y₁ + a) y₃ (y₃ + b) (nz hy₁) (nz hy₂) (nz hy₃) (nz hy₄) n12
        (cross hy₁ hy₃) (cross hy₁ hy₄) (cross hy₂ hy₃) (cross hy₂ hy₄) n34
        (by linear_combination hab + (y₁ + y₃) * h2)
        (by linear_combination inva + invb + p⁻¹ * h2)
      rw [show G y₁ + G (y₁ + a) + (G y₃ + G (y₃ + b)) = 0 by linear_combination this]
      ring
    · rw [L_fiber_empty hq hb hTb]
      have : 1 + T n (p * b⁻¹) = 0 := by
        rcases T_cases hq (p * b⁻¹) with h | h
        · exact absurd h hTb
        · rw [h]; linear_combination h2
      rw [this]; simp
  · rw [L_fiber_empty hq ha hTa]
    have : 1 + T n (p * a⁻¹) = 0 := by
      rcases T_cases hq (p * a⁻¹) with h | h
      · exact absurd h hTa
      · rw [h]; linear_combination h2
    rw [this]; simp

end PairSums

section ZForm
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {n : ℕ}

/-- The Laurent expression `P_k` before summation against `g`. -/
def Q (n k : ℕ) (y z : K) : K :=
  (y + (1 + z ^ 2) * y ^ 2) ^ k * (1 + T n (y * (1 + z⁻¹ ^ 2 + z + z⁻¹)))

theorem stepB (hq : Fintype.card K = 2 ^ n) (hn : Odd n) (G : K → K) (hG : QuadHyp G)
    {k : ℕ} (hk : 1 ≤ k) {z : K} (hz0 : z ≠ 0) :
    ∑ y, G y * (Q n k y z + Q n k y z⁻¹) = 0 := by
  have h2 : (2 : K) = 0 := two_eq_zero'
  by_cases hz1 : z = 1
  · rw [hz1, inv_one]
    refine sum_eq_zero (fun y _ => ?_)
    linear_combination (G y * Q n k y 1) * h2
  have hz2 : 1 + z ^ 2 ≠ 0 := by
    intro h
    have : (1 + z) ^ 2 = 0 := by linear_combination h + z * h2
    apply hz1
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linear_combination -this + z * h2
  set a : K := (1 + z ^ 2)⁻¹ with ha_def
  set b : K := z ^ 2 * (1 + z ^ 2)⁻¹ with hb_def
  have ha : a ≠ 0 := inv_ne_zero hz2
  have hb : b ≠ 0 := mul_ne_zero (pow_ne_zero 2 hz0) (inv_ne_zero hz2)
  have hab : a + b = 1 := by rw [ha_def, hb_def]; field_simp
  have hA := stepA hq hn G hG hk ha hb hab
  have e1 : ∀ y, G y * L a y ^ k * (1 + T n (L a y * b⁻¹)) = G y * Q n k y z := by
    intro y
    have hL : L a y = y + (1 + z ^ 2) * y ^ 2 := by rw [L, ha_def, inv_inv]; ring
    have hT : L a y * b⁻¹ = y * (1 + z⁻¹ ^ 2) + (y * (z + z⁻¹)) ^ 2 := by
      rw [hL, hb_def]; field_simp; ring
    rw [hT, hL, T_add, T_sq hq, ← T_add, Q, mul_assoc]
    congr 4; ring
  have e2 : ∀ y, G y * L b y ^ k * (1 + T n (L b y * a⁻¹)) = G y * Q n k y z⁻¹ := by
    intro y
    have hL : L b y = y + (1 + z⁻¹ ^ 2) * y ^ 2 := by
      rw [L, hb_def]; field_simp; ring
    have hT : L b y * a⁻¹ = y * (1 + z ^ 2) + (y * (z + z⁻¹)) ^ 2 := by
      rw [hL, ha_def]; field_simp; ring
    rw [hT, hL, T_add, T_sq hq, ← T_add, Q, mul_assoc, inv_inv]
    congr 4; ring
  simp only [e1, e2] at hA
  rw [← hA, ← sum_add_distrib]
  refine sum_congr rfl (fun y _ => ?_); ring

end ZForm

section Popcount

/-- Binary digit sum. -/
def pc (m : ℕ) : ℕ := if m = 0 then 0 else m % 2 + pc (m / 2)
decreasing_by omega

theorem pc_eq (m : ℕ) : pc m = m % 2 + pc (m / 2) := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; rw [pc]; simp
  · rw [pc]; simp [show m ≠ 0 by omega]

theorem pc_zero : pc 0 = 0 := by rw [pc]; simp

theorem pc_one : pc 1 = 1 := by rw [pc_eq]; simp [pc_zero]

theorem pc_add_le_aux (m : ℕ) : ∀ a b c : ℕ, a + b ≤ m → c ≤ 1 → pc (a + b + c) ≤ pc a + pc b + c := by
  induction m with
  | zero =>
    intro a b c hab hc
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h | h <;> subst h <;> simp [pc_zero, pc_one]
  | succ m ih =>
    intro a b c hab hc
    by_cases h0 : a + b = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha hb
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h | h <;> subst h <;> simp [pc_zero, pc_one]
    · have h1 := ih (a / 2) (b / 2) ((a % 2 + b % 2 + c) / 2) (by omega) (by omega)
      rw [pc_eq (a + b + c), pc_eq a, pc_eq b]
      have e1 : (a + b + c) / 2 = a / 2 + b / 2 + (a % 2 + b % 2 + c) / 2 := by omega
      rw [e1]; omega

theorem pc_add_le (a b : ℕ) : pc (a + b) ≤ pc a + pc b := by
  have := pc_add_le_aux (a + b) a b 0 le_rfl (by norm_num)
  simpa using this

theorem pc_choose : ∀ k j : ℕ, Odd (k.choose j) → pc (k + j) ≤ pc k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j hodd
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj; simp
      · rw [Nat.choose_eq_zero_of_lt hj] at hodd; exact absurd hodd (by decide)
    · have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := k) (k := j) (p := 2)
      have hodd' : Odd ((k % 2).choose (j % 2) * (k / 2).choose (j / 2)) := by
        rw [Nat.odd_iff] at hodd ⊢; rw [← hl]; exact hodd
      rw [Nat.odd_mul] at hodd'
      obtain ⟨h1, h2⟩ := hodd'
      have hjk : j % 2 ≤ k % 2 := by
        by_contra hc; push Not at hc
        rw [Nat.choose_eq_zero_of_lt hc] at h1; exact absurd h1 (by decide)
      have ih' := ih (k / 2) (by omega) (j / 2) h2
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj
      · rw [pc_eq (k + j), pc_eq k]
        have e1 : (k + j) / 2 = k / 2 + j / 2 := by omega
        have e2 : (k + j) % 2 = k % 2 := by omega
        rw [e1, e2]; omega
      · rw [pc_eq (k + j), pc_eq k]
        have e1 : (k + j) / 2 = k / 2 + j / 2 + 1 := by omega
        have e2 : (k + j) % 2 = 0 := by omega
        have := pc_add_le (k / 2 + j / 2) 1
        rw [e1, e2, pc_one] at *; omega

theorem pc_two_pow_sub_one (m : ℕ) : pc (2 ^ m - 1) = m := by
  induction m with
  | zero => simp [pc_zero]
  | succ m ih =>
    have h : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      have := Nat.one_le_two_pow (n := m); rw [pow_succ]; omega
    rw [h, pc_eq]
    have e1 : (2 * (2 ^ m - 1) + 1) / 2 = 2 ^ m - 1 := by omega
    have e2 : (2 * (2 ^ m - 1) + 1) % 2 = 1 := by omega
    rw [e1, e2, ih]; omega

theorem pc_two_pow (t : ℕ) : pc (2 ^ t) = 1 := by
  induction t with
  | zero => simp [pc_one]
  | succ t ih =>
    rw [pc_eq, pow_succ]
    have e1 : 2 ^ t * 2 / 2 = 2 ^ t := by omega
    have e2 : 2 ^ t * 2 % 2 = 0 := by omega
    rw [e1, e2, ih]

theorem pc_bound (m : ℕ) : (∀ x, x < 2 ^ m → pc x ≤ m) ∧ (∀ x, x + 2 ≤ 2 ^ m → pc x + 1 ≤ m) := by
  induction m with
  | zero =>
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have : x = 0 := by simpa using hx
      subst this; simp [pc_zero]
    · simp at hx
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [pc_eq]
      have := ih1 (x / 2) (by rw [pow_succ] at hx; omega)
      omega
    · rw [pc_eq]
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · have := ih1 (x / 2) (by rw [pow_succ] at hx; omega)
        omega
      · have := ih2 (x / 2) (by rw [pow_succ] at hx; omega)
        omega

/-- The binary weight step in the coefficient claim. -/
theorem pc_key {n k j i : ℕ} (hodd : Odd (k.choose j)) (hkq : 4 * k + 8 ≤ 2 ^ n)
    (hi1 : 1 ≤ i) (hin : i < n) : 2 * j + 2 ^ i + 2 * k + 2 ≠ 2 ^ n := by
  intro h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp at hkq
    · omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
  have hp : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  have hp1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have hti : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
  rw [hp] at hkq h; rw [hti] at h
  have hk2 : k + 2 ≤ 2 ^ m := by omega
  have hpck := (pc_bound m).2 k hk2
  have hsum : (k + j) + 2 ^ t = 2 ^ (m + 1) - 1 := by rw [hp1]; omega
  have h1 := pc_add_le (k + j) (2 ^ t)
  rw [hsum, pc_two_pow_sub_one, pc_two_pow] at h1
  have h2 := pc_choose k j hodd
  omega

end Popcount

section Delta

theorem dvd_cases {N X : ℤ} (h : N ∣ X) (hN : 0 < N) (h1 : -2 * N < X) (h2 : X < 2 * N) :
    X = -N ∨ X = 0 ∨ X = N := by
  obtain ⟨m, rfl⟩ := h
  have hm1 : -2 < m := by
    by_contra hc; push Not at hc; nlinarith
  have hm2 : m < 2 := by
    by_contra hc; push Not at hc; nlinarith
  interval_cases m <;> simp

variable {K : Type*} [Field K]

theorem ite_neg' {p : Prop} [Decidable p] {a b : K} (h : ¬p) : (if p then a else b) = b := by
  simp [h]

theorem ite_pos' {p : Prop} [Decidable p] {a b : K} (h : p) : (if p then a else b) = a := by
  simp [h]

/-- Coefficient indicator: `[N ∣ E - e] + [N ∣ E + e]` with `N = 2^n - 1`. -/
def δ (n e : ℕ) (E : ℤ) : K :=
  (if ((2 : ℤ) ^ n - 1) ∣ E - e then 1 else 0) + (if ((2 : ℤ) ^ n - 1) ∣ E + e then 1 else 0)

theorem delta_vals {n k j i : ℕ} (hk : 1 ≤ k) (hkq : 4 * k + 8 ≤ 2 ^ n) (hj : j ≤ k)
    (hodd : Odd (k.choose j)) (hi : i < n) :
    δ n (2 * k + 1) (2 * (j : ℤ)) = (0 : K) ∧
    δ n (2 * k + 1) (2 * (j : ℤ) - 2 * 2 ^ i) = (0 : K) ∧
    δ n (2 * k + 1) (2 * (j : ℤ) - 2 ^ i) = (0 : K) ∧
    δ n (2 * k + 1) (2 * (j : ℤ) + 2 ^ i) = (if j = k ∧ i = 0 then 1 else 0 : K) := by
  have hpc : 1 ≤ i → (2 * (j : ℤ) + (2 : ℤ) ^ i + 2 * k + 2 ≠ (2 : ℤ) ^ n) := by
    intro hi1 h
    apply pc_key hodd hkq hi1 hi
    have : ((2 * j + 2 ^ i + 2 * k + 2 : ℕ) : ℤ) = ((2 ^ n : ℕ) : ℤ) := by push_cast; exact h
    exact_mod_cast this
  have hS1 : (1 : ℤ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hSpar : (i = 0 ∧ (2 : ℤ) ^ i = 1) ∨ (1 ≤ i ∧ (2 : ℤ) ^ i % 2 = 0) := by
    rcases Nat.eq_zero_or_pos i with h | h
    · left; subst h; simp
    · right; refine ⟨h, ?_⟩
      obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
      rw [pow_succ]; simp
  have hSQ : 4 * (2 : ℤ) ^ i ≤ 2 ^ n ∨ 2 * (2 : ℤ) ^ i = 2 ^ n := by
    by_cases h : i + 2 ≤ n
    · left
      calc 4 * (2 : ℤ) ^ i = 2 ^ (i + 2) := by rw [pow_add]; ring
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h
    · right
      have : n = i + 1 := by omega
      rw [this, pow_succ]; ring
  have hQpar : (2 : ℤ) ^ n % 2 = 0 := by
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hkq
      · omega⟩
    rw [pow_succ]; simp
  have hkq' : 4 * (k : ℤ) + 8 ≤ (2 : ℤ) ^ n := by
    have := Nat.cast_le (α := ℤ) |>.mpr hkq; push_cast at this; exact this
  have hj' : (j : ℤ) ≤ k := by exact_mod_cast hj
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  unfold δ
  push_cast
  generalize (2 : ℤ) ^ n = Q at *
  generalize (2 : ℤ) ^ i = S at *
  have hN : 0 < Q - 1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ite_neg', ite_neg']
    · simp
    · intro hd; rcases dvd_cases hd hN (by omega) (by omega) with h | h | h <;> omega
    · intro hd; rcases dvd_cases hd hN (by omega) (by omega) with h | h | h <;> omega
  · rw [ite_neg', ite_neg']
    · simp
    · intro hd; rcases dvd_cases hd hN (by omega) (by omega) with h | h | h <;> omega
    · intro hd; rcases dvd_cases hd hN (by omega) (by omega) with h | h | h <;> omega
  · rw [ite_neg', ite_neg']
    · simp
    · intro hd; rcases dvd_cases hd hN (by omega) (by omega) with h | h | h <;> omega
    · intro hd; rcases dvd_cases hd hN (by omega) (by omega) with h | h | h <;> omega
  · have h2 : ¬ (Q - 1) ∣ 2 * (j : ℤ) + S + (2 * k + 1) := by
      intro hd; rcases dvd_cases hd hN (by omega) (by omega) with h | h | h
      · omega
      · omega
      · rcases hSpar with hs | hs
        · omega
        · exact hpc hs.1 (by omega)
    rw [ite_neg' h2, add_zero]
    by_cases hc : j = k ∧ i = 0
    · rw [ite_pos' hc, ite_pos']
      obtain ⟨rfl, rfl⟩ := hc
      have : S = 1 := by omega
      rw [this]; simp
    · rw [ite_neg' hc, ite_neg']
      intro hd; rcases dvd_cases hd hN (by omega) (by omega) with h | h | h
      · omega
      · apply hc; omega
      · omega

end Delta

section Extraction
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {n : ℕ}

/-- Integer powers of a unit, viewed in `K`. -/
def zp (z : Kˣ) (E : ℤ) : K := ((z ^ E : Kˣ) : K)

theorem zp_mul (z : Kˣ) (a b : ℤ) : zp z a * zp z b = zp z (a + b) := by
  simp only [zp, ← Units.val_mul, zpow_add]

theorem zp_inv (z : Kˣ) (E : ℤ) : zp z⁻¹ E = zp z (-E) := by
  simp only [zp, inv_zpow', zpow_neg]

theorem zp_nat (z : Kˣ) (m : ℕ) : zp z (m : ℤ) = (z : K) ^ m := by
  simp [zp]

theorem zp_negnat (z : Kˣ) (m : ℕ) : zp z (-(m : ℤ)) = (z : K)⁻¹ ^ m := by
  simp [zp, zpow_neg]

theorem zp_zero (z : Kˣ) : zp z 0 = 1 := by simp [zp]

theorem sum_zp (hq : Fintype.card K = 2 ^ n) (E : ℤ) :
    ∑ z : Kˣ, zp z E = if ((2 : ℤ) ^ n - 1) ∣ E then 1 else 0 := by
  have h1 : 1 < 2 ^ n := hq ▸ Fintype.one_lt_card
  have hcardU : Fintype.card Kˣ = 2 ^ n - 1 := by rw [Fintype.card_units, hq]
  set N : ℕ := 2 ^ n - 1 with hN
  have hNint : ((N : ℕ) : ℤ) = (2 : ℤ) ^ n - 1 := by
    rw [hN, Nat.cast_sub (by omega)]; push_cast; ring
  have hNpos : (0 : ℤ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpow : ∀ z : Kˣ, z ^ (N : ℤ) = 1 := by
    intro z; rw [zpow_natCast, ← hcardU]; exact pow_card_eq_one
  have h0 : 0 ≤ E % N := Int.emod_nonneg _ (by omega)
  have key : ∀ z : Kˣ, zp z E = (z : K) ^ ((E % N).toNat) := by
    intro z
    rw [← zp_nat, Int.toNat_of_nonneg h0, zp, zp]
    conv_lhs => rw [← Int.emod_add_mul_ediv E N]
    rw [zpow_add, zpow_mul, hpow, one_zpow, mul_one]
  simp only [key]
  rw [FiniteField.sum_pow_units, hq, ← hNint]
  have hlt : (E % N).toNat < N := by
    have := Int.emod_lt_of_pos E hNpos; omega
  by_cases hd : (N : ℤ) ∣ E
  · rw [ite_pos' hd, Int.emod_eq_zero_of_dvd hd]; simp [CharTwo.neg_one_eq_one]
  · rw [ite_neg' hd, ite_neg']
    intro hdvd
    have : (E % N).toNat = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    apply hd
    exact Int.dvd_of_emod_eq_zero (by omega)

/-- The coefficient-extraction functional for `h(z) + h(z⁻¹)` at exponent `e`. -/
def ext (e : ℕ) (h : Kˣ → K) : K := ∑ z : Kˣ, ((z⁻¹ : Kˣ) : K) ^ e * (h z + h z⁻¹)

theorem ext_add (e : ℕ) (f g : Kˣ → K) : ext e (fun z => f z + g z) = ext e f + ext e g := by
  simp only [ext, ← sum_add_distrib]; refine sum_congr rfl (fun z _ => ?_); ring

theorem ext_mul (e : ℕ) (c : K) (f : Kˣ → K) : ext e (fun z => c * f z) = c * ext e f := by
  simp only [ext, mul_sum]; refine sum_congr rfl (fun z _ => ?_); ring

theorem ext_sum {ι : Type*} (s : Finset ι) (e : ℕ) (f : ι → Kˣ → K) :
    ext e (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, ext e (f i) := by
  simp only [ext, mul_add, mul_sum, sum_add_distrib]
  rw [sum_comm, sum_comm (s := (univ : Finset Kˣ))]

theorem ext_zp (hq : Fintype.card K = 2 ^ n) (e : ℕ) (E : ℤ) :
    ext e (fun z => zp z E) = (δ n e E : K) := by
  have he : ∀ z : Kˣ, ((z⁻¹ : Kˣ) : K) ^ e = zp z (-(e : ℤ)) := by
    intro z; rw [zp_negnat, Units.val_inv_eq_inv_val]
  simp only [ext, he, zp_inv, mul_add, zp_mul, sum_add_distrib, sum_zp hq, δ]
  congr 1
  · congr 1; apply propext; constructor <;> intro h <;> convert h using 1 <;> ring
  · have : -(e : ℤ) + -E = -(E + e) := by ring
    rw [this]; simp only [dvd_neg]

theorem T_expand (y w : K) (i : ℕ) :
    (y * (1 + w⁻¹ ^ 2 + w + w⁻¹)) ^ (2 ^ i) =
      y ^ (2 ^ i) * (1 + w⁻¹ ^ (2 * 2 ^ i) + w ^ (2 ^ i) + w⁻¹ ^ (2 ^ i)) := by
  rw [mul_pow, frob_add, frob_add, frob_add, one_pow, ← pow_mul]

theorem Q_expand (y : K) (z : Kˣ) (k : ℕ) :
    Q n k y (z : K) = ∑ j ∈ range (k + 1), ((y ^ 2) ^ j * (y + y ^ 2) ^ (k - j) * (k.choose j : K)) *
      (zp z (2 * (j : ℤ)) + ∑ i ∈ range n, y ^ (2 ^ i) * (zp z (2 * (j : ℤ)) +
        zp z (2 * (j : ℤ) - 2 * 2 ^ i) + zp z (2 * (j : ℤ) + 2 ^ i) + zp z (2 * (j : ℤ) - 2 ^ i))) := by
  have hA : (y + (1 + (z : K) ^ 2) * y ^ 2) ^ k = ∑ j ∈ range (k + 1),
      ((y ^ 2) ^ j * (y + y ^ 2) ^ (k - j) * (k.choose j : K)) * zp z (2 * (j : ℤ)) := by
    rw [show y + (1 + (z : K) ^ 2) * y ^ 2 = y ^ 2 * (z : K) ^ 2 + (y + y ^ 2) by ring, add_pow]
    refine sum_congr rfl (fun j _ => ?_)
    rw [show (2 * (j : ℤ)) = ((2 * j : ℕ) : ℤ) by push_cast; ring, zp_nat, mul_pow, ← pow_mul]
    ring
  have hB : 1 + T n ((y : K) * (1 + (z : K)⁻¹ ^ 2 + z + (z : K)⁻¹)) =
      zp z 0 + ∑ i ∈ range n, y ^ (2 ^ i) * (zp z 0 + zp z (-(2 * 2 ^ i)) + zp z (2 ^ i) +
        zp z (-(2 ^ i))) := by
    rw [zp_zero, T]
    congr 1
    refine sum_congr rfl (fun i _ => ?_)
    rw [T_expand, show -(2 * (2 : ℤ) ^ i) = -((2 * 2 ^ i : ℕ) : ℤ) by push_cast; ring,
      show -((2 : ℤ) ^ i) = -((2 ^ i : ℕ) : ℤ) by push_cast; ring,
      show ((2 : ℤ) ^ i) = ((2 ^ i : ℕ) : ℤ) by push_cast; ring, zp_negnat, zp_negnat, zp_nat]
  rw [Q, hA, hB, sum_mul]
  refine sum_congr rfl (fun j _ => ?_)
  rw [mul_assoc]; congr 1
  rw [mul_add, zp_mul, add_zero, mul_sum]
  congr 1
  refine sum_congr rfl (fun i _ => ?_)
  rw [show zp z (2 * (j : ℤ)) * (y ^ 2 ^ i * (zp z 0 + zp z (-(2 * 2 ^ i)) + zp z (2 ^ i) +
      zp z (-(2 ^ i)))) = y ^ 2 ^ i * (zp z (2 * (j : ℤ)) * zp z 0 +
      zp z (2 * (j : ℤ)) * zp z (-(2 * 2 ^ i)) + zp z (2 * (j : ℤ)) * zp z (2 ^ i) +
      zp z (2 * (j : ℤ)) * zp z (-(2 ^ i))) by ring]
  simp only [zp_mul]
  ring_nf

/-- The coefficient claim: the extracted coefficient at `e = 2k+1` is exactly `y^e`. -/
theorem ext_Q (hq : Fintype.card K = 2 ^ n) {k : ℕ} (hk : 1 ≤ k) (hkq : 4 * k + 8 ≤ 2 ^ n)
    (y : K) : ext (2 * k + 1) (fun z => Q n k y (z : K)) = y ^ (2 * k + 1) := by
  have hfun : (fun z : Kˣ => Q n k y (z : K)) = fun z => ∑ j ∈ range (k + 1),
      ((y ^ 2) ^ j * (y + y ^ 2) ^ (k - j) * (k.choose j : K)) *
      (zp z (2 * (j : ℤ)) + ∑ i ∈ range n, y ^ (2 ^ i) * (zp z (2 * (j : ℤ)) +
        zp z (2 * (j : ℤ) - 2 * 2 ^ i) + zp z (2 * (j : ℤ) + 2 ^ i) + zp z (2 * (j : ℤ) - 2 ^ i))) :=
    funext (fun z => Q_expand y z k)
  rw [hfun]
  simp only [ext_sum, ext_mul, ext_add, ext_zp hq]
  rw [sum_eq_single_of_mem k (self_mem_range_succ k)]
  · have hodd : Odd (k.choose k) := by rw [Nat.choose_self]; exact odd_one
    have hin : ∀ i ∈ range n, y ^ (2 ^ i) * (δ n (2 * k + 1) (2 * (k : ℤ)) +
        δ n (2 * k + 1) (2 * (k : ℤ) - 2 * 2 ^ i) + δ n (2 * k + 1) (2 * (k : ℤ) + 2 ^ i) +
        δ n (2 * k + 1) (2 * (k : ℤ) - 2 ^ i)) = if i = 0 then y else 0 := by
      intro i hi
      obtain ⟨d1, d2, d3, d4⟩ := delta_vals (K := K) hk hkq le_rfl hodd (mem_range.mp hi)
      rw [d1, d2, d3, d4]
      by_cases h : i = 0
      · subst h; simp
      · simp [h]
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hkq
      · exact h
    rw [sum_congr rfl hin, sum_ite_eq' (range n) 0, ite_pos' (mem_range.mpr hn0),
      (delta_vals (K := K) hk hkq le_rfl hodd hn0).1]
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, zero_add]
    ring
  · intro j hj hjk
    have hjk' : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    by_cases hodd : Odd (k.choose j)
    · have hin : ∀ i ∈ range n, y ^ (2 ^ i) * (δ n (2 * k + 1) (2 * (j : ℤ)) +
          δ n (2 * k + 1) (2 * (j : ℤ) - 2 * 2 ^ i) + δ n (2 * k + 1) (2 * (j : ℤ) + 2 ^ i) +
          δ n (2 * k + 1) (2 * (j : ℤ) - 2 ^ i)) = (0 : K) := by
        intro i hi
        obtain ⟨d1, d2, d3, d4⟩ := delta_vals (K := K) hk hkq hjk' hodd (mem_range.mp hi)
        rw [d1, d2, d3, d4]
        simp [hjk]
      rw [sum_eq_zero hin, add_zero]
      by_cases hn0 : 0 < n
      · rw [(delta_vals (K := K) hk hkq hjk' hodd hn0).1, mul_zero]
      · simp at hn0; subst hn0; simp at hkq
    · have : (k.choose j : K) = 0 := by
        rw [CharTwo.natCast_eq_ite, ite_pos' (Nat.not_odd_iff_even.mp hodd)]
      rw [this]; ring

/-- Step C: the moments `∑ g(y) y^(2k+1)` vanish for `1 ≤ k ≤ q/4 - 2`. -/
theorem moment_odd_zero (hq : Fintype.card K = 2 ^ n) (hn : Odd n) (G : K → K)
    (hG : QuadHyp G) {k : ℕ} (hk : 1 ≤ k) (hkq : 4 * k + 8 ≤ 2 ^ n) :
    ∑ y, G y * y ^ (2 * k + 1) = 0 := by
  have hB : ∀ z : Kˣ, ∑ y, G y * (Q n k y (z : K) + Q n k y ((z⁻¹ : Kˣ) : K)) = 0 := by
    intro z; rw [Units.val_inv_eq_inv_val]; exact stepB hq hn G hG hk z.ne_zero
  calc ∑ y, G y * y ^ (2 * k + 1) = ∑ y, G y * ext (2 * k + 1) (fun z => Q n k y (z : K)) := by
        simp only [ext_Q hq hk hkq]
    _ = ∑ z : Kˣ, ((z⁻¹ : Kˣ) : K) ^ (2 * k + 1) *
          ∑ y, G y * (Q n k y (z : K) + Q n k y ((z⁻¹ : Kˣ) : K)) := by
        simp only [ext, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl (fun z _ => sum_congr rfl (fun y _ => ?_))
        ring
    _ = 0 := by simp only [hB, mul_zero, sum_const_zero]

end Extraction

section Orbits

/-- `2^n ≡ 1 (mod 2^n - 1)`. -/
theorem two_pow_modEq_one (n : ℕ) : 2 ^ n ≡ 1 [MOD 2 ^ n - 1] := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ n = N + 1 := ⟨2 ^ n - 1, by omega⟩
  rw [hN, Nat.add_sub_cancel, Nat.ModEq, Nat.add_mod_left]

theorem mul_two_pow_n_modEq (n a : ℕ) : a * 2 ^ n ≡ a [MOD 2 ^ n - 1] := by
  simpa using (two_pow_modEq_one n).mul_left a

theorem two_pow_modEq_mod (n m : ℕ) : 2 ^ m ≡ 2 ^ (m % n) [MOD 2 ^ n - 1] := by
  conv_lhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul]
  simpa using ((two_pow_modEq_one n).pow (m / n)).mul_right (2 ^ (m % n))

/-- Cyclic descent: every nonzero residue has a doubling-orbit representative that is odd and
below `2^(n-1)`. -/
theorem descent (n : ℕ) (hn : 3 ≤ n) :
    ∀ x : ℕ, 0 < x → x < 2 ^ n - 1 →
      ∃ r : ℕ, (x * 2 ^ r) % (2 ^ n - 1) % 2 = 1 ∧ 2 * ((x * 2 ^ r) % (2 ^ n - 1)) < 2 ^ n := by
  have h8 : 8 ≤ 2 ^ n := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx0 hxN
    rcases Nat.mod_two_eq_zero_or_one x with hpar | hpar
    · obtain ⟨r, hr1, hr2⟩ := ih (x / 2) (by omega) (by omega) (by omega)
      refine ⟨r + (n - 1), ?_⟩
      have hm : x * 2 ^ (r + (n - 1)) ≡ x / 2 * 2 ^ r [MOD 2 ^ n - 1] := by
        have hx2 : x = 2 * (x / 2) := by omega
        have hn' : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
        have e : x * 2 ^ (r + (n - 1)) = (x / 2 * 2 ^ r) * 2 ^ n := by
          calc x * 2 ^ (r + (n - 1)) = (2 * (x / 2)) * (2 ^ r * 2 ^ (n - 1)) := by
                rw [← hx2, pow_add]
            _ = (x / 2 * 2 ^ r) * (2 * 2 ^ (n - 1)) := by ring
            _ = (x / 2 * 2 ^ r) * 2 ^ n := by rw [hn']
        rw [e]; exact mul_two_pow_n_modEq n _
      rw [hm]; exact ⟨hr1, hr2⟩
    · by_cases hsmall : 2 * x < 2 ^ n
      · refine ⟨0, ?_⟩
        rw [pow_zero, mul_one, Nat.mod_eq_of_lt hxN]; exact ⟨hpar, hsmall⟩
      · obtain ⟨r, hr1, hr2⟩ := ih (2 * x - (2 ^ n - 1)) (by omega) (by omega) (by omega)
        refine ⟨r + 1, ?_⟩
        have hm : x * 2 ^ (r + 1) ≡ (2 * x - (2 ^ n - 1)) * 2 ^ r [MOD 2 ^ n - 1] := by
          have e1 : x * 2 ^ (r + 1) = (2 * x) * 2 ^ r := by rw [pow_succ]; ring
          rw [e1]
          apply Nat.ModEq.mul_right
          rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 2 * x - (2 ^ n - 1) < 2 ^ n - 1)]
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hm]; exact ⟨hr1, hr2⟩

theorem two_pow_lt_N {n i : ℕ} (hn : 2 ≤ n) (hi : i < n) : 2 ^ i < 2 ^ n - 1 := by
  have : 2 ^ i ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have : 2 ≤ 2 ^ (n - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- The doubling orbit containing `x` is that of `1`, of `-1`, or meets an odd residue
`3 ≤ y ≤ 2^(n-1) - 3`. -/
theorem orbit_trichotomy (n : ℕ) (hn : 3 ≤ n) (x : ℕ) (hx0 : 0 < x) (hxN : x < 2 ^ n - 1) :
    (∃ i < n, x = 2 ^ i) ∨ (∃ i < n, x + 2 ^ i = 2 ^ n - 1) ∨
      ∃ r : ℕ, (x * 2 ^ r) % (2 ^ n - 1) % 2 = 1 ∧ 3 ≤ (x * 2 ^ r) % (2 ^ n - 1) ∧
        2 * ((x * 2 ^ r) % (2 ^ n - 1)) + 6 ≤ 2 ^ n := by
  obtain ⟨r, hr1, hr2⟩ := descent n hn x hx0 hxN
  set N := 2 ^ n - 1 with hN
  set y := (x * 2 ^ r) % N with hy
  have h4 : 2 ^ n % 4 = 0 := by
    rw [show 2 ^ n = 2 ^ (n - 2) * 4 by rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega]
    simp
  have h8 : 8 ≤ 2 ^ n := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  by_cases hbig : 3 ≤ y ∧ 2 * y + 6 ≤ 2 ^ n
  · exact Or.inr (Or.inr ⟨r, hr1, hbig.1, hbig.2⟩)
  -- `x * 2^(r n) ≡ x`
  have hx : x ≡ y * 2 ^ ((n - 1) * r) [MOD N] := by
    have e : x * 2 ^ r * 2 ^ ((n - 1) * r) = x * (2 ^ n) ^ r := by
      rw [← pow_mul, mul_assoc, ← pow_add]; congr 2
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; simp
      · have : n = (n - 1) + 1 := by omega
        conv_rhs => rw [this]
        ring
    have h1 : x * (2 ^ n) ^ r ≡ x [MOD N] := by
      simpa using ((two_pow_modEq_one n).pow r).mul_left x
    have h2 : x * 2 ^ r * 2 ^ ((n - 1) * r) ≡ y * 2 ^ ((n - 1) * r) [MOD N] :=
      (Nat.mod_modEq _ _).symm.mul_right _
    rw [e] at h2
    exact h1.symm.trans h2
  rcases Nat.lt_or_ge y 3 with hy3 | hy3
  · -- y = 1
    have hy1 : y = 1 := by omega
    left
    refine ⟨((n - 1) * r) % n, Nat.mod_lt _ (by omega), ?_⟩
    rw [hy1, one_mul] at hx
    have := hx.trans (two_pow_modEq_mod n _)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hxN, Nat.mod_eq_of_lt (two_pow_lt_N (by omega)
      (Nat.mod_lt _ (by omega)))] at this
    exact this
  · -- 2 y + 2 = 2^n
    have hy2 : 2 * y + 2 = 2 ^ n := by omega
    right; left
    refine ⟨((n - 1) * (r + 1)) % n, Nat.mod_lt _ (by omega), ?_⟩
    have hpow : 2 ^ (n - 1) * 2 ^ ((n - 1) * r) = 2 ^ ((n - 1) * (r + 1)) := by
      rw [← pow_add]; congr 1; ring
    have h1 : x + 2 ^ ((n - 1) * (r + 1)) ≡ (y + 2 ^ (n - 1)) * 2 ^ ((n - 1) * r) [MOD N] := by
      rw [add_mul, hpow]; exact hx.add_right _
    have hyN : y + 2 ^ (n - 1) = N := by
      have : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    rw [hyN] at h1
    have h2 : x + 2 ^ (((n - 1) * (r + 1)) % n) ≡ 0 [MOD N] := by
      have := (Nat.ModEq.refl x).add (two_pow_modEq_mod n ((n - 1) * (r + 1)))
      refine this.symm.trans (h1.trans ?_)
      rw [Nat.ModEq, Nat.mul_mod_right, Nat.zero_mod]
    have hlt := two_pow_lt_N (n := n) (i := ((n - 1) * (r + 1)) % n) (by omega)
      (Nat.mod_lt _ (by omega))
    rw [Nat.ModEq, Nat.zero_mod] at h2
    have hpos : 0 < x + 2 ^ (((n - 1) * (r + 1)) % n) := Nat.add_pos_left hx0 _
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h2
    have : m = 1 := by
      rcases Nat.lt_or_ge m 2 with h | h
      · interval_cases m <;> omega
      · have : N * 2 ≤ N * m := Nat.mul_le_mul_left N h
        omega
    rw [hm, this, mul_one]

theorem pow_facts {n i : ℕ} (hi : i < n) : (2 ^ i = 1 ∨ 2 ^ i % 2 = 0) ∧ 2 * 2 ^ i ≤ 2 ^ n := by
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos i with h | h
    · left; subst h; simp
    · right; obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
      rw [pow_succ]; simp
  · rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hi

theorem two_pow_mod_four {n : ℕ} (hn : 2 ≤ n) : 2 ^ n % 4 = 0 := by
  rw [show 2 ^ n = 2 ^ (n - 2) * 4 by rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega]
  simp

theorem eight_le {n : ℕ} (hn : 3 ≤ n) : 8 ≤ 2 ^ n :=
  calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn

theorem pow_add_pow_ne {n i i' : ℕ} (hn : 3 ≤ n) (hi : i < n) (hi' : i' < n) :
    2 ^ i + 2 ^ i' ≠ 2 ^ n - 1 := by
  have h1 := pow_facts hi
  have h2 := pow_facts hi'
  have h4 := two_pow_mod_four (n := n) (by omega)
  have h8 := eight_le hn
  omega

end Orbits

section Moments
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {n : ℕ}

/-- Power-sum moments `M_j = ∑ g(y) y^j`. -/
def M (G : K → K) (j : ℕ) : K := ∑ y, G y * y ^ j

theorem M_sq (G : K → K) (hG2 : ∀ y, G y ^ 2 = G y) (j : ℕ) : M G j ^ 2 = M G (2 * j) := by
  unfold M; rw [CharTwo.sum_sq]
  refine sum_congr rfl (fun y _ => ?_)
  rw [mul_pow, hG2, ← pow_mul, mul_comm j 2]

theorem M_pow (G : K → K) (hG2 : ∀ y, G y ^ 2 = G y) (j r : ℕ) :
    M G (j * 2 ^ r) = M G j ^ (2 ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ 2, ← M_sq G hG2, ih, ← pow_mul]

theorem M_mod (hq : Fintype.card K = 2 ^ n) (G : K → K) (hG0 : G 0 = 0) (j : ℕ) :
    M G j = M G (j % (2 ^ n - 1)) := by
  unfold M
  refine sum_congr rfl (fun y _ => ?_)
  by_cases hy : y = 0
  · rw [hy, hG0]; simp
  · congr 1
    have hN : y ^ (2 ^ n - 1) = 1 := by
      rw [← hq]; exact FiniteField.pow_card_sub_one_eq_one y hy
    conv_lhs => rw [← Nat.div_add_mod j (2 ^ n - 1), pow_add, pow_mul, hN, one_pow, one_mul]

theorem M_vanish (hq : Fintype.card K = 2 ^ n) (hn : Odd n) (h3 : 3 ≤ n) (G : K → K)
    (hG : QuadHyp G) (hG0 : G 0 = 0) (hG2 : ∀ y, G y ^ 2 = G y) {x : ℕ} (hx0 : 0 < x)
    (hxN : x < 2 ^ n - 1) (h1 : ¬ ∃ i < n, x = 2 ^ i) (h2 : ¬ ∃ i < n, x + 2 ^ i = 2 ^ n - 1) :
    M G x = 0 := by
  rcases orbit_trichotomy n h3 x hx0 hxN with h | h | ⟨r, hr1, hr2, hr3⟩
  · exact absurd h h1
  · exact absurd h h2
  set y := (x * 2 ^ r) % (2 ^ n - 1) with hy
  have hk := moment_odd_zero hq hn G hG (k := y / 2) (by omega) (by omega)
  have hy' : 2 * (y / 2) + 1 = y := by omega
  rw [hy'] at hk
  have : M G x ^ (2 ^ r) = 0 := by
    rw [← M_pow G hG2, M_mod hq G hG0, ← hy]; exact hk
  exact pow_eq_zero_iff (by positivity) |>.mp this

theorem inversion (hq : Fintype.card K = 2 ^ n) (G : K → K) (hG0 : G 0 = 0) {y₀ : K}
    (hy₀ : y₀ ≠ 0) : G y₀ = ∑ j ∈ range (2 ^ n - 1), M G j * y₀⁻¹ ^ j := by
  have h1 : 1 < 2 ^ n := hq ▸ Fintype.one_lt_card
  simp only [M, sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, ← mul_pow]
  rw [sum_eq_single y₀]
  · rw [mul_inv_cancel₀ hy₀]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    have hodd : ¬ Even (2 ^ n - 1) := by
      rw [Nat.not_even_iff_odd, Nat.odd_iff]
      have := two_pow_mod_four (n := n)
      have h2 : 2 ^ n % 2 = 0 := by
        obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by
          rcases Nat.eq_zero_or_pos n with h | h
          · subst h; simp at h1
          · omega⟩
        rw [pow_succ]; simp
      omega
    rw [CharTwo.natCast_eq_ite, ite_neg' hodd, mul_one]
  · intro y _ hyy
    by_cases hy : y = 0
    · rw [hy, hG0, zero_mul]
    · have hv : y * y₀⁻¹ ≠ 1 := by
        intro h; apply hyy
        have := congrArg (· * y₀) h; simpa [hy₀] using this
      rw [geom_sum_eq hv]
      have hN : (y * y₀⁻¹) ^ (2 ^ n - 1) = 1 := by
        rw [← hq]; exact FiniteField.pow_card_sub_one_eq_one _ (mul_ne_zero hy (inv_ne_zero hy₀))
      rw [hN, sub_self, zero_div, mul_zero]
  · intro h; exact absurd (mem_univ y₀) h

/-- Recovery of `g` from the surviving moments. -/
theorem recover (hq : Fintype.card K = 2 ^ n) (hn : Odd n) (h3 : 3 ≤ n) (G : K → K)
    (hG : QuadHyp G) (hG0 : G 0 = 0) (hG2 : ∀ y, G y ^ 2 = G y) {y₀ : K} (hy₀ : y₀ ≠ 0) :
    G y₀ = M G 0 + T n (M G 1 * y₀⁻¹) + T n (M G (2 ^ n - 2) * y₀) := by
  rw [inversion hq G hG0 hy₀]
  set N := 2 ^ n - 1 with hN
  have h8 := eight_le h3
  have hlt : ∀ i < n, 2 ^ i < N := fun i hi => two_pow_lt_N (by omega) hi
  set A := (range n).image (fun i => 2 ^ i) with hA
  set B := (range n).image (fun i => N - 2 ^ i) with hB
  have hS : insert 0 (A ∪ B) ⊆ range N := by
    intro j hj
    simp only [hA, hB, mem_insert, mem_union, mem_image, mem_range] at hj
    rw [mem_range]
    rcases hj with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · omega
    · exact hlt i hi
    · have := Nat.one_le_two_pow (n := i); omega
  rw [← sum_subset hS]
  · have h0 : 0 ∉ A ∪ B := by
      simp only [hA, hB, mem_union, mem_image, mem_range, not_or, not_exists, not_and]
      refine ⟨fun i _ => (pow_pos (by norm_num : 0 < 2) i).ne', fun i hi => ?_⟩
      have := hlt i hi; omega
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro j hjA hjB
      simp only [hA, hB, mem_image, mem_range] at hjA hjB
      obtain ⟨i, hi, rfl⟩ := hjA
      obtain ⟨i', hi', he⟩ := hjB
      have := hlt i' hi'
      exact pow_add_pow_ne h3 hi hi' (by omega)
    rw [sum_insert h0, sum_union hAB, hA, hB,
      sum_image (fun i _ i' _ h => Nat.pow_right_injective le_rfl h),
      sum_image (fun i hi i' hi' h => by
        have := hlt i (mem_range.mp hi); have := hlt i' (mem_range.mp hi')
        have h' : N - 2 ^ i = N - 2 ^ i' := h
        exact Nat.pow_right_injective le_rfl (show 2 ^ i = 2 ^ i' by omega))]
    rw [pow_zero, mul_one, add_assoc]
    congr 1
    congr 1
    · unfold T
      refine sum_congr rfl (fun i _ => ?_)
      rw [show 2 ^ i = 1 * 2 ^ i by ring, M_pow G hG2, one_mul, mul_pow]
    · unfold T
      refine sum_congr rfl (fun i hi => ?_)
      have hi' := hlt i (mem_range.mp hi)
      have h1i := Nat.one_le_two_pow (n := i)
      have hmod : (N - 1) * 2 ^ i % N = N - 2 ^ i := by
        have e : (N - 1) * 2 ^ i = N * (2 ^ i - 1) + (N - 2 ^ i) := by
          zify [h1i, hi'.le, (show 1 ≤ N by omega)]
          ring
        rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hM : M G (N - 2 ^ i) = M G (N - 1) ^ (2 ^ i) := by
        rw [← M_pow G hG2, M_mod hq G hG0 ((N - 1) * 2 ^ i), ← hN, hmod]
      have hw : y₀⁻¹ ^ (N - 2 ^ i) = y₀ ^ (2 ^ i) := by
        have e1 : y₀⁻¹ ^ (N - 2 ^ i) * y₀⁻¹ ^ (2 ^ i) = 1 := by
          rw [← pow_add, Nat.sub_add_cancel hi'.le, hN, ← hq]
          exact FiniteField.pow_card_sub_one_eq_one _ (inv_ne_zero hy₀)
        rw [inv_pow] at e1
        exact (mul_inv_eq_one₀ (pow_ne_zero _ hy₀)).mp (by rw [← inv_pow]; rwa [inv_pow])
      have hN2 : N - 1 = 2 ^ n - 2 := by omega
      rw [hM, hw, hN2, mul_pow]
  · intro j hj hjS
    simp only [hA, hB, mem_insert, mem_union, mem_image, mem_range, not_or, not_exists,
      not_and] at hjS
    obtain ⟨hj0, hjA, hjB⟩ := hjS
    rw [M_vanish hq hn h3 G hG hG0 hG2 (Nat.pos_of_ne_zero hj0) (mem_range.mp hj), zero_mul]
    · rintro ⟨i, hi, rfl⟩; exact hjA i hi rfl
    · rintro ⟨i, hi, he⟩; exact hjB i hi (by omega)

end Moments

section Main
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {n : ℕ}

theorem exists_ne_zero_one (hq : Fintype.card K = 2 ^ n) (h3 : 3 ≤ n) :
    ∃ a : K, a ≠ 0 ∧ a ≠ 1 := by
  by_contra hc
  push Not at hc
  have hsub : (univ : Finset K) ⊆ {0, 1} := by
    intro a _
    by_cases h : a = 0
    · simp [h]
    · simp [hc a h]
  have h1 := card_le_card hsub
  have h2 := card_insert_le (0 : K) {1}
  rw [card_univ, hq, card_singleton] at *
  have := eight_le h3
  omega

/-- A zero-free quadruple: nonzero, distinct, sum one, reciprocal sum zero. -/
theorem exists_quad (hq : Fintype.card K = 2 ^ n) (hn : Odd n) (h3 : 3 ≤ n) :
    ∃ y₁ y₂ y₃ y₄ : K, y₁ ≠ 0 ∧ y₂ ≠ 0 ∧ y₃ ≠ 0 ∧ y₄ ≠ 0 ∧ y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₁ ≠ y₄ ∧
      y₂ ≠ y₃ ∧ y₂ ≠ y₄ ∧ y₃ ≠ y₄ ∧ y₁ + y₂ + y₃ + y₄ = 1 ∧
        y₁⁻¹ + y₂⁻¹ + y₃⁻¹ + y₄⁻¹ = 0 := by
  have h2 : (2 : K) = 0 := two_eq_zero'
  obtain ⟨a, ha, ha1⟩ := exists_ne_zero_one hq h3
  set b := a + 1 with hb_def
  have hb : b ≠ 0 := by
    intro h; apply ha1; linear_combination h - h2
  have hab : a + b = 1 := by rw [hb_def]; linear_combination a * h2
  obtain ⟨p, hp, hTa, hTb⟩ := exists_common_zero hq h3 a⁻¹ b⁻¹
  rw [mul_comm] at hTa hTb
  obtain ⟨y₁, hy₁⟩ := L_exists hq hn ha hTa
  obtain ⟨y₃, hy₃⟩ := L_exists hq hn hb hTb
  have hy₂ : L a (y₁ + a) = p := by rw [← hy₁, L_eq_iff ha]; exact Or.inr rfl
  have hy₄ : L b (y₃ + b) = p := by rw [← hy₃, L_eq_iff hb]; exact Or.inr rfl
  have n12 : y₁ ≠ y₁ + a := by intro e; apply ha; linear_combination -e
  have n34 : y₃ ≠ y₃ + b := by intro e; apply hb; linear_combination -e
  have nz : ∀ {c y : K}, L c y = p → y ≠ 0 := by
    intro c y h e; rw [e, L_zero] at h; exact hp h.symm
  have cross : ∀ {y y' : K}, L a y = p → L b y' = p → y ≠ y' := by
    intro y y' h h' e; rw [e] at h; exact L_cross hab hp h h'
  have inva : y₁⁻¹ + (y₁ + a)⁻¹ = p⁻¹ := by
    rw [inv_pair_val (nz hy₁) (nz hy₂), L_prod ha hy₁]; field_simp
  have invb : y₃⁻¹ + (y₃ + b)⁻¹ = p⁻¹ := by
    rw [inv_pair_val (nz hy₃) (nz hy₄), L_prod hb hy₃]; field_simp
  exact ⟨y₁, y₁ + a, y₃, y₃ + b, nz hy₁, nz hy₂, nz hy₃, nz hy₄, n12, cross hy₁ hy₃,
    cross hy₁ hy₄, cross hy₂ hy₃, cross hy₂ hy₄, n34,
    by linear_combination hab + (y₁ + y₃) * h2,
    by linear_combination inva + invb + p⁻¹ * h2⟩

theorem zmod2_sq (z : ZMod 2) : z ^ 2 = z := by revert z; decide

/-- Necessity for the normalized direction `u = 1`. -/
theorem necessity_one (hq : Fintype.card K = 2 ^ n) (hn : Odd n) (h3 : 3 ≤ n)
    (ι : ZMod 2 →+* K) (f : K → ZMod 2)
    (H : ∀ x₁ x₂ x₃ x₄ : K, x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₂ ≠ x₃ → x₂ ≠ x₄ → x₃ ≠ x₄ →
        x₁ + x₂ + x₃ + x₄ = 0 → x₁⁻¹ + x₂⁻¹ + x₃⁻¹ + x₄⁻¹ = 1 →
          f x₁ + f x₂ + f x₃ + f x₄ = 0) :
    ∃ c : ZMod 2, ∃ A B : K, T n B = 0 ∧ ∀ x, ι (f x) = ι c + T n (A * x + B * x⁻¹) := by
  have h2 : (2 : K) = 0 := two_eq_zero'
  set g' : K → ZMod 2 := fun y => if y = 0 then 0 else f y⁻¹ with hg'
  set G : K → K := fun y => ι (g' y) with hGdef
  have hG0 : G 0 = 0 := by simp [hGdef, hg']
  have hG2 : ∀ y, G y ^ 2 = G y := by intro y; simp only [hGdef, ← map_pow, zmod2_sq]
  have hGv : ∀ y, y ≠ 0 → G y = ι (f y⁻¹) := by intro y hy; simp [hGdef, hg', hy]
  have hG : QuadHyp G := by
    intro y₁ y₂ y₃ y₄ h1 h2' h3' h4 h12 h13 h14 h23 h24 h34 hs hi
    rw [hGv _ h1, hGv _ h2', hGv _ h3', hGv _ h4, ← map_add, ← map_add, ← map_add]
    have := H y₁⁻¹ y₂⁻¹ y₃⁻¹ y₄⁻¹ (by simpa using h12) (by simpa using h13) (by simpa using h14)
      (by simpa using h23) (by simpa using h24) (by simpa using h34) hi (by simpa using hs)
    rw [this, map_zero]
  have hrec := fun y (hy : y ≠ 0) => recover hq hn h3 G hG hG0 hG2 hy
  set c' := M G 0 with hc'
  set A := M G 1 with hA
  set B := M G (2 ^ n - 2) with hB
  have hc : c' = ι (∑ y, g' y) := by
    rw [hc', M, map_sum]; simp [hGdef]
  -- trace condition from a zero-free quadruple
  have hTB : T n B = 0 := by
    obtain ⟨y₁, y₂, y₃, y₄, h1, h2', h3', h4, h12, h13, h14, h23, h24, h34, hs, hi⟩ :=
      exists_quad hq hn h3
    have := hG y₁ y₂ y₃ y₄ h1 h2' h3' h4 h12 h13 h14 h23 h24 h34 hs hi
    rw [hrec _ h1, hrec _ h2', hrec _ h3', hrec _ h4] at this
    have e : c' + T n (A * y₁⁻¹) + T n (B * y₁) + (c' + T n (A * y₂⁻¹) + T n (B * y₂)) +
        (c' + T n (A * y₃⁻¹) + T n (B * y₃)) + (c' + T n (A * y₄⁻¹) + T n (B * y₄)) =
        c' * 4 + T n (A * (y₁⁻¹ + y₂⁻¹ + y₃⁻¹ + y₄⁻¹)) + T n (B * (y₁ + y₂ + y₃ + y₄)) := by
      simp only [mul_add, T_add]; ring
    rw [e, hs, hi, mul_zero, T_zero, mul_one] at this
    linear_combination this - (2 * c') * h2
  -- values at nonzero inputs
  have hfx : ∀ x, x ≠ 0 → ι (f x) = c' + T n (A * x) + T n (B * x⁻¹) := by
    intro x hx
    have := hrec x⁻¹ (inv_ne_zero hx)
    rw [hGv _ (inv_ne_zero hx), inv_inv] at this
    rw [this]
  -- value at zero
  have hf0 : ι (f 0) = c' := by
    obtain ⟨t, ht0, ht1⟩ := exists_ne_zero_one hq h3
    have ht1' : 1 + t ≠ 0 := by intro h; apply ht1; linear_combination h - h2
    set h := 1 + t⁻¹ + (1 + t)⁻¹ with hh
    have hh0 : h ≠ 0 := by
      intro e
      have e' : t ^ 2 + t = 1 := by
        have : h * (t * (1 + t)) = 0 := by rw [e, zero_mul]
        rw [hh] at this
        field_simp at this
        linear_combination this - (t + 1) * h2
      have := T_artin hq t
      rw [e', T_one hn] at this
      exact one_ne_zero this
    have hsum : (0 : K) + h + h * t + h * (1 + t) = 0 := by linear_combination (h + h * t) * h2
    have hinv : (0 : K)⁻¹ + h⁻¹ + (h * t)⁻¹ + (h * (1 + t))⁻¹ = 1 := by
      rw [inv_zero, zero_add, mul_inv, mul_inv]
      rw [show h⁻¹ + h⁻¹ * t⁻¹ + h⁻¹ * (1 + t)⁻¹ = h⁻¹ * h by rw [hh]; ring]
      exact inv_mul_cancel₀ hh0
    have hne1 : (0 : K) ≠ h := fun e => hh0 e.symm
    have hne2 : (0 : K) ≠ h * t := fun e => mul_ne_zero hh0 ht0 e.symm
    have hne3 : (0 : K) ≠ h * (1 + t) := fun e => mul_ne_zero hh0 ht1' e.symm
    have hne4 : h ≠ h * t := by
      intro e; apply ht1; exact (mul_left_cancel₀ hh0 (e.symm.trans (mul_one h).symm))
    have hne5 : h ≠ h * (1 + t) := by
      intro e; apply ht0
      have := mul_left_cancel₀ hh0 (e.symm.trans (mul_one h).symm)
      linear_combination this
    have hne6 : h * t ≠ h * (1 + t) := by
      intro e
      have := mul_left_cancel₀ hh0 e
      have : (1 : K) = 0 := by linear_combination -this
      exact one_ne_zero this
    have := H 0 h (h * t) (h * (1 + t)) hne1 hne2 hne3 hne4 hne5 hne6 hsum hinv
    have := congrArg ι this
    rw [map_add, map_add, map_add, map_zero, hfx h hh0, hfx _ (mul_ne_zero hh0 ht0),
      hfx _ (mul_ne_zero hh0 ht1')] at this
    have e : ι (f 0) + (c' + T n (A * h) + T n (B * h⁻¹)) +
        (c' + T n (A * (h * t)) + T n (B * (h * t)⁻¹)) +
        (c' + T n (A * (h * (1 + t))) + T n (B * (h * (1 + t))⁻¹)) =
        ι (f 0) + c' * 3 + T n (A * (0 + h + h * t + h * (1 + t))) +
          T n (B * (0⁻¹ + h⁻¹ + (h * t)⁻¹ + (h * (1 + t))⁻¹)) := by
      simp only [mul_add, T_add, inv_zero, mul_zero, T_zero]; ring
    rw [e, hsum, hinv, mul_zero, T_zero, mul_one, hTB] at this
    linear_combination this - (2 * c') * h2
  refine ⟨∑ y, g' y, A, B, hTB, fun x => ?_⟩
  rw [← hc]
  by_cases hx : x = 0
  · rw [hx, hf0, mul_zero, inv_zero, mul_zero, add_zero, T_zero, add_zero]
  · rw [hfx x hx, T_add, add_assoc]

/-- Necessity for an arbitrary nonzero direction `u`, by scaling. -/
theorem necessity (hq : Fintype.card K = 2 ^ n) (hn : Odd n) (h3 : 3 ≤ n)
    (ι : ZMod 2 →+* K) {u : K} (hu : u ≠ 0) (f : K → ZMod 2)
    (H : ∀ x₁ x₂ x₃ x₄ : K, x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₂ ≠ x₃ → x₂ ≠ x₄ → x₃ ≠ x₄ →
        x₁ + x₂ + x₃ + x₄ = 0 → x₁⁻¹ + x₂⁻¹ + x₃⁻¹ + x₄⁻¹ = u →
          f x₁ + f x₂ + f x₃ + f x₄ = 0) :
    ∃ c : ZMod 2, ∃ A B : K, T n (B * u) = 0 ∧ ∀ x, ι (f x) = ι c + T n (A * x + B * x⁻¹) := by
  have hu' : u⁻¹ ≠ 0 := inv_ne_zero hu
  have inj : ∀ {a b : K}, a * u⁻¹ = b * u⁻¹ → a = b := fun h => mul_right_cancel₀ hu' h
  obtain ⟨c, A, B, hB, hf⟩ := necessity_one hq hn h3 ι (fun X => f (X * u⁻¹)) (by
    intro x₁ x₂ x₃ x₄ h12 h13 h14 h23 h24 h34 hs hi
    refine H _ _ _ _ (fun e => h12 (inj e)) (fun e => h13 (inj e)) (fun e => h14 (inj e))
      (fun e => h23 (inj e)) (fun e => h24 (inj e)) (fun e => h34 (inj e)) ?_ ?_
    · linear_combination u⁻¹ * hs
    · simp only [mul_inv, inv_inv]; linear_combination u * hi)
  refine ⟨c, A * u, B * u⁻¹, by rw [mul_assoc, inv_mul_cancel₀ hu, mul_one]; exact hB,
    fun x => ?_⟩
  have := hf (x * u)
  rw [mul_assoc, mul_inv_cancel₀ hu, mul_one] at this
  rw [this]; congr 2; rw [mul_inv]; ring

/-- Sufficiency of the trace form. -/
theorem sufficiency (ι : ZMod 2 →+* K) (u : K) (f : K → ZMod 2) (c : ZMod 2) (A B : K)
    (hB : T n (B * u) = 0) (hf : ∀ x, ι (f x) = ι c + T n (A * x + B * x⁻¹)) :
    ∀ x₁ x₂ x₃ x₄ : K, x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₂ ≠ x₃ → x₂ ≠ x₄ → x₃ ≠ x₄ →
        x₁ + x₂ + x₃ + x₄ = 0 → x₁⁻¹ + x₂⁻¹ + x₃⁻¹ + x₄⁻¹ = u →
          f x₁ + f x₂ + f x₃ + f x₄ = 0 := by
  have h2 : (2 : K) = 0 := two_eq_zero'
  intro x₁ x₂ x₃ x₄ _ _ _ _ _ _ hs hi
  apply ι.injective
  rw [map_add, map_add, map_add, hf, hf, hf, hf, map_zero]
  have e : ι c + T n (A * x₁ + B * x₁⁻¹) + (ι c + T n (A * x₂ + B * x₂⁻¹)) +
      (ι c + T n (A * x₃ + B * x₃⁻¹)) + (ι c + T n (A * x₄ + B * x₄⁻¹)) =
      ι c * 4 + T n (A * (x₁ + x₂ + x₃ + x₄) + B * (x₁⁻¹ + x₂⁻¹ + x₃⁻¹ + x₄⁻¹)) := by
    simp only [mul_add, T_add]; ring
  rw [e, hs, hi, mul_zero, zero_add, hB]
  linear_combination (2 * ι c) * h2

/-- Theorem 1 with the trace written as a sum of Frobenius powers. -/
theorem apn_switch_iff_T (hq : Fintype.card K = 2 ^ n) (hn : Odd n) (h3 : 3 ≤ n)
    (ι : ZMod 2 →+* K) {u : K} (hu : u ≠ 0) (f : K → ZMod 2) :
    IsAPN (fun x => x⁻¹ + u * ι (f x)) ↔
      ∃ c : ZMod 2, ∃ A B : K, T n (B * u) = 0 ∧ ∀ x, ι (f x) = ι c + T n (A * x + B * x⁻¹) := by
  rw [isAPN_iff_no4, switch_no4_iff hq hn ι u f]
  constructor
  · exact necessity hq hn h3 ι hu f
  · rintro ⟨c, A, B, hB, hf⟩
    exact sufficiency ι u f c A B hB hf

/-- `x ↦ Tr(a x + b/x)` vanishes identically only for `a = b = 0`. -/
theorem T_sep (hq : Fintype.card K = 2 ^ n) (h3 : 3 ≤ n) {a b : K}
    (h : ∀ x : K, T n (a * x + b * x⁻¹) = 0) : a = 0 ∧ b = 0 := by
  have hexp : ∀ x : Kˣ, T n (a * x + b * (x : K)⁻¹) =
      ∑ i ∈ range n, (a ^ (2 ^ i) * zp x ((2 : ℤ) ^ i) + b ^ (2 ^ i) * zp x (-(2 : ℤ) ^ i)) := by
    intro x
    unfold T
    refine sum_congr rfl (fun i _ => ?_)
    rw [frob_add, mul_pow, mul_pow, show ((2 : ℤ) ^ i) = ((2 ^ i : ℕ) : ℤ) by push_cast; ring,
      zp_nat, show -((2 ^ i : ℕ) : ℤ) = -((2 ^ i : ℕ) : ℤ) from rfl, zp_negnat]
  have hS : ∀ m : ℤ, ∑ x : Kˣ, T n (a * x + b * (x : K)⁻¹) * zp x m =
      ∑ i ∈ range n, (a ^ (2 ^ i) * (if ((2 : ℤ) ^ n - 1) ∣ (2 : ℤ) ^ i + m then 1 else 0) +
        b ^ (2 ^ i) * (if ((2 : ℤ) ^ n - 1) ∣ -(2 : ℤ) ^ i + m then 1 else 0)) := by
    intro m
    simp only [hexp, sum_mul, add_mul, mul_assoc, zp_mul]
    rw [sum_comm]
    refine sum_congr rfl (fun i _ => ?_)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_zp hq, sum_zp hq]
  have hzero : ∀ m : ℤ, ∑ x : Kˣ, T n (a * x + b * (x : K)⁻¹) * zp x m = 0 := by
    intro m; simp [h]
  have h8 := eight_le h3
  have hfacts : ∀ i < n, ((2 : ℤ) ^ n - 1 ∣ (2 : ℤ) ^ i + -1 ↔ i = 0) ∧
      ¬ ((2 : ℤ) ^ n - 1 ∣ -(2 : ℤ) ^ i + -1) ∧ ¬ ((2 : ℤ) ^ n - 1 ∣ (2 : ℤ) ^ i + 1) ∧
      ((2 : ℤ) ^ n - 1 ∣ -(2 : ℤ) ^ i + 1 ↔ i = 0) := by
    intro i hi
    obtain ⟨hp1, hp2⟩ := pow_facts hi
    have h1i : 2 ^ i = 1 → i = 0 := fun e => by
      have := Nat.pow_right_injective le_rfl (show 2 ^ i = 2 ^ 0 by simpa using e); exact this
    have hz1 : (1 : ℤ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hz2 : 2 * (2 : ℤ) ^ i ≤ 2 ^ n := by exact_mod_cast hp2
    have hz8 : (8 : ℤ) ≤ 2 ^ n := by exact_mod_cast h8
    have hz3 : (2 : ℤ) ^ i = 1 → i = 0 := fun e => h1i (by exact_mod_cast e)
    have hz4 : i = 0 → (2 : ℤ) ^ i = 1 := fun e => by rw [e]; simp
    generalize (2 : ℤ) ^ n = Q at *
    generalize (2 : ℤ) ^ i = S at *
    have hN : 0 < Q - 1 := by omega
    refine ⟨⟨fun hd => ?_, fun e => ?_⟩, fun hd => ?_, fun hd => ?_, ⟨fun hd => ?_, fun e => ?_⟩⟩
    · rcases dvd_cases hd hN (by omega) (by omega) with h | h | h
      · omega
      · exact hz3 (by omega)
      · omega
    · rw [hz4 e]; simp
    · rcases dvd_cases hd hN (by omega) (by omega) with h | h | h <;> omega
    · rcases dvd_cases hd hN (by omega) (by omega) with h | h | h <;> omega
    · rcases dvd_cases hd hN (by omega) (by omega) with h | h | h
      · omega
      · exact hz3 (by omega)
      · omega
    · rw [hz4 e]; simp
  have hn0 : 0 ∈ range n := mem_range.mpr (by omega)
  constructor
  · have := hS (-1)
    rw [hzero, sum_eq_single_of_mem 0 hn0] at this
    · have f := hfacts 0 (by omega)
      rw [ite_pos' (f.1.mpr rfl), ite_neg' f.2.1] at this
      simpa using this.symm
    · intro i hi hi0
      have f := hfacts i (mem_range.mp hi)
      rw [ite_neg' (fun hd => hi0 (f.1.mp hd)), ite_neg' f.2.1]; simp
  · have := hS 1
    rw [hzero, sum_eq_single_of_mem 0 hn0] at this
    · have f := hfacts 0 (by omega)
      rw [ite_neg' f.2.2.1, ite_pos' (f.2.2.2.mpr rfl)] at this
      simpa using this.symm
    · intro i hi hi0
      have f := hfacts i (mem_range.mp hi)
      rw [ite_neg' f.2.2.1, ite_neg' (fun hd => hi0 (f.2.2.2.mp hd))]; simp

end Main

section GaloisFieldVersion

theorem trace_eq_T {n : ℕ} (hn : n ≠ 0) (x : GaloisField 2 n) :
    algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) x) =
      T n x := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank 2 hn, Nat.card_zmod]; rfl

/-- **Theorem 1 (exact APN criterion).** Let `K = GF(2^n)` with `n ≥ 3` odd, `I(x) = x⁻¹`
(with `I(0) = 0`), `u ≠ 0` and `f : K → 𝔽₂`. Then `I + u f` is APN if and only if
`f(x) = c + Tr(A x + B I(x))` for some `c ∈ 𝔽₂`, `A, B ∈ K` with `Tr(B u) = 0`. -/
theorem inverse_switch_isAPN_iff (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) (u : GaloisField 2 n)
    (hu : u ≠ 0) (f : GaloisField 2 n → ZMod 2) :
    IsAPN (fun x => x⁻¹ + u * algebraMap (ZMod 2) (GaloisField 2 n) (f x)) ↔
      ∃ c : ZMod 2, ∃ A B : GaloisField 2 n,
        Algebra.trace (ZMod 2) (GaloisField 2 n) (B * u) = 0 ∧
          ∀ x, f x = c + Algebra.trace (ZMod 2) (GaloisField 2 n) (A * x + B * x⁻¹) := by
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  classical
  have hn0 : n ≠ 0 := by omega
  have hq : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 n hn0]
  rw [apn_switch_iff_T hq hn h3 (algebraMap (ZMod 2) _) hu f]
  have hinj : Function.Injective (algebraMap (ZMod 2) (GaloisField 2 n)) :=
    (algebraMap (ZMod 2) (GaloisField 2 n)).injective
  constructor
  · rintro ⟨c, A, B, hB, hf⟩
    refine ⟨c, A, B, ?_, fun x => ?_⟩
    · apply hinj; rw [trace_eq_T hn0, hB, map_zero]
    · apply hinj; rw [map_add, trace_eq_T hn0]; exact hf x
  · rintro ⟨c, A, B, hB, hf⟩
    refine ⟨c, A, B, ?_, fun x => ?_⟩
    · rw [← trace_eq_T hn0, hB, map_zero]
    · rw [hf x, map_add, trace_eq_T hn0]

/-- **Theorem 1, EA assertion.** Every APN switch `I + u f` of inversion has the extended-affine
form `φ ∘ I + ℓ + d` with `φ` an invertible `𝔽₂`-linear map, `ℓ` an `𝔽₂`-linear map and `d` a
constant; that is, it is EA-equivalent to inversion. -/
theorem inverse_switch_EA (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) (u : GaloisField 2 n)
    (hu : u ≠ 0) (f : GaloisField 2 n → ZMod 2)
    (hAPN : IsAPN (fun x => x⁻¹ + u * algebraMap (ZMod 2) (GaloisField 2 n) (f x))) :
    ∃ φ : GaloisField 2 n ≃ₗ[ZMod 2] GaloisField 2 n,
      ∃ ℓ : GaloisField 2 n →ₗ[ZMod 2] GaloisField 2 n, ∃ d : GaloisField 2 n,
        ∀ x, x⁻¹ + u * algebraMap (ZMod 2) (GaloisField 2 n) (f x) = φ x⁻¹ + ℓ x + d := by
  obtain ⟨c, A, B, hB, hf⟩ := (inverse_switch_isAPN_iff n hn h3 u hu f).mp hAPN
  set tr := Algebra.trace (ZMod 2) (GaloisField 2 n) with htr
  let φ₀ : GaloisField 2 n →ₗ[ZMod 2] GaloisField 2 n :=
    LinearMap.id + (tr.comp (LinearMap.mulLeft (ZMod 2) B)).smulRight u
  have hφ₀ : ∀ w, φ₀ w = w + tr (B * w) • u := by
    intro w; simp [φ₀, LinearMap.smulRight_apply]
  have hinv : Function.Involutive φ₀ := by
    intro w
    rw [hφ₀, hφ₀, mul_add, mul_smul_comm, map_add, map_smul, hB, smul_zero, add_zero,
      add_assoc, ← add_smul, CharTwo.add_self_eq_zero, zero_smul, add_zero]
  refine ⟨LinearEquiv.ofInvolutive φ₀ hinv, (tr.comp (LinearMap.mulLeft (ZMod 2) A)).smulRight u,
    u * algebraMap (ZMod 2) (GaloisField 2 n) c, fun x => ?_⟩
  rw [LinearEquiv.coe_ofInvolutive, hφ₀, LinearMap.smulRight_apply, hf x]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, map_add, Algebra.smul_def]
  ring

/-- **Theorem 1, dimension count.** The Boolean switches `f` making `I + u f` APN are exactly
`2^(2n)` in number: the switch space has dimension `2n` over `𝔽₂`. -/
theorem inverse_switch_card (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) (u : GaloisField 2 n)
    (hu : u ≠ 0) :
    Nat.card {f : GaloisField 2 n → ZMod 2 //
      IsAPN (fun x => x⁻¹ + u * algebraMap (ZMod 2) (GaloisField 2 n) (f x))} = 2 ^ (2 * n) := by
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  classical
  have hn0 : n ≠ 0 := by omega
  have hq : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 n hn0]
  set tr := Algebra.trace (ZMod 2) (GaloisField 2 n) with htr
  set ι := algebraMap (ZMod 2) (GaloisField 2 n) with hι
  have hinj : Function.Injective ι := ι.injective
  have htrT : ∀ y, ι (tr y) = T n y := trace_eq_T hn0
  have htr0 : ∀ y, tr y = 0 ↔ T n y = 0 := by
    intro y; rw [← htrT, ← map_zero ι]; exact hinj.eq_iff.symm
  let D := ZMod 2 × GaloisField 2 n × {B : GaloisField 2 n // tr (B * u) = 0}
  let Φ : D → (GaloisField 2 n → ZMod 2) := fun d x => d.1 + tr (d.2.1 * x + d.2.2.1 * x⁻¹)
  have hΦ : Function.Injective Φ := by
    rintro ⟨c, A, ⟨B, hB⟩⟩ ⟨c', A', ⟨B', hB'⟩⟩ h
    have hx := congrFun h
    have hc : c = c' := by simpa [Φ] using hx 0
    subst hc
    have hT : ∀ x, T n ((A + A') * x + (B + B') * x⁻¹) = 0 := by
      intro x
      have e := hx x
      simp only [Φ, add_right_inj] at e
      have e' := congrArg ι e
      rw [htrT, htrT] at e'
      have : (A + A') * x + (B + B') * x⁻¹ = (A * x + B * x⁻¹) + (A' * x + B' * x⁻¹) := by ring
      rw [this, T_add, e', CharTwo.add_self_eq_zero]
    obtain ⟨hA, hB2⟩ := T_sep hq h3 hT
    have hA' : A = A' := CharTwo.add_eq_zero.mp hA
    have hB'' : B = B' := CharTwo.add_eq_zero.mp hB2
    subst hA' hB''
    rfl
  have hrange : ∀ f, IsAPN (fun x => x⁻¹ + u * ι (f x)) ↔ f ∈ Set.range Φ := by
    intro f
    rw [inverse_switch_isAPN_iff n hn h3 u hu f]
    constructor
    · rintro ⟨c, A, B, hB, hf⟩
      exact ⟨(c, A, ⟨B, hB⟩), funext (fun x => (hf x).symm)⟩
    · rintro ⟨⟨c, A, ⟨B, hB⟩⟩, rfl⟩
      exact ⟨c, A, B, hB, fun x => rfl⟩
  have hcardB : 2 * Nat.card {B : GaloisField 2 n // tr (B * u) = 0} = 2 ^ n := by
    have e1 : Nat.card {B : GaloisField 2 n // tr (B * u) = 0} =
        Nat.card {y : GaloisField 2 n // T n y = 0} :=
      Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulRight₀ u hu) (fun B => htr0 (B * u)))
    rw [e1, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact card_T_zero hq hn
  calc Nat.card {f : GaloisField 2 n → ZMod 2 // IsAPN (fun x => x⁻¹ + u * ι (f x))}
      = Nat.card (Set.range Φ) := Nat.card_congr (Equiv.subtypeEquivRight hrange)
    _ = Nat.card D := Nat.card_congr (Equiv.ofInjective Φ hΦ).symm
    _ = 2 * (2 ^ n * Nat.card {B : GaloisField 2 n // tr (B * u) = 0}) := by
        simp only [D, Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card (α := GaloisField 2 n),
          hq]
    _ = 2 ^ (2 * n) := by
        rw [mul_left_comm, hcardB, ← pow_add]; congr 1; ring

/-- The APN Boolean switches of inversion form an `F_2`-subspace of the Boolean functions. -/
def inverseSwitchSubspace (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) (u : GaloisField 2 n)
    (hu : u ≠ 0) : Submodule (ZMod 2) (GaloisField 2 n → ZMod 2) where
  carrier := {f | IsAPN (fun x => x⁻¹ + u * algebraMap (ZMod 2) (GaloisField 2 n) (f x))}
  zero_mem' := by
    show IsAPN _
    rw [inverse_switch_isAPN_iff n hn h3 u hu]
    exact ⟨0, 0, 0, by simp, fun x => by simp⟩
  add_mem' := by
    intro f g hf hg
    show IsAPN _
    have hf' := (inverse_switch_isAPN_iff n hn h3 u hu f).mp hf
    have hg' := (inverse_switch_isAPN_iff n hn h3 u hu g).mp hg
    rw [inverse_switch_isAPN_iff n hn h3 u hu]
    obtain ⟨c, A, B, hB, hfx⟩ := hf'
    obtain ⟨c', A', B', hB', hgx⟩ := hg'
    refine ⟨c + c', A + A', B + B', ?_, fun x => ?_⟩
    · rw [add_mul, map_add, hB, hB', add_zero]
    · show f x + g x = c + c' +
          Algebra.trace (ZMod 2) (GaloisField 2 n) ((A + A') * x + (B + B') * x⁻¹)
      have e : (A + A') * x + (B + B') * x⁻¹ = (A * x + B * x⁻¹) + (A' * x + B' * x⁻¹) := by ring
      rw [hfx, hgx, e, LinearMap.map_add (Algebra.trace (ZMod 2) (GaloisField 2 n))
        (A * x + B * x⁻¹) (A' * x + B' * x⁻¹)]
      generalize (Algebra.trace (ZMod 2) (GaloisField 2 n)) (A * x + B * x⁻¹) = t
      generalize (Algebra.trace (ZMod 2) (GaloisField 2 n)) (A' * x + B' * x⁻¹) = t'
      ring
  smul_mem' := by
    intro r f hf
    show IsAPN _
    rcases (show ∀ r : ZMod 2, r = 0 ∨ r = 1 by decide) r with rfl | rfl
    · have h0 : ((0 : ZMod 2) • f) = 0 := zero_smul _ _
      rw [h0]
      rw [inverse_switch_isAPN_iff n hn h3 u hu]
      exact ⟨0, 0, 0, by simp, fun x => by simp⟩
    · rw [one_smul]; exact hf

/-- The space of APN Boolean switches of inversion has `F_2`-dimension `2n`. -/
theorem inverse_switch_finrank (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) (u : GaloisField 2 n)
    (hu : u ≠ 0) :
    Module.finrank (ZMod 2) (inverseSwitchSubspace n hn h3 u hu) = 2 * n := by
  have hc := inverse_switch_card n hn h3 u hu
  have hcard : Nat.card (inverseSwitchSubspace n hn h3 u hu) = 2 ^ (2 * n) := hc
  have := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := inverseSwitchSubspace n hn h3 u hu)
  rw [hcard, Nat.card_zmod] at this
  exact (Nat.pow_right_injective le_rfl this).symm

end GaloisFieldVersion

end InverseAPNSwitching

#print axioms InverseAPNSwitching.inverse_switch_isAPN_iff
#print axioms InverseAPNSwitching.inverse_switch_EA
#print axioms InverseAPNSwitching.inverse_switch_card
#print axioms InverseAPNSwitching.inverse_switch_finrank
