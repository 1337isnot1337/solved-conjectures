import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.ReduceModChar

/-! # APN distance from the binary inverse: basic theory

Definitions (absolute trace, the character `χ`, APN maps, the triple collections
`𝒯(x, g)` and their unions `E(x, g)`) and the elementary lemmas of
`results/apn-inverse-distance/PROOF.md`.
-/

set_option linter.unusedSectionVars false

namespace APNInverseDistance

open Finset

section CharTwo

variable {F : Type*} [Field F] [CharP F 2]

theorem two_add_self (a : F) : a + a = 0 := CharTwo.add_self_eq_zero a

theorem eq_of_add_eq_zero' {a b : F} (h : a + b = 0) : a = b := by
  have := congrArg (· + b) h
  simpa [add_assoc, two_add_self] using this

theorem add_eq_zero_iff' {a b : F} : a + b = 0 ↔ a = b :=
  ⟨eq_of_add_eq_zero', fun h => h ▸ two_add_self a⟩

theorem sq_add' (a b : F) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := CharTwo.add_sq a b

theorem sq_inj' {a b : F} (h : a ^ 2 = b ^ 2) : a = b := by
  have h2 : (a + b) ^ 2 = 0 := by rw [sq_add', h, two_add_self]
  exact eq_of_add_eq_zero' (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2)

end CharTwo

/-! ## The absolute trace and the additive character -/

section Trace

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- The absolute trace `Tr_{F/𝔽₂}(y) = ∑_{i<n} y^(2^i)` of a field of order `2^n`. -/
def absTrace (n : ℕ) (y : F) : F := ∑ i ∈ range n, y ^ (2 ^ i)

/-- The canonical additive character `χ(y) = (-1)^{Tr(y)}`. -/
def chi (n : ℕ) (y : F) : ℤ := if absTrace n y = 0 then 1 else -1

variable {n : ℕ}

theorem absTrace_add (a b : F) : absTrace n (a + b) = absTrace n a + absTrace n b := by
  unfold absTrace
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  exact add_pow_char_pow a b 2 i

theorem pow_card_eq (hcard : Fintype.card F = 2 ^ n) (y : F) : y ^ (2 ^ n) = y := by
  rw [← hcard]; exact FiniteField.pow_card y

theorem absTrace_sq (hcard : Fintype.card F = 2 ^ n) (y : F) :
    absTrace n (y ^ 2) = absTrace n y := by
  unfold absTrace
  have h1 : ∀ i, (y ^ 2) ^ 2 ^ i = y ^ 2 ^ (i + 1) := fun i => by
    rw [← pow_mul, pow_succ, mul_comm]
  simp_rw [h1]
  rcases n with _ | n
  · simp
  rw [sum_range_succ, sum_range_succ' (fun i => y ^ 2 ^ i), pow_card_eq hcard, pow_zero,
    pow_one]

theorem absTrace_pow_two (hcard : Fintype.card F = 2 ^ n) (y : F) :
    absTrace n y ^ 2 = absTrace n y := by
  conv_rhs => rw [← absTrace_sq hcard y]
  unfold absTrace
  rw [sum_pow_char]
  refine sum_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_mul, mul_comm]

theorem absTrace_zero_or_one (hcard : Fintype.card F = 2 ^ n) (y : F) :
    absTrace n y = 0 ∨ absTrace n y = 1 := by
  have h := absTrace_pow_two hcard y
  have : absTrace n y * (absTrace n y - 1) = 0 := by rw [mul_sub, ← sq, h]; ring
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

theorem absTrace_artinSchreier (hcard : Fintype.card F = 2 ^ n) (b : F) :
    absTrace n (b ^ 2 + b) = 0 := by
  rw [absTrace_add, absTrace_sq hcard, two_add_self]

theorem absTrace_one (hn : Odd n) : absTrace n (1 : F) = 1 := by
  unfold absTrace
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  obtain ⟨k, rfl⟩ := hn
  push_cast
  rw [CharTwo.two_eq_zero]; simp

theorem absTrace_zero : absTrace n (0 : F) = 0 := by
  unfold absTrace
  refine sum_eq_zero fun i _ => ?_
  exact zero_pow (pow_ne_zero _ two_ne_zero)

theorem chi_mul (hcard : Fintype.card F = 2 ^ n) (a b : F) :
    chi n a * chi n b = chi n (a + b) := by
  unfold chi
  rw [absTrace_add]
  rcases absTrace_zero_or_one hcard a with ha | ha <;>
    rcases absTrace_zero_or_one hcard b with hb | hb <;>
    simp [ha, hb, two_add_self]

theorem chi_one (hn : Odd n) : chi n (1 : F) = -1 := by
  unfold chi; rw [absTrace_one hn]; simp

theorem chi_zero : chi n (0 : F) = 1 := by
  unfold chi; rw [absTrace_zero]; simp

theorem chi_sq_eq_one (y : F) : chi n y * chi n y = 1 := by
  unfold chi; split_ifs <;> simp

theorem chi_abs_le (y : F) : |(chi n y : ℝ)| ≤ 1 := by
  unfold chi; split_ifs <;> simp

/-- The character sum over the whole field vanishes. -/
theorem sum_chi_eq_zero (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) :
    ∑ y : F, chi n y = 0 := by
  have h : ∑ y : F, chi n y = ∑ y : F, chi n (y + 1) :=
    (Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun y => rfl)).symm
  have h2 : ∑ y : F, chi n (y + 1) = - ∑ y : F, chi n y := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← chi_mul hcard, chi_one hn]; ring
  linarith

/-- The trace-zero elements are exactly the values `b^2 + b`. -/
theorem exists_artinSchreier (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {y : F}
    (hy : absTrace n y = 0) : ∃ b : F, b ^ 2 + b = y := by
  classical
  set A : Finset F := univ.image (fun b : F => b ^ 2 + b) with hA
  set S0 : Finset F := univ.filter (fun y : F => absTrace n y = 0) with hS0
  have hAS : A ⊆ S0 := by
    intro y hy
    obtain ⟨b, -, rfl⟩ := mem_image.mp hy
    simp [hS0, absTrace_artinSchreier hcard]
  -- each fibre has two elements
  have hfib : ∀ y ∈ A, (univ.filter (fun b : F => b ^ 2 + b = y)).card = 2 := by
    intro y hy
    obtain ⟨b, -, rfl⟩ := mem_image.mp hy
    have : univ.filter (fun c : F => c ^ 2 + c = b ^ 2 + b) = {b, b + 1} := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro hc
        have : (c + b) * (c + b + 1) = 0 := by
          have e : (c + b) * (c + b + 1) = (c ^ 2 + c) + (b ^ 2 + b) := by
            linear_combination (c * b) * (CharTwo.two_eq_zero (R := F))
          rw [e, hc, two_add_self]
        rcases mul_eq_zero.mp this with h | h
        · exact Or.inl (eq_of_add_eq_zero' h)
        · right
          have := eq_of_add_eq_zero' (show c + (b + 1) = 0 by rw [← h]; ring)
          exact this
      · rintro (rfl | rfl)
        · rfl
        · linear_combination (b + 1) * (CharTwo.two_eq_zero (R := F))
    rw [this, card_pair]
    intro h
    apply one_ne_zero (α := F)
    rw [show (1 : F) = b + (b + 1) by
      linear_combination (-b) * (CharTwo.two_eq_zero (R := F)), ← h, two_add_self]
  have hcardA : 2 * A.card = 2 ^ n := by
    rw [← hcard, ← card_univ]
    rw [card_eq_sum_card_fiberwise (f := fun b : F => b ^ 2 + b) (s := univ) (t := A)
      (fun b _ => mem_image_of_mem _ (mem_univ b))]
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]
  -- the trace-zero set has `2^(n-1)` elements
  have hsum := sum_chi_eq_zero hcard hn
  have hS0card : 2 * S0.card = 2 ^ n := by
    have e : ∑ y : F, chi n y = (S0.card : ℤ) - ((univ.filter
        (fun y : F => ¬ absTrace n y = 0)).card : ℤ) := by
      simp only [chi]
      rw [sum_ite]
      simp [hS0]; ring
    have e2 := card_filter_add_card_filter_not (s := (univ : Finset F))
      (fun y : F => absTrace n y = 0)
    rw [card_univ, hcard] at e2
    rw [hsum] at e
    have : (S0.card : ℤ) + ((univ.filter (fun y : F => ¬ absTrace n y = 0)).card : ℤ)
        = 2 ^ n := by exact_mod_cast e2
    have : (2 * S0.card : ℤ) = 2 ^ n := by linarith
    exact_mod_cast this
  have hEq : A = S0 := eq_of_subset_of_card_le hAS (by omega)
  have : y ∈ S0 := by simp [hS0, hy]
  rw [← hEq] at this
  obtain ⟨b, -, hb⟩ := mem_image.mp this
  exact ⟨b, hb⟩

end Trace

/-! ## Derivatives of the inverse map -/

section Inverse

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n : ℕ}

/-- The criterion for `w` to be a value of the derivative of the inverse in direction `a`,
expressed through `q = a * w`: either `q = 1`, or `q ≠ 0` and `Tr(1/q) = 0`. -/
def Good (n : ℕ) (q : F) : Prop := q = 1 ∨ (q ≠ 0 ∧ absTrace n q⁻¹ = 0)

instance (q : F) : Decidable (Good n q) := by unfold Good; infer_instance

theorem inv_add_inv_eq {a u : F} (hu : u ≠ 0) (hua : u + a ≠ 0) :
    (u + a)⁻¹ + u⁻¹ = a / (u * (u + a)) := by
  field_simp
  linear_combination u * (CharTwo.two_eq_zero (R := F))

theorem not_good_zero : ¬ Good n (0 : F) := by
  rintro (h | ⟨h, -⟩)
  · exact zero_ne_one h
  · exact h rfl

/-- If `u ∉ {0, a}` solves `(u+a)⁻¹ + u⁻¹ = w`, then `Tr(1/(a w)) = 0`. -/
theorem trace_of_generic_solution (hcard : Fintype.card F = 2 ^ n) {a u w : F} (ha : a ≠ 0)
    (hu : u ≠ 0) (hua : u + a ≠ 0) (h : (u + a)⁻¹ + u⁻¹ = w) :
    a * w ≠ 0 ∧ absTrace n (a * w)⁻¹ = 0 := by
  rw [inv_add_inv_eq hu hua] at h
  subst h
  have hne : a * (a / (u * (u + a))) ≠ 0 := by
    refine mul_ne_zero ha (div_ne_zero ha (mul_ne_zero hu hua))
  refine ⟨hne, ?_⟩
  have : (a * (a / (u * (u + a))))⁻¹ = (u / a) ^ 2 + u / a := by
    field_simp
  rw [this, absTrace_artinSchreier hcard]

theorem exists_deriv_iff (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {a w : F}
    (ha : a ≠ 0) : (∃ u, (u + a)⁻¹ + u⁻¹ = w) ↔ Good n (a * w) := by
  constructor
  · rintro ⟨u, h⟩
    by_cases hu : u = 0
    · subst hu
      left
      rw [← h]; simp [ha]
    by_cases hua : u + a = 0
    · left
      rw [← h, hua, inv_zero, zero_add, eq_of_add_eq_zero' hua]
      exact mul_inv_cancel₀ (by rwa [← eq_of_add_eq_zero' hua])
    exact Or.inr (trace_of_generic_solution hcard ha hu hua h)
  · rintro (h | ⟨hq, htr⟩)
    · refine ⟨0, ?_⟩
      have : w = a⁻¹ := by
        field_simp; rw [mul_comm]; exact h
      simp [this]
    · obtain ⟨t, ht⟩ := exists_artinSchreier hcard hn htr
      have ht0 : t ≠ 0 := by
        rintro rfl
        simp at ht
        rcases ht with h | h <;> simp [h] at hq
      have ht1 : t + 1 ≠ 0 := by
        intro h1
        have := eq_of_add_eq_zero' h1
        subst this
        rw [one_pow, two_add_self] at ht
        exact hq (inv_eq_zero.mp ht.symm)
      refine ⟨a * t, ?_⟩
      have hu : a * t ≠ 0 := mul_ne_zero ha ht0
      have hua : a * t + a ≠ 0 := by
        rw [show a * t + a = a * (t + 1) by ring]; exact mul_ne_zero ha ht1
      rw [inv_add_inv_eq hu hua]
      have hw : w = a⁻¹ * (a * w) := by field_simp
      rw [hw, ← inv_inv (a * w), ← ht]
      have h2 : t ^ 2 + t ≠ 0 := by
        rw [ht]; exact inv_ne_zero hq
      field_simp

/-- A generic solution forces `w ≠ 1/a`, because `Tr(1) = 1` for odd `n`. -/
theorem ne_inv_of_generic (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {a u w : F}
    (ha : a ≠ 0) (hu : u ≠ 0) (hua : u + a ≠ 0) (h : (u + a)⁻¹ + u⁻¹ = w) : w ≠ a⁻¹ := by
  intro hw
  have := (trace_of_generic_solution hcard ha hu hua h).2
  rw [hw, mul_inv_cancel₀ ha, inv_one, absTrace_one hn] at this
  exact one_ne_zero this

/-- The inverse map is APN for odd `n`: two solutions of `(u+a)⁻¹ + u⁻¹ = w` differ by `0`
or `a`. -/
theorem deriv_solutions (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {a w u u' : F}
    (ha : a ≠ 0) (h : (u + a)⁻¹ + u⁻¹ = w) (h' : (u' + a)⁻¹ + u'⁻¹ = w) :
    u' = u ∨ u' = u + a := by
  have special : ∀ v : F, v = 0 ∨ v + a = 0 → (v + a)⁻¹ + v⁻¹ = a⁻¹ := by
    rintro v (rfl | hv)
    · simp
    · rw [hv, eq_of_add_eq_zero' hv]; simp
  by_cases hs : u = 0 ∨ u + a = 0
  · have hw : w = a⁻¹ := by rw [← h]; exact special u hs
    have hs' : u' = 0 ∨ u' + a = 0 := by
      by_contra hc
      push Not at hc
      exact ne_inv_of_generic hcard hn ha hc.1 hc.2 h' hw
    rcases hs with rfl | hu <;> rcases hs' with rfl | hu'
    · left; rfl
    · right; rw [eq_of_add_eq_zero' hu']; ring
    · right; rw [eq_of_add_eq_zero' hu, two_add_self]
    · left; rw [eq_of_add_eq_zero' hu, eq_of_add_eq_zero' hu']
  · push Not at hs
    have hw : w ≠ a⁻¹ := ne_inv_of_generic hcard hn ha hs.1 hs.2 h
    have hs' : u' ≠ 0 ∧ u' + a ≠ 0 := by
      by_contra hc
      rw [not_and_or, not_not, not_not] at hc
      exact hw (by rw [← h']; exact special u' hc)
    rw [inv_add_inv_eq hs.1 hs.2] at h
    rw [inv_add_inv_eq hs'.1 hs'.2, ← h] at h'
    have e : u' * (u' + a) = u * (u + a) := by
      rw [div_eq_mul_inv, div_eq_mul_inv] at h'
      exact inv_injective (mul_left_cancel₀ ha h')
    have : (u' + u) * (u' + u + a) = 0 := by
      linear_combination e + (u * u' + u * u + u * a) * (CharTwo.two_eq_zero (R := F))
    rcases mul_eq_zero.mp this with h0 | h0
    · left; exact eq_of_add_eq_zero' h0
    · right
      have := eq_of_add_eq_zero' h0
      rw [show u' = u' + u + u by rw [add_assoc, two_add_self, add_zero], this]
      ring

theorem deriv_card_le (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {a w : F} (ha : a ≠ 0) :
    (univ.filter (fun u : F => (u + a)⁻¹ + u⁻¹ = w)).card ≤ 2 := by
  by_cases hne : (univ.filter (fun u : F => (u + a)⁻¹ + u⁻¹ = w)).Nonempty
  · obtain ⟨u, hu⟩ := hne
    have hu' := (mem_filter.mp hu).2
    calc (univ.filter (fun u : F => (u + a)⁻¹ + u⁻¹ = w)).card ≤ ({u, u + a} : Finset F).card :=
          card_le_card fun v hv => by
            rcases deriv_solutions hcard hn ha hu' (mem_filter.mp hv).2 with h | h <;> simp [h]
      _ ≤ 2 := card_le_two
  · rw [not_nonempty_iff_eq_empty.mp hne]; simp

end Inverse

/-! ## Triples on the inverse graph -/

section Triples

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n : ℕ}

/-- `IsAPN G`: every nonzero derivative `z ↦ G (z + a) + G z` takes each value at most twice. -/
def IsAPN (G : F → F) : Prop :=
  ∀ a : F, a ≠ 0 → ∀ b : F, (univ.filter (fun z => G (z + a) + G z = b)).card ≤ 2

/-- `T x g`: the unordered triples `{a, b, c}` of distinct inputs with `a + b + c = x` and
`a⁻¹ + b⁻¹ + c⁻¹ = g` (the collection `𝒯(x, g)` of the proof). -/
def T (x g : F) : Finset (Finset F) :=
  (univ.powersetCard 3).filter (fun s => ∑ a ∈ s, a = x ∧ ∑ a ∈ s, a⁻¹ = g)

/-- `E x g`: the union of the triples in `T x g`. -/
def E (x g : F) : Finset F := (T x g).biUnion id

theorem mem_T_iff {x g : F} {s : Finset F} :
    s ∈ T x g ↔ ∃ a b c : F, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = {a, b, c} ∧ a + b + c = x ∧
      a⁻¹ + b⁻¹ + c⁻¹ = g := by
  unfold T
  rw [mem_filter, mem_powersetCard, card_eq_three]
  constructor
  · rintro ⟨⟨-, a, b, c, hab, hac, hbc, rfl⟩, h1, h2⟩
    refine ⟨a, b, c, hab, hac, hbc, rfl, ?_, ?_⟩
    · rw [sum_insert (by simp [hab, hac]), sum_pair hbc] at h1; rw [← h1]; ring
    · rw [sum_insert (by simp [hab, hac]), sum_pair hbc] at h2; rw [← h2]; ring
  · rintro ⟨a, b, c, hab, hac, hbc, rfl, h1, h2⟩
    refine ⟨⟨subset_univ _, a, b, c, hab, hac, hbc, rfl⟩, ?_, ?_⟩
    · rw [sum_insert (by simp [hab, hac]), sum_pair hbc, ← h1]; ring
    · rw [sum_insert (by simp [hab, hac]), sum_pair hbc, ← h2]; ring

theorem card_of_mem_T {x g : F} {s : Finset F} (hs : s ∈ T x g) : s.card = 3 :=
  (mem_powersetCard.mp (mem_filter.mp hs).1).2

/-- Writing a triple through one of its members. -/
theorem mem_T_through {x g y : F} {s : Finset F} (hs : s ∈ T x g) (hy : y ∈ s) :
    ∃ b c : F, b ≠ c ∧ y ≠ b ∧ y ≠ c ∧ s = {y, b, c} ∧ b + c = x + y ∧
      b⁻¹ + c⁻¹ = g + y⁻¹ := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl, h1, h2⟩ := mem_T_iff.mp hs
  have key : ∀ y b c : F, y + b + c = x → y⁻¹ + b⁻¹ + c⁻¹ = g →
      b + c = x + y ∧ b⁻¹ + c⁻¹ = g + y⁻¹ := by
    intro y b c e1 e2
    constructor
    · rw [← e1]; linear_combination (-y) * (CharTwo.two_eq_zero (R := F))
    · rw [← e2]; linear_combination (-y⁻¹) * (CharTwo.two_eq_zero (R := F))
  simp only [mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · exact ⟨b, c, hbc, hab, hac, rfl, key _ _ _ h1 h2⟩
  · refine ⟨a, c, hac, hab.symm, hbc, by ext; simp; tauto, key _ _ _ (by rw [← h1]; ring)
      (by rw [← h2]; ring)⟩
  · refine ⟨a, b, hab, hac.symm, hbc.symm, by ext; simp; tauto, key _ _ _ (by rw [← h1]; ring)
      (by rw [← h2]; ring)⟩

/-- No triple at `(x, g)` contains `x`. -/
theorem not_mem_of_mem_T {x g : F} {s : Finset F} (hs : s ∈ T x g) : x ∉ s := by
  intro hx
  obtain ⟨b, c, hbc, -, -, -, h1, -⟩ := mem_T_through hs hx
  rw [two_add_self] at h1
  exact hbc (eq_of_add_eq_zero' h1)

theorem not_mem_E {x g : F} : x ∉ E x g := by
  unfold E
  simp only [mem_biUnion, id, not_exists, not_and]
  exact fun s hs => not_mem_of_mem_T hs

/-- Distinct triples of one collection are disjoint (APN property of the inverse). -/
theorem T_disjoint (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {x g : F} {s t : Finset F}
    (hs : s ∈ T x g) (ht : t ∈ T x g) (hst : s ≠ t) : Disjoint s t := by
  rw [Finset.disjoint_left]
  intro y hys hyt
  obtain ⟨b, c, hbc, -, -, rfl, h1, h2⟩ := mem_T_through hs hys
  obtain ⟨b', c', hbc', -, -, rfl, h1', h2'⟩ := mem_T_through ht hyt
  apply hst
  set α := x + y
  have hα : α ≠ 0 := by
    intro h0; rw [h0] at h1; exact hbc (eq_of_add_eq_zero' h1)
  have sol : ∀ u v : F, u + v = α → u⁻¹ + v⁻¹ = g + y⁻¹ →
      u ∈ univ.filter (fun u : F => (u + α)⁻¹ + u⁻¹ = g + y⁻¹) ∧
      v ∈ univ.filter (fun u : F => (u + α)⁻¹ + u⁻¹ = g + y⁻¹) := by
    intro u v huv hinv
    have hv : u + α = v := by rw [← huv, ← add_assoc, two_add_self, zero_add]
    have hu : v + α = u := by rw [← huv, add_comm u v, ← add_assoc, two_add_self, zero_add]
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨by rw [hv, add_comm]; exact hinv, by rw [hu]; exact hinv⟩
  have hS := deriv_card_le hcard hn (w := g + y⁻¹) hα
  obtain ⟨hb, hc⟩ := sol b c h1 h2
  obtain ⟨hb', hc'⟩ := sol b' c' h1' h2'
  have hsub : ({b, c} : Finset F) ⊆ univ.filter (fun u : F => (u + α)⁻¹ + u⁻¹ = g + y⁻¹) := by
    intro v hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption
  have heq := eq_of_subset_of_card_le hsub (by rw [card_pair hbc]; exact hS)
  rw [← heq] at hb' hc'
  simp only [mem_insert, mem_singleton] at hb' hc'
  rcases hb' with rfl | rfl <;> rcases hc' with rfl | rfl
  · exact absurd rfl hbc'
  · rfl
  · ext v; simp; tauto
  · exact absurd rfl hbc'

theorem card_E (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) (x g : F) :
    (E x g).card = 3 * (T x g).card := by
  unfold E
  have hd : ((T x g : Finset (Finset F)) : Set (Finset F)).PairwiseDisjoint id :=
    fun s hs t ht hst => T_disjoint hcard hn hs ht hst
  rw [card_biUnion hd]
  simp only [id]
  rw [sum_congr rfl (fun s hs => card_of_mem_T hs), sum_const, smul_eq_mul, mul_comm]

/-- Membership in `E x g` through the trace criterion. -/
theorem mem_E_iff (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {x g : F} (hg : g ≠ x⁻¹)
    (z : F) : z ∈ E x g ↔ Good n ((x + z) * (g + z⁻¹)) := by
  unfold E
  simp only [mem_biUnion, id]
  constructor
  · rintro ⟨s, hs, hz⟩
    obtain ⟨b, c, hbc, -, -, -, h1, h2⟩ := mem_T_through hs hz
    have ha : x + z ≠ 0 := by
      rw [← h1]; intro h0; exact hbc (eq_of_add_eq_zero' h0)
    refine (exists_deriv_iff hcard hn ha).mp ⟨b, ?_⟩
    rw [← h2, show b + (x + z) = c by rw [← h1, ← add_assoc, two_add_self, zero_add], add_comm]
  · intro hgood
    have ha : x + z ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hgood; exact not_good_zero hgood
    obtain ⟨u, hu⟩ := (exists_deriv_iff hcard hn ha).mpr hgood
    obtain ⟨c, hc⟩ : ∃ c, c = u + (x + z) := ⟨_, rfl⟩
    rw [← hc] at hu
    have hbc : u ≠ c := by
      intro h; apply ha
      have : u + (x + z) = u + 0 := by rw [add_zero, ← hc, ← h]
      exact add_left_cancel this
    have e1 : z + u + c = x := by
      rw [hc]; linear_combination (z + u) * (CharTwo.two_eq_zero (R := F))
    have e2 : z⁻¹ + u⁻¹ + c⁻¹ = g := by
      rw [add_assoc, add_comm u⁻¹, hu]
      linear_combination z⁻¹ * (CharTwo.two_eq_zero (R := F))
    have hzu : z ≠ u := by
      intro h
      apply hg
      have hcx : c = x := by rw [← e1, h, two_add_self, zero_add]
      rw [← e2, h, two_add_self, zero_add, hcx]
    have hzc : z ≠ c := by
      intro h
      apply hg
      have hux : u = x := by
        rw [← e1, h]; linear_combination (-c) * (CharTwo.two_eq_zero (R := F))
      rw [← e2, h, hux]; linear_combination c⁻¹ * (CharTwo.two_eq_zero (R := F))
    exact ⟨{z, u, c}, mem_T_iff.mpr ⟨z, u, c, hzu, hzc, hbc, rfl, e1, e2⟩, by simp⟩

/-- Every triple at a changed point meets the changed set (APN property of `G`). -/
theorem triple_meets_changed {G : F → F} (hG : IsAPN G) {x : F} (hx : G x ≠ x⁻¹)
    {s : Finset F} (hs : s ∈ T x (G x)) : ∃ y ∈ s, G y ≠ y⁻¹ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, b, c, hab, hac, hbc, rfl, h1, h2⟩ := mem_T_iff.mp hs
  have hxs := not_mem_of_mem_T hs
  simp only [mem_insert, mem_singleton, not_or] at hxs
  obtain ⟨hxa, hxb, hxc⟩ := hxs
  have hGa := hcon a (by simp)
  have hGb := hcon b (by simp)
  have hGc := hcon c (by simp)
  set α := x + a
  have hα : α ≠ 0 := fun h0 => hxa (eq_of_add_eq_zero' h0)
  have hsub : ({a, x, b, c} : Finset F) ⊆
      univ.filter (fun z => G (z + α) + G z = G x + G a) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    simp only [mem_filter, mem_univ, true_and]
    rcases hz with rfl | rfl | rfl | rfl
    · rw [show z + (x + z) = x by linear_combination z * (CharTwo.two_eq_zero (R := F))]
    · rw [show z + (z + a) = a by linear_combination z * (CharTwo.two_eq_zero (R := F)),
        add_comm]
    · rw [show z + (x + a) = c by rw [← h1]; linear_combination (z + a) *
        (CharTwo.two_eq_zero (R := F)), hGc, hGb, hGa, ← h2]
      linear_combination (-a⁻¹) * (CharTwo.two_eq_zero (R := F))
    · rw [show z + (x + a) = b by rw [← h1]; linear_combination (z + a) *
        (CharTwo.two_eq_zero (R := F)), hGc, hGb, hGa, ← h2]
      linear_combination (-a⁻¹) * (CharTwo.two_eq_zero (R := F))
  have h4 : ({a, x, b, c} : Finset F).card = 4 := by
    rw [card_insert_of_notMem (by simp [Ne.symm hxa, hab, hac]),
      card_insert_of_notMem (by simp [hxb, hxc]), card_pair hbc]
  have := (card_le_card hsub).trans (hG α hα (G x + G a))
  omega

/-- Scaling the two graph coordinates by `c, c⁻¹`. -/
theorem mem_E_scale (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {x g c : F} (hc : c ≠ 0)
    (hg : g ≠ x⁻¹) (z : F) : z ∈ E (c * x) (c⁻¹ * g) ↔ c⁻¹ * z ∈ E x g := by
  have hg' : c⁻¹ * g ≠ (c * x)⁻¹ := by
    intro h; apply hg
    rw [mul_inv] at h
    exact mul_left_cancel₀ (inv_ne_zero hc) h
  rw [mem_E_iff hcard hn hg', mem_E_iff hcard hn hg]
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  have : (x + c⁻¹ * z) * (g + (c⁻¹ * z)⁻¹) = (c * x + z) * (c⁻¹ * g + z⁻¹) := by
    rw [mul_inv, inv_inv]
    linear_combination (z * z⁻¹ - x * g) * hcc
  rw [this]

theorem card_E_scale (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {x g c : F} (hc : c ≠ 0)
    (hg : g ≠ x⁻¹) : (E (c * x) (c⁻¹ * g)).card = (E x g).card := by
  have : E (c * x) (c⁻¹ * g) = (E x g).image (c * ·) := by
    ext z
    rw [mem_E_scale hcard hn hc hg, mem_image]
    constructor
    · intro h; exact ⟨c⁻¹ * z, h, by field_simp⟩
    · rintro ⟨y, hy, rfl⟩; rwa [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [this, card_image_of_injective _ (mul_right_injective₀ hc)]

theorem card_T_scale (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {x g c : F} (hc : c ≠ 0)
    (hg : g ≠ x⁻¹) : (T (c * x) (c⁻¹ * g)).card = (T x g).card := by
  have := card_E_scale hcard hn hc hg
  rw [card_E hcard hn, card_E hcard hn] at this
  omega

/-- Rows with a nonzero first input reduce to first input one. -/
theorem card_T_normalize (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {x g : F} (hx : x ≠ 0)
    (hg : g ≠ x⁻¹) : (T x g).card = (T 1 (x * g)).card := by
  have h1 : x * g ≠ (1 : F)⁻¹ := by
    intro h; apply hg; rw [inv_one] at h; field_simp; rw [mul_comm]; exact h
  have := card_T_scale hcard hn hx h1
  rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hx, one_mul] at this

/-- Rows with first input zero reduce to `(0, 1)`. -/
theorem card_T_normalize_zero (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {g : F}
    (hg : g ≠ 0) : (T 0 g).card = (T (0 : F) 1).card := by
  have h1 : (1 : F) ≠ (0 : F)⁻¹ := by simp
  have := card_T_scale hcard hn (inv_ne_zero hg) h1
  rwa [mul_zero, inv_inv, mul_one] at this

theorem E_scale_one (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {x g : F} (hx : x ≠ 0)
    (hg : g ≠ x⁻¹) (z : F) : z ∈ E x g ↔ x⁻¹ * z ∈ E 1 (x * g) := by
  have h1 : x * g ≠ (1 : F)⁻¹ := by
    intro h; apply hg; rw [inv_one] at h; field_simp; rw [mul_comm]; exact h
  have := mem_E_scale hcard hn hx h1 z
  rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hx, one_mul] at this

end Triples

/-! ## Partial fractions of the incidence function -/

section PartialFractions

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n : ℕ}

/-- The pole set of `z ↦ ((x + z) (g + z⁻¹))⁻¹`. -/
def poles (x g : F) : Finset F :=
  (if x = 0 then ∅ else {x}) ∪ (if g = 0 then ∅ else {g⁻¹})

/-- Constant term of the partial fraction decomposition. -/
def pfConst (g : F) : F := if g = 0 then 1 else 0

/-- Residues of the partial fraction decomposition. -/
def pfCoef (x g p : F) : F :=
  if x ≠ 0 ∧ p = x then (if g = 0 then x else x / (g * (x + g⁻¹)))
  else if g ≠ 0 ∧ p = g⁻¹ then (if x = 0 then g⁻¹ else g⁻¹ / (g * (x + g⁻¹)))
  else 0

theorem mem_poles {x g p : F} : p ∈ poles x g ↔ (x ≠ 0 ∧ p = x) ∨ (g ≠ 0 ∧ p = g⁻¹) := by
  unfold poles
  by_cases hx : x = 0 <;> by_cases hg : g = 0 <;> simp [hx, hg, eq_comm]

theorem card_poles_le (x g : F) : (poles x g).card ≤ 2 := by
  unfold poles
  refine (card_union_le _ _).trans ?_
  have h1 : (if x = 0 then (∅ : Finset F) else {x}).card ≤ 1 := by split_ifs <;> simp
  have h2 : (if g = 0 then (∅ : Finset F) else {g⁻¹}).card ≤ 1 := by split_ifs <;> simp
  omega

theorem self_mem_poles {x g : F} (hx : x ≠ 0) : x ∈ poles x g := mem_poles.mpr (Or.inl ⟨hx, rfl⟩)

theorem poles_zero {g : F} (hg : g ≠ 0) : poles 0 g = {g⁻¹} := by
  ext p; rw [mem_poles]; simp [hg]

theorem offgraph_ne {x g : F} (hg : g ≠ x⁻¹) (_hx : x ≠ 0) (_hg0 : g ≠ 0) : x ≠ g⁻¹ := by
  intro h; apply hg; rw [h, inv_inv]

theorem pfCoef_eq_zero {x g p : F} (hp : p ∉ poles x g) : pfCoef x g p = 0 := by
  rw [mem_poles, not_or] at hp
  unfold pfCoef
  simp only [hp.1, hp.2, ite_false]

theorem pfCoef_ne_zero {x g p : F} (hg : g ≠ x⁻¹) (hp : p ∈ poles x g) : pfCoef x g p ≠ 0 := by
  unfold pfCoef
  rcases mem_poles.mp hp with ⟨hx, rfl⟩ | ⟨hg0, rfl⟩
  · simp only [ne_eq, hx, not_false_eq_true, and_self, ite_true]
    split_ifs with hg0
    · exact hx
    · have := offgraph_ne hg hx hg0
      refine div_ne_zero hx (mul_ne_zero hg0 ?_)
      intro h; exact this (eq_of_add_eq_zero' h)
  · by_cases hx : x ≠ 0 ∧ g⁻¹ = x
    · exfalso; apply hg; rw [← hx.2, inv_inv]
    simp only [hx, ne_eq, hg0, not_false_eq_true, and_self, ite_true, ite_false]
    split_ifs with hx0
    · exact inv_ne_zero hg0
    · have := offgraph_ne hg hx0 hg0
      refine div_ne_zero (inv_ne_zero hg0) (mul_ne_zero hg0 ?_)
      intro h; exact this (eq_of_add_eq_zero' h)

/-- Away from the poles and zero, the incidence function is nonzero. -/
theorem incid_ne_zero {x g z : F} (hz : z ≠ 0) (hzp : z ∉ poles x g) :
    (x + z) * (g + z⁻¹) ≠ 0 := by
  rw [mem_poles, not_or, not_and_or, not_and_or] at hzp
  refine mul_ne_zero ?_ ?_
  · intro h
    have := eq_of_add_eq_zero' h
    rcases hzp.1 with h1 | h1
    · exact hz (by rw [← this]; simpa using h1)
    · exact h1 this.symm
  · intro h
    have := eq_of_add_eq_zero' h
    rcases hzp.2 with h1 | h1
    · apply hz; rw [not_not] at h1; rw [h1] at this; exact inv_eq_zero.mp this.symm
    · exact h1 (by rw [this, inv_inv])

/-- The partial fraction identity. -/
theorem pf_identity {x g z : F} (hg : g ≠ x⁻¹) (hz : z ≠ 0) (hzp : z ∉ poles x g) :
    ((x + z) * (g + z⁻¹))⁻¹ = pfConst g + ∑ p ∈ poles x g, pfCoef x g p / (z + p) := by
  have hzp' := hzp
  rw [mem_poles, not_or, not_and_or, not_and_or] at hzp'
  by_cases hx : x = 0
  · subst hx
    have hg0 : g ≠ 0 := by simpa using hg
    rw [poles_zero hg0, sum_singleton]
    have h1 : z ≠ g⁻¹ := by rcases hzp'.2 with h | h; exact absurd h (not_not.mpr hg0); exact h
    have h2 : z + g⁻¹ ≠ 0 := fun h => h1 (eq_of_add_eq_zero' h)
    unfold pfCoef pfConst
    simp only [ne_eq, not_true_eq_false, false_and, ite_false, hg0, not_false_eq_true,
      true_and, ite_true, zero_add]
    field_simp
  · have hx0 : x ≠ 0 := hx
    have h1 : z ≠ x := by rcases hzp'.1 with h | h; exact absurd h (not_not.mpr hx0); exact h
    have h1' : z + x ≠ 0 := fun h => h1 (eq_of_add_eq_zero' h)
    by_cases hg0 : g = 0
    · subst hg0
      have : poles x 0 = {x} := by ext p; rw [mem_poles]; simp [hx0]
      rw [this, sum_singleton]
      unfold pfCoef pfConst
      simp only [ne_eq, hx0, not_false_eq_true, and_self, ite_true, zero_add, inv_zero]
      have : x + z ≠ 0 := by rwa [add_comm]
      field_simp
      ring_nf; reduce_mod_char!
    · have h2 : z ≠ g⁻¹ := by rcases hzp'.2 with h | h; exact absurd h (not_not.mpr hg0); exact h
      have h2' : z + g⁻¹ ≠ 0 := fun h => h2 (eq_of_add_eq_zero' h)
      have hxg := offgraph_ne hg hx0 hg0
      have hxg' : x + g⁻¹ ≠ 0 := fun h => hxg (eq_of_add_eq_zero' h)
      have : poles x g = {x, g⁻¹} := by ext p; rw [mem_poles]; simp [hx0, hg0]
      rw [this, sum_pair hxg]
      unfold pfCoef pfConst
      simp only [ne_eq, hx0, not_false_eq_true, and_self, ite_true, hg0, ite_false, zero_add,
        hxg.symm, and_false]
      have h3 : x + z ≠ 0 := by rwa [add_comm]
      have h4 : z * g + 1 ≠ 0 := by
        intro h; apply h2'
        have : z * g + 1 = g * (z + g⁻¹) := by field_simp
        rw [this] at h; exact (mul_eq_zero.mp h).resolve_left hg0
      have h5 : x * g + 1 ≠ 0 := by
        intro h; apply hxg'
        have : x * g + 1 = g * (x + g⁻¹) := by field_simp
        rw [this] at h; exact (mul_eq_zero.mp h).resolve_left hg0
      field_simp
      ring_nf; reduce_mod_char!

/-- The exceptional inputs where `(x + z)(g + z⁻¹) = 1`. -/
def exc (x g : F) : Finset F := univ.filter (fun z => (x + z) * (g + z⁻¹) = 1)

theorem card_exc_le {x g : F} (hg : g ≠ x⁻¹) : (exc x g).card ≤ 2 := by
  by_cases hne : (exc x g).Nonempty
  · obtain ⟨z0, hz0⟩ := hne
    have key : ∀ z ∈ exc x g, z ≠ 0 ∧ g * z ^ 2 + g * x * z + x = 0 := by
      intro z hz
      have h := (mem_filter.mp hz).2
      have hz : z ≠ 0 := by
        rintro rfl; apply hg; simp at h; rw [eq_inv_of_mul_eq_one_right h]
      refine ⟨hz, ?_⟩
      have : (x + z) * (g * z + 1) = z := by
        have e : (x + z) * (g * z + 1) = (x + z) * (g + z⁻¹) * z := by field_simp
        rw [e, h, one_mul]
      linear_combination this
    obtain ⟨hz00, hq0⟩ := key z0 hz0
    have hg0 : g ≠ 0 := by
      rintro rfl
      simp at hq0
      subst hq0; exact hg (by simp)
    calc (exc x g).card ≤ ({z0, z0 + x} : Finset F).card := card_le_card fun z hz => by
          obtain ⟨-, hq⟩ := key z hz
          have : g * ((z + z0) * (z + z0 + x)) = 0 := by
            linear_combination hq - hq0 + (g * z * z0 + g * z0 ^ 2 + g * x * z0) *
              (CharTwo.two_eq_zero (R := F))
          rcases mul_eq_zero.mp this with h | h
          · exact absurd h hg0
          rcases mul_eq_zero.mp h with h | h
          · simp [eq_of_add_eq_zero' h]
          · have := eq_of_add_eq_zero' h
            simp only [mem_insert, mem_singleton]
            right
            rw [show z = z + z0 + z0 by rw [add_assoc, two_add_self, add_zero], this]; ring
      _ ≤ 2 := card_le_two
  · rw [not_nonempty_iff_eq_empty.mp hne]; simp

/-- The incidence sign `r_x(z) = 2·1_{E(x,g)}(z) - 1`. -/
def rsign (x g z : F) : ℤ := if z ∈ E x g then 1 else -1

theorem rsign_mul_le (x g y h z : F) : ((rsign x g z * rsign y h z : ℤ) : ℝ) ≤ 1 := by
  unfold rsign; split_ifs <;> norm_num

theorem rsign_eq_chi (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {x g z : F}
    (hg : g ≠ x⁻¹) (hz : z ≠ 0) (hzp : z ∉ poles x g) (hze : z ∉ exc x g) :
    rsign x g z = chi n ((x + z) * (g + z⁻¹))⁻¹ := by
  have hne := incid_ne_zero hz hzp
  have h1 : (x + z) * (g + z⁻¹) ≠ 1 := by
    intro h; exact hze (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hm := mem_E_iff hcard hn hg z
  unfold rsign chi
  unfold Good at hm
  split_ifs with ha hb hb
  · rfl
  · exfalso
    rcases hm.mp ha with h | ⟨_, h⟩
    · exact h1 h
    · exact hb h
  · exfalso; exact ha (hm.mpr (Or.inr ⟨hne, hb⟩))
  · rfl

end PartialFractions

/-! ## The character-sum hypothesis and the pairwise correlation bound -/

section Correlation

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n : ℕ}

/-- **Weil bound for Artin–Schreier sums with simple poles** (hypothesis).  For a rational
function `f(z) = c₀ + ∑_{p ∈ P} c_p / (z - p)` with a nonempty set `P` of distinct finite
simple poles (all `c_p ≠ 0`),
`|∑_{z ∉ P} χ(f(z))| ≤ 2 (|P| - 1) √q + 1`.  This is the special case of Weil's bound used in
`PROOF.md` (Carmon, Theorem 3.1, equations (3.5)–(3.6)); it is not in Mathlib. -/
def WeilBound (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) : Prop :=
  ∀ (P : Finset F) (c : F → F) (c₀ : F), P.Nonempty → (∀ p ∈ P, c p ≠ 0) →
    |((∑ z ∈ univ \ P, chi n (c₀ + ∑ p ∈ P, c p / (z - p)) : ℤ) : ℝ)| ≤
      2 * ((P.card : ℝ) - 1) * Real.sqrt (Fintype.card F) + 1

theorem abs_sum_chi_le (s : Finset F) (f : F → F) :
    |((∑ z ∈ s, chi n (f z) : ℤ) : ℝ)| ≤ s.card := by
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ z ∈ s, |(chi n (f z) : ℝ)| ≤ ∑ _z ∈ s, (1 : ℝ) := sum_le_sum fun z _ => chi_abs_le _
    _ = s.card := by simp

/-- The pairwise correlation bound for rows with different pole sets. -/
theorem correlation_bound (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) (hW : WeilBound F n)
    {x g y h : F} (hg : g ≠ x⁻¹) (hh : h ≠ y⁻¹) (hP : poles x g ≠ poles y h) :
    ∑ z, ((rsign x g z * rsign y h z : ℤ) : ℝ) ≤ 6 * Real.sqrt (Fintype.card F) + 19 := by
  set P1 := poles x g
  set P2 := poles y h
  set c : F → F := fun p => pfCoef x g p + pfCoef y h p with hc
  set P' := (P1 ∪ P2).filter (fun p => c p ≠ 0) with hP'
  set c₀ := pfConst g + pfConst h
  set f : F → F := fun z => c₀ + ∑ p ∈ P', c p / (z - p) with hf
  set B := P1 ∪ P2 ∪ {0} ∪ exc x g ∪ exc y h with hB
  -- pointwise identity off `B`
  have hpt : ∀ z ∉ B, rsign x g z * rsign y h z = chi n (f z) := by
    intro z hz
    simp only [hB, mem_union, mem_singleton, not_or] at hz
    obtain ⟨⟨⟨⟨hz1, hz2⟩, hz0⟩, hze1⟩, hze2⟩ := hz
    rw [rsign_eq_chi hcard hn hg hz0 hz1 hze1, rsign_eq_chi hcard hn hh hz0 hz2 hze2,
      chi_mul hcard, pf_identity hg hz0 hz1, pf_identity hh hz0 hz2]
    congr 1
    simp only [hf]
    have e1 : ∑ p ∈ P1, pfCoef x g p / (z + p) = ∑ p ∈ P1 ∪ P2, pfCoef x g p / (z + p) := by
      refine sum_subset subset_union_left fun p _ hp => ?_
      rw [pfCoef_eq_zero hp, zero_div]
    have e2 : ∑ p ∈ P2, pfCoef y h p / (z + p) = ∑ p ∈ P1 ∪ P2, pfCoef y h p / (z + p) := by
      refine sum_subset subset_union_right fun p _ hp => ?_
      rw [pfCoef_eq_zero hp, zero_div]
    have e3 : ∑ p ∈ P', c p / (z - p) = ∑ p ∈ P1 ∪ P2, c p / (z + p) := by
      rw [hP', sum_filter]
      refine sum_congr rfl fun p _ => ?_
      split_ifs with hcp
      · rw [CharTwo.sub_eq_add]
      · rw [not_not.mp hcp, zero_div]
    rw [e1, e2, e3, hc]
    simp only [add_div, sum_add_distrib]
    ring
  -- the effective pole set is nonempty
  have hne : P'.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    apply hP
    ext p
    have key : p ∈ P1 ∪ P2 → c p = 0 := fun hp => by
      by_contra hcp
      have : p ∈ P' := mem_filter.mpr ⟨hp, hcp⟩
      rw [hemp] at this; simp at this
    constructor
    · intro hp1
      by_contra hp2
      have := key (mem_union_left _ hp1)
      simp only [hc, pfCoef_eq_zero hp2, add_zero] at this
      exact pfCoef_ne_zero hg hp1 this
    · intro hp2
      by_contra hp1
      have := key (mem_union_right _ hp2)
      simp only [hc, pfCoef_eq_zero hp1, zero_add] at this
      exact pfCoef_ne_zero hh hp2 this
  have hcne : ∀ p ∈ P', c p ≠ 0 := fun p hp => (mem_filter.mp hp).2
  have hP'card : (P'.card : ℝ) ≤ 4 := by
    have : P'.card ≤ 4 :=
      (card_filter_le _ _).trans ((card_union_le _ _).trans
        (by have : P1.card ≤ 2 := card_poles_le x g
            have : P2.card ≤ 2 := card_poles_le y h
            omega))
    exact_mod_cast this
  have hBcard : (B.card : ℝ) ≤ 9 := by
    have : B.card ≤ 9 := by
      refine (card_union_le _ _).trans ?_
      refine (Nat.add_le_add_right (card_union_le _ _) _).trans ?_
      have h1 := card_union_le (P1 ∪ P2) {0}
      have h2 := card_union_le P1 P2
      have : P1.card ≤ 2 := card_poles_le x g
      have : P2.card ≤ 2 := card_poles_le y h
      have := card_exc_le hg; have := card_exc_le hh
      simp only [card_singleton] at h1
      omega
    exact_mod_cast this
  have hP'B : P' ⊆ B := fun p hp => by
    have := (mem_filter.mp hp).1
    simp only [hB, mem_union] at this ⊢
    tauto
  -- split the sum
  have hW' := hW P' c c₀ hne hcne
  have hsplit : ∑ z, ((rsign x g z * rsign y h z : ℤ) : ℝ) =
      ∑ z ∈ B, ((rsign x g z * rsign y h z : ℤ) : ℝ) + ∑ z ∈ Bᶜ, ((chi n (f z) : ℤ) : ℝ) := by
    rw [← sum_add_sum_compl B]
    congr 1
    refine sum_congr rfl fun z hz => ?_
    rw [hpt z (mem_compl.mp hz)]
  have hsub : Bᶜ ⊆ univ \ P' := fun z hz => by
    simp only [mem_sdiff, mem_univ, true_and]
    exact fun h => mem_compl.mp hz (hP'B h)
  have hsd := sum_sdiff hsub (f := fun z => ((chi n (f z) : ℤ) : ℝ))
  have hB1 : ∑ z ∈ B, ((rsign x g z * rsign y h z : ℤ) : ℝ) ≤ B.card := by
    calc ∑ z ∈ B, ((rsign x g z * rsign y h z : ℤ) : ℝ) ≤ ∑ _z ∈ B, (1 : ℝ) :=
          sum_le_sum fun z _ => rsign_mul_le _ _ _ _ _
      _ = B.card := by simp
  have hB2 : |((∑ z ∈ (univ \ P') \ Bᶜ, chi n (f z) : ℤ) : ℝ)| ≤ B.card := by
    refine (abs_sum_chi_le _ f).trans ?_
    have : (univ \ P') \ Bᶜ ⊆ B := fun z hz => by
      have := (mem_sdiff.mp hz).2; simpa using this
    exact_mod_cast card_le_card this
  have hW'' : |((∑ z ∈ univ \ P', chi n (f z) : ℤ) : ℝ)| ≤ 6 * Real.sqrt (Fintype.card F) + 1 := by
    refine hW'.trans ?_
    have := Real.sqrt_nonneg (Fintype.card F)
    nlinarith
  push_cast at hsd hB1 hB2 hW'' hsplit ⊢
  rw [hsplit]
  have := abs_le.mp hB2
  have := abs_le.mp hW''
  linarith

end Correlation

end APNInverseDistance
