import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# Exclude multiplicities of plateaued APN maps under symmetry

Let `F` be a plateaued almost perfect nonlinear map of `F₂ⁿ`, and let `mu F t x` count the
unordered triples of distinct graph points with sum `(x, F x + t)`, for `t ≠ 0`. It does not
depend on `x`. If an odd number of nonzero offsets sum to zero then their counts add to at
least `(2ⁿ - 1) / 3`. Consequently an invertible linear symmetry of the counts without
nonzero fixed vectors gives `mu F t x ≥ (2ⁿ - 1) / (3 (n + 1))`.
-/

namespace PlateauedAPNSymmetry

open Finset

variable {n : ℕ}

/-- The binary space `F₂ⁿ`. -/
abbrev V (n : ℕ) := Fin n → ZMod 2

/-- The standard pairing. -/
def dot (v y : V n) : ZMod 2 := ∑ i, v i * y i

/-- The sign `(-1) ^ z`. -/
def sgn (z : ZMod 2) : ℚ := if z = 0 then 1 else -1

/-- The Walsh coefficient of the component `v` of `F` at `b`. -/
def walsh (F : V n → V n) (v b : V n) : ℚ := ∑ x, sgn (dot v (F x) + dot b x)

/-- Each nonzero derivative takes every value at most twice. -/
def IsAPN (F : V n → V n) : Prop :=
  ∀ a, a ≠ 0 → ∀ c, (univ.filter fun x => F (x + a) + F x = c).card ≤ 2

/-- For each nonzero component the nonzero squared Walsh coefficients are equal. -/
def IsPlateaued (F : V n → V n) : Prop :=
  ∀ v, v ≠ 0 → ∃ s : ℚ, ∀ b, walsh F v b ^ 2 = 0 ∨ walsh F v b ^ 2 = s

/-- The unordered triples of distinct inputs whose graph points sum to `(x, F x + t)`. -/
def triples (F : V n → V n) (t x : V n) : Finset (Finset (V n)) :=
  (univ.powersetCard 3).filter fun s => ∑ a ∈ s, a = x ∧ ∑ a ∈ s, F a = F x + t

/-- The exclude multiplicity of the point `(x, F x + t)`. -/
def mu (F : V n → V n) (t x : V n) : ℕ := (triples F t x).card

/-! ### Characters -/

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> simp [sgn, h10, h11]

theorem sgn_zero : sgn 0 = 1 := by simp [sgn]

theorem dot_add_left (u v y : V n) : dot (u + v) y = dot u y + dot v y := by
  simp [dot, add_mul, sum_add_distrib]

theorem dot_add_right (v y z : V n) : dot v (y + z) = dot v y + dot v z := by
  simp [dot, mul_add, sum_add_distrib]

theorem dot_comm (v y : V n) : dot v y = dot y v := by
  simp [dot, mul_comm]

theorem dot_zero_left (y : V n) : dot 0 y = 0 := by simp [dot]

theorem dot_zero_right (v : V n) : dot v 0 = 0 := by simp [dot]

theorem vec_add_self (y : V n) : y + y = 0 := funext fun _ => CharTwo.add_self_eq_zero _

theorem vec_add_eq_zero {y z : V n} : y + z = 0 ↔ y = z := by
  constructor
  · intro h
    have h' := congrArg (· + z) h
    simpa [add_assoc, vec_add_self] using h'
  · rintro rfl
    exact vec_add_self _

theorem card_V : Fintype.card (V n) = 2 ^ n := by simp

theorem sum_sgn (y : V n) : ∑ v : V n, sgn (dot v y) = if y = 0 then (2 : ℚ) ^ n else 0 := by
  split_ifs with h
  · subst h
    simp [dot_zero_right, sgn_zero]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    have h1 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    have hdot : dot (Pi.single i 1) y = 1 := by
      rw [dot, sum_eq_single i]
      · rw [Pi.single_eq_same, one_mul]
        exact h1 _ (by simpa using hi)
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, zero_mul]
      · simp
    have hshift : ∑ v : V n, sgn (dot (v + Pi.single i 1) y) = ∑ v : V n, sgn (dot v y) :=
      Equiv.sum_comp (Equiv.addRight (Pi.single i 1)) fun v => sgn (dot v y)
    have hneg : ∑ v : V n, sgn (dot (v + Pi.single i 1) y) = -∑ v : V n, sgn (dot v y) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun v _ => ?_
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rw [dot_add_left, hdot, sgn_add, show sgn 1 = -1 by simp [sgn, h10], mul_neg_one]
    linarith

/-- Fourier inversion: summing a Walsh coefficient against a character. -/
theorem sum_walsh_mul (F : V n → V n) (v x : V n) :
    ∑ b, walsh F v b * sgn (dot b x) = 2 ^ n * sgn (dot v (F x)) := by
  simp_rw [walsh, sum_mul]
  rw [sum_comm]
  have h : ∀ y, ∑ b, sgn (dot v (F y) + dot b y) * sgn (dot b x) =
      sgn (dot v (F y)) * (if y = x then 2 ^ n else 0) := by
    intro y
    have h' : ∀ b : V n, sgn (dot v (F y) + dot b y) * sgn (dot b x) =
        sgn (dot v (F y)) * sgn (dot b (y + x)) := by
      intro b
      rw [sgn_add, dot_add_right, sgn_add, mul_assoc]
    rw [sum_congr rfl fun b _ => h' b, ← mul_sum, sum_sgn]
    simp only [vec_add_eq_zero]
  rw [sum_congr rfl fun y _ => h y]
  simp [mul_comm]

/-- Parseval's identity. -/
theorem sum_walsh_sq (F : V n → V n) (v : V n) : ∑ b, walsh F v b ^ 2 = (2 ^ n) ^ 2 := by
  have h : ∀ b, walsh F v b ^ 2 =
      ∑ x, sgn (dot v (F x)) * (walsh F v b * sgn (dot b x)) := by
    intro b
    rw [sq]
    conv_lhs => arg 2; rw [walsh]
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sgn_add]
    ring
  rw [sum_congr rfl fun b _ => h b, sum_comm]
  have h2 : ∀ x, ∑ b, sgn (dot v (F x)) * (walsh F v b * sgn (dot b x)) = 2 ^ n := by
    intro x
    rw [← mul_sum, sum_walsh_mul]
    have h3 : sgn (dot v (F x)) * sgn (dot v (F x)) = 1 := by
      rw [← sgn_add, CharTwo.add_self_eq_zero, sgn_zero]
    linear_combination (2 : ℚ) ^ n * h3
  rw [sum_congr rfl fun x _ => h2 x]
  simp [sq]

theorem walsh_zero (F : V n → V n) (b : V n) :
    walsh F 0 b = if b = 0 then 2 ^ n else 0 := by
  rw [walsh, ← sum_sgn b]
  refine sum_congr rfl fun x _ => ?_
  rw [dot_zero_left, zero_add, dot_comm]

/-! ### The weights -/

/-- The common value of the nonzero squared Walsh coefficients, read off from the fourth
moment. -/
def amp (F : V n → V n) (v : V n) : ℚ := (∑ b, walsh F v b ^ 4) / (2 ^ n) ^ 2

/-- The weight of a component: `(2 ^ k - 1) / 3` for a plateaued component with squared
amplitude `2 ^ (n + k)`, with weight zero on the zero component. -/
def weight (F : V n → V n) (v : V n) : ℚ := if v = 0 then 0 else (amp F v / 2 ^ n - 1) / 3

theorem walsh_cube {F : V n → V n} (hF : IsPlateaued F) (v b : V n) :
    walsh F v b ^ 3 = amp F v * walsh F v b := by
  have key : ∃ s : ℚ, ∀ b, walsh F v b ^ 2 = 0 ∨ walsh F v b ^ 2 = s := by
    rcases eq_or_ne v 0 with rfl | hv
    · refine ⟨(2 ^ n) ^ 2, fun b => ?_⟩
      rw [walsh_zero]
      split_ifs <;> simp
    · exact hF v hv
  obtain ⟨s, hs⟩ := key
  have h4 : ∀ b, walsh F v b ^ 4 = s * walsh F v b ^ 2 := by
    intro b
    rcases hs b with h | h
    · rw [show walsh F v b ^ 4 = (walsh F v b ^ 2) ^ 2 by ring, h]; ring
    · rw [show walsh F v b ^ 4 = (walsh F v b ^ 2) ^ 2 by ring, h]; ring
  have hamp : amp F v = s := by
    rw [amp, sum_congr rfl fun b _ => h4 b, ← mul_sum, sum_walsh_sq]
    field_simp
  rw [hamp, pow_succ]
  rcases hs b with h | h
  · rw [h, pow_eq_zero_iff two_ne_zero |>.1 h]; ring
  · rw [h]

theorem amp_ge {F : V n → V n} (hF : IsPlateaued F) (v : V n) : (2 : ℚ) ^ n ≤ amp F v := by
  have hle : ∀ b, walsh F v b ^ 2 ≤ amp F v := by
    intro b
    rcases eq_or_ne (walsh F v b) 0 with h | h
    · rw [h, zero_pow two_ne_zero]
      exact div_nonneg (sum_nonneg fun b _ => by positivity) (by positivity)
    · refine le_of_eq (mul_right_cancel₀ h ?_)
      rw [← walsh_cube hF]
      ring
  have h := sum_le_sum fun b (_ : b ∈ (univ : Finset (V n))) => hle b
  rw [sum_walsh_sq, sum_const, card_univ, card_V, nsmul_eq_mul] at h
  push_cast at h
  rw [sq] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem weight_nonneg {F : V n → V n} (hF : IsPlateaued F) (v : V n) : 0 ≤ weight F v := by
  have h : 1 ≤ amp F v / 2 ^ n := (one_le_div₀ (by positivity : (0 : ℚ) < 2 ^ n)).2 (amp_ge hF v)
  unfold weight
  split_ifs <;> linarith

theorem amp_zero (F : V n → V n) : amp F 0 = (2 ^ n) ^ 2 := by
  have h : ∑ b, walsh F 0 b ^ 4 = (2 ^ n) ^ 4 := by
    simp [walsh_zero, ite_pow]
  rw [amp, h]
  field_simp

/-- The number of solutions of `x + y + z + w = 0` with `F x + F y + F z + F w = 0`. -/
theorem card_quadruples {F : V n → V n} (hF : IsAPN F) :
    ∑ x, ∑ y, ∑ z, (if F x + F y + F z + F (x + y + z) = 0 then (1 : ℚ) else 0) =
      3 * (2 ^ n) ^ 2 - 2 * 2 ^ n := by
  have hfib : ∀ x a : V n,
      ∑ z, (if F x + F (x + a) + F z + F (z + a) = 0 then (1 : ℚ) else 0) =
        if a = 0 then 2 ^ n else 2 := by
    intro x a
    split_ifs with ha
    · subst ha
      simp [vec_add_self]
    · rw [sum_boole]
      have hset : (univ.filter fun z => F x + F (x + a) + F z + F (z + a) = 0) =
          univ.filter fun z => F (z + a) + F z = F (x + a) + F x := by
        refine filter_congr fun z _ => ?_
        rw [add_assoc, vec_add_eq_zero, add_comm (F x), add_comm (F z), eq_comm]
      have hsub : {x, x + a} ⊆ univ.filter fun z => F (z + a) + F z = F (x + a) + F x := by
        intro z hz
        rw [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · simp
        · refine mem_filter.2 ⟨mem_univ _, ?_⟩
          rw [add_assoc x a a, vec_add_self, add_zero, add_comm (F x)]
      have hne : x ≠ x + a := fun h => ha (left_eq_add.1 h)
      have heq := eq_of_subset_of_card_le hsub (by rw [card_pair hne]; exact hF a ha _)
      rw [hset, ← heq, card_pair hne, Nat.cast_ofNat]
  have h1 : ∀ x : V n,
      ∑ y, ∑ z, (if F x + F y + F z + F (x + y + z) = 0 then (1 : ℚ) else 0) =
        ∑ a : V n, if a = 0 then (2 : ℚ) ^ n else 2 := by
    intro x
    rw [← Equiv.sum_comp (Equiv.addLeft x)]
    refine sum_congr rfl fun a _ => ?_
    rw [← hfib x a]
    refine sum_congr rfl fun z _ => ?_
    rw [Equiv.coe_addLeft, ← add_assoc x x a, vec_add_self, zero_add, add_comm a z]
  rw [sum_congr rfl fun x _ => h1 x, sum_const, card_univ, card_V, nsmul_eq_mul]
  have h2 : ∑ a : V n, (if a = 0 then (2 : ℚ) ^ n else 2) = 2 ^ n + (2 ^ n - 1) * 2 := by
    rw [← add_sum_erase _ _ (mem_univ (0 : V n)), ite_eq_left rfl,
      sum_congr rfl fun a ha => ite_eq_right (ne_of_mem_erase ha), sum_const,
      card_erase_of_mem (mem_univ _), card_univ, card_V, nsmul_eq_mul,
      Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  rw [h2]
  push_cast
  ring

/-- Expansion of a third power of Walsh coefficients against a character. -/
theorem sum_cube (F : V n → V n) (x c : V n) :
    ∑ v, ∑ b, walsh F v b ^ 3 * sgn (dot v c + dot b x) =
      (2 ^ n) ^ 2 *
        ∑ y, ∑ z, ∑ u, (if y + z + u = x ∧ F y + F z + F u = c then (1 : ℚ) else 0) := by
  have h1 : ∀ v b : V n, walsh F v b ^ 3 * sgn (dot v c + dot b x) =
      ∑ y, ∑ z, ∑ u, sgn (dot v (F y + F z + F u + c)) * sgn (dot b (y + z + u + x)) := by
    intro v b
    rw [pow_succ, sq, walsh, sum_mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    simp only [dot_add_right, sgn_add]
    ring
  have h2 : ∀ y z u : V n,
      ∑ v, ∑ b, sgn (dot v (F y + F z + F u + c)) * sgn (dot b (y + z + u + x)) =
        (2 ^ n) ^ 2 * (if y + z + u = x ∧ F y + F z + F u = c then (1 : ℚ) else 0) := by
    intro y z u
    rw [← sum_mul_sum, sum_sgn, sum_sgn]
    simp only [vec_add_eq_zero]
    by_cases ha : y + z + u = x <;> by_cases hb : F y + F z + F u = c <;> simp [ha, hb, sq]
  simp_rw [h1, mul_sum]
  rw [sum_congr rfl fun v _ => sum_comm, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl fun v _ => sum_comm, sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_congr rfl fun v _ => sum_comm, sum_comm]
  exact sum_congr rfl fun u _ => h2 y z u

/-- The fourth moment of an APN map. -/
theorem sum_walsh_four {F : V n → V n} (hF : IsAPN F) :
    ∑ v, ∑ b, walsh F v b ^ 4 = (2 ^ n) ^ 2 * (3 * (2 ^ n) ^ 2 - 2 * 2 ^ n) := by
  have h1 : ∀ v b : V n, walsh F v b ^ 4 =
      ∑ x, walsh F v b ^ 3 * sgn (dot v (F x) + dot b x) := by
    intro v b
    rw [pow_succ, ← mul_sum]
    rfl
  simp_rw [h1]
  rw [sum_congr rfl fun v _ => sum_comm, sum_comm]
  rw [sum_congr rfl fun x _ => sum_cube F x (F x), ← mul_sum, ← card_quadruples hF]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  have h : ∀ u, (y + z + u = x ∧ F y + F z + F u = F x) ↔
      u = x + y + z ∧ F x + F y + F z + F (x + y + z) = 0 := by
    intro u
    have h1 : y + z + u = x ↔ u = x + y + z := by
      rw [add_assoc x y z]
      constructor
      · intro h
        rw [← h, add_comm (y + z) u, add_assoc, vec_add_self, add_zero]
      · intro h
        rw [h, add_comm x, ← add_assoc, vec_add_self, zero_add]
    have h2 : F y + F z + F u = F x ↔ F x + F y + F z + F u = 0 := by
      rw [← vec_add_eq_zero, add_comm _ (F x), ← add_assoc, ← add_assoc]
    rw [h1, h2]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
  simp_rw [h, ite_and]
  rw [sum_ite_eq' univ, ite_eq_left (mem_univ _)]

/-- The weights add up to `(2ⁿ - 1) / 3`. -/
theorem sum_weight {F : V n → V n} (hF : IsAPN F) :
    ∑ v, weight F v = (2 ^ n - 1) / 3 := by
  have h : ∑ v, amp F v = 3 * (2 ^ n) ^ 2 - 2 * 2 ^ n := by
    simp only [amp]
    rw [← sum_div, sum_walsh_four hF]
    field_simp
  have hw : ∀ v, weight F v = (amp F v / 2 ^ n - 1) / 3 - (if v = 0 then (2 ^ n - 1) / 3 else 0) := by
    intro v
    unfold weight
    split_ifs with hv
    · rw [hv, amp_zero]
      field_simp
      ring
    · rw [sub_zero]
  rw [sum_congr rfl fun v _ => hw v, sum_sub_distrib, sum_ite_eq' univ, ite_eq_left (mem_univ _),
    ← sum_div, sum_sub_distrib, ← sum_div, h, sum_const, card_univ, card_V, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-! ### The multiplicities -/

/-- Each unordered triple of distinct inputs is counted six times among ordered triples. -/
theorem sum_ordered (F : V n → V n) {t : V n} (ht : t ≠ 0) (x : V n) :
    ∑ y, ∑ z, ∑ u, (if y + z + u = x ∧ F y + F z + F u = F x + t then (1 : ℚ) else 0) =
      6 * mu F t x := by
  classical
  set good := univ.filter fun g : Fin 3 → V n =>
    g 0 + g 1 + g 2 = x ∧ F (g 0) + F (g 1) + F (g 2) = F x + t with hgood
  have hsum : ∑ y, ∑ z, ∑ u,
      (if y + z + u = x ∧ F y + F z + F u = F x + t then (1 : ℚ) else 0) = good.card := by
    rw [hgood, ← sum_boole]
    symm
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin 3 => V n), Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin 2 => V n), Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (V n)).symm]
    exact sum_congr rfl fun u _ => rfl
  have hne : ∀ a c : V n, a + a + c = x → F a + F a + F c ≠ F x + t := by
    intro a c h1 h2
    rw [vec_add_self, zero_add] at h1 h2
    rw [h1] at h2
    exact ht (left_eq_add.1 h2)
  have hinj : ∀ g ∈ good, Function.Injective g := by
    intro g hg
    obtain ⟨h1, h2⟩ := (mem_filter.1 hg).2
    have h01 : g 0 ≠ g 1 := fun h => by
      rw [← h] at h1 h2
      exact hne _ _ h1 h2
    have h02 : g 0 ≠ g 2 := fun h => by
      rw [← h] at h1 h2
      exact hne (g 0) (g 1) (by rw [← h1]; abel) (by rw [← h2]; abel)
    have h12 : g 1 ≠ g 2 := fun h => by
      rw [← h] at h1 h2
      exact hne (g 1) (g 0) (by rw [← h1]; abel) (by rw [← h2]; abel)
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hij h01
      | exact absurd hij h02
      | exact absurd hij h12
      | exact absurd hij.symm h01
      | exact absurd hij.symm h02
      | exact absurd hij.symm h12
  have hsumimg : ∀ g : Fin 3 → V n, Function.Injective g → ∀ f : V n → V n,
      ∑ a ∈ univ.image g, f a = f (g 0) + f (g 1) + f (g 2) := by
    intro g hg f
    rw [sum_image fun a _ b _ h => hg h, Fin.sum_univ_three]
  have hmaps : ∀ g ∈ good, univ.image g ∈ triples F t x := by
    intro g hg
    have hg' := hinj g hg
    obtain ⟨h1, h2⟩ := (mem_filter.1 hg).2
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_, ?_⟩
    · rw [card_image_of_injective _ hg', card_univ, Fintype.card_fin]
    · exact (hsumimg g hg' id).trans h1
    · exact (hsumimg g hg' F).trans h2
  have hfib : ∀ s ∈ triples F t x, (good.filter fun g => univ.image g = s).card = 6 := by
    intro s hs
    obtain ⟨hs3, h1, h2⟩ := mem_filter.1 hs
    have hcard : s.card = 3 := (mem_powersetCard.1 hs3).2
    have hset : (good.filter fun g => univ.image g = s) =
        (univ : Finset (Fin 3 ≃ s)).image fun e i => (e i : V n) := by
      ext g
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨hg, himg⟩
        have hmem : ∀ i, g i ∈ s := fun i => himg ▸ mem_image_of_mem g (mem_univ i)
        have hbij : Function.Bijective fun i => (⟨g i, hmem i⟩ : s) := by
          rw [Fintype.bijective_iff_injective_and_card]
          refine ⟨fun i j h => hinj g hg (congrArg Subtype.val h), ?_⟩
          rw [Fintype.card_fin, Fintype.card_coe, hcard]
        exact ⟨Equiv.ofBijective _ hbij, rfl⟩
      · rintro ⟨e, rfl⟩
        have he : Function.Injective fun i => (e i : V n) :=
          Subtype.val_injective.comp e.injective
        have himg : (univ.image fun i => (e i : V n)) = s := by
          refine eq_of_subset_of_card_le (fun a ha => ?_) ?_
          · obtain ⟨i, -, rfl⟩ := mem_image.1 ha
            exact (e i).2
          · rw [card_image_of_injective _ he, card_univ, Fintype.card_fin, hcard]
        refine ⟨mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, himg⟩
        · rw [← h1]
          exact ((hsumimg _ he id).symm.trans (by rw [himg]; rfl))
        · rw [← h2]
          exact ((hsumimg _ he F).symm.trans (by rw [himg]))
    rw [hset, card_image_of_injective _ fun a b h => Equiv.ext fun i =>
      Subtype.ext (congrFun h i), card_univ,
      Fintype.card_equiv (s.equivFinOfCardEq hcard).symm, Fintype.card_fin]
    rfl
  rw [hsum, card_eq_sum_card_fiberwise hmaps, sum_congr rfl hfib, sum_const, mu, smul_eq_mul]
  push_cast
  ring

/-- The multiplicity is the sum of the weights over the annihilator of the offset. -/
theorem mu_eq {F : V n → V n} (hA : IsAPN F) (hP : IsPlateaued F) {t : V n} (ht : t ≠ 0)
    (x : V n) : (mu F t x : ℚ) = ∑ v, if dot v t = 0 then weight F v else 0 := by
  have h1 := sum_cube F x (F x + t)
  rw [sum_ordered F ht] at h1
  have h2 : ∀ v, ∑ b, walsh F v b ^ 3 * sgn (dot v (F x + t) + dot b x) =
      2 ^ n * (amp F v * sgn (dot v t)) := by
    intro v
    have h3 : ∀ b, walsh F v b ^ 3 * sgn (dot v (F x + t) + dot b x) =
        (amp F v * sgn (dot v (F x + t))) * (walsh F v b * sgn (dot b x)) := by
      intro b
      rw [walsh_cube hP, sgn_add]
      ring
    rw [sum_congr rfl fun b _ => h3 b, ← mul_sum, sum_walsh_mul, dot_add_right, sgn_add]
    have h4 : sgn (dot v (F x)) * sgn (dot v (F x)) = 1 := by
      rw [← sgn_add, CharTwo.add_self_eq_zero, sgn_zero]
    linear_combination amp F v * sgn (dot v t) * 2 ^ n * h4
  rw [sum_congr rfl fun v _ => h2 v, ← mul_sum] at h1
  have hsgn : ∑ v, sgn (dot v t) = 0 := by rw [sum_sgn, ite_eq_right ht]
  have hamp : ∀ v, amp F v * sgn (dot v t) =
      2 ^ n * (3 * (weight F v * sgn (dot v t)) + sgn (dot v t)) +
        (if v = 0 then (2 ^ n) ^ 2 - 2 ^ n else 0) := by
    intro v
    unfold weight
    split_ifs with hv
    · rw [hv, amp_zero, dot_zero_left, sgn_zero]
      ring
    · field_simp
      ring
  rw [sum_congr rfl fun v _ => hamp v, sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum,
    hsgn, add_zero, sum_ite_eq' univ, ite_eq_left (mem_univ _)] at h1
  have h5 : ∑ v, weight F v * sgn (dot v t) = 2 * mu F t x - (2 ^ n - 1) / 3 := by
    refine mul_left_cancel₀ (show (3 : ℚ) * (2 ^ n) ^ 2 ≠ 0 by positivity) ?_
    linear_combination h1
  have h7 : ∀ v, (if dot v t = 0 then weight F v else 0) =
      (weight F v + weight F v * sgn (dot v t)) / 2 := by
    intro v
    unfold sgn
    split_ifs <;> ring
  rw [sum_congr rfl fun v _ => h7 v, ← sum_div, sum_add_distrib, h5, sum_weight hA]
  ring

/-! ### Dependencies among offsets -/

/-- **Odd dependencies.** If an odd number of nonzero offsets sum to zero, then their
multiplicities add to at least `(2ⁿ - 1) / 3`. -/
theorem odd_dependence {F : V n → V n} (hA : IsAPN F) (hP : IsPlateaued F) {ι : Type*}
    [Fintype ι] (hι : Odd (Fintype.card ι)) (t : ι → V n) (ht : ∀ i, t i ≠ 0)
    (hsum : ∑ i, t i = 0) (x : V n) :
    ((2 : ℚ) ^ n - 1) / 3 ≤ ∑ i, (mu F (t i) x : ℚ) := by
  rw [sum_congr rfl fun i _ => mu_eq hA hP (ht i) x, sum_comm, ← sum_weight hA]
  refine sum_le_sum fun v _ => ?_
  have hex : ∃ i, dot v (t i) = 0 := by
    by_contra h
    push Not at h
    have h1 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    have h2 : ∑ i, dot v (t i) = dot v (∑ i, t i) := by
      simp only [dot, Finset.sum_apply, mul_sum]
      exact sum_comm
    rw [hsum, dot_zero_right, sum_congr rfl fun i _ => h1 _ (h i), sum_const, card_univ,
      nsmul_one] at h2
    exact (Nat.not_even_iff_odd.2 hι) (ZMod.natCast_eq_zero_iff_even.1 h2)
  obtain ⟨i, hi⟩ := hex
  refine le_trans (by rw [ite_eq_left hi]) (single_le_sum (f := fun i =>
    if dot v (t i) = 0 then weight F v else 0) (fun j _ => ?_) (mem_univ i))
  split_ifs
  · exact weight_nonneg hP v
  · exact le_rfl

/-- There is an odd dependence among the members of `S`. -/
def HasOdd (S : Set (V n)) (k : ℕ) : Prop :=
  Odd k ∧ ∃ g : Fin k → V n, (∀ i, g i ∈ S) ∧ ∑ i, g i = 0

/-- A shortest odd dependence has at most `n + 1` terms. -/
theorem exists_short {S : Set (V n)} (h : ∃ k, HasOdd S k) : ∃ k ≤ n + 1, HasOdd S k := by
  classical
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  by_contra hlt
  push Not at hlt
  set k := Nat.find h with hk
  have hspec : HasOdd S k := Nat.find_spec h
  obtain ⟨hodd, g, hg, hsum⟩ := hspec
  have hdep : ¬ LinearIndependent (ZMod 2) fun i : Fin (n+1) => g (Fin.castLE hlt.le i) := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  have h1 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  set I : Finset (Fin k) := (univ.filter fun i => c i ≠ 0).map (Fin.castLEEmb hlt.le) with hI
  have hIsum : ∑ i ∈ I, g i = 0 := by
    rw [hI, sum_map, ← hc, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h0
    · rw [h1 _ h0, one_smul]
      rfl
    · push Not at h0
      rw [h0, zero_smul]
  have hIne : I.Nonempty :=
    ⟨Fin.castLE hlt.le i₀, mem_map.2 ⟨i₀, mem_filter.2 ⟨mem_univ _, hi₀⟩, rfl⟩⟩
  have hIcard : I.card < k := by
    have h2 := card_le_univ (univ.filter fun i => c i ≠ 0)
    rw [Fintype.card_fin] at h2
    rw [hI, card_map]
    omega
  have hsmall : ∀ J : Finset (Fin k), J.card < k → Odd J.card → ∑ i ∈ J, g i = 0 → False := by
    intro J hJ hJodd hJsum
    refine Nat.find_min h (hk ▸ hJ : J.card < Nat.find h) ⟨hJodd, fun i => g (J.equivFin.symm i), fun i => hg _, ?_⟩
    rw [Equiv.sum_comp J.equivFin.symm fun a => g a, ← hJsum]
    exact sum_coe_sort J g
  rcases Nat.even_or_odd I.card with he | ho
  · have hcompl : Iᶜ.card = k - I.card := by rw [card_compl, Fintype.card_fin]
    have hIpos := card_pos.2 hIne
    refine hsmall Iᶜ (by omega) ?_ ?_
    · rw [hcompl]
      exact Nat.Odd.sub_even hIcard.le hodd he
    · have h3 := sum_add_sum_compl I g
      rw [hIsum, zero_add, hsum] at h3
      exact h3
  · exact hsmall I hIcard ho hIsum

/-- A sum of `v + a` over an odd dependence: if `a` lies in the span of the `s + a` with
`s ∈ S` and `a ∈ S`, then `S` has an odd dependence. -/
theorem hasOdd_of_mem_span {S : Set (V n)} {a : V n} (ha : a ∈ S)
    (h : a ∈ Submodule.span (ZMod 2) ((fun s => s + a) '' S)) : ∃ k, HasOdd S k := by
  classical
  obtain ⟨c, hc, hsum⟩ := Finsupp.mem_span_image_iff_linearCombination (ZMod 2) |>.1 h
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hsum
  have h1 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  have hsum' : ∑ s ∈ c.support, (s + a) = a := by
    refine (sum_congr rfl fun s hs => ?_).trans hsum
    rw [h1 _ (Finsupp.mem_support_iff.1 hs), one_smul]
  have hcS : ∀ s ∈ c.support, s ∈ S := fun s hs => (Finsupp.mem_supported (ZMod 2) c).1 hc hs
  let g : Option (c.support ⊕ c.support) → V n := fun o =>
    o.elim a (Sum.elim (fun s => s.1) fun _ => a)
  have hg : ∑ o, g o = 0 := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    simp only [g, Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
    rw [sum_coe_sort c.support fun s => s, sum_coe_sort c.support fun _ => a, ← sum_add_distrib,
      hsum', vec_add_self]
  set e := (Fintype.equivFin (Option (c.support ⊕ c.support))).symm with he
  have hgS : ∀ o, g o ∈ S := by
    rintro (_ | s | s)
    · exact ha
    · exact hcS _ s.2
    · exact ha
  refine ⟨_, ?_, fun i => g (e i), fun i => hgS _, ?_⟩
  · rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe]
    exact ⟨c.support.card, by rw [two_mul]⟩
  · rw [Equiv.sum_comp e g, hg]

/-- **Small multiplicities.** The offsets with multiplicity below `(2ⁿ - 1) / (3 (n + 1))`
lie in an affine hyperplane avoiding zero. -/
theorem small_offsets {F : V n → V n} (hA : IsAPN F) (hP : IsPlateaued F) (x : V n) :
    ∃ v : V n, ∀ t : V n, t ≠ 0 → (mu F t x : ℚ) < (2 ^ n - 1) / (3 * (n + 1)) →
      dot v t = 1 := by
  classical
  set S : Set (V n) := {t | t ≠ 0 ∧ (mu F t x : ℚ) < (2 ^ n - 1) / (3 * (n + 1))} with hS
  have hno : ¬ ∃ k, HasOdd S k := by
    intro h
    obtain ⟨k, hk, hodd, g, hg, hsum⟩ := exists_short h
    have h1 := odd_dependence hA hP (by simpa using hodd) g (fun i => (hg i).1) hsum x
    have hk0 : 0 < k := hodd.pos
    have h2 : ∑ i, (mu F (g i) x : ℚ) < ∑ _i : Fin k, (2 ^ n - 1 : ℚ) / (3 * (n + 1)) :=
      sum_lt_sum_of_nonempty ⟨⟨0, hk0⟩, mem_univ _⟩ fun i _ => (hg i).2
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : (k : ℚ) * ((2 ^ n - 1) / (3 * (n + 1))) ≤ (2 ^ n - 1) / 3 := by
      have h4 : (k : ℚ) ≤ n + 1 := by exact_mod_cast hk
      have h5 : (0 : ℚ) ≤ (2 ^ n - 1) / (3 * (n + 1)) := by
        have : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ one_le_two
        exact div_nonneg (by linarith) (by positivity)
      refine (mul_le_mul_of_nonneg_right h4 h5).trans (le_of_eq ?_)
      field_simp
    linarith
  rcases S.eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · refine ⟨0, fun t ht hlt => ?_⟩
    have : t ∈ S := ⟨ht, hlt⟩
    rw [h0] at this
    exact this.elim
  have hna : a ∉ Submodule.span (ZMod 2) ((fun s => s + a) '' S) := fun h =>
    hno (hasOdd_of_mem_span ha h)
  have h1 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨φ, hφa, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hna
    (Module.Projective.of_free)
  have hdot : ∀ y, dot (fun i => φ (Pi.single i 1)) y = φ y := by
    intro y
    conv_rhs => rw [pi_eq_sum_univ' y]
    rw [map_sum, dot]
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨fun i => φ (Pi.single i 1), fun t ht hlt => ?_⟩
  have htS : t ∈ S := ⟨ht, hlt⟩
  have hmem : φ (t + a) ∈
      (Submodule.span (ZMod 2) ((fun s => s + a) '' S)).map φ :=
    Submodule.mem_map_of_mem (Submodule.subset_span ⟨t, htS, rfl⟩)
  rw [hφ, Submodule.mem_bot, map_add, h1 _ hφa] at hmem
  rw [hdot]
  refine h1 _ fun h => ?_
  rw [h, zero_add] at hmem
  exact one_ne_zero hmem

/-- **Symmetry bound.** If an injective linear map without nonzero fixed vectors preserves
the multiplicities, then every offset has multiplicity at least `(2ⁿ - 1) / (3 (n + 1))`. -/
theorem symmetry_bound {F : V n → V n} (hA : IsAPN F) (hP : IsPlateaued F)
    (L : V n →ₗ[ZMod 2] V n) (hL : Function.Injective L) (hfix : ∀ y, L y = y → y = 0)
    (x : V n) (hmu : ∀ t, t ≠ 0 → mu F (L t) x = mu F t x) {t : V n} (ht : t ≠ 0) :
    ((2 : ℚ) ^ n - 1) / (3 * (n + 1)) ≤ mu F t x := by
  classical
  set S : Set (V n) := Set.range fun k : ℕ => L^[k] t with hS
  have horbit : ∀ k, L^[k] t ≠ 0 ∧ mu F (L^[k] t) x = mu F t x := by
    intro k
    induction k with
    | zero => exact ⟨ht, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨fun h => ih.1 (hL (h.trans (map_zero L).symm)), ?_⟩
      rw [hmu _ ih.1, ih.2]
  have htS : t ∈ S := ⟨0, rfl⟩
  have hmaps : ∀ y ∈ Submodule.span (ZMod 2) S, L y ∈ Submodule.span (ZMod 2) S := by
    intro y hy
    have h : (Submodule.span (ZMod 2) S).map L ≤ Submodule.span (ZMod 2) S := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨k+1, Function.iterate_succ_apply' L k t⟩
    exact h (Submodule.mem_map_of_mem hy)
  -- `L + 1` is a bijection of the span of the orbit
  set U := Submodule.span (ZMod 2) S with hU
  let M : U →ₗ[ZMod 2] U :=
    (L + LinearMap.id).restrict (p := U) (q := U) fun y hy => U.add_mem (hmaps y hy) hy
  have hMinj : Function.Injective M := by
    refine (injective_iff_map_eq_zero M).2 fun y hy => ?_
    have h : L y.1 + y.1 = 0 := congrArg Subtype.val hy
    exact Subtype.ext (hfix _ (vec_add_eq_zero.1 h))
  obtain ⟨u, hu⟩ := Finite.injective_iff_surjective.1 hMinj ⟨t, Submodule.subset_span htS⟩
  have hu' : L u.1 + u.1 = t := congrArg Subtype.val hu
  have hspan : t ∈ Submodule.span (ZMod 2) ((fun s => s + t) '' S) := by
    have h : U.map (L + LinearMap.id) ≤ Submodule.span (ZMod 2) ((fun s => s + t) '' S) := by
      rw [hU, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      have h1 : (L + LinearMap.id : V n →ₗ[ZMod 2] V n) (L^[k] t) =
          (L^[k+1] t + t) + (L^[k] t + t) := by
        rw [LinearMap.add_apply, LinearMap.id_apply, Function.iterate_succ_apply',
          add_add_add_comm, vec_add_self, add_zero]
      rw [h1]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨_, ⟨k+1, rfl⟩, rfl⟩)
        (Submodule.subset_span ⟨_, ⟨k, rfl⟩, rfl⟩)
    have h2 := h (Submodule.mem_map_of_mem u.2)
    rwa [LinearMap.add_apply, LinearMap.id_apply, hu'] at h2
  obtain ⟨k, hk, hodd, g, hg, hsum⟩ := exists_short (hasOdd_of_mem_span htS hspan)
  have hg0 : ∀ i, g i ≠ 0 ∧ mu F (g i) x = mu F t x := by
    intro i
    obtain ⟨j, hj⟩ := hg i
    rw [← hj]
    exact horbit j
  have h1 := odd_dependence hA hP (by simpa using hodd) g (fun i => (hg0 i).1) hsum x
  rw [sum_congr rfl fun i _ => by rw [(hg0 i).2], sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1
  have h2 : (k : ℚ) ≤ n + 1 := by exact_mod_cast hk
  have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℚ) (mu F t x))
  rw [div_le_iff₀ (by positivity)]
  have h4 := h1.trans h3
  rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 3)] at h4
  linarith

/-- An affine symmetry `F (P x) = L (F x) + R x` carries the multiplicity at offset `t` to
the multiplicity at offset `L t`. -/
theorem mu_of_equivalence {F : V n → V n} (P : V n ≃ V n) (A B L : V n →ₗ[ZMod 2] V n)
    (p r : V n) (hP : ∀ x, P x = A x + p) (hF : ∀ x, F (P x) = L (F x) + (B x + r))
    (hL : Function.Injective L) (t x : V n) : mu F (L t) (P x) = mu F t x := by
  classical
  have three : ∀ (M : V n →ₗ[ZMod 2] V n) (q a b c : V n),
      (M a + q) + (M b + q) + (M c + q) = M (a + b + c) + q := by
    intro M q a b c
    have h : (M a + q) + (M b + q) + (M c + q) = M (a + b + c) + q + (q + q) := by
      simp only [map_add]
      abel
    rw [h, vec_add_self, add_zero]
  have key : ∀ y z u : V n,
      (P y + P z + P u = P x ∧ F (P y) + F (P z) + F (P u) = F (P x) + L t) ↔
        (y + z + u = x ∧ F y + F z + F u = F x + t) := by
    intro y z u
    have h1 : P y + P z + P u = P (y + z + u) := by
      rw [hP, hP, hP, hP, three]
    rw [h1, P.injective.eq_iff]
    refine and_congr_right fun h => ?_
    have h2 : F (P y) + F (P z) + F (P u) = L (F y + F z + F u) + (B x + r) := by
      rw [hF, hF, hF, ← h, ← three B r]
      simp only [map_add]
      abel
    have h3 : F (P x) + L t = L (F x + t) + (B x + r) := by
      rw [hF, map_add]
      abel
    rw [h2, h3, add_left_inj, hL.eq_iff]
  have hsum : ∀ (t' x' : V n),
      (∑ y, ∑ z, ∑ u, (if y + z + u = x' ∧ F y + F z + F u = F x' + t' then (1 : ℚ) else 0)) =
        ∑ y, ∑ z, ∑ u, (if P y + P z + P u = x' ∧ F (P y) + F (P z) + F (P u) = F x' + t'
          then (1 : ℚ) else 0) := by
    intro t' x'
    rw [← Equiv.sum_comp P]
    refine sum_congr rfl fun y _ => ?_
    rw [← Equiv.sum_comp P]
    refine sum_congr rfl fun z _ => ?_
    rw [← Equiv.sum_comp P]
  rcases eq_or_ne t 0 with rfl | ht
  · rw [map_zero]
    have h0 : ∀ x', mu F 0 x' = (triples F 0 x').card := fun _ => rfl
    refine (card_bij (fun s _ => s.map P.toEmbedding) (fun s hs => ?_)
      (fun a _ b _ h => map_injective _ h) fun s hs => ?_).symm
    all_goals
      have hsumP : ∀ s : Finset (V n), s.card = 3 →
          (∑ a ∈ s, P a = P (∑ a ∈ s, a)) ∧
          (∑ a ∈ s, F (P a) = L (∑ a ∈ s, F a) + (B (∑ a ∈ s, a) + r)) := by
        intro s hs3
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 hs3
        have h3 : ∀ f : V n → V n, ∑ y ∈ ({a, b, c} : Finset (V n)), f y = f a + f b + f c := by
          intro f
          rw [sum_insert (by simp [hab, hac]), sum_pair hbc, add_assoc]
        rw [h3, h3 (fun y => F (P y)), h3 (fun y => y), h3 F]
        refine ⟨by rw [hP, hP, hP, hP, three], ?_⟩
        rw [hF, hF, hF, ← three B r]
        simp only [map_add]
        abel
      have hrhs : F (P x) + 0 = L (F x + 0) + (B x + r) := by
        rw [add_zero, add_zero, hF]
      have hiff : ∀ s : Finset (V n), s.card = 3 →
          ((∑ a ∈ s.map P.toEmbedding, a = P x ∧ ∑ a ∈ s.map P.toEmbedding, F a = F (P x) + 0) ↔
            (∑ a ∈ s, a = x ∧ ∑ a ∈ s, F a = F x + 0)) := by
        intro s hs3
        obtain ⟨h1, h2⟩ := hsumP s hs3
        simp only [sum_map, Equiv.coe_toEmbedding]
        rw [h1, P.injective.eq_iff]
        refine and_congr_right fun h => ?_
        rw [h2, h, hrhs, add_left_inj, hL.eq_iff]
    · obtain ⟨h1, h2⟩ := mem_filter.1 hs
      have h3 : s.card = 3 := (mem_powersetCard.1 h1).2
      exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by rwa [card_map]⟩, (hiff s h3).2 h2⟩
    · obtain ⟨h1, h2⟩ := mem_filter.1 hs
      have h3 : s.card = 3 := (mem_powersetCard.1 h1).2
      have h4 : (s.map P.symm.toEmbedding).map P.toEmbedding = s := by
        rw [Finset.map_map]
        have : P.symm.toEmbedding.trans P.toEmbedding = Function.Embedding.refl _ := by
          ext a; simp
        rw [this, map_refl]
      have h5 : (s.map P.symm.toEmbedding).card = 3 := by rwa [card_map]
      refine ⟨s.map P.symm.toEmbedding, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, h5⟩,
        (hiff _ h5).1 (by rwa [h4])⟩, h4⟩
  · have hLt : L t ≠ 0 := fun h => ht (hL (h.trans (map_zero L).symm))
    have h1 := sum_ordered F hLt (P x)
    rw [hsum] at h1
    simp only [key] at h1
    rw [sum_ordered F ht] at h1
    have h2 : (mu F t x : ℚ) = mu F (L t) (P x) := by linarith
    exact_mod_cast h2.symm

/-- The symmetry bound for an affine symmetry `F (P x) = L (F x) + R x` of the graph. -/
theorem symmetry_bound_of_equivalence {F : V n → V n} (hA : IsAPN F) (hPl : IsPlateaued F)
    (P : V n ≃ V n) (A B L : V n →ₗ[ZMod 2] V n) (p r : V n) (hP : ∀ x, P x = A x + p)
    (hF : ∀ x, F (P x) = L (F x) + (B x + r)) (hL : Function.Injective L)
    (hfix : ∀ y, L y = y → y = 0) (x : V n) {t : V n} (ht : t ≠ 0) :
    ((2 : ℚ) ^ n - 1) / (3 * (n + 1)) ≤ mu F t x := by
  refine symmetry_bound hA hPl L hL hfix x (fun s hs => ?_) ht
  have hLs : L s ≠ 0 := fun h => hs (hL (h.trans (map_zero L).symm))
  have h1 : (mu F (L s) x : ℚ) = mu F (L s) (P x) := by
    rw [mu_eq hA hPl hLs, mu_eq hA hPl hLs]
  rw [mu_of_equivalence P A B L p r hP hF hL] at h1
  exact_mod_cast h1

end PlateauedAPNSymmetry
