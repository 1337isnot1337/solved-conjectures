module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteProduct.lean
-- Import paths adapted for the shared package.

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Multiplying the four local bounds of table (*) in §7.
All radices, numbers of free strings, and per-position losses are explicit.
At the top position f is W₀, not W. -/

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66.Remote

variable {I J : Type*}

/-- A merged position can contain many old restricted digits. Each occurs
in exactly one factor of the product. -/
theorem old_charge (S : Finset I) (old : I → Finset J) (x : J → ℝ)
    (hd : Set.PairwiseDisjoint (S : Set I) old) :
    (∏ i ∈ S, ∏ j ∈ old i, x j) = ∏ j ∈ S.biUnion old, x j :=
  (prod_biUnion hd).symm

theorem old_charge_le (S : Finset I) (old : I → Finset J) (x : J → ℝ)
    (hd : Set.PairwiseDisjoint (S : Set I) old) {K : ℝ} {m : ℕ}
    (hK : 1 ≤ K) (hx : ∀ j ∈ S.biUnion old, x j ∈ Set.Icc (0 : ℝ) K)
    (hm : (S.biUnion old).card ≤ m) :
    (∏ i ∈ S, ∏ j ∈ old i, x j) ≤ K ^ m := by
  rw [old_charge S old x hd]
  calc
    _ ≤ ∏ _j ∈ S.biUnion old, K :=
      prod_le_prod₀ (fun j hj ↦ (hx j hj).1) (fun j hj ↦ (hx j hj).2)
    _ = K ^ (S.biUnion old).card := prod_const _
    _ ≤ _ := pow_le_pow_right₀ hK hm

/-- An elementary two-factor version of the nonempty-subset expansion. -/
theorem two_hash_factors {x y T : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (ht : 1 ≤ T) :
    (1 + x / T) * (1 + y / T) ≤ 2 * (1 + x*y / T) := by
  have ht0 : 0 < T := zero_lt_one.trans_le ht
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have h0 : 0 ≤ 1 - 1 / T := sub_nonneg.mpr ((div_le_one ht0).mpr ht)
  have h : 0 ≤ (1 - 1 / T) + ((x-1)*(y-1))/T + (x*y / T)*(1 - 1/T) :=
    add_nonneg (add_nonneg h0
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)) ht0.le))
      (mul_nonneg (by positivity) h0)
  exact sub_nonneg.mp (by convert h using 1; ring)

theorem hash_product (S : Finset I) {x : I → ℝ} (hx : ∀ i ∈ S, 1 ≤ x i)
    {T : ℝ} (ht : 1 ≤ T) :
    (∏ i ∈ S, (1 + x i / T)) ≤ 2 ^ S.card * (1 + (∏ i ∈ S, x i) / T) := by
  have ht0 : 0 ≤ T := zero_le_one.trans ht
  induction S using Finset.induction_on with
  | empty => simp [ht0]
  | @insert i S hi ih =>
    have hi' := hx i (mem_insert_self _ _)
    have hs : ∀ j ∈ S, 1 ≤ x j := fun j hj ↦ hx j (mem_insert_of_mem hj)
    have hn : 0 ≤ x i := zero_le_one.trans hi'
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, pow_succ]
    calc
      _ ≤ (1 + x i / T) * (2 ^ S.card * (1 + (∏ j ∈ S, x j) / T)) :=
        mul_le_mul_of_nonneg_left (ih hs) (by positivity)
      _ = 2 ^ S.card * ((1 + x i / T) * (1 + (∏ j ∈ S, x j) / T)) := by ring
      _ ≤ 2 ^ S.card * (2 * (1 + (x i * ∏ j ∈ S, x j) / T)) :=
        mul_le_mul_of_nonneg_left (two_hash_factors hi' (one_le_prod₀ hs) ht) (by positivity)
      _ = _ := by ring

theorem product_both_free (S : Finset I) {a k u f : I → ℝ} {B : ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i)
    (hu : ∀ i ∈ S, 0 ≤ u i) (hf : ∀ i ∈ S, 0 ≤ f i)
    (hb : ∀ i ∈ S, a i ≤ B * k i * √(u i * f i)) :
    (∏ i ∈ S, a i) ≤ B ^ S.card * (∏ i ∈ S, k i) *
      √((∏ i ∈ S, u i) * (∏ i ∈ S, f i)) := by
  refine (prod_le_prod₀ ha hb).trans_eq ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_const,
    ← Real.sqrt_prod S (fun i hi ↦ mul_nonneg (hu i hi) (hf i hi)), prod_mul_distrib]

theorem product_old_fixed (S : Finset I) {a k f : I → ℝ} {B : ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) (hf : ∀ i ∈ S, 0 ≤ f i)
    (hb : ∀ i ∈ S, a i ≤ B * k i * √(f i)) :
    (∏ i ∈ S, a i) ≤ B ^ S.card * (∏ i ∈ S, k i) * √(∏ i ∈ S, f i) := by
  refine (prod_le_prod₀ ha hb).trans_eq ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, Real.sqrt_prod S hf]

theorem product_new_fixed (S : Finset I) {a k u : I → ℝ} {P T : ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) (hk : ∀ i ∈ S, 0 ≤ k i) (hu : ∀ i ∈ S, 1 ≤ u i)
    (hp : 0 ≤ P) (ht : 1 ≤ T)
    (hb : ∀ i ∈ S, a i ≤ P * k i * (1 + √(u i) / T)) :
    (∏ i ∈ S, a i) ≤ (2*P) ^ S.card * (∏ i ∈ S, k i) * (1 + √(∏ i ∈ S, u i) / T) := by
  refine (prod_le_prod₀ ha hb).trans ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_const]
  have h := hash_product S (x := fun i ↦ √(u i))
    (fun i hi ↦ Real.one_le_sqrt.mpr (hu i hi)) ht
  rw [← Real.sqrt_prod S (fun i hi ↦ zero_le_one.trans (hu i hi))] at h
  refine (mul_le_mul_of_nonneg_left h
    (mul_nonneg (pow_nonneg hp _) (prod_nonneg hk))).trans_eq ?_
  rw [mul_pow]
  ring

theorem product_both_fixed (S : Finset I) {a k : I → ℝ} {P : ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, a i ≤ P * k i) :
    (∏ i ∈ S, a i) ≤ P ^ S.card * ∏ i ∈ S, k i := by
  refine (prod_le_prod₀ ha hb).trans_eq ?_
  rw [prod_mul_distrib, prod_const]

/-- The four bounds of table (*), with U and VW₀/W expressed by the products
of the older free-string counts and of the later free radices. -/
theorem product_table (S : Finset I) {a b c e k u f : I → ℝ} {B P T U V W W₀ : ℝ}
    (hk : ∀ i ∈ S, 0 ≤ k i) (hu : ∀ i ∈ S, 1 ≤ u i) (hf : ∀ i ∈ S, 0 ≤ f i)
    (hp : 0 ≤ P) (ht : 1 ≤ T)
    (hU : (∏ i ∈ S, u i) = U) (hF : (∏ i ∈ S, f i) = V * W₀ / W)
    (ha : ∀ i ∈ S, a i ∈ Set.Icc (0 : ℝ) (B * k i * √(u i * f i)))
    (hb : ∀ i ∈ S, b i ∈ Set.Icc (0 : ℝ) (B * k i * √(f i)))
    (hc : ∀ i ∈ S, c i ∈ Set.Icc (0 : ℝ) (P * k i * (1 + √(u i) / T)))
    (he : ∀ i ∈ S, e i ∈ Set.Icc (0 : ℝ) (P * k i)) :
    (∏ i ∈ S, a i) ≤ B ^ S.card * (∏ i ∈ S, k i) * √(U * V * W₀ / W) ∧
    (∏ i ∈ S, b i) ≤ B ^ S.card * (∏ i ∈ S, k i) * √(V * W₀ / W) ∧
    (∏ i ∈ S, c i) ≤ (2*P) ^ S.card * (∏ i ∈ S, k i) * (1 + √U / T) ∧
    (∏ i ∈ S, e i) ≤ P ^ S.card * ∏ i ∈ S, k i := by
  have h₁ := product_both_free S (fun i hi ↦ (ha i hi).1)
    (fun i hi ↦ zero_le_one.trans (hu i hi)) hf (fun i hi ↦ (ha i hi).2)
  have h₂ := product_old_fixed S (fun i hi ↦ (hb i hi).1) hf (fun i hi ↦ (hb i hi).2)
  have h₃ := product_new_fixed S (fun i hi ↦ (hc i hi).1) hk hu hp ht (fun i hi ↦ (hc i hi).2)
  rw [hU, hF, ← mul_div_assoc, ← mul_assoc U] at h₁
  rw [hF] at h₂
  rw [hU] at h₃
  exact ⟨h₁, h₂, h₃, product_both_fixed S (fun i hi ↦ (he i hi).1) (fun i hi ↦ (he i hi).2)⟩

end Erdos66.Remote
