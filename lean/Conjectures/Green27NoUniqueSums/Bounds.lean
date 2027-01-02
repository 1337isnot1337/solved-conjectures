import Conjectures.Green27NoUniqueSums.Basic
import Conjectures.Green27NoUniqueSums.DetCore
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The bound `p ≤ 4 ^ (n - 1)` (Section 1)

`prime_le_four_pow`: an inclusion-minimal admissible subset of `ZMod p` with `n` elements has
`p ≤ 4 ^ (n - 1)`, which gives the bound `p ≤ 4 ^ n` used in the written proof.  The file also
contains helper lemmas shared with the rectangle fact (`Rectangle.lean`) and the determinant test
(`DetTest.lean`).
-/

open Finset Matrix

namespace Green27NoUniqueSums

section Helpers

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

omit [AddCommGroup G] in
theorem sum_cnt_eq_zsum {R : Type*} [CommRing R] (s : Finset G) (z : G → R) (q : Sym2 G)
    (hq : q ∈ s.sym2) : ∑ x ∈ s, (cnt q x : R) * z x = zsum z q := by
  obtain ⟨a, b, rfl⟩ := sym2_exists_mk q
  rw [mk_mem_sym2_iff] at hq
  rw [sum_cnt_mul s z a b hq.1 hq.2, zsum_mk]

omit [DecidableEq G] in
theorem zsum_id (q : Sym2 G) : zsum (fun x => x) q = pairSum q := by
  obtain ⟨a, b, rfl⟩ := sym2_exists_mk q
  rfl

omit [AddCommGroup G] in
/-- The sum over `s.erase a` equals the sum over `s` when the summand vanishes at `a`. -/
theorem sum_erase_of_zero {R : Type*} [AddCommMonoid R] (s : Finset G) (f : G → R) (a : G)
    (h : f a = 0) : ∑ x ∈ s.erase a, f x = ∑ x ∈ s, f x :=
  Finset.sum_erase s h

end Helpers

theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  rw [sq (∑ i ∈ s, f i), sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum hf hi) (hf i hi)

/-! ### `p ≤ 4 ^ n` -/

/-- **Section 1.**  If `A ⊆ ZMod p` is an inclusion-minimal admissible set with `n` elements,
then `p ≤ 4 ^ (n - 1)`. -/
theorem prime_le_four_pow {p : ℕ} [hp : Fact p.Prime] {A : Finset (ZMod p)}
    (hA : IsMinimalAdmissible A) : p ≤ 4 ^ (A.card - 1) := by
  classical
  obtain ⟨A, hA, h0, hc⟩ := hA.exists_translate_zero
  rw [← hc]
  obtain ⟨R⟩ := exists_rowSystem hA.1
  let κ := {a // a ∈ A.erase 0}
  let ι := {q // q ∈ A.sym2}
  let M : Matrix ι κ ℤ := fun q a => cnt q.1 a.1 - cnt (R.μ q.1) a.1
  -- the row identity for a function vanishing at `0`
  have rowsum : ∀ {S : Type} [CommRing S] (z : ZMod p → S), z 0 = 0 → ∀ q : ι,
      ∑ a : κ, ((M q a : ℤ) : S) * z a.1 = zsum z q.1 - zsum z (R.μ q.1) := by
    intro S _ z hz q
    have h1 : ∑ a : κ, ((M q a : ℤ) : S) * z a.1 =
        ∑ a ∈ A.erase 0, ((cnt q.1 a : S) - cnt (R.μ q.1) a) * z a := by
      rw [← sum_coe_sort (A.erase 0)]
      refine sum_congr rfl fun a _ => ?_
      simp [M]
    rw [h1, sum_erase_of_zero _ _ _ (by simp [hz]), ← sum_cnt_eq_zsum A z _ q.2,
      ← sum_cnt_eq_zsum A z _ (R.mapsTo _ q.2), ← sum_sub_distrib]
    simp only [sub_mul]
  have hQ : ∀ x : κ → ℚ, (M.map (Int.cast : ℤ → ℚ)) *ᵥ x = 0 → x = 0 := by
    intro x hx
    let z : ZMod p → ℚ := fun y => if h : y ∈ A.erase 0 then x ⟨y, h⟩ else 0
    have hz0 : z 0 = 0 := by simp [z]
    have hzx : ∀ a : κ, z a.1 = x a := fun a => by simp only [z, a.2, dite_true]; rfl
    have hrow : ∀ q ∈ A.sym2, zsum z (R.μ q) = zsum z q := by
      intro q hq
      have := congrFun hx ⟨q, hq⟩
      have h2 := rowsum z hz0 ⟨q, hq⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at this
      simp_rw [hzx] at h2
      rw [this] at h2
      exact (sub_eq_zero.1 h2.symm).symm
    have hconst := rigidity hA R z hrow
    funext a
    rw [← hzx a, Pi.zero_apply, hconst a.1 (mem_of_mem_erase a.2) 0 h0, hz0]
  obtain ⟨a0, ha0, ha0ne⟩ := hA.1.exists_ne 0
  let v : κ → ZMod p := fun a => a.1
  have hv0 : v ≠ 0 := by
    intro h
    have := congrFun h ⟨a0, mem_erase.2 ⟨ha0ne, ha0⟩⟩
    exact ha0ne this
  have hv : (M.map (Int.cast : ℤ → ZMod p)) *ᵥ v = 0 := by
    funext q
    have h2 := rowsum (fun y => y) rfl q
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    rw [h2, zsum_id, zsum_id, R.sum_eq _ q.2, sub_self]
  have hB : ∀ q, ∑ a, ((M q a : ℝ) / (fun _ => (1 : ℝ)) a) ^ 2 ≤ 16 := by
    intro q
    simp only [div_one]
    have hsum : ∑ a ∈ A.erase 0, ((cnt q.1 a : ℝ) + cnt (R.μ q.1) a) ≤ 4 := by
      rw [sum_add_distrib]
      have h1 : ∑ a ∈ A.erase 0, (cnt q.1 a : ℝ) ≤ 2 := by
        exact_mod_cast sum_cnt_le_two q.1 (A.erase 0)
      have h2 : ∑ a ∈ A.erase 0, (cnt (R.μ q.1) a : ℝ) ≤ 2 := by
        exact_mod_cast sum_cnt_le_two (R.μ q.1) (A.erase 0)
      linarith
    calc ∑ a : κ, ((M q a : ℤ) : ℝ) ^ 2
        = ∑ a ∈ A.erase 0, ((cnt q.1 a : ℝ) - cnt (R.μ q.1) a) ^ 2 := by
          rw [← sum_coe_sort (A.erase 0)]
          refine sum_congr rfl fun a _ => ?_
          simp [M]
      _ ≤ ∑ a ∈ A.erase 0, ((cnt q.1 a : ℝ) + cnt (R.μ q.1) a) ^ 2 := by
          refine sum_le_sum fun a _ => ?_
          have h1 : (0 : ℝ) ≤ cnt q.1 a := by exact_mod_cast cnt_nonneg _ _
          have h2 : (0 : ℝ) ≤ cnt (R.μ q.1) a := by exact_mod_cast cnt_nonneg _ _
          nlinarith
      _ ≤ (∑ a ∈ A.erase 0, ((cnt q.1 a : ℝ) + cnt (R.μ q.1) a)) ^ 2 := by
          refine sum_sq_le_sq_sum _ _ fun a _ => ?_
          have h1 : (0 : ℝ) ≤ cnt q.1 a := by exact_mod_cast cnt_nonneg _ _
          have h2 : (0 : ℝ) ≤ cnt (R.μ q.1) a := by exact_mod_cast cnt_nonneg _ _
          linarith
      _ ≤ 4 ^ 2 := by
          refine pow_le_pow_left₀ (sum_nonneg fun a _ => ?_) hsum 2
          have h1 : (0 : ℝ) ≤ cnt q.1 a := by exact_mod_cast cnt_nonneg _ _
          have h2 : (0 : ℝ) ≤ cnt (R.μ q.1) a := by exact_mod_cast cnt_nonneg _ _
          linarith
      _ = 16 := by norm_num
  have key := prime_sq_le M p hQ v hv0 hv (fun _ => 1) (fun _ => one_pos) 16 hB
  simp only [prod_const_one, one_pow, mul_one] at key
  have hcardκ : Fintype.card κ = A.card - 1 := by
    rw [Fintype.card_coe, card_erase_of_mem h0]
  rw [hcardκ] at key
  have key2 : (p : ℝ) ^ 2 ≤ ((4 : ℝ) ^ (A.card - 1)) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num; exact key
  have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 key2
  exact_mod_cast this

end Green27NoUniqueSums
