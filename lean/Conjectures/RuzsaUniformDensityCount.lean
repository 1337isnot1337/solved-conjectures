import Conjectures.RuzsaUniformDensityPatterns
import Mathlib.Algebra.Order.BigOperators.Expect

/-! A uniform progression bound, with no primality condition on the order. -/

noncomputable section
namespace Conjectures.Ruzsa
open Finset
open scoped BigOperators

variable {I : Type*} [Fintype I] {N : ℕ} [NeZero N]

/-- Each possible step is determined by its nearest lift index and the
integer residual. The factor L+1 is harmless for a fixed family. -/
theorem stepCount {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L)
    (S : Finset (ZMod N))
    (hs : ∀ d ∈ S, ∃ k : ℤ, (M : ℝ) * |L * (d.val / (N : ℝ)) - k| < 1) :
    (S.card : ℝ) ≤ (L + 1 : ℝ) * (2 * N / M + 3) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hm0 : (0 : ℝ) < M := by positivity
  let R : ℕ := ⌈(N : ℝ) / M⌉₊
  choose! k hk using hs
  let r (d : ZMod N) : ℤ := L * (d.val : ℤ) - k d * N
  let box := Icc (0 : ℤ) (L : ℤ) ×ˢ Icc (-(R : ℤ)) R
  have hc : S.card ≤ box.card := by
    apply card_le_card_of_injOn (fun d => (k d, r d))
    · intro d hd
      have e := hk d hd
      have h := (le_mul_of_one_le_left (abs_nonneg _) hm).trans_lt e
      have hlo : 0 ≤ (L : ℝ) * (d.val / (N : ℝ)) := by positivity
      have hhi := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) L)
        ((div_lt_one hn).mpr (by exact_mod_cast d.val_lt : (d.val : ℝ) < N)).le
      obtain ⟨h₁,h₂⟩ := abs_lt.mp h
      have hk₁ : (-1 : ℤ) < k d := by exact_mod_cast (show (-1 : ℝ) < k d by linarith)
      have hk₂ : k d < (L : ℤ) + 1 := by exact_mod_cast (show (k d : ℝ) < L + 1 by linarith)
      have hr : |(r d : ℝ)| < (N : ℝ) / M := by
        have eq : (r d : ℝ) = (N : ℝ) * (L * (d.val / (N : ℝ)) - k d) := by
          simp only [r, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
          field_simp
        rw [eq, abs_mul, abs_of_pos hn, lt_div_iff₀ hm0]
        nlinarith only [mul_lt_mul_of_pos_left e hn]
      have hr' : |r d| < (R : ℤ) := by
        exact_mod_cast (hr.trans_le (Nat.le_ceil _))
      rw [abs_lt] at hr'
      simp only [box, mem_coe, mem_product, mem_Icc]
      omega
    · intro d _ d' _ he
      obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
      dsimp [r] at he₂
      rw [he₁] at he₂
      have hd := mul_left_cancel₀ (by omega : (L : ℤ) ≠ 0) (sub_left_inj.mp he₂)
      exact ZMod.val_injective N (by exact_mod_cast hd)
  have eq : box.card = (L+1) * (2*R+1) := by
    unfold box
    rw [card_product, Int.card_Icc, Int.card_Icc]
    congr 1; omega
  rw [eq] at hc
  refine le_trans (Nat.cast_le.mpr hc) ?_
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr : (R : ℝ) < (N : ℝ) / M + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [mul_div_assoc]
  linarith

def ind (A : Finset (ZMod N)) (x : ZMod N) : ℝ := if x ∈ A then 1 else 0

/-- Both starting point and step range over the entire group. -/
def patternDensity (a : I → ℤ) (A : Finset (ZMod N)) : ℝ :=
  𝔼 d : ZMod N, 𝔼 n : ZMod N, ∏ i, ind A (n + a i * d)

theorem patternBound {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L)
    (a : I → ℤ) (A : Finset (ZMod N))
    (hp : ∀ n d : ZMod N, (∀ i, n + a i * d ∈ A) →
      ∃ k : ℤ, (M : ℝ) * |L * (d.val / (N : ℝ)) - k| < 1) :
    patternDensity a A ≤ (L+1 : ℝ) * (2 / M + 3 / N) := by
  classical
  let S := univ.filter fun d : ZMod N => ∃ n : ZMod N, ∀ i, n + a i * d ∈ A
  have hs := stepCount hM hL S (by
    intro d hd
    obtain ⟨n,hn⟩ := (mem_filter.mp hd).2
    exact hp n d hn)
  have h : patternDensity a A ≤ 𝔼 d, ind S d := by
    apply expect_le_expect
    intro d _
    apply expect_le univ_nonempty
    intro n _
    by_cases he : ∀ i, n + a i * d ∈ A
    · have hd : d ∈ S := mem_filter.mpr ⟨mem_univ _, n, he⟩
      simp [ind, he, hd]
    · push Not at he
      obtain ⟨i,hi⟩ := he
      rw [prod_eq_zero (mem_univ i) (by simp [ind, hi])]
      unfold ind; split <;> norm_num
  refine h.trans ?_
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos _))]
  simp only [ind, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  refine hs.trans_eq ?_
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hm : (M : ℝ) ≠ 0 := by positivity
  field_simp

end Conjectures.Ruzsa
