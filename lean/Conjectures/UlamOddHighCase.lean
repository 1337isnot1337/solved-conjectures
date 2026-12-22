import Conjectures.UlamOddHighMerge

/-! The high vertex-degree case of the odd-uniformity reduction. The estimate holds for every smaller positive choice of the final constant. -/

namespace Ulam.Odd
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real High

theorem high {d : ℕ} (hd : 2 ≤ d) (align : Align.Lemma d) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {A B : System (Fin n)} {m : ℕ} {t x : ℝ},
      Uniform (arity d) A → Uniform (arity d) B → A.card = m → B.card = m →
      0 < m → t = scale d n m → Middle d n t → 0 < x → x ≤ c →
      0 ∉ sizes B (arity d) ⌈x*t*log n/denom d n t⌉₊ →
      (∀ i, (degree A i:ℝ)*t^(2*d) ≤ 4*(arity d:ℝ)*m*(log n)^2) →
      (∃ i, m*(log n)^(d+2)/t < degree B i) →
      Hit A B ⌈x*t*log n/denom d n t⌉₊ := by
  let C := max 16 (max ((arity d:ℝ)^(d+1)) (rowPrice d*((d:ℝ)+1)))
  have top : (arity d:ℝ)^(d+1) ≤ C := le_max_of_le_right (le_max_left _ _)
  have cost : rowPrice d*((d:ℝ)+1) ≤ C := le_max_of_le_right (le_max_right _ _)
  obtain ⟨c,pc,one,budget⟩ := quota hd align (show 16 ≤ C from le_max_left _ _)
  refine ⟨c,pc,one,?_⟩
  filter_upwards [levels hd,budget] with n valid pay
  intro A B m t x a b left right hm et mid px cx _zero cap big
  have s := valid mid
  have pt := s.pt
  have pl := s.pl
  have pd := zero_lt_one.trans_le (denom_one d n t)
  have mass : (n:ℝ)^d*t^(d+1) = A.card := by rw [et,left,scale_pow s.pos]
  have low : ⌈x*t*log n/denom d n t⌉₊ ≤ Align.height n t := by
    apply Nat.ceil_mono
    rw [mul_assoc]
    exact (div_le_self (by positivity) (denom_one d n t)).trans
      (mul_le_of_le_one_left (by positivity) (cx.trans one))
  rw [← left] at hm cap big
  exact finish s a b hm (left.trans right.symm) mass (Nat.ceil_pos.mpr (by positivity))
    low cap big top cost (pay mid px cx)

end
end Ulam.Odd
