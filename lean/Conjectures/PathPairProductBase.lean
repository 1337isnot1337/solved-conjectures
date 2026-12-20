import Conjectures.PathPairProductRound

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W : Type} {G H : SimpleGraph V} {x y a c : I → V}

open Filter Real
variable {n m Q d : ℕ} {P σ : ℝ}

theorem narrow_product (pos : 0 < σ) (small : σ ≤ 1/100)
    (big : 4 ≤ σ*Q) (cap : (Q:ℝ) ≤ σ/2*d) (hp : (Q:ℝ)^d ≤ P*Q) (top : P ≤ (Q:ℝ)^d) :
    ∃ (m : ℕ) (q : Fin d → ℕ), 0 < m ∧ (∀ k, m ≤ q k ∧ q k ≤ Q) ∧
      (1-σ)*Q ≤ (m:ℝ) ∧ P ≤ Fintype.card (Word q) ∧
      (Fintype.card (Word q):ℝ) ≤ P*(1+σ) := by
  let m := ⌈(1-σ)*(Q:ℝ)⌉₊
  have q : (0:ℝ) < Q := pos_of_mul_pos_right (by linarith : 0 < σ*Q) pos.le
  have l : (1-σ)*Q ≤ (m:ℝ) := Nat.le_ceil _
  have u : (m:ℝ) < (1-σ)*Q + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by linarith) q.le)
  have p : 0 < (m:ℝ) := lt_of_lt_of_le (mul_pos (by linarith) q) l
  have s : 1 ≤ σ*m := by
    have half : (Q:ℝ)/2 ≤ m := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left half pos.le,big]
  have le : (m:ℝ) ≤ Q := by linarith
  have shrink : (1+σ/2)*m ≤ (Q:ℝ) := by
    linarith only [u,big,mul_le_mul_of_nonneg_left le pos.le]
  have gain : (Q:ℝ) ≤ (1+σ/2)^d :=
    le_trans (by linarith : (Q:ℝ) ≤ 1 + d*(σ/2)) (one_add_mul_le_pow (by linarith) _)
  have lower : (m:ℝ)^d ≤ P := by
    refine le_of_mul_le_mul_right ?_ q
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right gain (by positivity : 0 ≤ (m:ℝ)^d)).trans
      ((mul_pow _ _ _).ge.trans ((pow_le_pow_left₀ (by positivity) shrink d).trans hp))
  obtain ⟨r,h,lo,hi⟩ := prod_range (by exact_mod_cast p) (by exact_mod_cast le) s lower top
  exact ⟨m,r,by exact_mod_cast p,h,l,lo,hi⟩

theorem power_bracket (p : 1 < P) (q : 1 < (Q:ℝ)) :
    ∃ d : ℕ, 0 < d ∧ P ≤ (Q:ℝ)^d ∧ (Q:ℝ)^d ≤ P*Q ∧
      log P / log Q ≤ d ∧ (d:ℝ) ≤ log P / log Q + 1 := by
  let d := ⌈log P / log Q⌉₊
  have x := log_pos p
  have y := log_pos q
  have u : 0 < P := by linarith
  have v : (0:ℝ) < Q := by linarith
  have l : log P / log Q ≤ d := Nat.le_ceil _
  have h : (d:ℝ) ≤ log P / log Q + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have ld : 0 < (d:ℝ) := lt_of_lt_of_le (by positivity) l
  refine ⟨d,by exact_mod_cast ld,?_,?_,l,h⟩
  · rw [← log_le_log_iff u (by positivity),log_pow]
    exact (div_le_iff₀ y).mp l
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_mul u.ne' v.ne']
  linarith only [(le_div_iff₀ y).mp (show (d:ℝ)-1 ≤ log P / log Q by linarith)]

end
end PathPair
