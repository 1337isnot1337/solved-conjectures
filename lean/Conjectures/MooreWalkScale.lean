import Conjectures.MooreWalkResult

/-! Quantifiers for the small-error sequence in the spectral argument. -/

namespace MooreGap.Walk
open Filter Finset SimpleGraph Real
open scoped Topology

def Excludes (k : ℕ) : Prop :=
  ∀ (d : ℕ → ℕ) (V : ℕ → Type) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    [∀ n, Nonempty (V n)] (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj],
    (∀ n, Data (G n) (d n) k) → Tendsto d atTop atTop →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |(Fintype.card (V n):ℝ) - M (d n) k| ≤ (d n:ℝ)^ε) →
    (∀ᶠ n in atTop, (d n - 1)^(k-1) + 1 ≤ Fintype.card (V n)) → False

def Assert (k d : ℕ) (η : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    ((∀ v, d ≤ G.degree v) → ↑(2*k+1:ℕ) ≤ G.egirth →
      (M d k:ℝ) + (d:ℝ)^η ≤ Fintype.card V) ∧
    ((∀ v, G.degree v ≤ d) → G.ediam ≤ ↑k →
      (Fintype.card V:ℝ) + (d:ℝ)^η ≤ M d k)

noncomputable def exponent (n : ℕ) : ℝ := (1/2)*(1/((n:ℝ)+1))

theorem exponent_pos (n : ℕ) : 0 < exponent n := by unfold exponent; positivity

theorem exponent_lim : Tendsto exponent atTop (𝓝 0) := by
  unfold exponent
  simpa only [mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/2)

theorem power_small {d : ℕ} (hd : 9 ≤ d) (n : ℕ) : (d:ℝ)^exponent n ≤ (↑(d-2:ℕ):ℝ) := by
  have big : (9:ℝ) ≤ d := by exact_mod_cast hd
  have le : exponent n ≤ 1/2 := mul_le_of_le_one_right (by norm_num)
    ((div_le_one (by positivity)).mpr (by simp))
  rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  refine (rpow_le_rpow_of_exponent_le (by linarith) le).trans ?_
  rw [← sqrt_eq_rpow]
  apply (sqrt_le_iff).mpr
  constructor <;> nlinarith

theorem size_of_gap {d k s : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k)
    (near : M d k < s + (d-2)) : (d-1)^(k-1) + 1 ≤ s := by
  have term := single_le_sum (f:=fun i => (d-1)^i) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (show k-1 < k by omega))
  have big := Nat.mul_le_mul_left d term
  have one : 1 ≤ (d-1)^(k-1) := Nat.one_le_pow _ _ (by omega)
  have extra := Nat.mul_le_mul_left (d-1) one
  rw [mul_one,Nat.sub_mul,one_mul] at extra
  unfold M at near
  omega

end MooreGap.Walk
