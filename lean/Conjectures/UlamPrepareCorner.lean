import Conjectures.UlamPreparePartners

namespace Ulam.Moment
open Finset Function Filter Real Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k K : ℕ} {S T : Finset (Fin 3 → Fin n)} {Q : System (Fin n)}
    {z d : ℝ} {x y w : Fin n}

theorem capped_corners (hn : 0 < n) (hm : 0 < m) (tr : Triple Q)
    (room : 512 ≤ (n:ℝ)^(2*b k))
    (cap : ∀ x, (degree Q x:ℝ) ≤ 4*(n:ℝ)^2*p n m*(n:ℝ)^b k) :
    8*(Q.filter (corner Q (B n m*(n:ℝ)^(2*b k)))).card ≤ m := by
  let z := B n m*(n:ℝ)^(2*b k)
  have l : ((Q.filter (corner Q z)).card:ℝ) ≤
      ∑ x, ((heavyAt Q z x).card:ℝ)^2 := by exact_mod_cast count_corners Q z
  have q := l.trans (sum_le_sum (fun x _ =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) (heavyAt_bound hn hm tr cap x) 2))
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at q
  have pn : 0 < (n:ℝ) := by positivity
  have s : (8:ℝ)*((Q.filter (corner Q z)).card:ℝ) ≤ m := by
    refine (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 8)).trans ?_
    rw [mul_pow,mul_pow,← rpow_mul_natCast pn.le,
      show -b k*((2:ℕ):ℝ) = -(2*b k) by push_cast; ring,rpow_neg pn.le]
    calc
      _ = 512*((n:ℝ)*(B n m)^2)/(n:ℝ)^(2*b k) := by ring
      _ ≤ _ := by
        rw [B_eq hn,div_le_iff₀ (by positivity),mul_comm 512]
        exact mul_le_mul_of_nonneg_left room (Nat.cast_nonneg _)
  exact_mod_cast s

theorem eventually_corners (hk : 4 ≤ k) : ∀ᶠ n : ℕ in atTop, 512 ≤ (n:ℝ)^(2*b k) := by
  have bp := (coefficient hk).2.2
  exact ((tendsto_rpow_atTop (show 0 < 2*b k by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 512)

end
end Ulam.Moment
