import Conjectures.UlamMomentPower
import Conjectures.UlamMomentGrowth

namespace Ulam.Moment
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n r K : ℕ} {U V W β D : ℝ}

open Many
variable {k m : ℕ} {ρ η C : ℝ}

/-- Number of edges requested at a row of density ρ. -/
def demand (k n m : ℕ) (η ρ : ℝ) : ℕ := ⌈η*ρ*log n/Many.W k n m⌉₊

theorem demand_bound (pl : 1 ≤ log n) (pe : 0 < η) (ue : η ≤ 1)
    (p : 0 < ρ) (d : ρ ≤ 12) (pw : 1 ≤ Many.W k n m)
    (eq : r = demand k n m η ρ) :
    (r:ℝ) ≤ 20*log n ∧ (r = 1 ∨ (r:ℝ) ≤ 2*η*ρ*log n/Many.W k n m) := by
  have l : 0 < log n := by linarith
  have w : 0 < Many.W k n m := by linarith
  have h : 0 < η*ρ*log n/Many.W k n m := by positivity
  have a : (r:ℝ) < η*ρ*log n/Many.W k n m+1 := by
    rw [eq,demand]
    exact Nat.ceil_lt_add_one h.le
  have rb : (r:ℝ) ≤ 20*log n := by
    have b : η*ρ*log n/Many.W k n m ≤ 1*12*log n :=
      (div_le_self (by positivity) pw).trans (by gcongr)
    linarith
  refine ⟨rb,?_⟩
  by_cases one : r = 1
  · exact Or.inl one
  have pr : 0 < r := by rw [eq,demand]; exact Nat.ceil_pos.mpr h
  have t : 2 ≤ (r:ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
  right
  rw [show 2*η*ρ*log n/Many.W k n m = 2*(η*ρ*log n/Many.W k n m) by ring]
  linarith only [a,t]

theorem demand_cost (hk : 4 ≤ k) (win : Window k n m)
    (hm : 0 < m) (hn : 1 < (n:ℝ)) (pl : 1 ≤ log n)
    (hc : 0 < C) (pe : 0 < η) (ue : η ≤ 1) (he : 24*η*(3+2*C) ≤ a k/5)
    (low : c/log n ≤ ρ) (high : ρ ≤ 12) (pos : 0 ≤ U)
    (upper : U ≤ C/(ρ*μ k n m))
    (small : (2+1000000*C)*(log n)^(2*k+1) ≤ (n:ℝ)^(a k/5))
    (eq : r = demand k n m η ρ) :
    (2+(r:ℝ)*U)^r ≤ (n:ℝ)^(a k/5) := by
  have l : 0 < log n := by linarith
  have pn : 0 < (n:ℝ) := by linarith
  obtain ⟨ml,mh⟩ := win.alignment hk hn pl hm
  have p := (div_pos c_pos l).trans_le low
  rcases (demand_bound pl pe ue p high (win.weight hk hn pl hm) eq).2 with one|many
  · exact singleton_control _ one pl hc ml low upper small
  have pm : 0 < μ k n m := lt_of_lt_of_le (by positivity) ml
  rw [← log_le_log_iff (by positivity) (by positivity), log_rpow pn]
  exact (copies_price pl pm mh p high hc.le pe ue pos upper many).trans
    (mul_le_mul_of_nonneg_right he l.le)

end
end Ulam.Moment
