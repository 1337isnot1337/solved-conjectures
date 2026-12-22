import Conjectures.YanPengCoreScale
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {r q n : ℕ}

theorem small_positive {f : ℝ → ℝ} {b : ℝ} (hc : Continuous f) (h : f 0 < b) :
    ∃ d : ℝ, 0 < d ∧ f d < b := by
  obtain ⟨δ,hδ,hlt⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=0))
    (b - f 0) (by linarith)
  obtain ⟨d,hd,he⟩ := exists_between hδ
  have m := hlt (x:=d) (by rwa [Real.dist_eq,sub_zero,abs_of_pos hd])
  rw [Real.dist_eq,abs_lt] at m
  exact ⟨d,hd,by linarith [m.2]⟩

theorem gap_loss (hr : 3 ≤ r) (hq : 2*r ≤ q) :
    ∃ δ : ℝ, 0 < δ ∧ 4/((K r:ℝ)*q) + ((q-2).choose (r-1):ℝ)*(1/(q:ℝ)+δ)^(r-1) <
      r*level r q - δ := by
  let f (x : ℝ) := 4/((K r:ℝ)*q) + ((q-2).choose (r-1):ℝ)*(1/(q:ℝ)+x)^(r-1) + x
  have cont : Continuous f := by
    exact (continuous_const.add (continuous_const.mul
      ((continuous_const.add continuous_id').pow _))).add continuous_id'
  obtain ⟨δ,hδ,h⟩ := small_positive cont (b:=r*level r q)
    (by simpa only [f,add_zero] using gap_level hr hq)
  exact ⟨δ,hδ,lt_sub_iff_add_lt.mpr h⟩

theorem small_class_loss (hr : 3 ≤ r) (hq : 2*r ≤ q)
    (hn : space r (q+1) * 2^(r-3) * (K r * q) ≤ n) (hp : 0 < n)
    {a : ℕ} (ha : (a:ℝ) ≤ (n:ℝ)/((K r:ℝ)*q)) :
    ((a*n^(r-2) + n*(space r (q+1)*(n+1)^(r-3)) : ℕ):ℝ) ≤
      2/((K r:ℝ)*q) * (n:ℝ)^(r-1) := by
  have sq : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have bk : 0 < (K r:ℝ) := by exact_mod_cast K_pos r
  have h : n*(space r (q+1)*(n+1)^(r-3)) * (K r*q) ≤ n^(r-1) := by
    calc
      _ ≤ n*(space r (q+1)*(2*n)^(r-3)) * (K r*q) := by gcongr; omega
      _ = space r (q+1)*2^(r-3)*(K r*q)*n^(r-2) := by
        rw [mul_pow,show r-2 = r-3+1 by omega,pow_succ]
        ring
      _ ≤ n*n^(r-2) := Nat.mul_le_mul_right _ hn
      _ = _ := by rw [← pow_succ',show r-2+1 = r-1 by omega]
  have h' : ((n*(space r (q+1)*(n+1)^(r-3)):ℕ):ℝ) * ((K r:ℝ)*q) ≤ (n:ℝ)^(r-1) := by
    exact_mod_cast h
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  have m := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp ha)
    (show 0 ≤ (n:ℝ)^(r-2) by positivity)
  rw [← pow_succ',show r-2+1 = r-1 by omega] at m
  linarith

end
end YanPengSparsePerfection.Turan
