import Conjectures.PathPairScale
import Conjectures.PathPairCosts

/-! For fixed degree and loss tolerances, use a growing auxiliary power u
of the degree scale. The list length will be about D/u¹² and the group
size about u⁸. -/

namespace PathPair.Tuning
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

open Real
variable {n b r Q J d m W : ℕ} {u σ δ t κ : ℝ}

structure Scale (n : ℕ) (u σ δ t κ : ℝ) : Prop where
  pos : 0 < n
  slack : 0 < σ
  small : σ ≤ 1/100
  loss : 0 < δ
  unit : δ ≤ 1
  live : 0 < t*κ
  large : 100 ≤ u
  width : 100 ≤ σ*u
  cut : 100 ≤ δ*u
  budget : 100 ≤ Price.ν δ*δ*u
  low : u^40 ≤ D n
  high : D n ≤ (n:ℝ)^(1/2:ℝ)
  bits : log n ≤ D n*u^8
  radix : D n ^ (1-5*σ/4) = D n/u^10
  rare : 10*D n*exp (-(t*κ)*u) ≤ δ

structure Counts (n b r J Q : ℕ) (u σ : ℝ) : Prop where
  group : u^8 ≤ b
  top : (b:ℝ) ≤ 2*u^8
  list : D n ≤ r*u^12
  bound : r*u^12 ≤ 2*D n
  cutoff : σ*D n ≤ J
  ceil : (J:ℝ) ≤ σ*D n+1
  lower : (1+10*σ)*D n ≤ 2*b*(Q:ℝ)
  upper : 2*b*(Q:ℝ) ≤ (1+10*σ)*D n+2*b

structure Net (n b Q d m W : ℕ) (σ : ℝ) : Prop where
  mult : 0 < m
  min : (1-σ)*Q ≤ (m:ℝ)
  height : (d:ℝ) ≤ (1+2*σ)*D n
  size : (1+3*σ)*n ≤ 2*(b:ℝ)^2*W
  cap : 2*(b:ℝ)^2*W ≤ (1+3*σ)*(1+σ)*n

theorem Scale.one (h : Scale n u σ δ t κ) : 1 ≤ u := by linarith [h.large]
theorem Scale.pu (h : Scale n u σ δ t κ) : 0 < u := zero_lt_one.trans_le h.one

theorem Scale.pow (h : Scale n u σ δ t κ) {i : ℕ} (hi : i ≤ 40) : u^i ≤ D n :=
  (pow_le_pow_right₀ h.one hi).trans h.low

theorem Scale.pD (h : Scale n u σ δ t κ) : 0 < D n :=
  lt_of_lt_of_le (pow_pos h.pu _) h.low

theorem Scale.leD (h : Scale n u σ δ t κ) : u ≤ D n := by simpa using h.pow (i:=1) (by decide)

end
end PathPair.Tuning
