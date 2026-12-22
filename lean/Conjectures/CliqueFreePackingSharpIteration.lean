import Conjectures.CliqueFreePackingIteration

/-! Sharp triangle-free packing. Accumulate the one-round inequalities
along a surviving resource. K is the first excluded counter, Z is the
square of the load margin, and U is the gain on a grouped endpoint. -/

namespace CliqueFreePacking.Sharp
open Finset Real
noncomputable section

structure Rates where
  R : ℝ
  R₀ : ℝ
  K : ℝ
  Z : ℝ
  U : ℝ
  α : ℝ
  θ : ℝ
  β : ℝ
  E : ℝ
  variance : ℝ
  exposure : ℝ

structure Rates.Valid (a : Rates) : Prop where
  load : 0 < a.R
  start : a.R₀ ≤ a.R
  counter : 0 < a.K
  margin : 0 < a.Z
  gain : 0 < a.U
  alpha : 0 ≤ a.α
  rate : 0 < a.θ
  group : 0 < a.β
  err : 0 ≤ a.E
  coeff : 0 ≤ a.exposure

structure History where
  W : ℕ → ℝ
  Y : ℕ → ℝ
  J : ℕ → ℝ
  B : ℕ → ℝ
  Q : ℕ → ℝ
  D : ℕ → ℝ
  A : ℕ → ℝ
  I : ℕ → ℝ
  k : ℕ → ℝ
  l : ℕ → ℝ

structure Round (a : Rates) (s : History) (i : ℕ) : Prop where
  drop : 0 ≤ s.D i
  skip : 0 ≤ s.A i
  upper : s.W (i+1) ≤ s.W i + a.E
  lower : s.W i ≤ s.W (i+1) + (a.α/a.R)*s.D i + s.k i + s.l i + a.E
  energy : s.Y (i+1) + (s.D i + a.U*(a.β*s.A i))/2 ≤ s.Y i + a.E
  counter : s.J (i+1) + a.K*s.k i ≤ s.J i + a.β*s.A i + a.E
  budget : s.B (i+1) + a.β*s.I i ≤ s.B i + a.E
  variance : s.Q (i+1) + a.Z*s.l i ≤
    s.Q i + (10*a.α*a.R)*s.D i + a.variance + a.exposure*(a.β*s.I i) + a.E

structure Prefix (a : Rates) (s : History) (t : ℕ) : Prop where
  start : s.W 0 = 1
  energy : s.Y 0 ≤ a.R₀
  counter : s.J 0 = 0
  budget : s.B 0 ≤ a.K*a.R₀
  variance : s.Q 0 = 0
  pos : 0 ≤ s.Y t ∧ 0 ≤ s.J t ∧ 0 ≤ s.B t ∧ 0 ≤ s.Q t
  rounds : ∀ i < t, Round a s i

theorem accumulate {t : ℕ} {x f : ℕ → ℝ} (h : ∀ i < t, x (i+1) ≤ x i + f i) :
    x t ≤ x 0 + ∑ i ∈ range t, f i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,← add_assoc]
    exact (h t t.lt_succ_self).trans (add_le_add_left
      (ih fun i hi => h i (by omega)) _)

namespace Prefix

variable {a : Rates} {s : History} {t : ℕ} (h : Prefix a s t)
include h

theorem upper : s.W t ≤ 1+t*a.E := by
  have hb := accumulate (x:=s.W) (f:=fun _ => a.E) (t:=t) fun i hi => (h.rounds i hi).upper
  simpa only [h.start,sum_const,card_range,nsmul_eq_mul] using hb

theorem total_energy :
    (∑ i ∈ range t, s.D i) + a.U*(∑ i ∈ range t, a.β*s.A i) ≤ 2*(a.R₀+t*a.E) := by
  have hb := accumulate (x:=s.Y)
    (f:=fun i => a.E-(s.D i+a.U*(a.β*s.A i))/2) (t:=t) (fun i hi => by
      linarith only [(h.rounds i hi).energy])
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← sum_div,sum_add_distrib,← mul_sum] at hb
  linarith only [hb,h.pos.1,h.energy]

theorem total_exposure :
    ∑ i ∈ range t, a.β*s.I i ≤ a.K*a.R₀+t*a.E := by
  have hb := accumulate (x:=s.B) (f:=fun i => a.E-a.β*s.I i) (t:=t)
    (fun i hi => by linarith only [(h.rounds i hi).budget])
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hb
  linarith only [hb,h.pos.2.2.1,h.budget]

theorem total_counter :
    a.K*(∑ i ∈ range t, s.k i) ≤ (∑ i ∈ range t, a.β*s.A i) + t*a.E := by
  have hb := accumulate (x:=s.J) (f:=fun i => a.β*s.A i+a.E-a.K*s.k i) (t:=t)
    (fun i hi => by linarith only [(h.rounds i hi).counter])
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hb
  rw [mul_sum]
  linarith only [hb,h.counter,h.pos.2.1]

theorem total_pruning :
    a.Z*(∑ i ∈ range t, s.l i) ≤
    (10*a.α*a.R)*(∑ i ∈ range t, s.D i) + t*a.variance +
      a.exposure*(∑ i ∈ range t, a.β*s.I i) + t*a.E := by
  have hb := accumulate (x:=s.Q) (t:=t) (f:=fun i =>
    (10*a.α*a.R)*s.D i + a.variance + a.exposure*(a.β*s.I i) + a.E - a.Z*s.l i)
    (fun i hi => by linarith only [(h.rounds i hi).variance])
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum] at hb
  rw [← mul_sum]
  linarith only [hb,h.variance,h.pos.2.2.2]

theorem total_loss :
    1 ≤ s.W t + (a.α/a.R)*(∑ i ∈ range t, s.D i) + (∑ i ∈ range t, s.k i) +
      (∑ i ∈ range t, s.l i) + t*a.E := by
  have hb := accumulate (x:=fun i => -s.W i) (t:=t)
    (f:=fun i => (a.α/a.R)*s.D i + s.k i + s.l i + a.E)
    (fun i hi => by linarith only [(h.rounds i hi).lower])
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum] at hb
  linarith only [hb,h.start]

end Prefix
end
end CliqueFreePacking.Sharp
