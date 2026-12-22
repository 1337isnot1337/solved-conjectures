import Conjectures.CompoundTraceJSVPerfect

/-!
# Transfer from open to perfect matching pairs

Switching the entire source cycle exchanges which matching is open.
Under the product weights this leaves the new perfect endpoint with
the correct marginal distribution.
-/

namespace CompoundTrace.RandomTape.JSV
open Finset Equiv.Perm
noncomputable section

variable {n : ℕ} (M : Input n) (H : Holes n) (g : State n → ℝ)

def mass := ∑ s, activity M H s

def deviation (s : State n) :=
  ∑ τ, full M τ * (g s - g (none,τ))^2

def bridgeFactor (n : ℕ) := 2*routeFactor n + 8*n*perfectFactor n

def transferFactor (n : ℕ) := perfectFactor n + n*bridgeFactor n

theorem open_sum (a : Fin n) : ∑ σ, openMass M H a σ = ∑ v, H a v * minor M a v := by
  simp only [minor,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  simp [openWeight,openMass]

theorem perfect_sum :
    ∑ σ, full M σ * deviation M g (none,σ) = ∑ p, complete M g p := by
  rw [Fintype.sum_prod_type]
  simp only [complete,deviation,mul_sum,mul_assoc]

theorem split_mass :
    mass M H = total M + ∑ a, ∑ v, H a v * minor M a v := by
  rw [mass,Fintype.sum_prod_type,Fintype.sum_option]
  simp only [activity,total,open_sum]

namespace Balanced
variable {M H} (b : Balanced M H)
include b

theorem mass_pos : 0 < mass M H := sum_pos (fun _ _ => b.activity_pos _) univ_nonempty

theorem column_upper (a : Fin n) : ∑ σ, openMass M H a σ ≤ 4*n*total M := by
  rw [open_sum]
  refine (sum_le_sum (s:=univ) fun v _ => b.high a v).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem mass_upper : mass M H ≤ (1+4*(n:ℝ)^2)*total M := by
  rw [mass,Fintype.sum_prod_type,Fintype.sum_option]
  simp only [activity]
  refine (add_le_add le_rfl (sum_le_sum fun a _ => b.column_upper a)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold total
  ring

theorem exchange_open (a : Fin n) (p : Duo n) :
    openMass M H a p.1 * full M p.2 =
      full M (exchange {a} p).1 * openMass M H a (exchange {a} p).2 := by
  have e := (exchange_on ((meet_one a p a).mpr SameCycle.rfl)).2
  have h := exchange_full M {a} p
  rw [full_eq M a (exchange {a} p).2,e,full_eq M a p.1] at h
  apply mul_right_cancel₀ (b.edge_pos a (p.1 a)).ne'
  unfold openMass
  rw [e]
  linear_combination -H a (p.1 a) * h

theorem deviation_through (s r : State n) :
    deviation M g s ≤ 2 * total M * (g s-g r)^2 + 2 * deviation M g r := by
  unfold deviation total
  rw [mul_sum,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro τ _
  have bound := mul_le_mul_of_nonneg_left (through (g s) (g r) (g (none,τ))) (b.full_pos τ).le
  linarith only [bound]

private theorem shifted (a : Fin n) :
    ∑ p : Duo n, openMass M H a p.1 * full M p.2 *
      deviation M g (none,(exchange {a} p).1) =
      (∑ σ, openMass M H a σ) * ∑ p, complete M g p := by
  let f := fun p : Duo n => full M p.1 * openMass M H a p.2 * deviation M g (none,p.1)
  have h (p : Duo n) :
      openMass M H a p.1 * full M p.2 * deviation M g (none,(exchange {a} p).1) =
        f (trade {a} p) := by
    rw [b.exchange_open]
    rfl
  simp only [h]
  rw [Equiv.sum_comp,← perfect_sum,Fintype.sum_prod_type,mul_sum]
  simp only [f,← sum_mul,← mul_sum]
  simp_rw [mul_comm (full M _) (∑ σ, openMass M H a σ),mul_assoc]
  rw [mul_sum]

private theorem class_bound (a : Fin n) :
    ∑ σ, openMass M H a σ * deviation M g (some a,σ) ≤
      (bridgeFactor n:ℝ) * total M * energy M H g := by
  let f (p : Duo n) := openMass M H a p.1 * full M p.2
  have pos (p : Duo n) : 0 ≤ f p := mul_nonneg (b.open_pos _ _).le (b.full_pos _).le
  have step (p : Duo n) :
      f p * deviation M g (some a,p.1) ≤ 2*total M * routeCharge M H g a p +
        2*(f p * deviation M g (none,(exchange {a} p).1)) := by
    refine (mul_le_mul_of_nonneg_left
      (b.deviation_through g (some a,p.1) (none,(exchange {a} p).1)) (pos p)).trans_eq ?_
    unfold routeCharge f
    ring
  have id : ∑ p : Duo n, f p * deviation M g (some a,p.1) =
      total M * ∑ σ, openMass M H a σ * deviation M g (some a,σ) := by
    rw [Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl
    intro σ _
    simp only [f,← sum_mul,← mul_sum]
    unfold total
    ring
  have h := sum_le_sum (s:=univ) fun p _ => step p
  rw [id,sum_add_distrib,← mul_sum,← mul_sum,b.shifted] at h
  apply le_of_mul_le_mul_left _ b.total_pos
  have ht := b.total_pos
  have nn : 0 ≤ ∑ p, complete M g p :=
    sum_nonneg fun p _ => mul_nonneg (mul_nonneg (b.full_pos _).le (b.full_pos _).le)
      (sq_nonneg _)
  refine h.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (b.augment g a) (by positivity))
    (mul_le_mul_of_nonneg_left
      (mul_le_mul (b.column_upper a) (b.perfect g) nn (by positivity)) (by norm_num))).trans_eq ?_)
  unfold bridgeFactor
  push_cast
  ring

theorem transfer :
    ∑ s, activity M H s * deviation M g s ≤
      (transferFactor n:ℝ) * total M * energy M H g := by
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  simp only [activity]
  rw [perfect_sum]
  refine (add_le_add (b.perfect g) (sum_le_sum (s:=univ) fun a _ => b.class_bound g a)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold transferFactor
  push_cast
  ring

end Balanced
end
end CompoundTrace.RandomTape.JSV
