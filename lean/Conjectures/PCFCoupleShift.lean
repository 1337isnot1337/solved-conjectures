import Conjectures.PCFCoupleEvents
import Conjectures.PCFFirstLaw

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {V W : Type} [Fintype W] [Nonempty W] [DecidableEq V]
  {r : V → ℕ} {x y : V} {S : Finset V} {t : ℝ}

theorem forecast_coin (E : W → Prop) (ht : 0 ≤ t) (small : t ≤ 1) :
    avg (fun w => exp (t*((if E w then (1:ℝ) else 0) - prob E))) ≤ exp (t^2) := by
  let d (w : W) := (if E w then (1:ℝ) else 0) - prob E
  have z : avg d = 0 := by
    have e : d = fun w => (if E w then (1:ℝ) else 0) + -prob E := by
      funext w; rw [← sub_eq_add_neg]
    rw [e,avg_add,avg_const,← sub_eq_add_neg]
    exact sub_self (prob E)
  have b (w : W) : |t*d w| ≤ t := by
    rw [abs_mul,abs_of_nonneg ht]
    apply mul_le_of_le_one_right ht
    rw [abs_le]
    unfold d
    split <;> constructor <;> linarith only [prob_le_one E,prob_nonneg E]
  have p (w : W) : exp (t*d w) ≤ (1+t^2) + t*d w := by
    have sq := pow_le_pow_left₀ (abs_nonneg _) (b w) 2
    rw [sq_abs] at sq
    linarith only [sq,(abs_le.mp (abs_exp_sub_one_sub_id_le ((b w).trans small))).2]
  refine (avg_mono p).trans ?_
  rw [avg_add,avg_const,avg_mul,z,mul_zero,add_zero,add_comm]
  exact add_one_le_exp _

variable [Fintype V]

theorem Forecast.last (P : Forecast r W) (x : V) (hx : x ∉ S) (before : ∀ y ∈ S, r y < r x)
    (ht : 0 ≤ t) (small : t ≤ 1) :
    avg (fun u => exp (t * ∑ y ∈ insert x S, P.increment y u)) ≤
    exp (t^2) * avg (fun u => exp (t * ∑ y ∈ S, P.increment y u)) := by
  rw [← avg_mix {x},← avg_mul]
  apply avg_mono
  intro u
  let g (w : W) := exp (t*((if P.event x u w then (1:ℝ) else 0) - P.rate x u))
  let b := exp (t * ∑ y ∈ S, P.increment y u)
  have h (v : V → W) : exp (t * ∑ y ∈ insert x S, P.increment y (mix {x} u v)) = b*g (v x) := by
    rw [sum_insert hx,add_comm,mul_add,exp_add,P.mix_new]
    rw [sum_congr rfl (fun y hy => P.mix_old u v x (before y hy))]
  have atx : avg (fun v : V → W => g (v x)) = avg g := by
    simpa using avg_coords {x} (fun _ => g)
  simp only [h,avg_mul,atx]
  rw [mul_comm (exp (t^2))]
  exact mul_le_mul_of_nonneg_left (forecast_coin _ ht small) (exp_pos _).le

end
end PCF
