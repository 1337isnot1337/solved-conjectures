import Conjectures.CliqueFreePackingSharpConcentration

/-! Exponential moments for bounded changes of independent finite
coordinates. Averaging the last coordinate gives a centered increment
of size at most its oscillation and preserves the other oscillations. -/

namespace CliqueFreePacking.Sharp
open Finset Real Sampling Drift
noncomputable section

variable {S A : Type} [Fintype S] {p : S → ℝ} {t : ℝ}

theorem mean_change (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    {f g : S → ℝ} {d : ℝ} (h : ∀ s, |f s - g s| ≤ d) :
    |mean p f - mean p g| ≤ d := by
  unfold mean
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (s:=univ) (g:=fun s => p s*d) fun s _ => ?_).trans_eq ?_
  · rw [← mul_sub,abs_mul,abs_of_nonneg (hp s)]
    exact mul_le_mul_of_nonneg_left (h s) (hp s)
  rw [← sum_mul,hs,one_mul]

private theorem centered (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    {f : S → ℝ} {d : ℝ} (h : ∀ i j, |f i - f j| ≤ d) (ht : 0 ≤ t) (hd : t*d ≤ 1) :
    mean p (fun i => exp (t*f i)) ≤ exp (t^2*d^2) * exp (t*mean p f) := by
  let u (i : S) := t*(f i-mean p f)
  have b (i : S) : |u i| ≤ t*d := by
    have m := mean_change (f:=fun _ => f i) hp hs (h i)
    rw [show mean p (fun _ => f i) = f i by rw [mean,← sum_mul,hs,one_mul]] at m
    rw [show u i = _ from rfl,abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left m ht
  have z : mean p u = 0 := by
    simp only [mean,u,mul_left_comm (p _) t,← mul_sum,mul_sub,sum_sub_distrib,
      ← sum_mul,hs,one_mul,sub_self]
  have e (i : S) : exp (u i) ≤ 1 + u i + t^2*d^2 := by
    have le := (abs_le.mp (abs_exp_sub_one_sub_id_le ((b i).trans hd))).2
    have hh := pow_le_pow_left₀ (abs_nonneg _) (b i) 2
    rw [sq_abs,mul_pow] at hh
    linarith
  have m : mean p (fun i => exp (u i)) ≤ exp (t^2*d^2) := by
    refine (sum_le_sum (s:=univ) fun i _ =>
      mul_le_mul_of_nonneg_left (e i) (hp i)).trans ?_
    unfold mean at z
    simp only [mul_add,mul_one,sum_add_distrib,z,← sum_mul,hs,one_mul,add_zero]
    rw [add_comm]
    exact add_one_le_exp _
  have fac (i : S) : exp (t*f i) = exp (u i)*exp (t*mean p f) := by
    rw [← exp_add,show u i + t*mean p f = t*f i by unfold u; ring]
  simp only [mean,fac,← mul_assoc,← sum_mul]
  exact mul_le_mul_of_nonneg_right m (exp_pos _).le

def Changes (c : A → ℝ) (f : (A → S) → ℝ) : Prop :=
  ∀ a (ω ω' : A → S), (∀ j, j ≠ a → ω j = ω' j) → |f ω - f ω'| ≤ c a

variable [DecidableEq A] {c : A → ℝ} {f : (A → S) → ℝ}

private def smooth (p : S → ℝ) (a : A) (f : (A → S) → ℝ) (ω : A → S) :=
  mean p fun s => f (Function.update ω a s)

private theorem change_smooth (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (h : Changes c f) (a : A) : Changes c (smooth p a f) := by
  intro i ω ω' eq
  refine mean_change hp hs fun s => h i _ _ fun j hj => ?_
  by_cases e : j = a
  · simp [e]
  simp [Function.update_of_ne e,eq j hj]

variable [Fintype A]

private theorem mean_smooth (hs : ∑ s, p s = 1) (a : A) (f : (A → S) → ℝ) :
    mean (groupLaw p) (smooth p a f) = mean (groupLaw p) f := by
  let swap : (A → S) × S → (A → S) × S := fun z => (Function.update z.1 a z.2,z.1 a)
  have inv : Function.Involutive swap := by
    intro z
    simp [swap]
  let g (z : (A → S) × S) := groupLaw p z.1 * (p z.2 * f z.1)
  have e (ω : A → S) (s : S) :
      groupLaw p ω * (p s * f (Function.update ω a s)) = g (swap (ω,s)) := by
    have prod : (∏ j ∈ univ.erase a, p (Function.update ω a s j)) =
        ∏ j ∈ univ.erase a, p (ω j) :=
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    simp only [g,swap,groupLaw,← mul_prod_erase _ _ (mem_univ a),prod,Function.update_self]
    ring
  have total := Equiv.sum_comp (inv.toPerm) g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at total
  change (∑ ω, ∑ s, g (swap (ω,s))) = ∑ ω, ∑ s, g (ω,s) at total
  simp only [← e] at total
  simpa only [g,mean,smooth,← mul_sum,← sum_mul,hs,one_mul] using total

private theorem group_expose (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (h : Changes c f) (ht : 0 ≤ t) (hd : ∀ a, t*c a ≤ 1) (a : A) :
    mean (groupLaw p) (fun ω => exp (t*f ω)) ≤
      exp (t^2*(c a)^2) * mean (groupLaw p) (fun ω => exp (t*smooth p a f ω)) := by
  rw [← mean_smooth hs a (fun ω => exp (t*f ω))]
  unfold mean
  rw [mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (groupLaw_nonneg hp ω)
  exact centered (f:=fun s => f (Function.update ω a s)) hp hs
    (fun _ _ => h a _ _ fun j hj => by simp [Function.update_of_ne hj]) ht (hd a)

private theorem group_moment [Nonempty S] (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (h : Changes c f) (ht : 0 ≤ t) (hd : ∀ a, t*c a ≤ 1)
    (T : Finset A) (locality : ∀ ω ω', (∀ a ∈ T, ω a = ω' a) → f ω = f ω') :
    mean (groupLaw p) (fun ω => exp (t*f ω)) ≤
      exp (t*mean (groupLaw p) f + t^2*∑ a ∈ T, (c a)^2) := by
  induction T using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨s⟩ := ‹Nonempty S›
    have e : f = fun _ => f (fun _ => s) := funext fun _ => locality _ _ (by simp)
    rw [e]
    simp only [mean,← sum_mul,groupLaw_sum hs,one_mul,sum_empty,mul_zero,add_zero,le_refl]
  | @insert a T ha ih =>
    have local' (ω ω' : A → S) (eq : ∀ i ∈ T, ω i = ω' i) :
        smooth p a f ω = smooth p a f ω' := by
      unfold smooth
      refine congrArg (mean p) (funext fun s => locality _ _ fun i hi => ?_)
      by_cases e : i = a
      · simp [e]
      simp [Function.update_of_ne e,eq i ((mem_insert.mp hi).resolve_left e)]
    refine (group_expose hp hs h ht hd a).trans ?_
    refine (mul_le_mul_of_nonneg_left (ih (change_smooth hp hs h a) local') (exp_pos _).le).trans ?_
    rw [← exp_add,mean_smooth hs,sum_insert ha]
    exact le_of_eq (congrArg exp (by ring))

theorem group_mgf [Nonempty S] (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (h : Changes c f) (ht : 0 ≤ t) (hd : ∀ a, t*c a ≤ 1) :
    mean (groupLaw p) (fun ω => exp (t*f ω)) ≤
      exp (t*mean (groupLaw p) f + t^2*∑ a, (c a)^2) :=
  group_moment hp hs h ht hd univ fun _ _ eq =>
    congrArg f (funext fun i => eq i (mem_univ _))

end
end CliqueFreePacking.Sharp
