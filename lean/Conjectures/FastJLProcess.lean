import Conjectures.FastJLCircuit
import Conjectures.FastJLAverage

/-!
# Summing independent block rotations

The energy error has mean-zero signed increments. We bound a two-sided
exponential potential only while the previous error is small. If a
threshold has already been crossed the potential alone pays the entire
failure probability, so no optional-stopping result is needed.
-/
namespace FastJL
open Finset Real
open scoped Classical
noncomputable section

variable {A I : Type} [Fintype A] [Fintype I] {v ε : ℝ}
variable {Z : A → Rotation I}

def Proxy (Z : A → Rotation I) (v : ℝ) : Prop :=
  ∀ (x y : V I) (t : ℝ), avg (fun a => exp (t * ip y ((Z a).act x))) ≤
    exp (v*t^2*en x*en y)

def pot (t e : ℝ) := exp (t * e) + exp (-t * e)

lemma pot_nn (t e : ℝ) : 0 ≤ pot t e :=
  add_nonneg (exp_pos _).le (exp_pos _).le
lemma pot_ge {t e u : ℝ} (ht : 0 ≤ t) (h : u ≤ |e|) :
    exp (t*u) ≤ pot t e := by
  unfold pot
  by_cases he : 0 ≤ e
  · rw [abs_of_nonneg he] at h
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)).trans
      (le_add_of_nonneg_right (exp_pos _).le)
  rw [abs_of_neg (not_le.mp he)] at h
  rw [neg_mul,← mul_neg]
  exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)).trans
    (le_add_of_nonneg_left (exp_pos _).le)

theorem Proxy.step (hz : Proxy Z v) (hv : 0 ≤ v) (x y : V I) (s t T : ℝ)
    (hy : en y ≤ 2*T) :
    avg (fun a => exp (t*(en (y+(Z a).act x) - (s+en x)))) ≤
      exp (t*(en y-s)) * exp (8*v*t^2*T*en x) := by
  have h (a : A) :
      exp (t*(en (y+(Z a).act x) - (s+en x))) =
      exp (t*(en y-s)) * exp (2*t * ip y ((Z a).act x)) := by
    rw [en_add,(Z a).keep,← exp_add]
    congr 1
    ring
  refine (avg_congr h).trans_le ?_
  rw [mul_avg]
  refine mul_le_mul_of_nonneg_left ((hz x y (2*t)).trans (exp_le_exp.mpr ?_)) (exp_pos _).le
  linarith [mul_le_mul_of_nonneg_left hy
    (mul_nonneg (mul_nonneg hv (sq_nonneg t)) (en_nn x))]

theorem Proxy.update (hz : Proxy Z v) (hv : 0 ≤ v) (x y : V I) (s t T : ℝ)
    (hy : en y ≤ 2*T) :
    avg (fun a => pot t (en (y+(Z a).act x) - (s+en x))) ≤
      pot t (en y-s) * exp (8*v*t^2*T*en x) := by
  unfold pot
  rw [avg_add,add_mul]
  have hn := hz.step hv x y s (-t) T hy
  rw [neg_sq] at hn
  exact add_le_add (hz.step hv x y s t T hy) hn

def accum (Z : A → Rotation I) {m : ℕ} (x : Fin m → V I) (y : V I)
    (w : Fin m → A) := y + ∑ i, (Z (w i)).act (x i)

def misses (ε T : ℝ) (z : V I) := ε*T < |en z - T|

theorem Proxy.stopped [Nonempty A] (hz : Proxy Z v) (hv : 0 ≤ v)
    (he : ε ≤ 1) {t T : ℝ} (ht : 0 ≤ t) (hT : 0 ≤ T)
    {m : ℕ} (x : Fin m → V I) (y : V I) (s : ℝ) (hs : s + ∑ i, en (x i) = T) :
    avg (fun w => hit (misses ε T (accum Z x y w)) * exp (t*(ε*T))) ≤
      pot t (en y-s) * exp (8*v*t^2*T*(T-s)) := by
  induction m generalizing y s with
  | zero =>
    have h : s = T := by simpa using hs
    subst s
    rw [sub_self,mul_zero,exp_zero,mul_one]
    apply avg_le
    intro w
    by_cases hm : misses ε T (accum Z x y w)
    · rw [hit_true hm,one_mul]
      simp [misses,accum] at hm
      exact pot_ge ht hm.le
    rw [hit_false hm,zero_mul]
    exact pot_nn _ _
  | succ n ih =>
    have hs' : s ≤ T := by
      rw [← hs]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => en_nn _)
    by_cases hm : ε*T ≤ |en y-s|
    · have hg : 1 ≤ exp (8*v*t^2*T*(T-s)) :=
        one_le_exp_iff.mpr (by have : 0 ≤ T-s := by linarith
                               positivity)
      apply avg_le
      intro w
      exact (mul_le_of_le_one_left (exp_pos _).le (hit_le _)).trans
        ((pot_ge ht hm).trans (le_mul_of_one_le_right (pot_nn _ _) hg))
    have hy : en y ≤ 2*T := by
      linarith [le_abs_self (en y-s),mul_le_of_le_one_left hT he]
    let u := fun i : Fin n => x i.succ
    have h' : s + en (x 0) + ∑ i, en (u i) = T := by
      rw [Fin.sum_univ_succ,← add_assoc] at hs
      exact hs
    have hacc (a : A) (w : Fin n → A) :
        accum Z x y (Fin.cons a w) = accum Z u (y+(Z a).act (x 0)) w := by
      simp [accum,Fin.sum_univ_succ,u,add_assoc]
    rw [avg_succ]
    refine le_trans (avg_mono (g:=fun a =>
      pot t (en (y+(Z a).act (x 0)) - (s+en (x 0))) * exp (8*v*t^2*T*(T-(s+en (x 0)))))
      (fun a => ?_)) ?_
    · simp only [hacc]
      exact ih u _ _ h'
    rw [avg_mul]
    refine (mul_le_mul_of_nonneg_right (hz.update hv (x 0) y s t T hy) (exp_pos _).le).trans ?_
    rw [mul_assoc,← exp_add]
    exact le_of_eq (by congr 2; ring)

end
end FastJL
