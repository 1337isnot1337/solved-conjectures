import Conjectures.CompoundTraceJSVMixing
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Size

/-! Conditional on a uniform label, round the acceptance probability
down on a binary grid. The error for a bounded test is at most one grid
unit per step, independently of the number of states and labels. -/

namespace CompoundTrace.RandomTape.JSV.Chain
open Finset

def precision (t p : ℕ) := p+1+t.size

def bits (k D B p : ℕ) :=
  let t := steps (2^k) D B p
  t * (k + precision t p)

noncomputable section

variable {Ω F : Type} [Fintype Ω] [Fintype F] [Nonempty F] (c : Chain Ω F)

def acceptance (x : Ω) (j : F) :=
  min (c.μ x) (c.μ (c.flip j x)) / (2*c.μ x)

def Accurate (s : ℕ) (m : Ω → F → ℕ) :=
  ∀ x j, (m x j:ℝ) ≤ 2^s*c.acceptance x j ∧ 2^s*c.acceptance x j ≤ (m x j:ℝ)+1

def fraction (s : ℕ) (m : Ω → F → ℕ) (x : Ω) (j : F) := (m x j:ℝ)/2^s

def mix (a v w : ℝ) := v + a*(w-v)

def rounded (s : ℕ) (m : Ω → F → ℕ) (g : Ω → ℝ) (x : Ω) :=
  (∑ j, mix (fraction s m x j) (g x) (g (c.flip j x))) / Fintype.card F

def approx (s : ℕ) (m : Ω → F → ℕ) : ℕ → (Ω → ℝ) → Ω → ℝ
  | 0, g => g
  | t+1, g => c.rounded s m (approx s m t g)

theorem acceptance_range (x : Ω) (j : F) :
    0 ≤ c.acceptance x j ∧ c.acceptance x j ≤ 1 := by
  have hp := c.pos x
  exact ⟨div_nonneg (le_min hp.le (c.pos _).le) (by positivity),
    (div_le_one (by positivity)).mpr ((min_le_left _ _).trans (by linarith))⟩

theorem exact_step (g : Ω → ℝ) (x : Ω) :
    c.step g x = (∑ j, mix (c.acceptance x j) (g x) (g (c.flip j x))) / Fintype.card F := by
  have hf := labels_pos (F:=F)
  have hp := c.pos x
  have eq (j : F) : c.jump x j = c.acceptance x j / (Fintype.card F:ℝ) := by
    unfold jump acceptance
    field_simp
  rw [c.step_change]
  simp only [mix,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,add_div,
    mul_div_cancel_left₀ _ hf.ne',sum_div,eq,div_mul_eq_mul_div]

variable {c} {s t p : ℕ} {m : Ω → F → ℕ}

theorem Accurate.le (a : c.Accurate s m) (x : Ω) (j : F) : m x j ≤ 2^s := by
  have h := (a x j).1.trans (mul_le_of_le_one_right (by positivity)
    (c.acceptance_range x j).2)
  exact_mod_cast h

theorem Accurate.error (a : c.Accurate s m) (x : Ω) (j : F) :
    0 ≤ fraction s m x j ∧ fraction s m x j ≤ 1 ∧
    |fraction s m x j - c.acceptance x j| ≤ 1 / 2^s := by
  have hp : 0 < (2:ℝ)^s := by positivity
  obtain ⟨l,r⟩ := a x j
  have low : fraction s m x j ≤ c.acceptance x j := (div_le_iff₀' hp).mpr l
  refine ⟨div_nonneg (by positivity) hp.le,low.trans (c.acceptance_range x j).2,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr low),neg_sub,sub_le_iff_le_add,fraction,← add_div]
  exact (le_div_iff₀' hp).mpr (by linarith only [r])

private theorem mixture {a b e δ v w x y : ℝ}
    (pa : 0 ≤ a) (qa : a ≤ 1) (ab : |a-b| ≤ δ)
    (vx : |v-x| ≤ e) (wy : |w-y| ≤ e)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    |mix a v w - mix b x y| ≤ e+δ := by
  have q : |y-x| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have d := mul_le_of_le_one_right (abs_nonneg (a-b)) q
  rw [show mix a v w - mix b x y = (1-a)*(v-x) + a*(w-y) + (a-b)*(y-x)
    by unfold mix; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr qa),abs_of_nonneg pa]
    linarith only [mul_le_mul_of_nonneg_left vx (sub_nonneg.mpr qa),
      mul_le_mul_of_nonneg_left wy pa]
  rw [abs_mul]
  exact d.trans ab

theorem Accurate.walk_error (a : c.Accurate s m) {g : Ω → ℝ}
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (t : ℕ) (x : Ω) :
    |c.approx s m t g x - c.walk t g x| ≤ (t:ℝ)/2^s := by
  induction t generalizing x with
  | zero => simp [approx,walk]
  | succ t ih =>
    rw [approx,walk,c.exact_step,rounded,← sub_div,← sum_sub_distrib,abs_div,
      abs_of_pos (labels_pos (F:=F))]
    apply (div_le_iff₀' (labels_pos (F:=F))).mpr
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have eq : (Fintype.card F : ℝ)*((↑(t+1:ℕ):ℝ)/2^s) =
        ∑ _ : F, ((t:ℝ)/2^s + 1/2^s) := by
      rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,add_div]
    rw [eq]
    refine sum_le_sum fun j _ => ?_
    obtain ⟨l,r,b⟩ := a.error x j
    exact mixture l r b (ih _) (ih _) (c.walk_range hg t _) (c.walk_range hg t _)

theorem grid_error (t p : ℕ) : (t:ℝ)/2^(precision t p) ≤ 1/2^(p+1) := by
  have h : (t:ℝ) ≤ 2^t.size := by exact_mod_cast (Nat.lt_size_self t).le
  rw [precision,pow_add,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (2:ℝ)^(p+1) by positivity)]

theorem Poincare.rounded_mix {D B : ℕ} (h : c.Poincare D) (hd : 1 ≤ D)
    {g : Ω → ℝ} (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1) {x : Ω}
    (hx : 1 / (2:ℝ)^B ≤ c.μ x) (p : ℕ)
    (a : c.Accurate (precision (steps (Fintype.card F) D B p) p) m) :
    let t := steps (Fintype.card F) D B p
    |c.approx (precision t p) m t g x - c.average g| ≤ 1/(2:ℝ)^p := by
  let t := steps (Fintype.card F) D B p
  refine (abs_sub_le _ (c.walk t g x) _).trans ?_
  refine (add_le_add ((a.walk_error hg t x).trans (grid_error t p)) (h.mix hd hg hx p)).trans_eq ?_
  rw [pow_succ]
  ring

end
end CompoundTrace.RandomTape.JSV.Chain
