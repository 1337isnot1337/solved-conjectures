import Conjectures.CliqueFreePackingMiddle

/-!
# Iterating the square-root reduction

Write p(l) for the loss fraction. At large l the next loss
p(√l) is at least twice p(l). This gives a direct inductive
bound for the total mass divided by 1 - 2 p(l), avoiding a
product over a variable number of levels.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling Filter Asymptotics
open scoped Classical
noncomputable section

namespace Dual

variable {I B : Type} [Fintype I] [DecidableEq I] {H : SimpleGraph I}
    {w x y : I → ℝ} {part : I → B} {X C L l Λ : ℝ} {r : ℕ}

def loss (C l : ℝ) := C*log l / √l

theorem loss_nonneg (hc : 0 ≤ C) (hl : 1 ≤ l) : 0 ≤ loss C l :=
  div_nonneg (mul_nonneg hc (log_nonneg hl)) (sqrt_nonneg _)

theorem loss_small (C : ℝ) : ∀ᶠ l : ℝ in atTop, loss C l ≤ 1/4 := by
  have h := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).const_mul_left C).bound
    (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [eventually_gt_atTop 0,h] with l hl e
  rw [Real.norm_eq_abs,Real.norm_eq_abs,← sqrt_eq_rpow,abs_of_nonneg (sqrt_nonneg _)] at e
  exact (div_le_iff₀ (sqrt_pos.mpr hl)).mpr ((le_abs_self _).trans e)

theorem loss_grows (hc : 0 ≤ C) (hl : 256 ≤ l) : 2*loss C l ≤ loss C (√l) := by
  have hp : 0 < l := by linarith
  have a := sqrt_pos.mpr hp
  have b := sqrt_pos.mpr a
  have low : 4 ≤ √(√l) := by
    rw [le_sqrt (by norm_num) a.le,le_sqrt (by norm_num) hp.le]
    linarith
  have m : 4*√(√l) ≤ √l := by
    nlinarith only [mul_le_mul_of_nonneg_right low b.le,sq_sqrt a.le]
  rw [loss,loss,log_sqrt hp.le,← mul_div_assoc,div_le_div_iff₀ a b]
  linarith only [mul_le_mul_of_nonneg_left m (mul_nonneg hc (log_nonneg (by linarith : 1 ≤ l)))]

private theorem descend {T S Z a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/4)
    (hb : 2*a ≤ b) (hz : 0 ≤ Z)
    (step : (1-a)*T ≤ S) (next : S ≤ (1-2*b)*Z) : T ≤ (1-2*a)*Z := by
  have e : 1-2*b ≤ (1-a)*(1-2*a) := by nlinarith
  apply le_of_mul_le_mul_left _ (show 0 < 1-a by linarith)
  rw [← mul_assoc]
  exact step.trans (next.trans (mul_le_mul_of_nonneg_right e hz))

def Reduction (r : ℕ) (C X Λ : ℝ) :=
  ∀ {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    (H : SimpleGraph I) (part : I → B) (w x y : I → ℝ), LevelData H part w x y r Λ →
    ∀ (F : Family H w x y) (l : ℝ), X ≤ l → l ≤ log (8*Λ) → F.size l →
      ∃ F' : Family H w x y, F'.size (√l) ∧
        (1-loss C l)*(F.total + edgeMass H w x) ≤ F'.total + edgeMass H w x

def finish (L : ℝ) := 2*(6*exp (L^2)+1)

theorem finish_pos (L : ℝ) : 0 < finish L := by unfold finish; positivity

omit [DecidableEq I] in
theorem edgeMass_nonneg (H : SimpleGraph I) (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ edgeMass H w x := by
  rw [← mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 2),← gross_sum]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => gross_nonneg hw hx i j

variable [Fintype B] [DecidableEq B]

theorem Reduction.iterate (step : Reduction r C X Λ) (hc : 0 ≤ C)
    (data : LevelData H part w x y r Λ) (hL : 256 ≤ L) (hx : X ≤ L)
    (small : ∀ s, L ≤ s → loss C s ≤ 1/4) (n : ℕ) (F : Family H w x y)
    (hl : L ≤ l) (start : l ≤ log (8*Λ)) (hn : l ≤ n) (cap : F.size l) :
    F.total + edgeMass H w x ≤ (1 - 2*loss C l)*(finish L*edgeMass H w x) := by
  have hw : ∀ i, 0 < w i := fun i => (data.weight i).1
  have nn := edgeMass_nonneg H hw data.price
  have bound := (hL.trans hl)
  induction n generalizing l F with
  | zero => norm_num at hn; linarith
  | succ n ih =>
    by_cases big : L^2 < l
    · have hs : L ≤ √l := (le_sqrt (by linarith) (by linarith)).mpr big.le
      have shrink : √l ≤ l-1 := sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
      obtain ⟨F',cap',pay⟩ := step H part w x y data F l (hx.trans hl) start cap
      have hn' : √l ≤ n := by push_cast at hn; linarith
      have next := ih F' hs (by linarith) hn' cap' (hL.trans hs)
      exact descend (loss_nonneg hc (by linarith)) (small l hl) (loss_grows hc bound)
        (mul_nonneg (finish_pos L).le nn) pay next
    have final := F.final_mass hw data.price cap
    have terminal : F.total + edgeMass H w x ≤ 1/2*(finish L*edgeMass H w x) := by
      unfold finish
      linarith only [final,mul_le_mul_of_nonneg_right (exp_le_exp.mpr (le_of_not_gt big)) nn]
    exact terminal.trans (mul_le_mul_of_nonneg_right (by linarith [small l hl])
      (mul_nonneg (finish_pos L).le nn))

theorem Reduction.bound (step : Reduction r C X Λ) (hc : 0 ≤ C) (hL : 256 ≤ L) (hx : X ≤ L)
    (small : ∀ s, L ≤ s → loss C s ≤ 1/4) (start : L ≤ log (8*Λ)) :
    TriangleBound r (finish L) Λ := by
  intro I B _ _ _ _ H part w x y data
  have pay := step.iterate hc data hL hx small ⌈log (8*Λ)⌉₊ _ start le_rfl
    (Nat.le_ceil _) data.initial_size
  rw [Family.initial_mass] at pay
  have nn := edgeMass_nonneg H (fun i => (data.weight i).1) data.price
  have he := loss_nonneg hc (show 1 ≤ log (8*Λ) by linarith)
  linarith only [pay,nn,mul_nonneg he (mul_nonneg (finish_pos L).le nn)]

theorem packing_of_reduction (hc : 0 ≤ C)
    (step : ∀ᶠ Λ : ℝ in atTop, Reduction r C X Λ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℝ in atTop, Packing (r+2) c d := by
  obtain ⟨L₀,h⟩ := eventually_atTop.1 (loss_small C)
  let L := max 256 (max X L₀)
  have main : ∀ᶠ Λ : ℝ in atTop, TriangleBound r (finish L) Λ := by
    filter_upwards [step,eventually_ge_atTop (exp L)] with Λ s large
    have hΛ := (exp_pos L).trans_le large
    have hl : L ≤ log (8*Λ) := by
      rw [le_log_iff_exp_le (by positivity)]
      linarith
    intro I B _ _ _ _ H part w x y data
    exact s.bound hc (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      (fun _ hd => h _ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd)) hl H part w x y data
  exact ⟨_,by positivity,packing_of_triangle_bound (finish_pos L).le main⟩

end Dual

end
end CliqueFreePacking.Drift
