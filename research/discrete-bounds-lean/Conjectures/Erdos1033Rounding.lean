import Conjectures.Erdos1033Cut

/-!
# Rounding the four masses and the two edge parameters

The coarse rational enclosures suffice once there are at least 1,000 vertices.
All rounding inequalities are stated over the reals.
-/
namespace Erdos1033
open scoped Classical
noncomputable section

structure Rounded (n a p x w k d : ℕ) : Prop where
  count : a + p + x + w = n
  aLo : aOpt * n - 1 < a
  aHi : (a : ℝ) ≤ aOpt * n
  pLo : pOpt * n - 1 < p
  pHi : (p : ℝ) ≤ pOpt * n
  xLo : xOpt * n - 1 < x
  xHi : (x : ℝ) ≤ xOpt * n
  wLo : wOpt * n ≤ w
  wHi : (w : ℝ) < wOpt * n + 3
  cols : 0 < x
  ratio : a ≤ 7*x
  run : k ≤ x
  half : 2*d < w
  kLo : thetaOpt * x - 1 < k
  kHi : (k : ℝ) ≤ thetaOpt * x
  dLo : cOpt * n + 98 < 2*(d : ℝ)
  dHi : 2*(d : ℝ) ≤ cOpt * n + 100

private lemma rounded_floor {z : ℝ} (h : 0 ≤ z) :
    z - 1 < (⌊z⌋₊ : ℝ) ∧ (⌊z⌋₊ : ℝ) ≤ z :=
  ⟨by linarith [Nat.lt_floor_add_one z], Nat.floor_le h⟩

theorem rounded_exists (n : ℕ) (hn : 1000 ≤ n) : ∃ a p x w k d, Rounded n a p x w k d := by
  obtain ⟨ha, hp, hx, -, ht, ht', hc, -, hw, -⟩ := butterfly_feasibility
  have hn' : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  let a := ⌊aOpt * n⌋₊
  let p := ⌊pOpt * n⌋₊
  let x := ⌊xOpt * n⌋₊
  let w := n - (a + p + x)
  let k := ⌊thetaOpt * x⌋₊
  let d := ⌊(cOpt * n + 100) / 2⌋₊
  have a0 : aOpt*n-1 < a ∧ (a : ℝ) ≤ aOpt*n := rounded_floor (mul_nonneg ha.le hn0)
  have p0 : pOpt*n-1 < p ∧ (p : ℝ) ≤ pOpt*n := rounded_floor (mul_nonneg hp.le hn0)
  have x0 : xOpt*n-1 < x ∧ (x : ℝ) ≤ xOpt*n := rounded_floor (mul_nonneg hx.le hn0)
  have k0 : thetaOpt*x-1 < k ∧ (k : ℝ) ≤ thetaOpt*x :=
    rounded_floor (mul_nonneg ht.le (Nat.cast_nonneg x))
  have d0 : (cOpt*n+100)/2-1 < d ∧ (d : ℝ) ≤ (cOpt*n+100)/2 :=
    rounded_floor (by have := mul_nonneg hc.le hn0; linarith)
  have mass : aOpt*n + pOpt*n + xOpt*n + wOpt*n = (n : ℝ) := by unfold wOpt; ring
  have hw0 := mul_le_mul_of_nonneg_right hw.le hn0
  have hsum : a + p + x ≤ n := by
    have aux : (a : ℝ) + p + x ≤ n := by linarith only [mass, hw0, hn0, a0.2, p0.2, x0.2]
    exact_mod_cast aux
  have total : a + p + x + w = n := Nat.add_sub_of_le hsum
  have total' : (a : ℝ) + p + x + w = n := by exact_mod_cast total
  have wl : wOpt * n ≤ w := by linarith only [mass, total', a0.2, p0.2, x0.2]
  have xl := mul_le_mul_of_nonneg_right xOpt_bounds.1.le hn0
  have al := mul_le_mul_of_nonneg_right aOpt_bounds.2.le hn0
  have cl := mul_le_mul_of_nonneg_right cOpt_bounds.2.le hn0
  refine ⟨a, p, x, w, k, d, total, a0.1, a0.2, p0.1, p0.2, x0.1, x0.2, wl, ?_, ?_, ?_,
    ?_, ?_, k0.1, k0.2, ?_, ?_⟩
  · linarith only [total', mass, a0.1, p0.1, x0.1]
  · have : (0 : ℝ) < x := by linarith only [xl, x0.1, hn']
    exact_mod_cast this
  · have : (a : ℝ) ≤ 7*x := by linarith only [xl, x0.1, al, a0.2, hn']
    exact_mod_cast this
  · have : (k : ℝ) ≤ x := k0.2.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) ht'.le)
    exact_mod_cast this
  · have : 2*(d : ℝ) < w := by linarith only [cl, d0.2, hn', hw0, wl]
    exact_mod_cast this
  · linarith only [d0.1]
  · linarith only [d0.2]

lemma DOpt_eq : pOpt + thetaOpt * xOpt + wOpt = DOpt := by
  obtain ⟨ha, -, hx, _⟩ := butterfly_feasibility
  unfold wOpt thetaOpt mOpt
  field_simp [ha.ne', hx.ne']
  ring

lemma X_target : thetaOpt * aOpt + pOpt = tOpt - sOpt := by
  have ha := butterfly_feasibility.1
  unfold thetaOpt pOpt tOpt
  field_simp [ha.ne']
  ring

lemma P_target : aOpt + xOpt = tOpt + sOpt := by unfold tOpt xOpt; ring

end
end Erdos1033
