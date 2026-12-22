import Conjectures.CompoundTraceJSVAccuracy

/-! One accurate empirical table suffices to preserve both invariants.
The accumulated relative error of the permanent estimate grows by at
most 1/(8T) per successful transition. -/

namespace CompoundTrace.RandomTape.JSV
noncomputable section

private theorem scaled {p y t T : ℝ} (ht : 0 < T) :
    |p-y| ≤ t/(8*T)*y ↔ 32*T * |p-y| ≤ 4*t*y := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  constructor <;> intro e <;> linarith only [e]

private theorem propagate {p y t T r s : ℝ} (ht : t < T) (hp : 0 < T)
    (hy : 0 < y) (hs : 0 < s)
    (before : |p-y| ≤ t/(8*T)*y) (localErr : 32*T * |r-s| ≤ 3*s) :
    |p*(2*r)-y*(2*s)| ≤ (t+1)/(8*T)*(y*(2*s)) := by
  rw [scaled hp] at before ⊢
  have abs_p : |p| ≤ 9/8*y := by
    have bound : |p-y| ≤ 1/8*y := by
      apply le_of_mul_le_mul_left _ (show 0 < 32*T by positivity)
      linarith only [before,mul_le_mul_of_nonneg_right ht.le hy.le]
    linarith only [bound,abs_sub_abs_le_abs_sub p y,abs_of_pos hy]
  have sum : |p*(2*r)-y*(2*s)| ≤ |p| * (2*|r-s|) + |p-y| * (2*s) := by
    rw [show p*(2*r)-y*(2*s) = p*(2*(r-s)) + (p-y)*(2*s) by ring]
    simpa only [abs_mul,abs_of_pos hs,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
      using abs_add_le (p*(2*(r-s))) ((p-y)*(2*s))
  refine (mul_le_mul_of_nonneg_left sum (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left localErr (abs_nonneg p),
    mul_le_mul_of_nonneg_right abs_p hs.le,mul_le_mul_of_nonneg_right before hs.le,
    mul_pos hy hs]

private theorem track {y y' z p a d t T : ℝ}
    (ht : t < T) (hp : 1 ≤ T) (hy : 0 < y) (hz : 0 < z)
    (before : |p-y| ≤ t/(8*T)*y)
    (ha : Relative (32*T) a (y/z)) (hd : Relative (32*T) d (y'/2/z)) :
    |p*(2*d/a)-y'| ≤ (t+1)/(8*T)*y' := by
  have step := propagate ht (by linarith) hy (div_pos hd.pos ha.pos) before
    (hd.ratio ha (by linarith))
  have eq : y*(2*(y'/2/z/(y/z))) = y' := by field_simp
  rwa [eq,← mul_div_assoc] at step

private theorem balance {u v y y' z w m m' K : ℝ} (hk : 6 ≤ K)
    (hz : 0 < z) (hw : 0 < w) (hm : 0 < m) (hy : y ≤ y' ∧ y' ≤ 2*y)
    (inc : m ≤ m' ∧ m' ≤ 2*m)
    (ha : Relative K u (y/z)) (hb : Relative K v (w*m/z)) :
    0 < w*u/v ∧ y' ≤ 4*(w*u/v*m') ∧ w*u/v*m' ≤ 4*y' := by
  have hp := ha.positive (by linarith)
  have hq := hb.positive (by linarith)
  have pos : 0 < w*u/v := by positivity
  have pair := ha.factor hb hk
  rw [div_div_div_cancel_right₀ hz.ne'] at pair
  have low := (div_le_iff₀ (mul_pos hw hm)).mp pair.1
  have high := mul_le_mul_of_nonneg_right pair.2 (mul_pos hw hm).le
  rw [mul_assoc 2,div_mul_cancel₀ _ (mul_pos hw hm).ne'] at high
  refine ⟨pos,?_ ,?_⟩ <;> rw [mul_div_assoc]
  · rw [mul_div_assoc] at pos
    linarith only [low,hy.2,mul_le_mul_of_nonneg_left inc.1 pos.le]
  rw [mul_div_assoc] at pos
  linarith only [high,hy.1,mul_le_mul_of_nonneg_left inc.2 pos.le]

variable {n N h t : ℕ} {M : Input n} {x : Estimate n}

theorem Estimate.Valid.advance (hv : x.Valid (atTime M h t) (rounds n h) t)
    (ht : t < rounds n h) (v : Fin N → State n)
    (good : ∀ i, |(empirical (atTime M h t) (atTime M h (t+1)) v i : ℝ) -
      truth (atTime M h t) (atTime M h (t+1)) x.holes i| ≤ 1/(accuracy n (rounds n h) : ℝ)) :
    (x.advance (atTime M h t) (atTime M h (t+1)) v).Valid
      (atTime M h (t+1)) (rounds n h) (t+1) := by
  have pos : 0 < rounds n h := Nat.zero_lt_of_lt ht
  have hp : (1:ℝ) ≤ rounds n h := by exact_mod_cast pos
  have rel (i : Test n) := hv.1.relative (total_step M ht).1 i pos (good i)
  have hbal (i j : Fin n) := balance (by linarith : (6:ℝ) ≤ 32*rounds n h)
    hv.1.mass_pos (hv.1.weights i j) (hv.1.minor_pos i j)
    (total_step M ht) (minor_step M ht i j) (rel none) (rel (some (some (i,j))))
  have hpos (i j : Fin n) : 1 ≤ atTime M h (t+1) j i :=
    (hv.1.pos i j).trans (increment M h t j i).1
  constructor
  · unfold Estimate.holes
    simp only [Estimate.advance,Estimate.update,Rat.cast_div,Rat.cast_mul]
    exact ⟨hpos,fun i j => (hbal i j).1,fun i j => (hbal i j).2.1,fun i j => (hbal i j).2.2⟩
  simp only [Estimate.advance,Estimate.update,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Nat.cast_succ]
  exact track (by exact_mod_cast ht) hp hv.1.total_pos hv.1.mass_pos hv.2
    (rel none) (rel (some none))

end
end CompoundTrace.RandomTape.JSV
