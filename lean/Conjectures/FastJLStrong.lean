import Conjectures.FastJLScatter

/-! Above exponent 1/4 the cap contribution is of order √(k/N)
and the residual variance has order 1/N. -/
namespace FastJL
open Real
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {B p j : ℕ} {M q : ℝ} {x y : V I}

theorem peak (hB : 1 < B) (hj : j ≤ p) (hr : ratio B q ≤ 1/2) :
    (q^j)^2 ≤ √(width B p j/↑(B^p:ℕ) : ℝ) := by
  have hk := width_pos hB p j
  have hn : 0 < B^p := pow_pos (by omega) _
  have hh : (ratio B q)^j ≤ 1 :=
    pow_le_one₀ (by unfold ratio; positivity) (by linarith)
  rw [← mass_shift hB hj,div_le_iff₀ (by positivity),one_mul] at hh
  rw [le_sqrt (by positivity) (by positivity),le_div_iff₀' (by positivity),← pow_mul]
  exact hh

def threshold (M q : ℝ) := 2*M^2+(1+12*var M q)

theorem threshold_pos (hM : 0 < M) (q : ℝ) : 0 < threshold M q := by
  have := var_pos hM q
  unfold threshold
  positivity

theorem strong_tail (hB : 1 < B) (hj : j ≤ p) (hr : ratio B q ≤ 1/2)
    (hM : 0 < M) (hu : len x ≤ 1) (hv : len y ≤ 1)
    (hx : Caps B p j M q x) (hy : Caps B p j M q y) :
    risk (fun a => |ip ((flip a).act x) y| ≤ threshold M q *
      √(width B p j/↑(B^p:ℕ) : ℝ)) ≤ loss (width B p j) := by
  have hk := width_pos hB p j
  have hn : 0 < B^p := pow_pos (by omega) _
  have hc := var_pos hM q
  let u := (1+12*var M q)*√(width B p j/↑(B^p:ℕ) : ℝ)
  have hp : 6*width B p j * (2 * (var M q / ↑(B^p:ℕ))) ≤ u^2 := by
    have hh : 12*var M q ≤ (1+12*var M q)^2 := by nlinarith
    unfold u
    rw [mul_pow,sq_sqrt (by positivity)]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hh (by positivity))
  have hh := signed_trim (hx j le_rfl) (hy j le_rfl) hk
    (coeff_four (hx.strong hu hB hj hr) (hy.strong hv hB hj hr))
    (by positivity) (by unfold u; positivity) hp
  refine risk.slant (risk.tail _ hh) fun _ he => he.trans ?_
  rw [threshold,add_mul]
  refine add_le_add ?_ le_rfl
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (peak hB hj hr) (by positivity))

end
end FastJL
