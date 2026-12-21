import Conjectures.FastJLQuartic

/-! The two regimes needed before and after the last amplification. -/
namespace FastJL
open Real
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {B p j : ℕ} {M q : ℝ} {x y : V I}

theorem Caps.weak (hx : Caps B p j M q x) (hu : len x ≤ 1)
    (hB : 1 < B) (hj : j ≤ p) (hr : 2 ≤ ratio B q) :
    four (trim (width B p j) (M*q^j) x) ≤
      var M q * ((q^2)^j)^2 / width B p j := by
  have h := mass_weak hB hj hr hu hx
  rw [mass,← mass_shift hB hj] at h
  have hw := width_pos hB p j
  have hn : 0 < B^p := pow_pos (by omega) _
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(B^p:ℕ) by positivity)
  refine h.trans_eq ?_
  rw [← pow_mul q 2 j,Nat.mul_comm 2 j,pow_mul q j 2,← pow_mul (q^j)]
  field_simp

theorem Caps.strong (hx : Caps B p j M q x) (hu : len x ≤ 1)
    (hB : 1 < B) (hj : j ≤ p) (hr : ratio B q ≤ 1/2) :
    four (trim (width B p j) (M*q^j) x) ≤ var M q / ↑(B^p:ℕ) := by
  have hn : 0 < B^p := pow_pos (by omega) _
  rw [le_div_iff₀' (by positivity)]
  exact (le_add_of_nonneg_right (by unfold offset ratio; positivity)).trans
    (mass_strong hB hj hr hu hx)

def spread (B : ℕ) (M q : ℝ) := 2*M^2 + fee B (var M q)

theorem spread_pos (hB : 1 < B) (hM : 0 < M) (q : ℝ) : 0 < spread B M q :=
  add_pos_of_nonneg_of_pos (by positivity) (fee_pos hB (var_pos hM _).le)

theorem weak_tail (hB : 1 < B) (hj : j ≤ p) (hr : 2 ≤ ratio B q)
    (hM : 0 < M) (hq : 0 < q) (hu : len x ≤ 1) (hv : len y ≤ 1)
    (hx : Caps B p j M q x) (hy : Caps B p j M q y) :
    risk (fun a => |ip ((flip a).act x) y| ≤ spread B M q * (2*q^2)^j) ≤
      2 * exp (-chargePair (B^p) (width B p j)) := by
  have hw := width_pos hB p j
  have hc := var_pos hM q
  have hf := fee_pos hB hc.le
  have hh := signed_trim (hx j le_rfl) (hy j le_rfl) hw
    (coeff_four (hx.weak hu hB hj hr) (hy.weak hv hB hj hr))
    (by positivity) (by positivity) (pay hB hj hc.le (q^2))
  refine risk.slant (risk.tail _ hh) fun _ he => he.trans ?_
  rw [spread,add_mul]
  refine add_le_add ?_ le_rfl
  calc
    _ = 2*M^2 * (q^2)^j := by rw [← pow_mul q 2 j,Nat.mul_comm 2 j,pow_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [sq_nonneg q]) _) (by positivity)

end
end FastJL
