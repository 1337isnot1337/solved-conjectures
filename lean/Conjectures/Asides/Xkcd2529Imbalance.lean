import Conjectures.Asides.Xkcd2529Transport

/-! # Controlling the difference between incoming and outgoing degrees -/

namespace MarbleWalk.Slots
open Finset
noncomputable section

def delta (p r q : ℕ) (w : Path) := degree p r q false w - degree p r q true w

variable {p r q n : ℕ} {w v : Path} {F : Finset Path}

private theorem change_le (h : Move p r q w v) (f : Bool) :
    |degree p r q f w - degree p r q f v| ≤ 500 * q := by
  obtain ⟨a,_,b,_,e⟩ := h
  let x (u : Path) := scan u f p q
  let y (u : Path) := scan u (!f) (r+offset f) q
  have hx : |x w - x v| ≤ 250 := e.scan_bound _ _ _
  have hy : |y w - y v| ≤ 250 := e.scan_bound _ _ _
  have hx' : |x v| ≤ q := by
    rw [abs_of_nonneg (scan_nonneg _ _ _ _)]
    exact scan_le _ _ _ _
  have hy' : |y w| ≤ q := by
    rw [abs_of_nonneg (scan_nonneg _ _ _ _)]
    exact scan_le _ _ _ _
  change |x w * y w - x v * y v| ≤ _
  rw [show x w * y w - x v * y v = (x w - x v) * y w + (y w - y v) * x v by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,show (500:ℝ)*q = 250*q+250*q by ring]
  exact add_le_add (mul_le_mul hx hy' (abs_nonneg _) (by norm_num))
    (mul_le_mul hy hx' (abs_nonneg _) (by norm_num))

private theorem energy (hs : Stable n p r q F) (sep : p+q+16 ≤ r) :
    ∑ w ∈ F, delta p r q w ^ 2 ≤ 1000 * (q:ℝ)^3 * F.card := by
  let d := delta p r q
  let R := degree p r q false
  let L := degree p r q true
  have e : ∑ w ∈ F, R w * d w ≤ ∑ v ∈ F, L v * (d v + 1000*q) := by
    apply transport hs sep
    intro w _ v _ h
    dsimp only [d,delta]
    linarith [(abs_sub_le_iff.mp (change_le h false)).1,
      (abs_sub_le_iff.mp (change_le h true)).2]
  calc
    _ = ∑ w ∈ F, (R w * d w - L w * d w) := by
      refine sum_congr rfl fun w _ => ?_
      dsimp only [d,R,L,delta]
      ring
    _ ≤ ∑ v ∈ F, L v * (d v + 1000*q) - ∑ w ∈ F, L w * d w := by
      rw [sum_sub_distrib]
      exact sub_le_sub e le_rfl
    _ = ∑ w ∈ F, L w * (1000*q) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ _ ∈ F, 1000 * (q:ℝ)^3 := by
      refine sum_le_sum fun w _ => ?_
      exact (mul_le_mul_of_nonneg_right (degree_le p r q true w)
        (show (0:ℝ) ≤ 1000*q by positivity)).trans_eq (by ring)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

/-- The bound also applies after imposing any switch-invariant restrictions. -/
theorem imbalance (hs : Stable n p r q F) (sep : p+q+16 ≤ r) (hq : 0 < q)
    {z : ℝ} (hz : z ^ 2 ≤ q) :
    z * (∑ w ∈ F, |delta p r q w|) ≤ 1001 * (q:ℝ)^2 * F.card := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*q by positivity)
  calc
    _ = ∑ w ∈ F, 2 * q * (z * |delta p r q w|) := by rw [mul_sum,mul_sum]
    _ ≤ ∑ w ∈ F, (delta p r q w ^ 2 + (q:ℝ)^3) := by
      refine sum_le_sum fun w _ => ?_
      have h := sq_nonneg (|delta p r q w| - q*z)
      rw [sub_sq, sq_abs] at h
      nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg (q:ℝ))]
    _ ≤ 1000 * (q:ℝ)^3 * F.card + F.card * (q:ℝ)^3 := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add (energy hs sep) le_rfl
    _ ≤ _ := by nlinarith [show 0 ≤ (q:ℝ)^3 * F.card by positivity]

end
end MarbleWalk.Slots
