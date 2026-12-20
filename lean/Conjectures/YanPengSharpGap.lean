import Conjectures.YanPengSharpDensity

/-! Finite error budget. With m ≥ r²t² the loss to repetitions
is at most 1/(2t²), strictly less than 1/(t−1) − 1/t. -/

namespace YanPengSparsePerfection
namespace Sharp
open Finset

variable {r t h m n : ℕ} {U K : Finset (Fin t)}

theorem dval_gap (hr : 2 ≤ r) (ht : r ≤ n) : dval r n ≤ 1 - 1/(n:ℝ) := by
  have hn : 0 < n := by omega
  have pos : 0 < (n:ℝ) := by positivity
  have mem : 1 ∈ range r := mem_range.mpr hr
  let f (i : ℕ) := 1 - (i:ℝ)/n
  have nonneg (i : ℕ) (hi : i ∈ range r) : 0 ≤ f i := by
    unfold f
    rw [sub_nonneg,div_le_one pos]
    exact_mod_cast (mem_range.mp hi).le.trans ht
  have b : ∏ i ∈ (range r).erase 1, f i ≤ 1 := by
    apply prod_le_one₀
    · exact fun i hi => nonneg i (mem_of_mem_erase hi)
    intro i _
    exact sub_le_self _ (by positivity)
  rw [dval_eq_prod ht hn,← prod_erase_mul _ f mem]
  simpa [f] using mul_le_mul_of_nonneg_right b (nonneg 1 mem)

theorem repetition (hr : 2 ≤ r) (ht : 0 < t) (size : r^2*t^2 ≤ n) :
    1 - dval r n ≤ 1/(2*(t:ℝ)^2) := by
  have rn : r ≤ n := (Nat.le_self_pow (by decide : 2 ≠ 0) r).trans
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans size)
  have pos : 0 < n := by omega
  refine (one_sub_dval_le rn pos).trans ?_
  have b : (r:ℝ)^2*t^2 ≤ n := by exact_mod_cast size
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [b,mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (sq_nonneg (t:ℝ))]

theorem host_beats (hr : 2 ≤ r) (ht : r+1 ≤ t) (parts : t ≤ h^(r-1))
    (hm : r^2*t^2 ≤ m) :
    dval r (t-1) < lagrangian r (host r h m) := by
  have tp : 0 < t := by omega
  have hp : 0 < h := by
    by_contra! z
    have e : h = 0 := by omega
    rw [e,zero_pow (by omega : r-1 ≠ 0)] at parts
    omega
  have mp : 0 < m := lt_of_lt_of_le (by positivity) hm
  have b := repetition hr tp (hm.trans (Nat.le_mul_of_pos_left _ hp))
  have c := host_lower (by omega : 1 ≤ r) hp mp
  have d : 1/(h:ℝ)^(r-1) ≤ 1/(t:ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast parts)
  have e : 1/(t:ℝ) + 1/(2*(t:ℝ)^2) < 1/((t-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    have pos : (1:ℝ) < t := by exact_mod_cast (show 1 < t by omega)
    have : 0 < (t:ℝ) - 1 := by linarith
    field_simp
    linarith
  linarith only [dval_gap hr (by omega : r ≤ t-1),b,c,d,e]

end Sharp
end YanPengSparsePerfection
