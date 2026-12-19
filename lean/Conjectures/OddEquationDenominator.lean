import Conjectures.OddEquationLipschitz
import Conjectures.OddEquationWeighted

namespace OddEquation.Law
open Finset
noncomputable section

open scoped Classical
variable (e : Law) {r n : ℕ} {p q : Paint r n}

theorem tally_all (p : Paint r n) : e.tally (e.sols n) p = ∑ c, count e.a (p c) := by
  apply sum_congr rfl
  intro c _
  rw [sols,sum_filter];rfl

theorem tally_split (p : Paint r n) :
    e.tally (e.simple n) p + e.tally (e.repeats n) p = e.tally (e.sols n) p := by
  rw [tally,tally,tally,← sum_add_distrib]
  exact sum_congr rfl fun c _ => sum_filter_add_sum_filter_not _ _ _

theorem freq_scale (hn : 1 ≤ n) (hd : 0 < e.sizeCount n) (p : Paint r n) :
    e.colorFreq p * ((n:ℝ) * e.density n) =
      e.stat p + e.tally (e.repeats n) p / (n:ℝ)^(e.d-1) := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [stat,← add_div,e.tally_split,e.tally_all,colorFreq,density]
  simp only [freq,← sum_div]
  have he : (n:ℝ)^e.d = n*(n:ℝ)^(e.d-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (show 1 ≤ e.d from le_trans (by decide) e.lower)]
  rw [he]
  field_simp

theorem scaled_diff (hn : 1 ≤ n) (hd : 0 < e.sizeCount n) (hp : Distribution p)
    (hq : Distribution q) :
    (e.colorFreq q-e.colorFreq p)*((n:ℝ)*e.density n) ≤ (e.stat q-e.stat p)+e.slack r := by
  rw [sub_mul,e.freq_scale hn hd,e.freq_scale hn hd]
  linarith [(e.tally_repeats hp).1,(e.tally_repeats hq).2]

end
end OddEquation.Law
