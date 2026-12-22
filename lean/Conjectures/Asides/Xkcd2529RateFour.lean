import Conjectures.Asides.Xkcd2529Dominant

/-! # A real algebraic characterization and rational enclosure of the fourth rate -/

namespace MarbleWalk.Perfect
open Sweep Sweep.D4
noncomputable section

theorem rate_four_eq {x : ℝ} (hx : 8 ≤ x) (h : characteristic x = 0) : rate 4 = x := by
  have hp : 0 < weighted x 0 := by
    have ht := (control hx h 0).1
    have hd : countD 6 = 330070628 := D4_base.2.2.2.2.2.2
    linarith
  apply compare_rate (s := 8) (a := weighted x 0)
    (b := 2*774*6^6 + 4*weighted x 0 + 4*516*4^6) (by decide) (by linarith) hp (by positivity)
  intro n
  rw [show n+8 = n+6+2 from rfl,four]
  push_cast
  let z := 2*value C4.rep (n+6) + 2*countD (n+6) + 4*value E4.rep (n+6)
  change _ ≤ z ∧ z ≤ _
  have hu := control hx h n
  rw [geometric h] at hu
  have hc := C4_le (n+6)
  rw [pow_add] at hc
  have he := E4_exact (n+6)
  rw [pow_add] at he
  have hc' := pow_le_pow_left₀ (by norm_num) (show 6 ≤ x by linarith) n
  have he' := pow_le_pow_left₀ (by norm_num) (show 4 ≤ x by linarith) n
  unfold z
  constructor <;> linarith [Sweep.nonneg C4.rep (n+6),Sweep.nonneg E4.rep (n+6)]

theorem rate_four : characteristic (rate 4) = 0 ∧
    8.066306486245609470 < rate 4 ∧ rate 4 < 8.066306486245609471 := by
  let a : ℝ := 8.066306486245609470
  let b : ℝ := 8.066306486245609471
  have h : Continuous characteristic := by unfold characteristic;fun_prop
  have ha : characteristic a < 0 := by norm_num [characteristic,a]
  have hb : 0 < characteristic b := by norm_num [characteristic,b]
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc (show a ≤ b by norm_num [a,b])
    h.continuousOn (show 0 ∈ Set.Icc (characteristic a) (characteristic b) from ⟨ha.le,hb.le⟩)
  have hx' := hx.1
  have hl : a < x := lt_of_le_of_ne hx.1 (by rintro rfl; linarith)
  have hr : x < b := lt_of_le_of_ne hx.2 (by rintro rfl; linarith)
  rw [rate_four_eq ((show 8 ≤ a by norm_num [a]).trans hx') e]
  exact ⟨e,hl,hr⟩

theorem five_marbles : H 4 5 = 1690452 := by
  have c := C4_rec 0
  have e := E4_exact 3
  have d : value D4.rep 3 = 628816 := D4_base.2.2.2.1
  have ht : (H 4 5 : ℝ) = 2*value C4.rep 3 + 2*value D4.rep 3 + 4*value E4.rep 3 := by
    rw [four 3]
    push_cast
    rfl
  have he : (H 4 5 : ℝ) = 1690452 := by linarith [C4_base.2.2,C4_base.2.1]
  exact_mod_cast he

end
end MarbleWalk.Perfect
