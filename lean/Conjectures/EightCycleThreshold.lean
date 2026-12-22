import Conjectures.EightCycleConverse
import Conjectures.EightCycleGuarantee

/-! The exponent classification for ordinary eight-cycle connectivity
and the incident-edge strengthening, both including equality. -/

namespace EightCycle
open Finset Filter
open scoped Classical
noncomputable section

open Real

theorem not_guaranteed {β : ℝ} (hb : 1/3 < β) (ht : β < 1) (incident : Bool) :
    ¬ Guarantee β incident := by
  rintro ⟨c,hc,N,lower⟩
  obtain ⟨η,hη,ex⟩ := converse hb ht
  obtain ⟨n,hN,pos,big,spec⟩ :=
    ((eventually_ge_atTop N).and ((eventually_gt_atTop 0).and
      ((Power.eventually_power hη (2/c)).and ex))).exists
  obtain ⟨X,fi,G,card,_,num,cap⟩ := spec
  obtain ⟨H,sub,conn,_,size⟩ := lower X G (by rwa [card]) (by rwa [card])
  rw [card] at size
  have gap := size.trans (cap H sub conn)
  have pn : 0 < (n:ℝ) := by positivity
  have le : 2 ≤ c*(n:ℝ)^η := (div_le_iff₀' hc).mp big
  have eq : (n:ℝ)^(2-2*β) = (n:ℝ)^η * (n:ℝ)^(2-2*β-η) := by
    rw [← rpow_add pn]
    congr 1
    ring
  rw [eq,← mul_assoc] at gap
  exact not_lt.mpr gap (lt_mul_of_one_lt_left (by positivity) (by linarith only [le]))

theorem threshold {β : ℝ} (_hb : 0 < β) (ht : β < 1) (incident : Bool) :
    Guarantee β incident ↔ β ≤ 1/3 := by
  constructor
  · exact fun h => le_of_not_gt fun high => not_guaranteed high ht incident h
  intro h
  cases incident
  · exact ordinary_positive h
  · exact incident_positive h

theorem ordinary_threshold {β : ℝ} (hb : 0 < β) (ht : β < 1) :
    Guarantee β false ↔ β ≤ 1/3 := threshold hb ht false

theorem incident_threshold {β : ℝ} (hb : 0 < β) (ht : β < 1) :
    Guarantee β true ↔ β ≤ 1/3 := threshold hb ht true

end
end EightCycle
