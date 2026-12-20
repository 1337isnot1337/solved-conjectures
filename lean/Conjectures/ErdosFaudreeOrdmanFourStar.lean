import Conjectures.ErdosFaudreeOrdmanFourCoverage
import Conjectures.ErdosFaudreeOrdmanStarData4Part0
import Conjectures.ErdosFaudreeOrdmanStarData4Part1
import Conjectures.ErdosFaudreeOrdmanStarData4Part2
import Conjectures.ErdosFaudreeOrdmanStarData4Part3
import Conjectures.ErdosFaudreeOrdmanStarData4Part4
import Conjectures.ErdosFaudreeOrdmanStarData4Part5
import Conjectures.ErdosFaudreeOrdmanStarData4Part6
import Conjectures.ErdosFaudreeOrdmanStarData4Part7
import Conjectures.ErdosFaudreeOrdmanStarData4Part8
import Conjectures.ErdosFaudreeOrdmanStarData4Part9
import Conjectures.ErdosFaudreeOrdmanStarData4Part10
import Conjectures.ErdosFaudreeOrdmanStarData4Part11
import Conjectures.ErdosFaudreeOrdmanStarData4Part12
import Conjectures.ErdosFaudreeOrdmanStarData4Part13
import Conjectures.ErdosFaudreeOrdmanStarData4Part14
import Conjectures.ErdosFaudreeOrdmanStarData4Part15

/-! The stationary four-arm bound. The large-arm test covers one
range directly. In each of the remaining rectangles the two systems
of clique-supported coordinates are mixed in the certified ratio. -/

namespace ErdosFaudreeOrdmanRectangle.Four
open Finset Lift ErdosFaudreeOrdmanRectangle.Star
noncomputable section

theorem all_regions {k : ℕ} (hk : k < 16) :
    Certificates (region k) (mix (region k)) := by
  suffices ∀ j : Fin 16, Certificates (region j.val) (mix (region j.val)) from this ⟨k,hk⟩
  intro j
  fin_cases j
  · exact region0_certificates
  · exact region1_certificates
  · exact region2_certificates
  · exact region3_certificates
  · exact region4_certificates
  · exact region5_certificates
  · exact region6_certificates
  · exact region7_certificates
  · exact region8_certificates
  · exact region9_certificates
  · exact region10_certificates
  · exact region11_certificates
  · exact region12_certificates
  · exact region13_certificates
  · exact region14_certificates
  · exact region15_certificates

variable {Y : Face → Face → ℝ} {x : Face → ℝ}

theorem star (h : Dual (masks 4) Y) (s : Stationary Y x)
    (hu : 0 < x univ) (ha : ∀ i : Fin 4, 0 < x {i} ∧ 527/1000 ≤ Y univ {i}) :
    bilinear x Y x ≤ 1/7 := by
  by_cases big : -Y univ univ ≤ 11/10 ∧ 3/4 + 3*top (-Y univ univ) ≤ ∑ i : Fin 4, Y univ {i}
  · exact large_star h s hu (fun i => (ha i).1) big.1 big.2
  push Not at big
  obtain ⟨k,hk,a⟩ := region_exists h (fun i => (ha i).2) big
  obtain ⟨v,hv,gram⟩ := mixed_coordinates hk
  have ht := certified (B:=region k) h s a hu (fun i => (ha i).1) hv gram
    (all_regions hk) (by change 0 < (7:ℕ); decide) (theta_pos hk) (by change 500 ≤ (527:ℕ); decide)
  change bilinear x Y x ≤ ((1:ℕ):ℝ) / ((7:ℕ):ℝ) at ht
  norm_num at ht
  exact ht

end
end ErdosFaudreeOrdmanRectangle.Four
