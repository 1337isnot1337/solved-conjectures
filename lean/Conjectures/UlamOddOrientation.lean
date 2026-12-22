import Conjectures.UlamOddOrientationDefs
import Conjectures.UlamOddPolylog

namespace Ulam.Odd
open Finset Filter Real Duo
open scoped Classical

theorem intermediate {d : ℕ} (hd : 2 ≤ d) (low : Case d false) (high : Case d true) :
    Intermediate d := by
  obtain ⟨u,pu,su,lo⟩ := low
  obtain ⟨v,pv,_,hi⟩ := high
  let x := min u v
  have px : 0 < x := lt_min pu pv
  have xu : x ≤ u := min_le_left _ _
  have xv : x ≤ v := min_le_right _ _
  refine ⟨x,px,?_⟩
  filter_upwards [Low.windows hd,lo,hi] with n lim small large
  intro m H t inputs hm et mid
  have w := lim mid
  have pt := w.positive
  have pl := w.pl
  have pd := zero_lt_one.trans_le (denom_one d n t)
  let h := ⌈x*t*log n/denom d n t⌉₊
  have bound : (h:ℝ) ≤ 2*t*log n := by
    have a : x*t*log n/denom d n t ≤ t*log n := by
      rw [mul_assoc]
      exact (div_le_self (by positivity) (denom_one _ _ _)).trans
        (mul_le_of_le_one_left (by positivity) (xu.trans su))
    have b : (h:ℝ) < x*t*log n/denom d n t + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [a,b,one_le_mul_of_one_le_of_one_le w.pt w.ge]
  have oriented {A B : System (Fin n)} (a : Uniform (arity d) A ∧ A.card = m)
      (b : Uniform (arity d) B ∧ B.card = m)
      (no : ¬Hit A B h) (zero : 0 ∉ sizes B (arity d) h) : False := by
    have cap := degree_bound w.pn hm a.1 b.1 b.2 et bound no zero
    apply no
    by_cases g : ∃ i, m*(log n)^(d+2)/t < degree B i
    · exact large a.1 b.1 a.2 b.2 hm et mid px xv zero cap g
    push Not at g
    exact small a.1 b.1 a.2 b.2 hm et mid px xu zero cap g
  suffices Hit (H 0) (H 1) h from Hit.piece (H:=H) (this.mono (Nat.le_ceil _))
  by_contra no
  by_cases z : 0 ∈ sizes (H 1) (arity d) h
  · exact oriented (inputs 1) (inputs 0) (fun p => no p.symm)
      (fun y => no (share (inputs 0).1 (inputs 1).1 y z))
  exact oriented (inputs 0) (inputs 1) no z

end Ulam.Odd
