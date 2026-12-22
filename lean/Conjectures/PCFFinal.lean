import Conjectures.PCFFull
import Conjectures.PCFTestReads
import Conjectures.PCFLocalLemma

/-! Passing from the per-test bound to a single successful outcome. -/

namespace PCF

theorem TestBound.partial_lists {a ε : ℝ} {k R q m r J : ℕ}
    (h : TestBound a (k:ℝ)⁻¹ ε R r J)
    (s : Scale a (k:ℝ)⁻¹ ε R q m r J) (hk : 0 < k) :
    ∃ ξ K : ℝ, 0 < ξ ∧ 0 < K ∧ ∃ Q₀ : ℕ, Partial ε ξ K Q₀ := by
  obtain ⟨c,d,hc,hd,b,probability⟩ := h
  obtain ⟨K,hK,Q₀,choose⟩ := simultaneous (2*r+1) c d hc hd b
  obtain ⟨ξ,hξ,price⟩ := incidence_constant s.pos J
  obtain ⟨t,threshold⟩ := block_threshold s.apos Q₀
  refine ⟨ξ,K,hξ,hK,t,?_⟩
  intro V C _ _ _ _ N A T B Q L M large data
  obtain ⟨le,pos,cap⟩ := threshold Q large
  let _ : NeZero k := ⟨hk.ne'⟩
  let _ : NeZero R := ⟨s.rpos.ne'⟩
  let _ : NeZero Q := ⟨pos.ne'⟩
  have law := FirstLaw.uniform (k := k) data.lists
  let draw := firstDraw (k := k) data.lists
  obtain ⟨u,ok⟩ := choose le data (badTest (R:=R) N A B draw r J ε)
    (fun S _ => badTest_reads N A B draw R r J ε S)
    (probability data law cap price)
  exact law.success data.simple u ok

end PCF
