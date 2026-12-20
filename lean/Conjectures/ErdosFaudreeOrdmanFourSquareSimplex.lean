import Conjectures.ErdosFaudreeOrdmanFourSquareMax
import Conjectures.ErdosFaudreeOrdmanStarLinear

/-! Subdivision of the simplex. Keep the common denominator implicit
by doubling all unchanged vertices on each bisection. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
open Finset Lift
noncomputable section

abbrev Ray := Fin 4 → ℕ
abbrev Corners := Fin 4 → Ray

def axes : Corners := fun i j => if i = j then 1 else 0

def split (V : Corners) (i j : Fin 4) : Corners :=
  fun r k => if r = i then V i k + V j k else 2 * V r k

def Span (V : Corners) (v : Vec) :=
  ∃ t : Vec, (∀ r, 0 ≤ t r) ∧ ∀ k, ∑ r, t r * V r k = v k

theorem initial_span {v : Vec} (nn : ∀ i, 0 ≤ v i) : Span axes v :=
  ⟨v,nn,fun k => by simp [axes]⟩

private theorem step {V : Corners} {t v : Vec} {i j : Fin 4}
    (h : ∀ k, ∑ r, t r * V r k = v k) (nn : ∀ r, 0 ≤ t r)
    (ne : i ≠ j) (small : t i ≤ t j) : Span (split V i j) v := by
  let a : Vec := fun r => if r = i then t i else if r = j then (t j - t i)/2 else t r/2
  refine ⟨a,fun r => ?_,fun k => ?_⟩
  · unfold a
    split_ifs
    · exact nn i
    · exact div_nonneg (sub_nonneg.mpr small) (by norm_num)
    · exact div_nonneg (nn r) (by norm_num)
  have eq (r : Fin 4) : a r * split V i j r k = t r * V r k +
      (if r = i then t i * V j k else 0) - (if r = j then t i * V j k else 0) := by
    by_cases hi : r = i
    · subst r
      simp [a,split,ne]
      ring
    by_cases hj : r = j
    · subst r
      simp [a,split,hi]
      ring
    simp [a,split,hi,hj]
    ring
  simp only [eq,sum_sub_distrib,sum_add_distrib,h]
  simp

theorem Span.bisect {V : Corners} {v : Vec} (h : Span V v) (i j : Fin 4) (ne : i ≠ j) :
    Span (split V i j) v ∨ Span (split V j i) v := by
  obtain ⟨t,nn,rep⟩ := h
  exact (le_total (t i) (t j)).imp (step rep nn ne) (step rep nn ne.symm)

def weight (v q : Vec) := ∑ k, v k * q k

theorem Span.interpolate {V : Corners} {v q : Vec} (h : Span V v)
    (corners : ∀ r, weight (fun k => V r k) q ≤ 0) : weight v q ≤ 0 := by
  obtain ⟨t,nn,rep⟩ := h
  have bound := sum_nonpos (s:=univ) fun r _ => mul_nonpos_of_nonneg_of_nonpos (nn r) (corners r)
  simp only [weight,mul_sum,← mul_assoc] at bound
  rw [sum_comm] at bound
  simpa only [← sum_mul,rep,weight] using bound

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle
