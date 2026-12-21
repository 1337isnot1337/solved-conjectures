import Conjectures.MooreFifthIntegral
import Conjectures.MooreFifthTerms
import Conjectures.MooreJointIntegral

namespace MooreGap.Fifth
open Finset Matrix Spectrum EvenWalk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {c : G.Coloring (Fin 2)} {σ : ℝ}

theorem integral_e (hd : 1 ≤ d) (hs : |σ| = 1) (h : Data G d 4 c σ)
    (U : Joint.Data G d 4 c σ) {l : V} (hl : l ∈ other U)
    {t : ℤ} (ht : y U l = (t:ℝ)) : ∃ n : ℤ, U.e l = (n:ℝ) := by
  have rel := relation hs U hl
  rw [ht] at rel
  have sign : ∃ r : ℤ, σ = (r:ℝ) := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with e|e
    · exact ⟨1,by simpa⟩
    · exact ⟨-1,by simpa⟩
  obtain ⟨r,hr⟩ := sign
  let q : ℚ := (5*((d:ℚ)-1)^2 - (t:ℚ)^2)/(4*r)
  have eq : (q:ℝ) = U.e l := by
    unfold q
    push_cast
    rw [← hr]
    have ne : σ ≠ 0 := by intro e; simp [e] at hs
    rw [div_eq_iff (mul_ne_zero (by norm_num) ne)]
    linarith only [rel]
  obtain ⟨p,hp,_,rts⟩ := Joint.charpoly U.herm U.eig (Joint.integral hd hs h)
  rw [← eq]
  apply rational_root hp
  rw [eq,rts]
  exact Multiset.mem_map.mpr ⟨l,mem_univ _,rfl⟩

theorem select (hd : 1 ≤ d) (hs : |σ| = 1) (h : Data G d 4 c σ)
    (U : Joint.Data G d 4 c σ) (hz : 8 ≤ (d:ℝ)-1) (sm : 8*Joint.gap V d 4 ≤ (d:ℝ)-1)
    (small : Small U) : ∃ b : ℤ, 1 ≤ |(b:ℝ)| ∧ |(b:ℝ)| ≤ Joint.gap V d 4 ∧
    ∀ l ∈ other U, (U.e l ≠ (b:ℝ) ↔ l ∈ nonlinear U) := by
  obtain ⟨l,hl,t,ht⟩ := linear h U hz small
  obtain ⟨b,hb⟩ := integral_e hd hs h U hl ht
  have rel := relation hs U hl
  rw [ht,hb] at rel
  have ne : b ≠ 0 := by
    intro e
    rw [e,Int.cast_zero,mul_zero,sub_zero] at rel
    have z : 0 < d-1 := by
      have h9 : (9:ℝ) ≤ d := by linarith
      have : 9 ≤ d := by exact_mod_cast h9
      omega
    exact nonsquare t z (by rw [Nat.cast_sub hd,Nat.cast_one];exact rel)
  refine ⟨b,by exact_mod_cast (show 1 ≤ |b| by have := abs_pos.mpr ne; omega),hb ▸ U.bound l,?_⟩
  intro j hj
  simp only [nonlinear,mem_filter,hj,true_and]
  have cur := relation hs U hj
  constructor
  · rintro diff ⟨u,hu⟩
    have tl := close hs U hl
    have uj := close hs U hj
    rw [ht] at tl
    rw [hu] at uj cur
    have eq := same_square hz sm uj tl
    apply diff
    apply mul_left_cancel₀ (show 4*σ ≠ 0 from mul_ne_zero (by norm_num)
      (fun e => by simp [e] at hs))
    linarith only [eq,rel,cur]
  · intro out eq
    rw [eq,← rel] at cur
    obtain eq|eq := sq_eq_sq_iff_eq_or_eq_neg.mp cur
    · exact out ⟨t,eq⟩
    · exact out ⟨-t,by simpa using eq⟩

end
end MooreGap.Fifth
