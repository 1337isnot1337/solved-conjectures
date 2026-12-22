import Conjectures.EightCycleBoundaryTrial

namespace EightCycle.Boundary.Random
open Finset PCF Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {C t E F : ℕ}

theorem hits_probability (ha : Fintype.card A = t^192) (hb : Fintype.card B = t^192)
    (ht : 400 ≤ t) (hc : C ≤ t) (hf : 768*(E+2) ≤ F) :
    prob (fun w : A × B → Fin ((t^64)^2) => ¬Hits (draw C t w) t E F) ≤ 1/32 := by
  have hp : 0 < t := by omega
  let _ : NeZero t := ⟨hp.ne'⟩
  let event (V Y : Finset B) (u : Block A B t) :=
    V.card ≤ E*t^64 ∧ Y.card ≤ t^60 ∧
      F*t^64 < (univ.filter (hit (rows C t u) V Y)).card
  rw [row_prob C t (fun R => ¬Hits R t E F)]
  refine (prob_mono ?_).trans (choices hb hb ht event ?_)
  · intro u bad
    unfold Hits at bad
    push Not at bad
    exact bad
  intro x y
  by_cases admissible : x ≤ E*t^64 ∧ y ≤ t^60
  · have e : 192*(x+y)+400 ≤ 2*(F*t^64) := by
      have hl : 1 ≤ t^64 := Nat.pow_pos hp
      have hd : y ≤ t^64 := admissible.2.trans (Nat.pow_le_pow_right hp (by decide))
      nlinarith only [Nat.mul_le_mul_right (t^64) hf,admissible.1,hd,hl,
        Nat.zero_le (E*t^64)]
    refine ⟨(1/(t:ℝ)^2)^(F*t^64),by positivity,set_cost ht e,?_⟩
    intro V Y hV hY
    have budget : 3*t^192*Y.card*V.card*C^2*t^2 ≤ F*t^64*t^256 := by
      rw [hV,hY]
      calc
        _ ≤ 3*t^192*t^60*(E*t^64)*t^2*t^2 := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul_left _ admissible.2) admissible.1)
            (Nat.pow_le_pow_left hc _))
        _ = 3*E*t^64*t^256 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have tail := hits_fixed ha (room hp hc) Y V (by positivity : 0 < t^2) budget
    rw [Nat.cast_pow] at tail
    refine (prob_mono ?_).trans tail
    intro u bad
    have eq : univ.filter (hit (rows C t u) V Y) =
        univ.filter fun i => twice C t Y V (u i) := by
      exact filter_congr fun _ _ => Iff.rfl
    rw [← eq]
    exact bad.2.2
  refine ⟨0,le_rfl,by simp,?_⟩
  intro V Y hV hY
  have bad (u : Block A B t) : ¬event V Y u :=
    fun h => admissible ⟨hV ▸ h.1,hY ▸ h.2.1⟩
  simp [prob,bad,avg_const]

end
end EightCycle.Boundary.Random
