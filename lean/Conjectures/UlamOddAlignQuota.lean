import Conjectures.UlamOddAlignFamily
import Conjectures.UlamOddAlignAsymptotic

namespace Ulam.Odd.Align
open Finset Function Real
open scoped Classical
noncomputable section

variable {d n K : ℕ} {C t z N : ℝ} {A : System (Fin n)}

def η (d : ℕ) (C : ℝ) := alpha d / (1000*(1+16*C))

def W (d n : ℕ) (t z : ℝ) := denom d n t + 2*log z

def due (d n : ℕ) (C t z u : ℝ) := η d C*u*log n/(t^d*W d n t z)

def quota (d n : ℕ) (C t z : ℝ) (u : ℕ) := ⌈due d n C t z u⌉₊

theorem ηpos (d : ℕ) (hc : 1 ≤ C) : 0 < η d C :=
  div_pos (alpha_pos _) (by linarith)

theorem ηle (d : ℕ) (hc : 1 ≤ C) : η d C ≤ 1 := by
  have b : 1 ≤ (arity d:ℝ) := by unfold arity; simp
  have c : alpha d ≤ 1 := by unfold alpha; rw [div_le_iff₀ (by linarith)]; linarith
  unfold η
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem quota_le (s : Scale d K n C t z N) (a : Row d n t N A) :
    (1 ≤ quota d n C t z A.card) ∧ (quota d n C t z A.card:ℝ) ≤ N^2 := by
  let u : ℝ := A.card
  have p := ηpos d s.one
  have hu : 0 < u := a.pos s
  have hl := s.lpos
  have ht := s.tpos
  have hw : 0 < W d n t z := s.wpos
  have hg : 1 ≤ W d n t z := s.wlo
  have hp : 0 < due d n C t z u := by unfold due; positivity
  refine ⟨Nat.ceil_pos.mpr hp,(Nat.ceil_lt_add_one hp.le).le.trans ?_⟩
  have atmost : due d n C t z u ≤ N := by
    rw [due,div_le_iff₀ (by positivity)]
    calc
      _ ≤ 1*t^d*N := mul_le_mul (mul_le_mul (ηle d s.one) a.high hu.le zero_le_one)
        s.loghi hl.le (by positivity)
      _ = N*(t^d*1) := by ring
      _ ≤ _ := by have := s.pos; gcongr
  have := s.big
  nlinarith only [this,atmost,sq_nonneg (N-2)]

theorem quota_small (s : Scale d K n C t z N) (a : Row d n t N A)
    {i : ℕ} (hi : i < quota d n C t z A.card) :
    d*(i:ℝ)*(N^2*t^(d-1)) ≤ A.card/2 := by
  have b := (Nat.cast_le.mpr hi.le).trans (quota_le s a).2
  have m : (d:ℝ) ≤ N := by linarith only [s.dcap]
  have p := s.pos
  have q := s.tpos
  have hd : 1 ≤ d := by have := s.hd; omega
  refine le_of_mul_le_mul_left ?_ (pow_pos p 6)
  rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ N^6*(N*N^2*(N^2*t^(d-1)))*2 := by gcongr
    _ = 2*N^11*t^(d-1) := by ring
    _ ≤ t*t^(d-1) := mul_le_mul_of_nonneg_right
      (by linarith only [pow_pos p 11,s.room (i:=11) (j:=10000) (by decide),s.low])
      (by positivity)
    _ = t^d := by rw [← pow_succ',Nat.sub_add_cancel hd]
    _ ≤ _ := a.low

end
end Ulam.Odd.Align
