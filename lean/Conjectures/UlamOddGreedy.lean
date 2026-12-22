import Conjectures.UlamOddSplit
import Conjectures.UlamBound

/-! The same potential drop pays for one common piece at each positive edge count. -/

namespace Ulam.Odd
open Finset Filter
open scoped Classical
noncomputable section

variable {V : Type} {d m r : ℕ} {H : Fin 2 → System V} {F : System V}

theorem greedy (φ : ℕ → ℝ) {b : ℝ} (hb : 0 < b) (start : 0 ≤ φ 0)
    (step : ∀ {m : ℕ} {H : Fin 2 → System V}, Inputs d H m → 0 < m →
      ∃ F, Piece H F ∧ φ (m-F.card) + b ≤ φ m)
    (h : Inputs d H m) : ∃ r, Split H r ∧ (r:ℝ)*b ≤ φ m := by
  induction m using Nat.strong_induction_on generalizing H with
  | h m ih =>
    by_cases z : m = 0
    · subst m
      exact ⟨0,empty_split h,by simpa using start⟩
    obtain ⟨F,g,cost⟩ := step h (Nat.pos_of_ne_zero z)
    have pos : 0 < F.card := by
      by_contra! lo
      rw [Nat.eq_zero_of_le_zero lo,Nat.sub_zero] at cost
      linarith only [cost,hb]
    obtain ⟨p,hp⟩ := g.images
    obtain ⟨r,part,lim⟩ := ih (m-F.card) (by omega) (residual p hp h)
    exact ⟨r+1,prepend p hp (card_pos.mp pos) part,by push_cast; linarith only [cost,lim]⟩

theorem decompose {M T c : ℝ} (pm : 0 < M) (pt : 0 < T) (pc : 0 < c)
    (step : ∀ {m : ℕ} {H : Fin 2 → System V}, Inputs d H m → 0 < m →
      ∃ F, Piece H F ∧ c * need m M T ≤ F.card)
    (h : Inputs d H m) : ∃ r, Split H r ∧ (r:ℝ) ≤ (24/c)*T := by
  have pay {m} {H : Fin 2 → System V} (i : Inputs d H m) (p : 0 < m) :
      ∃ F, Piece H F ∧ credit (m-F.card : ℕ) M T + c/24 ≤ credit m M T := by
    obtain ⟨F,g,b⟩ := step i p
    have le := (g.card_le 0).trans_eq (i _).2
    have enough : c * need m M T ≤ (m:ℝ) - ↑(m-F.card : ℕ) := by
      rwa [Nat.cast_sub le,sub_sub_cancel]
    have l : (↑(m-F.card : ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le _ _
    exact ⟨F,g,credit_drop (by positivity) (by positivity) l pm pt pc enough⟩
  have start := credit_nonneg (show (0:ℝ) ≤ (↑(0:ℕ):ℝ) by simp) pm pt.le
  obtain ⟨r,s,u⟩ := greedy (fun m => credit m M T) (by positivity : 0 < c/24) start pay h
  have all := u.trans (credit_le m M (by positivity) pm pt.le)
  refine ⟨r,s,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ pc]
  linarith only [all]

end
end Ulam.Odd
