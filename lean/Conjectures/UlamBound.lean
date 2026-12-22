import Conjectures.UlamGreedy
import Conjectures.UlamDrop

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

variable {c T : ℝ} {S : Finset ℝ}

def total (S : Finset ℝ) (T : ℝ) (m : ℕ) := ∑ M ∈ S, credit m M T

theorem total_drop (pos : ∀ M ∈ S, 0 < M) (pt : 0 < T) (pc : 0 < c)
    (h : 0 < m) (le : r ≤ m) {M : ℝ} (mem : M ∈ S)
    (enough : c * need m M T ≤ r) :
    total S T (m-r) + c/24 ≤ total S T m := by
  have low : c * need m M T ≤ (m:ℝ) - ↑(m-r : ℕ) := by
    rwa [Nat.cast_sub le,sub_sub_cancel]
  have l : (↑(m-r : ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le _ _
  have one := credit_drop (by positivity) (by positivity) l (pos M mem) pt pc low
  have rest : ∑ x ∈ S.erase M, credit (m-r : ℕ) x T ≤ ∑ x ∈ S.erase M, credit m x T :=
    sum_le_sum (fun x hx => credit_mono (by positivity) l (pos x (mem_of_mem_erase hx)) pt.le)
  unfold total
  rw [← add_sum_erase _ _ mem,← add_sum_erase _ (fun x => credit m x T) mem,add_right_comm]
  exact add_le_add one rest

theorem decompose (hk : 0 < k) (pos : ∀ M ∈ S, 0 < M) (pt : 0 < T) (pc : 0 < c)
    (step : ∀ {m} {H : Fin k → System V}, Inputs H m → 0 < m →
      ∃ F, Piece H F ∧ ∃ M ∈ S, c * need m M T ≤ F.card)
    (h : Inputs H m) : ∃ r, Split H r ∧ (r:ℝ) ≤ (24*S.card/c)*T := by
  have start : 0 ≤ total S T 0 :=
    sum_nonneg (fun M hM => credit_nonneg (by simp) (pos M hM) pt.le)
  have pay {m} {H : Fin k → System V} (i : Inputs H m) (p : 0 < m) :
      ∃ F, Piece H F ∧ total S T (m-F.card) + c/24 ≤ total S T m := by
    obtain ⟨F,g,M,b,d⟩ := step i p
    have le := (g.card_le ⟨0,hk⟩).trans_eq (i _).2
    exact ⟨F,g,total_drop pos pt pc p le b d⟩
  obtain ⟨r,s,u⟩ := greedy (total S T) (by positivity : 0 < c/24) start pay h
  have all := u.trans (sum_le_sum (fun M hM => credit_le m M (by positivity) (pos M hM) pt.le))
  rw [sum_const,nsmul_eq_mul] at all
  refine ⟨r,s,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ pc]
  linarith only [all]

end
end Ulam
