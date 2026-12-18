import Conjectures.RohrbachRound
import Conjectures.RohrbachSparse
import Conjectures.PostagePlaces

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


/-- Turn real weights into a finite placement. Distinct copies of a
mark are labels. Only two of the copies are used in any one team. -/
theorem Weights.place (p : Weights n w) (hd : Dirichlet) (hn : 0 < n) (hQ : 0 < Q)
    (hk : threshold 2 Q ≤ k) (hw : total n w < k) : Placed true 2 n k Q := by
  obtain ⟨x,hx,h₁,h₂⟩ := room hw Q
  let t := (Q+1)*x
  let T := Labels n (copies w t)
  let f : T → ℕ := mark w t
  have ht : 0 < t := mul_pos (Nat.succ_pos _) hx
  have hc : Fintype.card T ≤ k*t := p.budget h₂
  have hK : n * (4 * Fintype.card T) ≤ t^2 := by
    calc
      _ ≤ n*(4*(k*t)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)
      _ = n*(4*k)*t := by ring
      _ ≤ t*t := Nat.mul_le_mul_right t h₁
      _ = t^2 := (sq _).symm
  obtain ⟨u⟩ := select_pairs (n:=n) (K:=t^2) (f:=f)
    (fun _ hz => p.enough f (fun _ hi => abundant w hi) hz)
  have hs : 0 < Q*x := mul_pos hQ hx
  have hst : (Q+1)*(Q*x) = Q*t := by unfold t;ring
  exact Stage.from_plan hd (by decide) hn hQ hk (u.plan (pow_pos ht 2) hK)
    (Nat.zero_le _) (fewer_slots (by decide) (Nat.mul_le_mul_right x (Nat.le_succ _)) hst)
    hs hst.ge hc

end
end Rohrbach
