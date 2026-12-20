import Conjectures.UlamPrepareBase
import Conjectures.UlamPrepareShape
import Conjectures.UlamPrepareRow
import Conjectures.UlamPrepareCodegree
import Conjectures.UlamMomentNumbers

namespace Ulam.Moment
open Finset Function Filter Real Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k K : ℕ} {S T : Finset (Fin 3 → Fin n)} {Q : System (Fin n)}
    {z d : ℝ} {x y w : Fin n}

structure Target (S : Finset (Fin 3 → Fin n)) (m k : ℕ) (z : ℝ) : Prop where
  mass : c*m ≤ (S.card:ℝ)
  lower : ∀ x ∈ rows (row S), c*(B n m)^2 ≤ ((row S x).card:ℝ)
  upper : ∀ x, ((row S x).card:ℝ) ≤ 4*(B n m)^2*(n:ℝ)^(b k)
  max : ∀ x, MaxRow (row S x) z

theorem prepare_target (hn : 0 < n) (tr : Triple Q) (mass : m ≤ 2*Q.card)
    (cap : ∀ x, (degree Q x:ℝ) ≤ 4*(n:ℝ)^2*p n m*(n:ℝ)^b k)
    (hz : 0 ≤ z) (few : 8*(Q.filter (corner Q z)).card ≤ m) :
    ∃ S : Finset (Fin 3 → Fin n), InHost S Q ∧ Target S m k z := by
  obtain ⟨T,h,top,t⟩ := orient tr mass few (Protected Q z)
    (fun e he => protectable (tr e he))
  let d := c*(B n m)^2
  let S := trim T d
  have sub : S ⊆ T := trim_sub _ _
  have hs := h.sub sub
  have cp := c_pos
  have dp : 0 ≤ d := by unfold d; positivity
  have size : ((rows (row T)).card:ℝ) ≤ n := by
    exact_mod_cast (card_le_univ (rows (row T))).trans_eq (Fintype.card_fin n)
  have loss : ((rows (row T)).card:ℝ)*d ≤ 3*c*m := by
    refine (mul_le_mul_of_nonneg_right size dp).trans ?_
    unfold d
    rw [mul_left_comm, B_eq hn]
    linarith only [mul_nonneg cp.le (Nat.cast_nonneg m)]
  refine ⟨S,hs,trim_keeps top dp loss,trim_low T d,?_,
    hs.row_max hz (fun e he => t e (sub he))⟩
  intro x
  rw [B_sq,← mul_assoc]
  exact (Nat.cast_le.mpr (hs.row_degree x)).trans (cap x)

end
end Ulam.Moment
