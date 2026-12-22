import Conjectures.UlamPrepareFinal
import Conjectures.UlamMomentUniform
import Mathlib.Data.Fin.SuccPred

namespace Ulam.Moment
open Finset Function Filter Real Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k K : ℕ} {S T : Finset (Fin 3 → Fin n)} {Q : System (Fin n)}
    {z d : ℝ} {x y w : Fin n}

variable {H R : Fin k → System (Fin n)}

theorem aligned (hk : 4 ≤ k) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {H : Fin k → System (Fin n)},
      Inputs H m → 0 < m → Window k n m →
      ∀ (i : Fin k) (R : Fin k → System (Fin n)), (∀ j, R j ⊆ H j) →
      (∀ j, m ≤ 2*(R j).card) → ((Duo.supp (R i)).card:ℝ) ≤ 3*s m*log n →
      (∀ j, j ≠ i → ∀ v, (degree (R j) v:ℝ) ≤ 4*(n:ℝ)^2*p n m*(n:ℝ)^b k) →
      (∃ j, j ≠ i ∧ ∀ q : Finset (Fin n), q.card = 2 →
        (codegree (R j) q:ℝ) ≤ (n:ℝ)^(1-a k)) →
      (∃ j, j ≠ i ∧ 8*((R j).filter (corner (R j) (B n m*(n:ℝ)^(-a k)))).card < m) →
      ∃ F, Piece H F ∧ d*s m*log n/W k n m ≤ F.card := by
  cases k with
  | zero => omega
  | succ K =>
    obtain ⟨d,dp,result⟩ := simultaneous_rows hk (K:=K) rfl
    refine ⟨d,dp,?_⟩
    filter_upwards [result,prepare (K:=K) hk] with n good pre
    intro m H inp hm win i R sub mass size cap rare few
    have tr (l) : Triple (R l) := fun e he => (inp l).1 e (sub _ he)
    have cnt : (R i).card ≤ m := (card_le_card (sub i)).trans_eq (inp i).2
    obtain ⟨S,part,edges,count,supp,rest⟩ := pre hm i i.succAbove (Fin.succAbove_ne i)
      (fun _ h => Fin.exists_succAbove_eq h) tr mass cnt size cap rare few
    have cover (l : Fin (K+1)) : l = i ∨ ∃ j, i.succAbove j = l :=
      or_iff_not_imp_left.mpr Fin.exists_succAbove_eq
    exact good hm win i i.succAbove cover S part (fun j e he => sub j (edges j e he))
      count supp rest

end
end Ulam.Moment
