import Conjectures.UlamPrepareTargets
import Conjectures.UlamPrepareSource
import Conjectures.UlamPrepareCorner

namespace Ulam.Moment
open Finset Function Filter Real Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k K : ℕ} {S T : Finset (Fin 3 → Fin n)} {Q : System (Fin n)}
    {z d : ℝ} {x y w : Fin n}

def req (n m : ℕ) (j l : Fin k) :=
  if l = j then B n m*(n:ℝ)^(-a k) else B n m*(n:ℝ)^(2*b k)

theorem req_le (hk : 4 ≤ k) (hn : 1 < (n:ℝ)) (m : ℕ) (j l : Fin k) :
    req n m j l ≤ B n m*(n:ℝ)^(2*b k) := by
  unfold req
  split
  · refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn.le ?_)
      (by unfold B p; positivity)
    obtain ⟨ap,_,bp,_,_⟩ := exponents hk
    linarith
  exact le_rfl

theorem assign {Q₀ : Fin k → System (Fin n)} (hn : 1 < (n:ℝ))
    (room : 512 ≤ (n:ℝ)^(2*b k)) (hm : 0 < m) (i j : Fin k)
    (tr : ∀ l, Triple (Q₀ l)) (mass : ∀ l, m ≤ 2*(Q₀ l).card)
    (small : (Q₀ i).card ≤ m)
    (size : ((Duo.supp (Q₀ i)).card:ℝ) ≤ 3*s m*log n)
    (cap : ∀ l, l ≠ i → ∀ x, (degree (Q₀ l) x:ℝ) ≤ 4*(n:ℝ)^2*p n m*(n:ℝ)^b k)
    (few : 8*((Q₀ j).filter (corner (Q₀ j) (B n m*(n:ℝ)^(-a k)))).card < m)
    (l : Fin k) :
    ∃ S : Finset (Fin 3 → Fin n), InHost S (Q₀ l) ∧
      (l = i → Source S m) ∧ (l ≠ i → Target S m k (req n m j l)) := by
  by_cases eq : l = i
  · subst l
    obtain ⟨S,h,u⟩ := prepare_source hn hm (tr i) (mass i) small size
    exact ⟨S,h,fun _ => u,fun ne => (ne rfl).elim⟩
  have np : 0 < n := Nat.cast_pos.mp (zero_lt_one.trans hn)
  have z : 0 ≤ req n m j l := by unfold req B p; split <;> positivity
  have cost : 8*((Q₀ l).filter (corner (Q₀ l) (req n m j l))).card ≤ m := by
    unfold req
    split
    · next p => subst l; exact few.le
    exact capped_corners np hm (tr l) room (cap l eq)
  obtain ⟨S,h,u⟩ := prepare_target np (tr l) (mass l) (cap l eq) z cost
  exact ⟨S,h,fun t => (eq t).elim,fun _ => u⟩

end
end Ulam.Moment
