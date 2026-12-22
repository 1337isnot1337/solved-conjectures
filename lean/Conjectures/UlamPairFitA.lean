import Conjectures.UlamPairFit
import Conjectures.UlamPairMass

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Pairs
open Duo Real Filter
variable [DecidableEq V] {A B Q R : System V} {T U : Finset V} {g : Finset V → Finset V}
  {s h d j b : ℕ} {p : Equiv.Perm V}

variable {t : ℝ}

/-- The small support forces a quadratic supply of pairs with many
available third vertices. -/
theorem source {A : System (Fin n)} {T : Finset (Fin n)}
    (u : Budget n m t r s h) (tr : Triple A) (size : (T.card:ℝ) ≤ 10*t*log n)
    (many : m ≤ 2*(A.filter fun e => 2 ≤ (e ∩ T).card).card) :
    ∃ Q, Rich A Q T h ∧ t^2/4 ≤ Q.card ∧ (r-1)*2*T.card < Q.card := by
  obtain ⟨Q,rich,b⟩ := mass tr T h many
  rw [Fintype.card_fin] at b
  have p := u.big.pt
  have l := u.big.pl
  have nn : 0 < (n:ℝ) := by exact_mod_cast u.big.pn
  have err : (T.card:ℝ)^3 + T.card^2*h ≤ n*t^2/4 := by
    calc
      _ ≤ (10*t*log n)^3 + (10*t*log n)^2*(2*t*(log n)^5) := by
        have := u.maxh
        gcongr
      _ = 1000*t^3*(log n)^3 + 200*t^3*(log n)^7 := by ring
      _ ≤ 1000*t^3*(log n)^7 + 200*t^3*(log n)^7 := by
        gcongr
        · linarith [u.big.two]
        · decide
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right u.small (sq_nonneg t),
          show 0 ≤ t^3*(log n)^7 by positivity]
  have le : (m:ℝ) ≤ 2*(T.card^3 + T.card^2*h + Q.card*(n:ℝ)) := by exact_mod_cast b
  have cnt : t^2/4 ≤ Q.card := by
    apply le_of_mul_le_mul_left _ nn
    linarith only [le,err,u.big.mass]
  refine ⟨Q,rich,cnt,?_⟩
  have small : (r:ℝ)*2*T.card < Q.card := by
    apply lt_of_lt_of_le _ cnt
    calc
      _ ≤ (r:ℝ)*2*(10*t*log n) := by gcongr
      _ < _ := by
        linarith only [mul_le_mul_of_nonneg_right u.high p.le,show 0 < t^2 by positivity]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le r 1)))
    (by exact_mod_cast small)

theorem price {c z x D L : ℝ} (c0 : 0 < c) (lz : 1 ≤ z) (d : 1 ≤ D)
    (l : 0 ≤ L) (hit : c*L/(D+2*log z) ≤ x) : c/3*L/D ≤ x*z := by
  have dz := log_nonneg lz
  have dp : 0 < D := by linarith
  have zp : 0 < z := by linarith
  have cap : D+2*log z ≤ 3*D*z := by
    nlinarith [log_le_sub_one_of_pos zp]
  have lp : 0 < D+2*log z := by positivity
  have xp : 0 ≤ x := (show 0 ≤ c*L/(D+2*log z) by positivity).trans hit
  rw [div_le_iff₀ lp] at hit
  rw [div_le_iff₀ dp]
  linarith only [hit,mul_le_mul_of_nonneg_left cap xp]

end Pairs

end
end Ulam
