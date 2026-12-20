import Conjectures.UlamStarPiece
import Conjectures.UlamRandom
import Conjectures.UlamRegime

/-! A largest common piece satisfies the star and random overlap estimates simultaneously. -/

namespace Ulam.Duo
open Finset Filter
open scoped Classical
noncomputable section

open Function Real
variable {n m : ℕ} {H : Fin 2 → System (Fin n)} {F : System (Fin n)}
  {t x u c : ℝ}


def Maximal (H : Fin 2 → System (Fin n)) (F : System (Fin n)) :=
  Piece H F ∧ ∀ G, Piece H G → (G.card:ℝ) ≤ F.card

theorem maximal (H : Fin 2 → System (Fin n)) : ∃ F, Maximal H F := by
  let A := univ.filter (Piece H)
  have pos : A.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,fun _ => ⟨Equiv.refl _,?_⟩⟩⟩
    simp
  obtain ⟨F,hF,best⟩ := exists_max_image A Finset.card pos
  refine ⟨F,(mem_filter.mp hF).2,?_⟩
  exact fun G g => Nat.cast_le.mpr (best G (mem_filter.mpr ⟨mem_univ _,g⟩))

theorem elementary (a : Inputs H m) (hm : 0 < m) (hn : 0 < n)
    (eq : t = sqrt ((m:ℝ)/n)) (best : Maximal H F) :
    1 ≤ (F.card:ℝ) ∧ t/2 ≤ F.card ∧ t^4/n ≤ F.card := by
  obtain ⟨G,g,hg⟩ := star_piece (by decide) a hm
  obtain ⟨R,r,hr⟩ := random a (by decide) hm
  have pt : 0 < t := by rw [eq]; positivity
  rw [← eq] at hg
  have star := hg.trans (best.2 G g)
  have ne : 0 < F.card := by
    exact_mod_cast lt_of_lt_of_le (by positivity : 0 < t/2) star
  refine ⟨by exact_mod_cast ne,star,?_⟩
  have d : t^2 = (m:ℝ)/n := by rw [eq,sq_sqrt (by positivity)]
  have e : t^4/n = (m:ℝ)*((m:ℝ)/n^3)^(2-1:ℕ) := by
    rw [show 4 = 2*2 by rfl,pow_mul,d,show 2-1 = (1:ℕ) by rfl,pow_one]
    field_simp
  rw [e]
  exact hr.trans (best.2 R r)

end
end Ulam.Duo
