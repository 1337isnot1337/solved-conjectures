import Conjectures.UlamStages
import Conjectures.UlamStrip
import Conjectures.UlamCenters

/-! A small collection of high-degree centres contributes the required common piece by restarting from the full hosts. -/

namespace Ulam.Duo
open Finset Filter
open scoped Classical
noncomputable section

open Function Real
variable {n m s h j : ℕ} {A B F : System (Fin n)} {C S T : Finset (Fin n)}
  {x y : Fin n} {p : Equiv.Perm (Fin n)} {t c u z : ℝ}


theorem few_centres (u : Big n m t) (mid : Middle n t)
    (sh : Short n c) (pc : 0 < c) (le : c ≤ 1) (a : Triple A) (b : Triple B)
    (cb : B.card = m) (deg : ∀ y, (degree B y:ℝ) ≤ n*(log n)^2)
    (cap : z ≤ t*log n) (target : z ≤ c*t*log n/denom n t/3)
    (few : (S.card:ℝ) ≤ (log n)^2) (many : (m:ℝ)/4 ≤ ∑ x ∈ S, (degree A x:ℝ)) :
    Hit A B z := by
  by_contra miss
  obtain ⟨J,js,pos,strong⟩ := centre_selection S (fun x => (degree A x:ℝ)) u.pm many
  have one : (1:ℝ) ≤ J.card := by exact_mod_cast pos
  have maxj := (Nat.cast_le.mpr (card_le_card js)).trans few
  obtain ⟨S',sj,F,Q,q,manyQ,budget,exposed,stop⟩ := selection u a b cb deg miss cap J
    (Budget n t c J.card)
  have all : J ⊆ S' := by
    intro x hx
    by_contra unused
    obtain ⟨out,none⟩ := stop x hx unused
    obtain ⟨dense,room⟩ := available u a pos maxj exposed out (strong x hx)
    have r : Pairs (link (free A J F x) x) :=
      link_pairs (fun _ he => a _ (avoid_sub _ _ he)) _
    exact none (sh.long u mid one maxj le q manyQ r dense room)
  rw [Subset.antisymm sj all] at budget
  exact budget.not_ge (target.trans (full_budget u one pc))

theorem allowance (u : Big n m t) (le : c ≤ z) :
    c*t*log n/denom n t ≤ z*t*log n/denom n t := by
  have pt := u.pt
  have pl := u.pl
  have d : 0 ≤ denom n t := by linarith [denom_one n t]
  gcongr

theorem small_target (u : Big n m t) (le : c ≤ 1/200) :
    c*t*log n/denom n t ≤ t*log n/200 := by
  have pt := u.pt
  have pl := u.pl
  have d := denom_one n t
  rw [div_le_iff₀ (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left d (show 0 ≤ t*log n by positivity),
    mul_le_mul_of_nonneg_right le (show 0 ≤ t*log n by positivity)]

end
end Ulam.Duo
