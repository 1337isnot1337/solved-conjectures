import Conjectures.UlamFinish

/-! Case split for one orientation of the hosts. The small-set case can be applied after an arbitrary exchange of the two host labels. -/

namespace Ulam.Duo
open Finset Filter
open scoped Classical
noncomputable section

open Function Real
variable {n m s h j : ℕ} {A B F : System (Fin n)} {C S T : Finset (Fin n)}
  {x y : Fin n} {p : Equiv.Perm (Fin n)} {t c u z : ℝ}


def Near (n : ℕ) (d : ℝ) :=
  ∀ {m : ℕ} {A B : System (Fin n)} {t : ℝ},
    Big n m t → Middle n t → Triple A → Triple B → A.card = m → B.card = m →
    (∀ y, (degree B y:ℝ) ≤ n*(log n)^2) →
    ∀ T : Finset (Fin n), (T.card:ℝ) ≤ 10*t*log n → m ≤ 2*(double A T).card →
      Hit A B (d*t*log n/denom n t)

theorem near_available (small : SmallPairs) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, Near n d := by
  obtain ⟨d,pd,good⟩ := small
  refine ⟨d,pd,?_⟩
  filter_upwards [good] with n hn
  intro m A B t u mid a b ca cb deg T size many
  let H : Fin 2 → System (Fin n) := fun i => if i = 0 then A else B
  have inputs : Inputs H m := by
    intro i
    unfold H
    split
    · exact ⟨a,ca⟩
    exact ⟨b,cb⟩
  have root : t = sqrt ((m:ℝ)/n) := by
    have pn := u.pn
    rw [u.mass,mul_div_cancel_left₀ _ (by positivity),Real.sqrt_sq u.pt.le]
  have pm : 0 < m := by exact_mod_cast u.pm
  obtain ⟨G,into,large⟩ := hn inputs pm root mid deg T size many
  exact to_hit into large

theorem oriented {d : ℝ} (u : Big n m t) (mid : Middle n t)
    (sh : Short n c) (pc : 0 < c) (le : c ≤ 1) (near : Near n d)
    (a : Triple A) (b : Triple B) (ca : A.card = m) (cb : B.card = m)
    (coverC : Covers A C) (few : (C.card:ℝ) ≤ 3*t*log n)
    (one : z ≤ 1/200) (left : z ≤ c/3) (right : z ≤ d) :
    Hit A B (z*t*log n/denom n t) := by
  by_contra miss
  have cap := small_target u one
  have deg := degree_control u a b ca coverC few
    (fun h => miss (h.mono (by linarith only [cap,u.unit])))
  rcases alternatives u a b ca cb deg miss cap coverC few with ⟨T,size,many⟩ | ⟨S,size,many⟩
  · exact miss ((near u mid a b ca cb deg T size many).mono (allowance u right))
  have budget : z*t*log n/denom n t ≤ c*t*log n/denom n t/3 :=
    (allowance u left).trans_eq (by ring)
  exact miss (few_centres u mid sh pc le a b cb deg
    (by linarith only [cap,u.unit]) budget size many)

end
end Ulam.Duo
