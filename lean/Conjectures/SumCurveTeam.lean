import Conjectures.SumCurvePairs

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open Rohrbach

variable {T : Type} [Fintype T] (f : T → ℕ)

theorem duo_inj : Function.Injective (duo (n:=n) (t:=t) f) := by
  intro p r he
  have hi : p.1 = r.1 := Fin.ext (by rw [← duo_score f p,he,duo_score])
  by_cases hp : realRow f p
  · by_cases hr : realRow f r
    · obtain ⟨x,y⟩ := p
      obtain ⟨z,w⟩ := r
      change x = z at hi
      subst z
      simp only [duo,dite_eq_left hp,dite_eq_left hr,Prod.mk.injEq,Sum.inl.injEq] at he
      have hv : (actual f (n:=n) (t:=t) (x,y) hp).val = (actual f (x,w) hr).val :=
        Prod.ext he.1 he.2
      have hu := (take f (t^2) x.val).injective (Subtype.ext hv)
      have hval := congrArg Fin.val hu
      exact Prod.ext rfl (Fin.ext hval)
    simp [duo,hp,hr,reserve] at he
  by_cases hr : realRow f r
  · simp [duo,hp,hr,reserve] at he
  rw [duo,dite_eq_right hp,duo,dite_eq_right hr] at he
  exact reserve_inj he

theorem no_swap (p r : Row n t) : duo f p ≠ (duo f r).swap := by
  intro he
  by_cases hp : realRow f p
  · by_cases hr : realRow f r
    · simp only [duo,dite_eq_left hp,dite_eq_left hr,Prod.swap,Prod.mk.injEq,Sum.inl.injEq] at he
      have h₁ := (actual f p hp).property.2
      have h₂ := (actual f r hr).property.2
      unfold ascending at h₁ h₂
      rw [he.1,he.2] at h₁
      exact h₂.not_ge h₁.le
    simp [duo,hp,hr,reserve] at he
  by_cases hr : realRow f r <;> simp [duo,hp,hr,reserve] at he

def team (p : Row n t) : Fin 2 ↪ Tag T n t where
  toFun i := if i = 0 then (duo f p).1 else (duo f p).2
  inj' := by
    intro i j he
    have hn := duo_ne f p
    fin_cases i <;> fin_cases j <;> simp_all

theorem team_inj (p r : Row n t) (he : ∀ i, ∃ j, team f p i = team f r j) : p = r := by
  obtain ⟨i,hi⟩ := he 0
  obtain ⟨j,hj⟩ := he 1
  have hn : i ≠ j := by
    intro h
    subst j
    exact (by decide : (0 : Fin 2) ≠ 1) ((team f p).injective (hi.trans hj.symm))
  fin_cases i <;> fin_cases j
  · exact (hn rfl).elim
  · exact duo_inj f (Prod.ext hi hj)
  · exact (no_swap f p r (Prod.ext hi hj)).elim
  exact (hn rfl).elim

end
end SumCurve
