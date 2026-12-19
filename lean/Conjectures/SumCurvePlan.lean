import Conjectures.SumCurveTeam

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

theorem coordinate (x : Tag T n t) (j : Fin 2) :
    num (fun p : Row n t => x = team f p j) ≤ Fintype.card (Tag T n t) := by
  fin_cases j
  · exact num_inj_card (fun p => team f p 1) (fun _ hp _ hr he =>
      duo_inj f (Prod.ext (hp.symm.trans hr) he))
  exact num_inj_card (fun p => team f p 0) (fun _ hp _ hr he =>
    duo_inj f (Prod.ext he (hp.symm.trans hr)))

theorem close (p : Row n t) :
    num (fun r => Meet (team f p) (team f r)) ≤ 4*Fintype.card (Tag T n t) := by
  let g := fun (r : Row n t) (i : Fin 2 × Fin 2) => team f p i.1 = team f r i.2
  have h : ∀ r, Meet (team f p) (team f r) → ∃ i ∈ univ, g r i := by
    rintro r ⟨i,j,hij⟩
    exact ⟨(i,j),mem_univ _,hij⟩
  apply (num_union univ g h).trans
  have h' : ∀ i, num (fun r => g r i) ≤ Fintype.card (Tag T n t) :=
    fun i => coordinate f _ _
  simpa using sum_max h'

/-- Complete each column to the same size, keeping every available
genuine pair up to the cap. Reserve pairs use separate tags. -/
def scheme (ht : 0 < t) (hc : n * (4*Fintype.card (Tag T n t)) ≤ t^2) :
    Plan true 2 n (Row n t) (Tag T n t) where
  K := t^2
  O := 4*Fintype.card (Tag T n t)
  d := 0
  posK := pow_pos ht _
  mark a := (index f a:ℤ)
  team := team f
  score p := p.1.val
  allowed _ _ := Int.natCast_nonneg _
  size := by simp [Row,Rows]
  scarce := hc
  below p := p.1.isLt
  value p := by
    rw [Fin.sum_univ_two]
    exact_mod_cast (show index f (team f p 0) + index f (team f p 1) = p.1.val from
      duo_score f p)
  recover := team_inj f
  fiber := Teams.fixed_score _ _
  nearby := close f

end
end SumCurve
