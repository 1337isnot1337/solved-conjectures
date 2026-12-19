import Conjectures.RohrbachTeams

namespace Rohrbach.Teams
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


variable {α : Type} [Fintype α] {f : α → ℕ} (p : Teams n K f)

theorem one_coordinate (x : α) (j : Fin 2) :
    num (fun v => x = p.team v j) ≤ Fintype.card α := by
  fin_cases j
  · exact num_inj_card (fun v => p.team v 1) (fun u hu v hv => p.inj u v (hu.symm.trans hv))
  exact num_inj_card (fun v => p.team v 0)
    (fun u hu v hv h => p.inj u v h (hu.symm.trans hv))

theorem close (u : Rows n K) :
    num (fun v => Meet (p.team u) (p.team v)) ≤ 4 * Fintype.card α := by
  let g := fun (v : Rows n K) (i : Fin 2 × Fin 2) => p.team u i.1 = p.team v i.2
  have h : ∀ v, Meet (p.team u) (p.team v) → ∃ i ∈ univ, g v i := by
    rintro v ⟨i,j,hij⟩
    exact ⟨(i,j),mem_univ _,hij⟩
  apply (num_union univ g h).trans
  have h' : ∀ i, num (fun v => g v i) ≤ Fintype.card α := fun i => p.one_coordinate _ _
  simpa using sum_max h'

theorem fixed_score (n K z : ℕ) : num (fun u : Rows n K => u.1.val = z) ≤ K := by
  have h := num_inj_card (p:=fun u : Rows n K => u.1.val = z)
    (fun u => u.2) (fun _ hu _ hv he => Prod.ext (Fin.ext (hu.trans hv.symm)) he)
  simpa using h

def plan (hK : 0 < K) (hc : n * (4*Fintype.card α) ≤ K) :
    Plan true 2 n (Rows n K) α where
  K := K
  O := 4*Fintype.card α
  d := 0
  posK := hK
  mark x := (f x:ℤ)
  team := p.team
  score u := u.1.val
  allowed _ _ := Int.natCast_nonneg _
  size := by simp [Rows]
  scarce := hc
  below u := u.1.isLt
  value := p.value
  recover := p.recover
  fiber := fixed_score n K
  nearby := p.close

end
end Rohrbach.Teams
