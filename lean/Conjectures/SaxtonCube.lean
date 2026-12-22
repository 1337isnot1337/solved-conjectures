import Conjectures.SaxtonTop
import Conjectures.SaxtonTranspose

namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

def Bit (x : J → K) := ∀ j, x j = 0 ∨ x j = 1

def point (c : I → J → K) (b : I → K) (D : Finset J) (x : J → K) (i : I) :=
  (∑ j ∈ D, c i j * x j) + b i

/-- A maximal nonzero permanent supplies a Boolean point avoiding every
affine translate of the corresponding rows at once. -/
theorem avoids_square [Finite J] (b : I → K) (e : R ≃ B)
    (hp : (square c R B e).permanent ≠ 0) :
    ∃ x : J → K, Bit x ∧ ∀ i ∈ R, point c b B x i ≠ 0 := by
  classical
  let d := target (fun _ => 1) B
  have hd : d.degree = R.card := by
    rw [deg_target]
    simpa [budget] using Fintype.card_congr e.symm
  have hw : (affinePoly c b R B).coeff d ≠ 0 := by
    rw [affine_top _ _ _ _ hd]
    rwa [permanent_eq,← swap_weight _ e] at hp
  have ht : (affinePoly c b R B).totalDegree = d.degree := by
    apply le_antisymm
    · rw [hd];exact deg_affine _ _ _ _
    · exact le_totalDegree (mem_support_iff.mpr hw)
  have hs (j : J) : d j < ({0,1}:Finset K).card := by
    simp [d,target_apply]
    split <;> decide
  obtain ⟨x,hx,hy⟩ := combinatorial_nullstellensatz_exists_eval_nonzero _ d hw ht
    (fun _ => {0,1}) hs
  refine ⟨x,fun j => by simpa using hx j,?_⟩
  simpa [affinePoly,col,flip,map_prod,map_sum,prod_ne_zero_iff,point] using hy
end
end Saxton
