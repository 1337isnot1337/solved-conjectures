import Conjectures.MooreBiPair
import Conjectures.MooreBiPoly
import Conjectures.MooreBiBound

/-! The nonprincipal spectrum in the bipartite case. The only deleted
indices account for one copy each of d and −d. -/

namespace MooreGap.Bi
open Finset Polynomial Spectrum EvenWalk
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d m : ℕ} {c : G.Coloring (Fin 2)} {σ : ℝ}

theorem graph (hd : 0 < d) (hs : |σ| = 1) (h : Data G d m c σ) :
    ∃ p : ℤ[X], p.Monic ∧ (p.map (Int.castRingHom ℝ)).Splits ∧
      (let R := (p.map (Int.castRingHom ℝ)).roots
       R.card + 2 = Fintype.card V ∧
       (∀ a ∈ R, |Roots.P ((d:ℝ)-1) m a| ≤ |(Fintype.card V:ℝ) - 2*T d m|/2) ∧
       ∀ l, (R.map (Roots.P ((d:ℝ)-1) l)).sum + Roots.P ((d:ℝ)-1) l d +
         Roots.P ((d:ℝ)-1) l (-(d:ℝ)) = Matrix.trace (Walk.P ((d:ℝ)-1) (G.adjMatrix ℝ) l)) := by
  have herm : (G.adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  have lift : (G.adjMatrix ℤ).charpoly.map (Int.castRingHom ℝ) = (G.adjMatrix ℝ).charpoly := by
    rw [← Matrix.charpoly_map]
    congr 1
    ext u v
    simp
  have pl := positive h.regular
  have mi := negative c h.regular
  obtain ⟨i,hi⟩ := pick herm (w := 1) one_ne_zero
  obtain ⟨j,hj⟩ := pick herm (signs_ne c)
  have pos := equal herm pl (eigen herm i) hi
  have neg := equal herm mi (eigen herm j) hj
  have diff : (d:ℝ) ≠ -(d:ℝ) := by linarith [show 0 < (d:ℝ) by exact_mod_cast hd]
  have ji : j ≠ i := fun eq => diff (pos.symm.trans ((congrArg herm.eigenvalues eq.symm).trans neg))
  obtain ⟨p,hp,sp,roots,all⟩ :=
    remove_two herm (G.adjMatrix ℤ).charpoly_monic lift pos neg ji
  refine ⟨p,hp,sp,?_⟩
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [roots,Multiset.card_map,← Finset.card_def,show 2 = 1+1 from rfl,← Nat.add_assoc,
      card_erase_add_one (mem_erase.mpr ⟨ji,mem_univ _⟩),card_erase_add_one (mem_univ _),card_univ]
  · intro a ha
    rw [roots] at ha
    obtain ⟨l,hl,rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨lj,hl⟩ := mem_erase.mp hl
    obtain ⟨x,ex,wx,sx,nx⟩ := other herm pl mi diff hi hj (mem_erase.mp hl).1 lj
    exact bound hs h ex wx sx nx
  · intro l
    rw [← trace_walk herm,all]
    simp only [Multiset.map_add,Multiset.map_singleton,Multiset.sum_add,Multiset.sum_singleton]
    ac_rfl

end
end MooreGap.Bi
