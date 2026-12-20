import Conjectures.TripleOuter
import Conjectures.ABSSOuterBoard

/-! Packing at all orders above the grouping scale. -/

namespace PackingBoundedCodegree
open ABSS Finset Real Filter SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def sparseBoard (g : V → V) (F H : SimpleGraph V) (s : SparseRows F.Adj) :
    Board V where
  g := g
  R := F.Adj
  L := H.Adj
  rs := fun h => h.symm
  ls := fun h => h.symm
  ri := fun _ h => h.ne rfl
  li := fun _ h => h.ne rfl
  tri := Or.inr s

omit [DecidableEq V] in
private theorem count (F : SimpleGraph V) [DecidableRel F.Adj] (x : V) :
    (@Finset.filter V (F.Adj x) (fun _ => Classical.propDecidable _) univ).card = F.degree x := by
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp

theorem large_of_nibble (done : Nibble) : Large := by
  unfold Large
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Outer.shaped done),
    eventually_ge_atTop (5:ℕ)] with D solve hd
  intro V _ _ F H _ _ sparse order guest host
  obtain ⟨n,B,lo,hi,g,p,q⟩ := Outer.size (by exact_mod_cast hd : (5:ℝ) ≤ D) order
  obtain ⟨f,good⟩ := solve (sparseBoard g F H sparse) lo hi n
    (fun x => (Nat.cast_le.mpr ((count F x).le.trans (guest x)))) p q
    (fun i => (Nat.cast_le.mpr (count H i).le).trans (host i))
  exact ⟨f,fun _ _ h => good h⟩

end
end PackingBoundedCodegree
