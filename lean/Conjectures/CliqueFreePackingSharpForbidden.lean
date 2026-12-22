import Conjectures.CliqueFreePackingConflictGraph

/-! View a correspondence assignment as a graph on the pairs
(vertex, color). Projecting an edge gives an edge of the base graph.
The matching condition makes the projection injective on every
neighborhood. -/

namespace CliqueFreePacking.Sharp
open Finset Drift Sampling
open scoped Classical
noncomputable section

variable {B : Type} {k : ℕ} {G : SimpleGraph B} {M : B → Fin k → B → Fin k → Prop}

structure Forbidden (G : SimpleGraph B) (M : B → Fin k → B → Fin k → Prop) : Prop where
  edges : ∀ b i c j, M b i c j → G.Adj b c
  symm : ∀ b i c j, M b i c j → M c j b i
  unique : ∀ b i c j l, M b i c j → M b i c l → j = l

namespace Forbidden

def part (k : ℕ) (b : B) : Finset (B × Fin k) := {b} ×ˢ univ

theorem mem_part {v : B × Fin k} {b : B} : v ∈ part k b ↔ v.1 = b := by
  rw [part,mem_product,mem_singleton,and_iff_left (mem_univ _)]

theorem parts (v : B × Fin k) : ∃! b, v ∈ part k b :=
  ⟨v.1,mem_part.mpr rfl,fun _ h => (mem_part.mp h).symm⟩

theorem size (b : B) : (part k b).card = k := by simp [part]

variable (h : Forbidden G M)

def graph : SimpleGraph (B × Fin k) where
  Adj v u := M v.1 v.2 u.1 u.2
  symm := ⟨fun _ _ e => h.symm _ _ _ _ e⟩
  loopless := ⟨fun _ e => (h.edges _ _ _ _ e).ne rfl⟩

theorem projects : PartMatching h.graph Prod.fst := by
  rintro ⟨b,i⟩ ⟨c,j⟩ ⟨d,l⟩ e e' he
  change c = d at he
  subst d
  exact Prod.ext rfl (h.unique b i c j l e e')

theorem matching (b t : B) (_ : b ≠ t) (u : B × Fin k) (_ : u ∈ part k t)
    (v : B × Fin k) (hv : v ∈ part k b) (w : B × Fin k) (hw : w ∈ part k b)
    (e : h.graph.Adj v u) (e' : h.graph.Adj w u) : v = w :=
  h.projects u v w e.symm e'.symm ((mem_part.mp hv).trans (mem_part.mp hw).symm)

theorem free {r : ℕ} (tri : NoClique G r) : NoClique h.graph r :=
  tri.pullback Prod.fst fun _ _ e => h.edges _ _ _ _ e

theorem degree [Fintype B] {d : ℝ} (hd : Degree G d) : Degree h.graph d := by
  intro v
  refine le_trans (Nat.cast_le.mpr ?_) (hd v.1)
  refine card_le_card_of_injOn Prod.fst
    (fun _ e => mem_filter.mpr ⟨mem_univ _,h.edges _ _ _ _ (mem_filter.mp e).2⟩) ?_
  exact fun _ a _ b => h.projects v _ _ (mem_filter.mp a).2 (mem_filter.mp b).2

end Forbidden

end
end CliqueFreePacking.Sharp
