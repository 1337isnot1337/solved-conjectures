import Conjectures.PCFCouplePartial
import Conjectures.PCFCouplePrefix

/-! The colors contributed by an ordinary member of a block
are equal on both sides at the current proposal. -/

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}

def Chronology.mistakes (L : Chronology σ) (M : System V (C ⊕ V)) (N : V → Finset V)
    (A : V → Finset C) (f : V → Option C) (q : ℕ) (S : Finset V) (x : V) (ω : Tape V C) :=
  (L.conflict M N A f).hits (priorSet L.rank (past f σ q S) x) ω

def Chronology.exceptions (L : Chronology σ) (M : System V (C ⊕ V)) (N : V → Finset V)
    (A : V → Finset C) (f : V → Option C) (q : ℕ) (S : Finset V) (x : V) (ω : Tape V C) :=
  proposers f S ∪ slot f σ (σ x).val S ∪
    holes (stage N A f σ ω (σ x).val) (past f σ (σ x).val S) ∪ L.mistakes M N A f q S x ω

theorem Chronology.pair (L : Chronology σ) {S : Finset V} (lt : (σ x).val < q)
    (hy : y ∈ S) (ok : y ∉ L.exceptions M N A f q S x ω) :
    (stage N A f σ ω (σ x).val y).map Sum.inl = M.ideal (L.prior x) ω y := by
  simp only [exceptions,mem_union,not_or] at ok
  obtain ⟨⟨⟨n,m⟩,keep⟩,off⟩ := ok
  have fresh : f y = none := by_contradiction fun h => n (mem_filter.mpr ⟨hy,h⟩)
  have ne : (σ y).val ≠ (σ x).val := fun e => m (mem_filter.mpr ⟨hy,fresh,e⟩)
  rcases ne.lt_or_gt with t|t
  · have le := L.earlier t
    have kept : stage N A f σ ω (σ x).val y ≠ none :=
      fun h => keep (mem_filter.mpr ⟨mem_filter.mpr ⟨hy,fresh,t⟩,h⟩)
    have prev : y ∈ priorSet L.rank (past f σ q S) x :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨hy,fresh,t.trans lt⟩,le⟩
    rw [L.ideal_old _ _ le]
    exact (L.agreement prev off fresh t kept).symm
  have outside : y ∉ past f σ (σ x).val univ :=
    fun h => (not_lt.mpr t.le) (mem_filter.mp h).2.2
  rw [stage_eq outside,fresh,Option.map_none,L.ideal_new _ _ (L.earlier t).le]

end
end PCF
