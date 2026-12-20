import Conjectures.PCFCoupleStep
import Conjectures.PCFCoupleGlobal

/-! The good prefix event is only needed on those blocks
which contain a member of the test. -/

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}

omit [Fintype V] [Fintype C] in
theorem BlockAt.short {S : Finset V} (b : BlockAt N A Q a x S) (small : a ≤ 1/100)
    (f : V → Option C) (σ : V → Fin R) (q : ℕ) : (past f σ q S).card ≤ 2*Q := by
  have h : (S.card:ℝ) ≤ 2*Q := by
    linarith only [b.size,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) Q),
      Nat.cast_nonneg (α:=ℝ) Q]
  exact (card_le_card (filter_subset _ _)).trans (by exact_mod_cast h)

theorem Coupling.rate (h : Coupling N A Q a I B f σ q T E)
    (ha : 0 < a) (small : a ≤ 1/100) (pos : 0 < Q)
    (tiny : 1000000*(a+2*a*exp 2000000) ≤ 1/1000)
    (L : Chronology σ)
    (sys : ∀ j ∈ I, ∀ y ∈ B j, M.group y = B j ∧ M.colors y = padded (B j) (A j))
    (he : ¬ E ω) (hx : x ∈ past f σ q (T ∩ I.biUnion B))
    (dev : ¬ (L.conflict M N A f).excess (past f σ q (M.group x)) (a*Q) ω) :
    (L.conflict M N A f).rate x ω ≤ 1/1000 := by
  obtain ⟨m,cond⟩ := mem_filter.mp hx
  obtain ⟨t,b⟩ := mem_inter.mp m
  obtain ⟨j,hj,hm⟩ := mem_biUnion.mp b
  have test : (T ∩ B j).Nonempty := ⟨x,mem_inter.mpr ⟨t,hm⟩⟩
  rw [(sys j hj x hm).1] at dev
  refine (L.conflict M N A f).rare L.inj ha pos tiny
    ((h.blocks.block _ hj).short small f σ q) ω dev ?_ x (mem_filter.mpr ⟨hm,cond⟩)
  intro y hy
  obtain ⟨group,pal⟩ := sys j hj y (mem_filter.mp hy).1
  exact h.step ha pos L he hj test hy group pal

end
end PCF
