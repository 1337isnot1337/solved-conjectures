import Conjectures.PCFIdealPalette
import Conjectures.PCFIdealLower

/-! Extend the block family to a partition by using trivial
one-point systems outside its union. -/

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q : ℕ} {a : ℝ} {x y z : V}

theorem Blocks.system (h : Blocks N A Q a I B) :
    ∃ M : System V (C ⊕ V), ∀ i ∈ I, ∀ v ∈ B i,
      M.group v = B i ∧ M.colors v = padded (B i) (A i) := by
  let d (v : V) : Finset V × Finset (C ⊕ V) :=
    if hv : ∃ i ∈ I, v ∈ B i then
      (B hv.choose,padded (B hv.choose) (A hv.choose)) else ({v},{Sum.inr v})
  have pair (i : V) (hi : i ∈ I) (v : V) (hv : v ∈ B i) :
      d v = (B i,padded (B i) (A i)) := by
    have a : ∃ j ∈ I, v ∈ B j := ⟨i,hi,hv⟩
    have e : a.choose = i := by
      by_contra ne
      exact disjoint_left.mp (h.disjoint _ a.choose_spec.1 _ hi ne) a.choose_spec.2 hv
    unfold d; rw [dite_eq_left a,e]
  have prop (v : V) : v ∈ (d v).1 ∧ (∀ u ∈ (d v).1, d u = d v) ∧
      (d v).1.card ≤ (d v).2.card := by
    by_cases m : ∃ i ∈ I, v ∈ B i
    · obtain ⟨i,hi,hv⟩ := m
      rw [pair i hi v hv]
      exact ⟨hv,pair i hi,by simp [padded_size]⟩
    have e : d v = ({v},{Sum.inr v}) := by simp [d,m]
    rw [e]
    exact ⟨by simp,fun u hu => by rw [mem_singleton.mp hu, e],by simp⟩
  refine ⟨⟨fun v => (d v).1,fun v => (d v).2,fun v => (prop v).1,?_,
    fun v => (prop v).2.2⟩,?_⟩
  · intro u v hu
    exact Prod.mk.inj (show ((d u).1,(d u).2) = ((d v).1,(d v).2) from (prop v).2.1 u hu)
  intro i hi v hv
  exact Prod.mk.inj (show ((d v).1,(d v).2) = (B i,padded (B i) (A i)) from pair i hi v hv)

end
end PCF
