import Conjectures.PathPairLayout

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I W : Type} [Fintype W] {b d n Q m : ℕ} {N : ℕ → W → W}

def portAt (n : ℕ) (N : ℕ → W → W) (j : ℕ) (p : W × Fin b) :
    Rack n N b := emit n N j p.1 p.2

theorem level_image {v : Rack n N b} :
    v ∈ univ.image (portAt n N (level v)) := by
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp v.1.property
  obtain ⟨x,_,e⟩ := mem_image.mp h
  have a : j = level v := congrArg Prod.fst e
  rw [← a]
  refine mem_image.mpr ⟨(x,v.2),mem_univ _,Prod.ext (Subtype.ext ?_) rfl⟩
  change (min j n,N (min j n) x) = v.1.val
  rw [min_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))]
  exact e

theorem network_ports (n : ℕ) (N : ℕ → W → W) (b : ℕ) :
    ∃ bad : Finset (Rack n N b), bad.card ≤ 4*Fintype.card W*b ∧
      ∀ p, Sum.elim (portAt n N 0) (portAt n N n) p ∈ bad ∧
        ∀ v, (network n N b).Adj (Sum.elim (portAt n N 0) (portAt n N n) p) v →
          v ∈ bad := by
  let s : Finset ℕ := {0,1,n-1,n}
  let f (j : ℕ) := univ.image (portAt (b := b) n N j)
  have sub (v : Rack n N b) (h : level v ∈ s) : v ∈ s.biUnion f :=
    mem_biUnion.mpr ⟨_,h,level_image⟩
  refine ⟨s.biUnion f,?_,?_⟩
  · have c : s.card ≤ 4 := by
      unfold s
      exact (card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (by simp)))))
    have f' (j : ℕ) : (f j).card ≤ Fintype.card W*b := by
      refine card_image_le.trans ?_
      rw [card_univ,Fintype.card_prod,Fintype.card_fin]
    refine card_biUnion_le.trans ((sum_le_sum fun j _ => f' j).trans ?_)
    rw [sum_const,smul_eq_mul,Nat.mul_assoc 4]
    exact Nat.mul_le_mul_right _ c
  · intro p
    let u : Rack n N b := Sum.elim (portAt n N 0) (portAt n N n) p
    have z : level u = 0 ∨ level u = n := by
      cases p with
      | inl x => exact Or.inl (emit_level x.1 x.2 (Nat.zero_le _))
      | inr x => exact Or.inr (emit_level x.1 x.2 le_rfl)
    refine ⟨sub u ?_,fun v h => sub v ?_⟩
    · simp only [s,mem_insert,mem_singleton]
      tauto
    · have a : level v = level u + 1 ∨ level u = level v + 1 :=
        Or.imp Forward.level_eq Forward.level_eq h
      have bound : level v ≤ n := by
        obtain ⟨j,hj,h⟩ := mem_biUnion.mp v.1.property
        obtain ⟨x,_,e⟩ := mem_image.mp h
        rw [← show j = level v from congrArg Prod.fst e]
        exact Nat.le_of_lt_succ (mem_range.mp hj)
      simp only [s,mem_insert,mem_singleton]
      omega
end
end PathPair
