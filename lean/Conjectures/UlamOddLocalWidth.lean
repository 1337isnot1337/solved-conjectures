import Conjectures.UlamOddPackStop
import Conjectures.UlamOddHighLinks

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}
open Duo

namespace Low
variable [DecidableEq V] {C T U : Finset V} {G M : System V} {p i j : ℕ} {u : Equiv.Perm V}

theorem dense_sizes {J : System (Fin n)} (a : Uniform d J) (lt : i < d)
    (big : d*p*n^(d-1) < J.card) : Available J i p := by
  have dp : d*p ≤ n := by
    have w := a.capacity
    rw [Fintype.card_fin] at w
    by_contra! high
    exact big.not_ge (w.trans (by
      nth_rw 1 [show d = d-1+1 by omega]
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ high.le))
  by_contra miss
  have bound := branches a ∅ (by simp) p
  rw [card_empty,Nat.Ico_zero_eq_range,← around_card,around_empty,Fintype.card_fin,
    ← mul_prod_erase _ _ (mem_range.mpr lt),
    ite_eq_right (show i ∉ sizes J d p from fun hi => miss (mem_sizes.mp hi).2)] at bound
  apply big.not_ge
  apply bound.trans
  apply Nat.mul_le_mul_left
  rw [show d-1 = ((range d).erase i).card by rw [card_erase_of_mem (mem_range.mpr lt),card_range],
    ← prod_const]
  exact prod_le_prod fun j _ => by split <;> omega

theorem Stop.blocks (s : Stop r p A B T) (pos : 0 < p)
    (lt : i + U.card < r) (av : Available A (i+U.card) p) :
    ¬ Available (outside B T U) i p := by
  rintro ⟨X,e,M,sub,mat,many⟩
  obtain ⟨f,hf⟩ := card_pos.mp (pos.trans_le many)
  have dis := (out_mem.mp (mem_around.mp (sub hf)).2).1.1.mono_left
    (show X ⊆ f ∪ X from subset_union_right)
  have len : (X ∪ U).card = i + U.card := by rw [card_union_of_disjoint dis,e]
  refine (s (X ∪ U) (by omega) (by rwa [len]) M ?_ mat).not_ge many
  intro g hg
  obtain ⟨a,b⟩ := mem_around.mp (sub hg)
  obtain ⟨⟨d,o⟩,z⟩ := out_mem.mp b
  rw [union_assoc] at o
  exact mem_avoid.mpr ⟨mem_around.mpr ⟨disjoint_union_right.mpr ⟨a,d.mono_left subset_union_left⟩,o⟩,
    z.mono_left subset_union_left⟩

end Low

end
end Ulam.Odd
