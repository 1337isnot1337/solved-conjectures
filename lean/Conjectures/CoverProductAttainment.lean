import Conjectures.CoverProductFormula

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

theorem listed (hr : 3 ≤ r) (hv : r ≤ V.card) (hk : k ∈ keys V.card r) :
    ∃ E, Parameters V E r k (allowance V.card r k) := by
  obtain ⟨hp,hk'⟩ := (key_iff hr).mp hk
  obtain ⟨hq,hd,he⟩ := split_key hr hp
  rw [allowance]
  split
  · rename_i h
    exact ⟨_,complete_parameters (by omega) hv h⟩
  split
  · rename_i h
    exact attain_special hr (h.1.symm.trans he) h.1 hq hd h.2
  exact attain_ordinary hr (by omega) he hq hd (by omega)

theorem attain_maximum (hr : 3 ≤ r) (hv : r ≤ V.card) :
    ∃ E k t, Parameters V E r k t ∧ k*t = maximum V.card r := by
  obtain ⟨k,hk,he⟩ := exists_retained hr hv
  obtain ⟨E,hE⟩ := listed hr hv hk
  exact ⟨E,k,_,hE,he⟩

theorem dominates (hr : 3 ≤ r) (hn : k+r = n) (h : maximum n r ≤ k*(q+2)) :
    Competitive k q r := by
  intro j hj h'
  have hu := (key_iff (k:=j) (n:=n) hr).mpr ⟨hj,by omega⟩
  apply le_trans _ ((le_maximum hu).trans h)
  apply Nat.mul_le_mul_left
  rw [show k+1-j = n+1-(j+r) by omega]
  exact ordinary_le (by omega)

theorem compare_boundary (g : Parameters V E r k t) (hr : 3 ≤ r) (hk : k+r = V.card)
    (hp : 1 ≤ k) (ht : maximum V.card r ≤ k*t) :
    t ≤ allowance V.card r k := by
  obtain ⟨hq,hd,he⟩ := split_key hr hp
  by_cases hh : t ≤ k ⌈/⌉ r + 1
  · exact le_trans (by omega) (ordinary_le hk.le)
  have hb : Bad V E r (k ⌈/⌉ r) ((k-1)%r) 1 := by
    refine ⟨g.1,hk.symm.trans he,g.1.density g.2.1 (by omega),fun h => ?_,hr,hq,hd⟩
    exact hh (g.2.2.2 _ h)
  have hc := (bounds g hb.order he hq hd).1
  have ht' : t = k ⌈/⌉ r + 2 := by omega
  rw [ht'] at ht
  have hs := hb.critical hk (dominates hr hk ht)
  rw [allowance,ite_eq_right (by omega : ¬ k+r = V.card+1),ite_eq_left ⟨hk,hs⟩,ht']

end
end CoverProduct
