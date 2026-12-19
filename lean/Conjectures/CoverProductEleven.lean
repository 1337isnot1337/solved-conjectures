import Conjectures.CoverProductActivate

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

/-- No boundary obstruction on eleven points with edge size four.
The two pairs needed by each of six points would all be distinct
pairs in a single four-set. -/
theorem Bad.eleven (g : Bad V E 4 2 2 1) : False := by
  obtain ⟨A,ha,C,P,M,u⟩ := g.six
  have hi := u.excess
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < P.card)
  have hl := u.rest.order
  refine no_supply (X:=C) (g.sys.uniform ha) (by omega) (fun _ hx => u.abundant ha hp hx) ?_
  intro x hx y hy hxy
  refine disjoint_left.mpr ?_
  intro T ht hu
  obtain ⟨htA,hc,he⟩ := supply_mem.mp ht
  have he' := (supply_mem.mp hu).2.2
  have hs := u.core
  have hP := u.isolated
  have hpA := (mem_sdiff.mp (u.part hp)).2
  have hxA := (mem_sdiff.mp (hs hx)).2
  have hf := u.six_erase hx hy hxy
  have hd : Disjoint (insert p (insert x T)) (C \ {x,y}) := disjoint_left.mpr (by grind)
  have hd' : Disjoint (insert p (insert y T)) (C \ {x,y}) := disjoint_left.mpr (by grind)
  obtain ⟨R,N,S,v,_,_⟩ := u.activate ha hp hf sdiff_subset he (mem_insert_self _ _) hd
  exact v.rest.sparse.separate hpA hxA (by grind) hxy htA hc
    (v.mem.mpr ⟨he,hd⟩) (v.mem.mpr ⟨he',hd'⟩)

end
end CoverProduct
