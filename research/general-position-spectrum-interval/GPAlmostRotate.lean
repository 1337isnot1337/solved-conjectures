import GPAlmostDefs

/-!
# Rotating a terminal clique into the preceding path

At a contact before the end of the path, traverse the clique with
prescribed ends and return along the unused suffix in reverse order.
This leaves every rank through the contact unchanged.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [DecidableEq V] {U : Arcs V}
    {X P : Finset V} {r : V → ℕ} {x y : V}

/-- As in clique_bridge, prescribe the two ends by swapping two ranks in turn. -/
private theorem clique_ends (cl : Clique U X) (hy : y ∈ X) (hx : x ∈ X) (ne : y ≠ x) :
    ∃ s, PathOrder U X s ∧ s y = 0 ∧ s x + 1 = X.card := by
  have two : 1 < X.card := one_lt_card.mpr ⟨y,hy,x,hx,ne⟩
  let a : Fin X.card := ⟨0,by omega⟩
  let b : Fin X.card := ⟨X.card-1,by omega⟩
  let f := X.equivFin.trans (Equiv.swap (X.equivFin ⟨y,hy⟩) a)
  have fy : f ⟨y,hy⟩ = a := Equiv.swap_apply_left _ _
  have fx : a ≠ f ⟨x,hx⟩ := fun eq =>
    ne (congrArg Subtype.val (f.injective (fy.trans eq)))
  have ab : a ≠ b := by
    intro h
    have := congrArg Fin.val h
    dsimp only [a,b] at this
    omega
  let g := f.trans (Equiv.swap (f ⟨x,hx⟩) b)
  have gy : g ⟨y,hy⟩ = a := by
    change Equiv.swap (f ⟨x,hx⟩) b (f ⟨y,hy⟩) = a
    rw [fy,Equiv.swap_apply_of_ne_of_ne fx ab]
  have gx : g ⟨x,hx⟩ = b := Equiv.swap_apply_left _ _
  let s (z : V) := if h : z ∈ X then (g ⟨z,h⟩).val else 0
  have val (z : V) (hz : z ∈ X) : s z = (g ⟨z,hz⟩).val := dite_eq_left hz
  refine ⟨s,⟨fun z hz => (val z hz).trans_lt (g ⟨z,hz⟩).isLt,?_,?_,?_⟩,?_,?_⟩
  · intro j hj
    obtain ⟨⟨z,hz⟩,eq⟩ := g.surjective ⟨j,hj⟩
    exact ⟨z,hz,(val z hz).trans (congrArg Fin.val eq)⟩
  · intro u hu v hv eq
    rw [val u hu,val v hv] at eq
    exact congrArg Subtype.val (g.injective (Fin.ext eq))
  · intro u hu v hv step
    exact cl u hu v hv (by rintro rfl; omega)
  · exact (val y hy).trans (congrArg Fin.val gy)
  rw [val x hx,gx]
  dsimp only [b]
  omega

variable [Fintype V] {t : ℕ} {z e p c l : V}

private theorem path_partition (ctx : LeafCtx U t z X P r e x p) :
    Disjoint P X ∧ P ∪ X = univ \ {z} := by
  rw [ctx.cover]
  refine ⟨disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_insert_of_mem h'),?_⟩
  ext v
  have := ctx.out
  simp only [mem_union,mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton]
  by_cases eq : v = z
  · simp [eq,this]
  simp [eq]
  exact or_iff_not_imp_left.mpr not_not.mp

/-- After visiting the clique from y to x we return to e and follow the
suffix backwards. The new last vertex is the old successor of l. -/
private theorem rotated_path (ctx : LeafCtx U t z X P r e x p)
    (hy : y ∈ X.erase x) (hl : l ∈ P) (ly : U l y) (le : r l < r e) :
    ∃ s w, PathOrder U (univ \ {z}) s ∧ (∀ j ∈ P, r j ≤ r l → s j = r j) ∧
      w ∈ P ∧ r l < r w ∧ s w + 1 = (univ \ {z}).card := by
  let B := before P r (r l + 1)
  let C := P \ B
  have bs : B ⊆ P := filter_subset _ _
  have cs : C ⊆ P := sdiff_subset
  have last := ctx.last
  obtain ⟨nc,tail,head⟩ := path_parts ctx.ord (show r l + 1 ≤ P.card by omega)
  change C.card = P.card - (r l + 1) at nc
  change PathOrder U B r at head
  change PathOrder U C (fun v => r v - (r l + 1)) at tail
  have nb : B.card = r l + 1 := by
    have : C.card + B.card = P.card := card_sdiff_add_card_eq_card bs
    omega
  obtain ⟨dis,cover⟩ := path_partition ctx
  have bx : Disjoint B X := disjoint_of_subset_left bs dis
  have bc : Disjoint (B ∪ X) C := disjoint_union_left.mpr
    ⟨sdiff_disjoint.symm,disjoint_of_subset_right cs dis.symm⟩
  obtain ⟨f,cl,first,finish⟩ := clique_ends ctx.cl (mem_of_mem_erase hy) ctx.hx
    (mem_erase.mp hy).1
  obtain ⟨g,front,keep,gx⟩ := concatenate head cl bx (by
    intro u hu endu v hv startv
    rw [ctx.ord.inj _ (bs hu) l hl (by omega),cl.inj _ hv y (mem_of_mem_erase hy)
      (startv.trans first.symm)]
    exact ly)
  have nfront := card_union_of_disjoint bx
  obtain ⟨s,path,old,back⟩ := concatenate front (turn_segment ctx.sym tail) bc (by
    intro u hu endu v hv startv
    have ex : g x + 1 = (B ∪ X).card := by rw [gx x ctx.hx,nfront]; omega
    have vc : r l + 1 ≤ r v := le_of_not_gt fun h =>
      (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨cs hv,h⟩)
    change C.card - 1 - (r v - (r l + 1)) = 0 at startv
    have := ctx.ord.lt v (cs hv)
    rw [front.inj _ hu x (mem_union_right B ctx.hx) (by omega),
      ctx.ord.inj v (cs hv) e ctx.he (by omega)]
    exact (ctx.sym _ _).mp ctx.edge)
  have full : B ∪ X ∪ C = univ \ {z} := by
    rw [← cover,union_right_comm,show B ∪ C = P from union_sdiff_of_subset bs]
  obtain ⟨w,hw,eq⟩ := ctx.ord.onto (r l + 1) (by omega)
  have wc : w ∈ C := mem_sdiff.mpr ⟨hw,fun h => (mem_filter.mp h).2.ne eq⟩
  refine ⟨s,w,full ▸ path,?_,hw,by omega,?_⟩
  · intro j hj le
    have jb : j ∈ B := mem_filter.mpr ⟨hj,by omega⟩
    exact (old j (mem_union_left X jb)).trans (keep j jb)
  rw [← full,card_union_of_disjoint bc,back w wc,eq]
  omega

/-- A contact between y and l after the last neighbour c of z gives a
new terminal clique. Its last vertex was strictly after l on the old path.
All contacts of z are unchanged, as is the entire prefix through c. -/
theorem almost_rotate (ctx : LeafCtx U t z X P r e x p) (last : LastHit U P r z c)
    {y l : V} (hy : y ∈ X.erase x) (hl : l ∈ P) (ly : U l y) (cl : r c < r l)
    (le : r l < r e) :
    ∃ X' P' s e' x' p' w, LeafCtx U t z X' P' s e' x' p' ∧ LastHit U P' s z c ∧
      s c = r c ∧ (∀ j ∈ P, r j ≤ r c → j ∈ P' ∧ s j = r j) ∧
      (∀ j ∈ P', s j ≤ s c → j ∈ P ∧ s j = r j) ∧
      w ∈ P ∧ r l < r w ∧ w ∈ X'.erase x' := by
  obtain ⟨s,w,path,keep,hw,late,sw⟩ := rotated_path ctx hy hl ly le
  obtain ⟨X',P',e',x',p',next,spl⟩ := leaf_gap_path ctx.sym ctx.loopless rfl path last.adj
    ctx.low ctx.high ctx.miss
  obtain ⟨dis,cover⟩ := path_partition ctx
  obtain ⟨dis',cover'⟩ := path_partition next
  have old : ∀ j ∈ P, j ∈ univ \ {z} := fun j hj => cover ▸ mem_union_left _ hj
  have new : ∀ j ∈ P', j ∈ univ \ {z} := fun j hj => cover' ▸ mem_union_left _ hj
  have sz := ctx.size
  have card := card_union_of_disjoint dis
  rw [cover] at card
  have card' := card_union_of_disjoint dis'
  rw [cover'] at card'
  have early (j) (hj : j ∈ P) (lo : r j ≤ r c) : j ∈ P' ∧ s j = r j := by
    have eq := keep j hj (lo.trans cl.le)
    have := ctx.ord.lt j hj
    exact ⟨spl.symm ▸ mem_filter.mpr ⟨old j hj,by omega⟩,eq⟩
  obtain ⟨hc,sc⟩ := early c last.mem le_rfl
  have hits : LastHit U P' s z c := by
    refine ⟨hc,last.adj,?_⟩
    intro j hj zj
    have pj := (mem_union.mp (show j ∈ P ∪ X by rw [cover]; exact new j hj)).resolve_right
      (fun h => ctx.anti j h zj)
    have jle := last.last j pj zj
    rw [(early j pj jle).2,sc]
    exact jle
  refine ⟨X',P',s,e',x',p',w,next,hits,sc,early,?_,hw,late,?_⟩
  · intro j hj lo
    have := ctx.ord.lt c last.mem
    obtain ⟨v,hv,rv⟩ := ctx.ord.onto (s j) (by omega)
    have sv := keep v hv (by omega)
    rw [path.inj j (new j hj) v (old v hv) (by omega)]
    exact ⟨hv,sv⟩
  have two : 1 < X.card :=
    one_lt_card.mpr ⟨y,mem_of_mem_erase hy,x,ctx.hx,(mem_erase.mp hy).1⟩
  have nx := next.size
  have sx := next.next
  have wx : w ≠ x' := by
    intro eq
    rw [eq] at sw
    omega
  refine mem_erase.mpr ⟨wx,?_⟩
  exact (mem_union.mp (show w ∈ P' ∪ X' by rw [cover']; exact old w hw)).resolve_left
    (fun h => by have := next.ord.lt w h; omega)

/-- Any clique vertex adjacent to the end e can be the next vertex
without changing the path up to e. -/
theorem almost_swap (ctx : LeafCtx U t z X P r e x p) {y : V} (hy : y ∈ X) (ey : U e y) :
    ∃ s, LeafCtx U t z X P s e y p ∧ ∀ j ∈ P, s j = r j := by
  have yp := disjoint_right.mp (path_partition ctx).1 hy
  have one : PathOrder U {y} (fun _ => 0) := by
    constructor
    · simp
    · intro j hj
      rw [card_singleton] at hj
      exact ⟨y,mem_singleton_self _,by omega⟩
    · intro u hu v hv _
      exact (mem_singleton.mp hu).trans (mem_singleton.mp hv).symm
    · simp
  obtain ⟨s,ext,keep,after⟩ := concatenate ctx.ord one (by simp [yp]) (by
    intro u hu last v hv _
    have := ctx.last
    rw [ctx.ord.inj u hu e ctx.he (by omega),mem_singleton.mp hv]
    exact ey)
  rw [union_comm,singleton_union] at ext
  have sy : s y = P.card := after y (mem_singleton_self _)
  have ord : PathOrder U P s := by
    have eq : before (insert y P) s P.card = P := by
      ext v
      rw [before,mem_filter,mem_insert]
      constructor
      · rintro ⟨rfl | hv,lt⟩
        · omega
        exact hv
      intro hv
      exact ⟨.inr hv,(keep v hv).trans_lt (ctx.ord.lt v hv)⟩
    exact eq ▸ (path_parts ext (show P.card ≤ (insert y P).card by
      rw [card_insert_of_notMem yp]; omega)).2.2
  exact ⟨s,⟨ctx.sym,ctx.loopless,ctx.miss,ctx.high,ctx.low,ctx.cover,ctx.out,
    ctx.cl,ctx.anti,ctx.size,ord,ext,ctx.hp,ctx.he,hy,(keep p ctx.hp).trans ctx.first,
    by rw [keep e ctx.he,ctx.last],sy,ey,ctx.hit,ctx.start⟩,keep⟩

end GPInterval.Rank.Pair.Top
