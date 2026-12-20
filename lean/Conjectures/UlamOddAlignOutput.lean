import Conjectures.UlamOddAlignCut

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {q : ℕ}
    {Q R : System V} {l : Finset V → Finset V} {g f : V → V} {P : Batch V}

theorem Placement.extend (a : Placement Q R l P g f) {w z : V → Bool}
    (src : ∀ p ∈ P, colors w p.1 p.2)
    (tgt : ∀ p ∈ P, colors z (p.1.image g) (p.2.image f)) :
    ∃ e : Equiv.Perm V, ∀ p ∈ P, (input p).map e.toEmbedding = output g f p := by
  let v (x : V) := if w x then g x else f x
  let U := P.biUnion input
  have one (p) (hp : p ∈ P) (x) (m : x ∈ p.1) : v x = g x := by
    simp [v,(src _ hp).1 x m]
  have two (p) (hp : p ∈ P) (x) (m : x ∈ p.2) : v x = f x := by
    simp [v,(src _ hp).2 x m]
  have inj : Set.InjOn v ↑U := by
    intro x hx y hy e
    obtain ⟨p,hp,m⟩ := mem_biUnion.mp hx
    obtain ⟨r,hr,n⟩ := mem_biUnion.mp hy
    rcases mem_union.mp m with h|h <;> rcases mem_union.mp n with k|k
    · exact a.centers _ hp _ h _ hr _ k ((one _ hp _ h).symm.trans (e.trans (one _ hr _ k)))
    · have t := (tgt p hp).1 _ (mem_image_of_mem g h)
      rw [← one _ hp _ h,e,two _ hr _ k,(tgt r hr).2 _ (mem_image_of_mem f k)] at t
      contradiction
    · have t := (tgt p hp).2 _ (mem_image_of_mem f h)
      rw [← two _ hp _ h,e,one _ hr _ k,(tgt r hr).1 _ (mem_image_of_mem g k)] at t
      contradiction
    exact a.cols _ hp _ h _ hr _ k ((two _ hp _ h).symm.trans (e.trans (two _ hr _ k)))
  obtain ⟨e,b⟩ := Equiv.Perm.exists_extending_pair (fun x : ↥U => x.val)
    (fun x => v x.val) Subtype.val_injective (fun x y he => Subtype.ext (inj x.property y.property he))
  refine ⟨e,?_⟩
  intro p m
  rw [map_eq_image,input,image_union,output]
  congr 1
  · exact image_congr fun x hx => (b ⟨x,mem_biUnion.mpr ⟨p,m,mem_union_left _ hx⟩⟩).trans
      (one p m x hx)
  exact image_congr fun x hx => (b ⟨x,mem_biUnion.mpr ⟨p,m,mem_union_right _ hx⟩⟩).trans
    (two p m x hx)

theorem Placement.publish (a : Placement Q R l P g f) {w z : V → Bool}
    (src : ∀ p ∈ P, colors w p.1 p.2)
    (tgt : ∀ p ∈ P, colors z (p.1.image g) (p.2.image f)) :
    Embed.Found Q R l P.card := by
  obtain ⟨e,b⟩ := a.extend src tgt
  refine ⟨P.image input,?_,e,?_,?_,?_⟩
  · intro x h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact a.src p hp
  · intro x h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    rw [b p hp]
    exact a.hit p hp
  · intro x hx y hy ne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hy
    change Disjoint (l ((input p).map e.toEmbedding)) (l ((input r).map e.toEmbedding))
    rw [b p hp,b r hr]
    exact a.sep hp hr (fun e => ne (congrArg input e))
  have hi : Set.InjOn input ↑P := fun p hp r hr e => colors.unique (src _ hp) (src _ hr) e
  rw [card_image_of_injOn hi]

variable [Fintype V]

theorem Placement.output_bound (a : Placement Q R l P g f)
    (hQ : Uniform q Q) (hR : Uniform q R) :
    Embed.Found Q R l (P.card/(4:ℝ)^q) := by
  obtain ⟨w,hw⟩ := cut P Prod.fst Prod.snd a.left (fun p hp => hQ _ (a.src p hp))
  let T := keep P w
  have b := a.sub (show T ⊆ P from filter_subset _ _)
  obtain ⟨z,hz⟩ := cut T (fun p => p.1.image g) (fun p => p.2.image f)
    b.right (fun p hp => hR _ (b.hit p hp))
  have c := b.sub (show check T g f z ⊆ T from filter_subset _ _)
  refine (c.publish (w:=w) (z:=z) (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2)
    (fun _ h => (mem_filter.mp h).2)).mono (Subset.refl _) (Subset.refl _) ?_
  refine le_trans ?_ hz
  rw [show (4:ℝ) = 2*2 by norm_num,mul_pow,← div_div]
  exact div_le_div_of_nonneg_right hw (by positivity)

end
end Ulam.Odd.Align
