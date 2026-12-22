import Conjectures.ABSSUpdate

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)
variable (ω : V → Option V)

theorem part_sub (b : Bool) (x : V) : (A.update ω).part b x ⊆ S.part b x := by
  intro i h
  obtain ⟨hi,e⟩ := G.mem_pool.mp h
  exact G.mem_pool.mpr ⟨A.update_sub ω b hi,e⟩

theorem part_eq (b : Bool) (x : V) :
    (A.update ω).part b x = (S.part b x).filter (A.avail ω b) := by
  ext i
  unfold State.part
  rw [mem_filter,G.mem_pool,G.mem_pool,A.keep]
  tauto

theorem balanced (bal : S.balanced) : (A.update ω).balanced := by
  intro t
  let D := A.fixed ω
  let f := chosen ω
  let U := G.pool D t
  have fit : S.Fits D f := A.fits ω
  have hU : U ⊆ S.part false t := fun x h =>
    G.mem_pool.mpr ⟨fit.src (G.mem_pool.mp h).1,(G.mem_pool.mp h).2⟩
  have hI : U.image f ⊆ S.part true t := by
    intro i hi
    obtain ⟨x,h,rfl⟩ := mem_image.mp hi
    obtain ⟨hx,e⟩ := G.mem_pool.mp h
    exact G.mem_pool.mpr ⟨fit.tgt x hx,(fit.entry x hx).1.trans e⟩
  have e : G.pool (D.image f) t = U.image f := by
    ext i
    rw [G.mem_pool]
    constructor
    · rintro ⟨hi,hg⟩
      obtain ⟨x,h,rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨x,G.mem_pool.mpr ⟨h,(fit.entry x h).1.symm.trans hg⟩,rfl⟩
    · intro hi
      obtain ⟨x,h,rfl⟩ := mem_image.mp hi
      obtain ⟨hx,g⟩ := G.mem_pool.mp h
      exact ⟨mem_image.mpr ⟨x,hx,rfl⟩,(fit.entry x hx).1.trans g⟩
  have pool (X Y : Finset V) : G.pool (X \ Y) t = G.pool X t \ G.pool Y t := by
    ext
    simp only [Board.mem_pool,mem_sdiff]
    tauto
  have ix : (A.update ω).part false t = S.part false t \ U := by
    change G.pool (A.update ω).X t = _
    rw [A.update_x,pool]
    rfl
  have ii : (A.update ω).part true t = S.part true t \ U.image f := by
    change G.pool (A.update ω).I t = _
    rw [A.update_i,pool]
    exact congrArg (G.pool S.I t \ ·) e
  have k : (U.image f).card = U.card :=
    card_image_of_injOn (fun _ h _ h' z =>
      fit.inject (G.mem_pool.mp h).1 (G.mem_pool.mp h').1 z)
  rw [ix,ii,card_sdiff_of_subset hU,card_sdiff_of_subset hI,k,bal t]

end Round

end
end ABSS
