import GPSplit
import GPModuleMoveBase
import GPModuleRoutes

/-!
# Orders for a split with a contact endpoint

Adapt the choice of a first contact and the cycle rotation in GPModule.lean
and GPModuleMiddle.lean to a general split. Only the last contact on B
needs to be an endpoint. The second contact f can lie anywhere else.
-/

namespace GPInterval.Rank.Pair.Top.ContactEnd
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
  {U D : Arcs V} {A B : Finset V} {r s : V → ℕ} {L R w f h a : V}

structure Order (U : Arcs V) (A B : Finset V) (r s : V → ℕ)
    (L R w f h : V) : Prop extends SplitCut U A B w h where
  left : PathOrder U A r
  right : PathOrder U B s
  nontrace : ¬ HasPath U univ
  low : ∃ F, Orients U F ∧ score F ≤ 2
  hL : L ∈ A
  hR : R ∈ A
  hf : f ∈ B
  rL : r L = 0
  rR : r R + 1 = A.card
  sf : s f < s h
  sh : s h + 1 = B.card
  wf : U w f
  first : ∀ x ∈ A, ∀ y ∈ B, U x y → r w ≤ r x
  mid : r L < r w ∧ r w < r R
  missL : ∀ b ∈ B, ¬ U L b
  missR : ∀ b ∈ B, ¬ U R b

structure Arc (U D : Arcs V) (A B : Finset V) (r s : V → ℕ)
    (L R w f h : V) : Prop extends Order U A B r s L R w f h where
  o : Orients U D
  stepA : ∀ x ∈ A, ∀ y ∈ A, D x y → r y ≤ r x + 1
  stepB : ∀ x ∈ B, ∀ y ∈ B, D x y → s y ≤ s x + 1
  nextA : ∀ x ∈ A, ∀ y ∈ A, r x + 1 = r y → D x y
  nextB : ∀ x ∈ B, ∀ y ∈ B, s x + 1 = s y → D x y
  back : D h w
  only : ∀ b ∈ B, ∀ a ∈ A, D b a → b = h ∧ a = w

omit [Fintype V] [DecidableEq V] in
private theorem induced_order (o : PathOrder U A r) :
    PathOrder (fun x y : ↥A => U x y) univ (fun x => r x) := by
  have size : (univ : Finset ↥A).card = A.card := card_univ.trans (Fintype.card_coe A)
  constructor
  · intro x _
    exact (o.lt x x.2).trans_eq size.symm
  · intro i hi
    obtain ⟨v,hv,rv⟩ := o.onto i (hi.trans_eq size)
    exact ⟨⟨v,hv⟩,mem_univ _,rv⟩
  · intro x _ y _ eq
    exact Subtype.ext (o.inj x x.2 y y.2 eq)
  exact fun x _ y _ => o.next x x.2 y y.2

private theorem join (cut : SplitCut U A B w h) (right : PathOrder U B s)
    (sh : s h + 1 = B.card) (left : PathOrder U A r)
    (ha : a ∈ A) (ra : r a = 0) (ah : U a h) : HasPath U univ := by
  have link (x) (hx : x ∈ B) (last : s x + 1 = B.card)
      (y) (hy : y ∈ A) (first : r y = 0) : U x y := by
    rw [right.inj x hx h cut.hb (Nat.succ.inj (last.trans sh.symm)),
      left.inj y hy a ha (first.trans ra.symm)]
    exact (cut.sym _ _).mp ah
  obtain ⟨p,path,_⟩ := concatenate right left cut.dis.symm link
  rw [union_comm,cut.cover] at path
  exact ⟨p,path⟩

theorem Order.missLR (d : Order U A B r s L R w f h) : ¬ U R L := by
  intro e
  have close (x y : ↥A) (endx : r x + 1 = Fintype.card ↥A) (starty : r y = 0) : U x y := by
    rw [Fintype.card_coe] at endx
    have xr := d.left.inj x x.2 R d.hR (Nat.succ.inj (endx.trans d.rR.symm))
    have yl := d.left.inj y y.2 L d.hL (starty.trans d.rL.symm)
    rwa [xr,yl]
  obtain ⟨_,path,first⟩ := rotate_cycle (induced_order d.left) close ⟨w,d.ha⟩
  obtain ⟨_,o,eq⟩ := module_subtype_path path
  exact d.nontrace (join d.toSplitCut d.right d.sh o d.ha ((eq ⟨w,d.ha⟩).trans first) d.ab)

theorem choose_order (cut : SplitCut U A B a h) (path : HasPath U A)
    (right : PathOrder U B s) (sh : s h + 1 = B.card)
    (hf : f ∈ B) (af : U a f) (ne : f ≠ h) (nt : ¬ HasPath U univ)
    (low : ∃ F, Orients U F ∧ score F ≤ 2) :
    ∃ r L R w, Order U A B r s L R w f h := by
  classical
  obtain ⟨r,left⟩ := path
  have pos := card_pos.mpr (show A.Nonempty from ⟨a,cut.ha⟩)
  obtain ⟨L,hL,rL⟩ := left.onto 0 pos
  obtain ⟨R,hR,rR⟩ := left.onto (A.card-1) (by omega)
  obtain ⟨w,mem,best⟩ :=
    exists_min_image (A.filter fun x => U x h) r ⟨a,mem_filter.mpr ⟨cut.ha,cut.ab⟩⟩
  obtain ⟨hw,wh⟩ := mem_filter.mp mem
  have contact (y) (hy : y ∈ B) : U w y ↔ U y a := by
    rw [cut.cross w hw y hy, and_iff_right wh]
  have atW : SplitCut U A B w h := by
    refine ⟨cut.sym,cut.loopless,cut.cover,cut.dis,hw,cut.hb,wh,?_⟩
    intro x hx y hy
    rw [cut.cross x hx y hy,cut.sym y w,contact y hy]
  have missL (b) (hb : b ∈ B) (lb : U L b) : False :=
    nt (join cut right sh left hL rL ((cut.cross L hL b hb).mp lb).1)
  have missR (b) (hb : b ∈ B) (rb : U R b) : False :=
    nt (join cut right sh (turn_segment cut.sym left) hR (by omega)
      ((cut.cross R hR b hb).mp rb).1)
  have lw : r L ≠ r w := fun eq => missL h cut.hb ((left.inj _ hL _ hw eq).symm ▸ wh)
  have wr : r w ≠ r R := fun eq => missR h cut.hb ((left.inj _ hw _ hR eq) ▸ wh)
  have := left.lt w hw
  have := right.lt f hf
  have neq : s f ≠ s h := fun eq => ne (right.inj _ hf _ cut.hb eq)
  exact ⟨r,L,R,w,atW,left,right,nt,low,hL,hR,hf,rL,by omega,by omega,sh,
    (contact f hf).mpr ((cut.sym _ _).mp af),
    fun x hx b hb xb => best x (mem_filter.mpr ⟨hx,((cut.cross x hx b hb).mp xb).1⟩),
    ⟨by omega,by omega⟩,missL,missR⟩

end GPInterval.Rank.Pair.Top.ContactEnd
