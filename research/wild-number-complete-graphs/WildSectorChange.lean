import WildSectorList
import WildColumnFlip

/-!
# Relabelling the whole schedule

The same nonzero multiplier acts on all offsets. The signs in
a pair may reverse. Only the new distance from zero matters.
We also permit independent translations and all permutations
of the three teams.
-/

namespace WildExchange.Sectors
open WildFour Cyclic Pairs
open Fin.CommRing

def site (a : Choice) (v : Vector3) := pull a.2.1 a.2.2 (flipVector a.1 v)

private def magnitude (z : Block) : Radius :=
  ⟨min z.val (11-z.val),by omega⟩

private def distance (u : Fin 10) (d : Radius) :=
  magnitude (u.succ * ⟨d.val,by omega⟩)

private theorem abs_mul : ∀ (u : Fin 10) (z : Block),
    magnitude (u.succ*z) = distance u (magnitude z) := by
  decide +kernel

private theorem rescale (a : Choice) (v : Vector3) (p : Point) :
    radius v (transform a p) =
      distance a.2.2.1 (radius (site a v) p) := by
  rcases a with ⟨b,h,g⟩
  rcases p with _|⟨i,k⟩
  · have z : ∀ u, (0 : Radius) = distance u 0 := by decide
    exact z _
  change magnitude (line g k i - get v (sign b (k+h))) =
    distance g.1 (magnitude (i - get (pull h g (flipVector b v)) k))
  have e : get v (sign b (k+h)) =
      line g k (get (pull h g (flipVector b v)) k) :=
    by rw [image_get,flipVector,at_tab]
  rw [e,formula,formula,add_sub_add_right_eq_sub,← mul_sub,abs_mul]

private theorem basic_image (a : Choice) (j : Layer) (v : Vector3) :
    (fun x => (transform a).symm (basic j v (transform a x))) =
      basic (sign a.1 j-a.2.1) (site a v) := by
  rcases a with ⟨b,h,g⟩
  have eq : (fun x => (face b).symm (basic j v (face b x))) =
      basic (sign b j) (flipVector b v) :=
    by
      cases b
      · exact flip_partner false .plain j (0,v)
      exact flip_partner true .plain j (0,v)
  have e := basic_pull h g (sign b j) (flipVector b v)
  funext p
  exact (congrArg (rename h g).symm (congrFun eq (rename h g p))).trans (congrFun e p)

theorem column_image (a : Choice) (v : Vector3) (f : Choices) :
    ∃ g : Choices, (fun x => (transform a).symm (column v f (transform a x))) =
      column (site a v) g := by
  refine ⟨fun d => sign a.1 (f (distance a.2.2.1 d))-a.2.1,?_⟩
  funext p
  rw [column,rescale]
  exact congrFun (basic_image a _ v) p

def Good (C : Type*) [Fintype C] (S : Set Vector3) :=
  ∀ (F : Factorization Point C), Fintype.card C = 33 →
    (∀ c, ∃ v ∈ S, ∃ f, F.mate c = column v f) →
    ∃ P : Line, P none = none ∧ bad F P = ∅

variable {C : Type*} [Fintype C]

theorem good_list {V R} (h : Works R V) : Good C {v | v ∈ V} :=
  fun F n u => win F n R V h u

def move (F : Factorization Point C) (e : Equiv.Perm Point) : Factorization Point C where
  colour x y := F.colour (e x) (e y)
  symm _ _ := F.symm _ _
  mate c x := e.symm (F.mate c (e x))
  ne c x := fun g => F.ne c (e x) (e.symm_apply_eq.mp g)
  edge c x y ne := by rw [F.edge _ _ _ (e.injective.ne ne),Equiv.symm_apply_eq]

theorem inherit_good {S T : Set Vector3} (a : Choice) (ok : Good C T)
    (subset : ∀ v ∈ S, site a v ∈ T) : Good C S := by
  intro F nc u
  have works (c : C) :
      ∃ v ∈ T, ∃ f, (move F (transform a)).mate c = column v f := by
    obtain ⟨v,hv,f,e⟩ := u c
    refine ⟨site a v,subset v hv,?_⟩
    change ∃ g, (fun x => (transform a).symm (F.mate c (transform a x))) = _
    rw [e]
    exact column_image a v f
  obtain ⟨P,root,w⟩ := ok (move F (transform a)) nc works
  refine ⟨P.trans (transform a),by rw [Equiv.trans_apply,root]; rfl,?_⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  have e := (mapTest_iff F c P (transform a)).mpr ((mem_bad _ _ _).mp hc)
  have d : c ∈ bad (move F (transform a)) P := (mem_bad _ _ _).mpr
    ((failedTest_iff _ _ _).mp e)
  simp [w] at d

end WildExchange.Sectors
