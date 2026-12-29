import GPModuleDefs
import GPModuleLift
import GPMiddleReposition
import GPModuleGlue
import GPDualClique

/-!
# Induced path scores and endpoints at a module

A Hamilton order restricts to an order on the subtype of its support.
Use the traceable spectrum on that subtype, extending its orientation
as in GPInducedSide. An endpoint adjacent to the module gives a
spanning path when the module itself is traceable.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U : Arcs V} {A B : Finset V} {r s : V → ℕ}
    {L R w f h a z : V}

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

private theorem capacity_bound {D : Arcs V} {S T : Finset V} (o : Orients U D)
    (sub : S ⊆ T) (tr : TransitiveOn D S) : S.card ≤ cap U T := by
  classical
  unfold cap
  exact Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr sub,_,o,tr⟩)

/-- Restrict a maximum transitively orientable subset to the subtype. -/
private theorem induced_capacity {D : Arcs V} (o : Orients U D) (A : Finset V) :
    cap U A ≤ cap (fun x y : ↥A => U x y) univ := by
  classical
  obtain ⟨T,E,sub,e,tr,size⟩ := cap_attained U D o A
  let S := T.subtype (· ∈ A)
  have eq : S.card = T.card := by
    unfold S
    rw [card_subtype,filter_true_of_mem (fun x hx => sub hx)]
  have ord : Orients (fun x y : ↥A => U x y) (fun x y => E x y) := fun x y => e x y
  have trans : TransitiveOn (fun x y : ↥A => E x y) S :=
    fun x hx y hy z hz => tr x (mem_subtype.mp hx) y (mem_subtype.mp hy) z (mem_subtype.mp hz)
  rw [← size,← eq]
  exact capacity_bound ord (subset_univ S) trans

variable [Fintype V]

/-- Every score from two through the capacity of a traceable side is realized
by the restriction of some orientation of the whole graph. -/
theorem module_induced (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (path : HasPath U A) (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ cap U A) :
    ∃ D, Orients U D ∧ scoreOn D A = t := by
  classical
  obtain ⟨D,o⟩ := simple_orientation U sym loopless
  obtain ⟨T,_,sub,_,_,size⟩ := cap_attained U D o A
  have large : 2 ≤ Fintype.card ↥A := by
    rw [Fintype.card_coe]
    exact lo.trans (hi.trans (size.symm.trans_le (card_le_card sub)))
  obtain ⟨_,ord⟩ := path
  obtain ⟨E,e,eq⟩ := (traceable_spectrum (fun x y : ↥A => U x y)
    (fun x y => sym x y) (fun x => loopless x) ⟨_,induced_order ord⟩ large t).mpr
      ⟨lo,hi.trans (induced_capacity o A)⟩
  let F : Arcs V := fun x y => if q : x ∈ A ∧ y ∈ A then E ⟨x,q.1⟩ ⟨y,q.2⟩ else D x y
  refine ⟨F,?_,(scoreOn_subtype (fun x y => ?_)).trans eq⟩
  · intro x y
    by_cases q : x ∈ A ∧ y ∈ A
    · simp only [F,dite_eq_left q,dite_eq_left (And.intro q.2 q.1)]
      exact e ⟨x,q.1⟩ ⟨y,q.2⟩
    have back : ¬ (y ∈ A ∧ x ∈ A) := fun h => q h.symm
    simp only [F,dite_eq_right q,dite_eq_right back]
    exact o x y
  simp only [F,dite_eq_left (And.intro x.2 y.2)]

variable [DecidableEq V]

/-- Place B first. Its last vertex sees the prescribed contact by the module property. -/
theorem module_endpoint (cut : ModuleCut U A B) (right : HasPath U B)
    (o : PathOrder U A r) (ha : a ∈ A) (hz : z ∈ B) (first : r a = 0) (az : U a z) :
    HasPath U univ := by
  obtain ⟨_,b⟩ := right
  have link : ∀ x ∈ B, ∀ y ∈ A, r y = 0 → U x y := by
    intro x hx y hy zero
    rw [o.inj y hy a ha (zero.trans first.symm)]
    exact (cut.sym x a).mpr ((cut.hom a ha z hz x hx).mp az)
  obtain ⟨p,path,_,_⟩ := concatenate b o cut.dis.symm (fun x hx _ => link x hx)
  rw [union_comm,cut.cover] at path
  exact ⟨p,path⟩

/-- The left path cannot close into a cycle, since it could then start at w. -/
theorem ModuleOrder.missLR (d : ModuleOrder U A B r s L R w f h) : ¬ U R L := by
  intro e
  have close (x y : ↥A) (endx : r x + 1 = Fintype.card ↥A) (starty : r y = 0) : U x y := by
    rw [Fintype.card_coe] at endx
    have xr := d.left.inj x x.2 R d.hR (Nat.succ.inj (endx.trans d.rR.symm))
    have yl := d.left.inj y y.2 L d.hL (starty.trans d.rL.symm)
    rwa [xr,yl]
  obtain ⟨_,path,first⟩ := rotate_cycle (induced_order d.left) close ⟨w,d.hw⟩
  obtain ⟨_,o,eq⟩ := module_subtype_path path
  exact d.nontrace (module_endpoint d.toModuleCut ⟨s,d.right⟩ o d.hw d.hf
    ((eq ⟨w,d.hw⟩).trans first) (d.contact f d.hf))

end GPInterval.Rank.Pair.Top

/-!
## Scores from four through the module capacity plus two

Compress the module to a sink. A score of two on the compressed
graph would force a Hamilton path starting at that sink. Removing
the sink gives a path in A starting at a contact, so the full graph
would be traceable. Thus two vertices can be selected with the sink.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [DecidableEq V] {U D : Arcs V} {A B : Finset V} {z : V}

/-- Dropping the sink preserves general position within A. -/
theorem sinkScore_le (U D : Arcs V) (out : z ∉ A) : sinkScore U D A z ≤ scoreOn D A := by
  obtain ⟨S,sub,g,size⟩ := sinkScore_max U D A z
  rw [← size]
  apply scoreOn_bound _ _ _ sub
  apply (module_sink_general (U := U) out sub).mp
  exact fun a ha b hb c hc =>
    g a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) c (mem_insert_of_mem hc)

private theorem subtype_orients (sym : ∀ x y, U x y ↔ U y x)
    (loopless : ∀ x, ¬ U x x) (o : Orients U D) (out : z ∉ A) :
    Orients (fun x y : ↥(insert z A) => U x y)
      (fun x y : ↥(insert z A) => sideWithSink U D A z x y) := by
  have aux (x) (hx : x ∈ insert z A) (y) (hy : y ∈ insert z A) :
      (sideWithSink U D A z x y → U x y) ∧
      (sideWithSink U D A z x y → ¬ sideWithSink U D A z y x) ∧
      (U x y → sideWithSink U D A z x y ∨ sideWithSink U D A z y x) := by
    rcases mem_insert.mp hx with ex | ax <;> rcases mem_insert.mp hy with ey | ay
    · simp [sideWithSink,restricted,ex,ey,out,loopless]
    · simp [sideWithSink,restricted,ex,out,ay,sym z y]
    · simp [sideWithSink,restricted,ey,out,ax]
    have xz := ne_of_mem_of_not_mem ax out
    have yz := ne_of_mem_of_not_mem ay out
    simpa [sideWithSink,restricted,ax,ay,xz,yz] using o x y
  exact fun x y => aux x x.2 y y.2

variable [Fintype V]

/-- For every score-two orientation of the traceable exterior, a pair
remains selectable together with the sink representing the module. -/
private theorem select_pair (cut : ModuleCut U A B) (hz : z ∈ B)
    (touch : ∃ a ∈ A, U a z) (nt : ¬ HasPath U univ)
    (other : HasPath U B)
    (o : Orients U D) (two : scoreOn D A = 2) : sinkScore U D A z = 2 := by
  have out := disjoint_right.mp cut.dis hz
  refine le_antisymm ((sinkScore_le U D out).trans_eq two) ?_
  by_contra! low
  obtain ⟨a,ha,az⟩ := touch
  let H := insert z A
  let W : Arcs ↥H := fun x y => U x y
  let E : Arcs ↥H := fun x y => sideWithSink U D A z x y
  let z' : ↥H := ⟨z,mem_insert_self ..⟩
  let a' : ↥H := ⟨a,mem_insert_of_mem ha⟩
  have small : score E ≤ 2 := by
    rw [show score E = _ from module_sink_subtype U D out]
    omega
  have oe : Orients W E := subtype_orients cut.sym cut.loopless o out
  have edge : W z' a' := (cut.sym a z).mp az
  have sink : ∀ x, ¬ E z' x := by
    intro x
    simp [E,z',sideWithSink,restricted,out]
  obtain ⟨r,walk,first⟩ := extreme_geodesic_path (U := W)
    (fun x y => cut.sym x y) oe small edge (.inr sink)
  obtain ⟨s,path,eq⟩ := module_subtype_path (U := U) walk
  have zero : s z = 0 := (eq z').trans first
  have tail := drop_start path (mem_insert_self ..) zero
  rw [erase_insert out] at tail
  obtain ⟨v,hv,sv⟩ := tail.onto 0 (card_pos.mpr ⟨a,ha⟩)
  have ne : s v ≠ s z := fun e =>
    out ((path.inj v (mem_insert_of_mem hv) z (mem_insert_self ..) e) ▸ hv)
  have zv := path.next z (mem_insert_self ..) v (mem_insert_of_mem hv) (by omega)
  exact nt (module_endpoint cut other tail hv hz sv ((cut.sym z v).mp zv))

/-- Vary the score in the module, adding a pair from the exterior. -/
theorem module_middle (cut : ModuleCut U A B) (hz : z ∈ B) (touch : ∃ a ∈ A, U a z)
    (path : HasPath U A) (other : HasPath U B) (nt : ¬ HasPath U univ)
    (u : ℕ) (lo : 2 ≤ u) (hi : u ≤ cap U B) :
    ∃ D, Orients U D ∧ score D = u+2 := by
  obtain ⟨r,ord⟩ := path
  obtain ⟨a,ha,az⟩ := touch
  have big : 2 ≤ A.card := by
    have := ord.lt a ha
    have ne : r a ≠ 0 := fun first => nt (module_endpoint cut other ord ha hz first az)
    omega
  obtain ⟨D,o,two⟩ := dual_two cut.sym cut.loopless ord big
  have pair := select_pair cut hz ⟨a,ha,az⟩ nt other o two
  obtain ⟨E,e,size⟩ := module_induced cut.sym cut.loopless other u lo hi
  obtain ⟨F,f,eq⟩ := module_glue cut hz o e
  exact ⟨F,f,by omega⟩

end GPInterval.Rank.Pair.Top
