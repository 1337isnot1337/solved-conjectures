import GPContactEndRoutes

/-! # Reaching all vertices from the first contact

The last unreachable vertex of B would give a bridge. We can therefore
measure shortest routes into B using the actual distance from w. This
also handles noncontacts of B.
-/

namespace GPInterval.Rank.Pair.Top.ContactEnd.Arc
open Finset Two

variable {V : Type*} [Fintype V] [DecidableEq V]
  {A B : Finset V} {U D : Arcs V} {r s : V → ℕ} {L R w f h a b : V}

noncomputable def len (D : Arcs V) (w b : V) : ℕ := by
  classical
  exact if p : ∃ n, Walk D n w b then Nat.find p else 0

variable (d : Arc U D A B r s L R w f h)
include d

private theorem reaches (hb : b ∈ B) : ∃ n, Walk D n w b := by
  classical
  let can (x : V) := ∃ n, Walk D n w x
  have wf : Walk D 1 w f := ⟨f, d.toB d.ha d.hf d.wf (ne_of_apply_ne s d.sf.ne), rfl⟩
  have ch : can h := ⟨_, append wf (d.geoB d.hf d.hb d.sf.le).1⟩
  have contact (x) (hx : x ∈ B) (wx : U w x) : can x := by
    by_cases eq : x = h
    · exact eq.symm ▸ ch
    exact ⟨1, x, d.toB d.ha hx wx eq, rfl⟩
  by_contra no
  let bad := B.filter fun z => ¬can z
  obtain ⟨u, hu, best⟩ := exists_max_image bad s ⟨b, mem_filter.mpr ⟨hb,no⟩⟩
  obtain ⟨ub, cu⟩ := mem_filter.mp hu
  have ne : s u ≠ s h := fun eq => cu ((d.right.inj u ub h d.hb eq).symm ▸ ch)
  have := d.sh
  have := d.right.lt u ub
  obtain ⟨v, vb, sv⟩ := d.right.onto (s u + 1) (by omega)
  have vc : v ∈ badᶜ := mem_compl.mpr fun hv => by have := best v hv; omega
  have cover : bad ∪ badᶜ = univ := by ext; simp
  have dis : Disjoint bad badᶜ := disjoint_left.mpr fun _ hx hy => mem_compl.mp hy hx
  obtain ⟨_,o,small⟩ := d.low
  apply d.nontrace
  refine bridge_two_path d.sym d.loopless cover dis hu vc
    (d.right.next u ub v vb sv.symm) ?_ o small
  intro x hx y hy edge
  have xu := best x hx
  obtain ⟨xb, cx⟩ := mem_filter.mp hx
  have yb : y ∈ B := by
    have side : y ∈ A ∪ B := by rw [d.cover]; exact mem_univ y
    rcases mem_union.mp side with ya | yb
    · have xw := ((d.cross y ya x xb).mp ((d.sym x y).mp edge)).2
      exact (cx (contact x xb ((d.sym x w).mp xw))).elim
    exact yb
  have cy : can y := by
    by_contra missing
    exact mem_compl.mp hy (mem_filter.mpr ⟨yb,missing⟩)
  obtain ⟨k, p⟩ := cy
  have uy : s u < s y :=
    lt_of_not_ge fun le => cu ⟨_, append p (d.geoB yb ub le).1⟩
  have xy := ((d.o x y).2.2 edge).resolve_right fun back =>
    cx ⟨_, append p (show Walk D 1 y x from ⟨x,back,rfl⟩)⟩
  have := d.stepB x xb y yb xy
  exact ⟨d.right.inj x xb u ub (by omega), d.right.inj y yb v vb (by omega)⟩

theorem geoW (hb : b ∈ B) : Geo D w b (len D w b) := by
  classical
  have p := d.reaches hb
  rw [len, dite_eq_left p]
  exact ⟨Nat.find_spec p, fun _ lt => Nat.find_min p lt⟩

/-- A first crossing from u can be prefixed by the forward segment
from w to u. Hence the initial distance to w is additive. -/
theorem geoAB (ha : a ∈ A) (hb : b ∈ B) (le : r a ≤ r w) :
    Geo D a b (r w - r a + len D w b) := by
  have g := d.geoW hb
  refine ⟨append (d.geoA ha d.ha le).1 g.1, ?_⟩
  intro n short path
  obtain ⟨u, hu, v, hv, i, j, pre, arc, post, eq⟩ := crossing d.cover d.dis ha hb path
  have wu := d.first u hu v hv ((d.o u v).1 arc)
  have bound : r u - r a ≤ i := le_of_not_gt fun lt =>
    (d.geoA ha hu (le.trans wu)).2 i lt pre
  exact g.2 (r u - r w + (j+1)) (by omega)
    (append (d.geoA d.ha hu wu).1 (show Walk D (j+1) u b from ⟨v,arc,post⟩))

/-- Going to R before a crossing is longer than going straight to its
departure vertex, which lies strictly before R. -/
theorem no_AR (ha : a ∈ A) (hb : b ∈ B) (le : r a ≤ r w) : ¬ Between D a R b := by
  intro bet
  obtain ⟨m, n, start, finish, all⟩ := geo_between bet
  have := geo_unique start (d.geoA ha d.hR (le.trans d.mid.2.le))
  obtain ⟨u, hu, v, hv, i, j, _, arc, post, eq⟩ := crossing d.cover d.dis d.hR hb finish.1
  have edge := (d.o u v).1 arc
  have wu := d.first u hu v hv edge
  have := d.rR
  have := d.left.lt u hu
  have ne : r u ≠ r R := fun eq => d.missR v hv ((d.left.inj u hu R d.hR eq) ▸ edge)
  exact all.2 (r u - r a + (j+1)) (by omega)
    (append (d.geoA ha hu (le.trans wu)).1 (show Walk D (j+1) u b from ⟨v,arc,post⟩))

end GPInterval.Rank.Pair.Top.ContactEnd.Arc
