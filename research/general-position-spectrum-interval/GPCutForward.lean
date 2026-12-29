import GPCutRooted

/-!
# Orienting the Hamilton side at a cut vertex

Direct consecutive edges forward and chords backward. Every forward
segment is shortest. If the old orientation was strong, so is the
new orientation on this side, since a directed cut separating two
vertices would have only one edge across it.
-/

namespace GPInterval.Rank.Joint
open Finset Two

variable {V : Type*} {U D E : Arcs V} {A B : Finset V} {z a b : V} {r : V → ℕ}

structure Forward (U D : Arcs V) (A B : Finset V) (z : V) (r : V → ℕ) : Prop where
  j : Joint U A B z
  o : Orients U D
  ord : PathOrder U A r
  next : ∀ u ∈ A, ∀ v ∈ A, r u + 1 = r v → D u v
  bound : ∀ u ∈ A, ∀ v ∈ A, D u v → r v ≤ r u + 1

/-- Reorient only edges of A, keeping all edges of B. -/
theorem orient (j : Joint U A B z) (o : Orients U D) (ord : PathOrder U A r) :
    ∃ E, Forward U E A B z r ∧ ∀ x ∈ B, ∀ y ∈ B, D x y ↔ E x y := by
  classical
  let E (u v : V) := if u ∈ A ∧ v ∈ A then
      U u v ∧ (r u + 1 = r v ∨ r v + 1 < r u) else D u v
  have e : Orients U E := by
    intro u v
    by_cases both : u ∈ A ∧ v ∈ A
    · obtain ⟨hu,hv⟩ := both
      simp only [E,hu,hv,and_self,ite_true]
      refine ⟨And.left,?_,?_⟩
      · rintro ⟨_,h⟩ ⟨_,k⟩
        omega
      intro adj
      have ne : r u ≠ r v := fun eq => j.loopless _ (ord.inj _ hu _ hv eq ▸ adj)
      by_cases dir : r u + 1 = r v ∨ r v + 1 < r u
      · exact .inl ⟨adj,dir⟩
      exact .inr ⟨(j.sym u v).mp adj,by omega⟩
    have opp : ¬ (v ∈ A ∧ u ∈ A) := fun h => both h.symm
    simpa only [E,ite_eq_right both,ite_eq_right opp] using o u v
  refine ⟨E,⟨j,e,ord,?_,?_⟩,?_⟩
  · intro u hu v hv next
    simp only [E,hu,hv,and_self,ite_true]
    exact ⟨ord.next _ hu _ hv next,.inl next⟩
  · intro u hu v hv edge
    simp only [E,hu,hv,and_self,ite_true] at edge
    obtain ⟨_,h⟩ := edge
    omega
  intro x hx y hy
  by_cases both : x ∈ A ∧ y ∈ A
  · have eq := (j.only _ both.1 hx).trans (j.only _ both.2 hy).symm
    subst x
    exact iff_of_false (fun h => (o _ _).2.1 h h) (fun h => (e _ _).2.1 h h)
  exact (ite_eq_right both : E x y = _).symm.to_iff

theorem Forward.turn (f : Forward U D A B z r) :
    Forward U (Bip.rev D) A B z (fun x => A.card - 1 - r x) := by
  refine ⟨f.j,Bip.orients_rev f.j.sym f.o,Pair.turn_segment f.j.sym f.ord,?_,?_⟩
  · intro x hx y hy eq
    have := f.ord.lt _ hx
    have := f.ord.lt _ hy
    exact f.next y hy x hx (by omega)
  intro x hx y hy edge
  have := f.bound y hy x hx edge
  omega

theorem Forward.up (f : Forward U D A B z r) (ha : a ∈ A) (hb : b ∈ A) (le : r a ≤ r b) :
    Walk D (r b - r a) a b := by
  induction h : r b - r a generalizing a with
  | zero => exact f.ord.inj _ ha _ hb (by omega)
  | succ n ih =>
    have := f.ord.lt _ hb
    obtain ⟨u,hu,next⟩ := f.ord.onto (r a + 1) (by omega)
    exact ⟨u,f.next _ ha _ hu next.symm,ih hu (by omega) (by omega)⟩

theorem Forward.length_bound (f : Forward U D A B z r) (ha : a ∈ A) (hb : b ∈ A)
    {n : ℕ} (g : Geo D a b n) : r b ≤ r a + n := by
  induction n generalizing a with
  | zero => rw [show a = b from g.1, add_zero]
  | succ n ih =>
    obtain ⟨u,e,p⟩ := geo_front g
    have hu := f.j.flip.next_in f.o ha hb g e p.1
    have := f.bound _ ha _ hu e
    have := ih hu p
    omega

theorem Forward.geo (f : Forward U D A B z r) (ha : a ∈ A) (hb : b ∈ A) (le : r a ≤ r b) :
    Geo D a b (r b - r a) := by
  refine ⟨f.up ha hb le,?_⟩
  intro k lt w
  obtain ⟨n,g⟩ := shortest (show Reach D a b from ⟨k,w⟩)
  have := f.length_bound ha hb g
  exact g.2 k (by omega) w

/-- Strong connectivity in the old orientation supplies a directed
crossing inside A, in either required direction. -/
private theorem crossing (j : Joint U A B z) (o : Orients U D) (strong : ∀ x y, Reach D x y)
    (P : V → Prop) (ha : a ∈ A) (hb : b ∈ A) (pa : P a) (pb : ¬ P b) :
    ∃ u ∈ A, ∃ v ∈ A, P u ∧ ¬ P v ∧ D u v := by
  obtain ⟨n,g⟩ := shortest (strong a b)
  induction n generalizing a with
  | zero => exact (pb ((show a = b from g.1) ▸ pa)).elim
  | succ n ih =>
    obtain ⟨u,e,p⟩ := geo_front g
    have hu := j.flip.next_in o ha hb g e p.1
    by_cases pu : P u
    · exact ih hu pu p
    exact ⟨a,ha,u,hu,pa,pu,e⟩

theorem Forward.reach (f : Forward U E A B z r)
    (o : Orients U D) (strong : ∀ x y, Reach D x y) (ha : a ∈ A) (hb : b ∈ A) :
    Reach E a b := by
  classical
  by_contra fail
  let P (x : V) := Reach E x b
  have pb : P b := ⟨0,rfl⟩
  have sep {u v : V} (hu : u ∈ A) (hv : v ∈ A) (pu : P u) (pv : ¬ P v) : r u < r v := by
    by_contra! le
    obtain ⟨n,w⟩ := pu
    exact pv ⟨_,Two.append (f.up hv hu le) w⟩
  have gap {u v : V} (hu : u ∈ A) (hv : v ∈ A) (pu : P u) (pv : ¬ P v) (uv : U u v) :
      r v ≤ r u + 1 := by
    apply f.bound _ hu _ hv
    apply ((f.o u v).2.2 uv).resolve_right
    intro vu
    obtain ⟨n,w⟩ := pu
    exact pv ⟨n+1,u,vu,w⟩
  obtain ⟨x,hx,y,hy,px,py,xy⟩ := f.j.crossing o strong P hb ha pb fail
  obtain ⟨v,hv,u,hu,pv,nu,vu⟩ := f.j.crossing o strong (fun a => ¬ P a) ha hb fail (not_not.mpr pb)
  have pu := not_not.mp nu
  have := gap hx hy px py ((o _ _).1 xy)
  have := gap hu hv pu pv ((f.j.sym _ _).mpr ((o _ _).1 vu))
  have := sep hx hv px pv
  have := sep hu hy pu py
  rw [f.ord.inj _ hu _ hx (by omega), f.ord.inj _ hv _ hy (by omega)] at vu
  exact (o _ _).2.1 xy vu

end GPInterval.Rank.Joint
