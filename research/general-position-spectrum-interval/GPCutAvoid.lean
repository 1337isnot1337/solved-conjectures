import GPCutOrder

/-!
# Avoiding the first vertex

Adapt the incompatible orders argument of GPModuleCases. A shortest
walk to the cut vertex from elsewhere on A cannot use L internally.
-/

namespace GPInterval.Rank.Joint.Ready
open Finset Two

variable {V : Type*} {U D : Arcs V} {A B : Finset V}
  {z a b L R : V} {r : V → ℕ}

theorem positive (d : Ready U D A B z r L R) (ha : a ∈ A) (ne : a ≠ L) :
    0 < r a := by
  exact Nat.pos_of_ne_zero fun h => ne (d.ord.inj _ ha _ d.hl (h.trans d.first.symm))

theorem before_last (d : Ready U D A B z r L R) (ha : a ∈ A) : r a ≤ r R := by
  have := d.ord.lt _ ha
  have := d.last
  omega

theorem unique (d : Ready U D A B z r L R) (ax : D L a) (bx : D L b) : a = b := by
  have ha := d.j.step d.hl d.left_ne ((d.o _ _).1 ax)
  have hb := d.j.step d.hl d.left_ne ((d.o _ _).1 bx)
  have := d.first
  have := d.bound _ d.hl _ ha ax
  have := d.bound _ d.hl _ hb bx
  have := d.positive ha (by rintro rfl; exact (d.o _ _).2.1 ax ax)
  have := d.positive hb (by rintro rfl; exact (d.o _ _).2.1 bx bx)
  exact d.ord.inj _ ha _ hb (by omega)

/-- Increasing walks from points other than L never need L. -/
theorem avoid_up (d : Ready U D A B z r L R) (ha : a ∈ A) (na : a ≠ L)
    (hb : b ∈ A) (le : r a ≤ r b) : ¬ Between D a L b := by
  intro h
  obtain ⟨_,_,_,p,q⟩ := geo_between h
  have := d.first
  have := d.positive ha na
  have := geo_unique p (d.geo d.hl hb (by omega))
  have := geo_unique q (d.geo ha hb le)
  omega

/-- Every point after z can be included on the shortest route through R. -/
theorem late (d : Ready U D A B z r L R) (ha : a ∈ A) (lt : r z < r a) :
    Between D z a L ∧ Between D a R L := by
  have le := d.before_last ha
  have ne : z ≠ R := by intro h; rw [h] at lt; omega
  obtain ⟨i,k,p,q,g⟩ := geo_between (d.via.resolve_left ne)
  have := geo_unique p (d.geo d.j.za d.hr (by omega))
  have za := d.geo d.j.za ha lt.le
  have ar := d.geo ha d.hr le
  exact ⟨⟨_,_,za.1,Two.append ar.1 q.1,fun n h => g.2 n (by omega)⟩,
    ⟨_,_,ar.1,q.1,fun n h w => g.2 (_ + n) (by omega) (Two.append za.1 w)⟩⟩

/-- The two orders z,R,L and R,L,z cannot coexist when z is internal.
The first step from R towards L shortens one of the two routes. -/
theorem incompatible (d : Ready U D A B z r L R) (ne : z ≠ R) :
    ¬ Between D R L z := by
  intro second
  obtain ⟨i,n,zr,rl,zl⟩ := geo_between (d.via.resolve_left ne)
  obtain ⟨m,k,p,lz,rz⟩ := geo_between second
  have := geo_unique rl p
  have := geo_unique zr (d.geo d.j.za d.hr (d.before_last d.j.za))
  have := d.first
  have := geo_unique lz (d.geo d.hl d.j.za (by omega))
  have := d.positive d.j.za d.left_ne.symm
  have := d.before_last d.j.za
  cases n with
  | zero =>
    have eq : R = L := rl.1
    have := congrArg r eq
    omega
  | succ n =>
    obtain ⟨u,e,tail⟩ := geo_front rl
    have hu := d.j.flip.next_in d.o d.hr d.hl rl e tail.1
    have nu : u ≠ L := by
      rintro rfl
      exact d.gap ne ((d.o _ _).1 e)
    have := d.positive hu nu
    have := d.before_last hu
    rcases le_total (r z) (r u) with le | le
    · exact zl.2 (r u - r z + n) (by omega)
        (Two.append (d.geo d.j.za hu le).1 tail.1)
    exact rz.2 (r z - r u + 1) (by omega) ⟨u,e,(d.geo hu d.j.za le).1⟩

theorem avoid_z (d : Ready U D A B z r L R) (ha : a ∈ A) (na : a ≠ L) :
    ¬ Between D a L z := by
  rcases le_or_gt (r a) (r z) with le | lt
  · exact d.avoid_up ha na d.j.za le
  intro path
  have ne : z ≠ R := by intro h; rw [h] at lt; exact lt.not_ge (d.before_last ha)
  obtain ⟨_,_,ar,rl,al⟩ := geo_between (d.late ha lt).2
  obtain ⟨_,_,p,lz,az⟩ := geo_between path
  have := geo_unique al p
  exact d.incompatible ne ⟨_,_,rl.1,lz.1,fun n h w =>
    az.2 (_ + n) (by omega) (Two.append ar.1 w)⟩

end GPInterval.Rank.Joint.Ready
