import GPCutStrong

/-!
# Paths on either side of a cut vertex

The two sides A and B both contain z. Every walk between opposite
sides visits z. This permits extending shortest paths from z, and
restricting them to either side, without changing any distances there.
-/

namespace GPInterval.Rank
open Finset Two

variable {V : Type*}

/-- A decomposition into two induced subgraphs with just one common
vertex z, each having at least one other vertex. -/
structure Joint (U : Arcs V) (A B : Finset V) (z : V) : Prop where
  sym : ∀ u v, U u v ↔ U v u
  loopless : ∀ u, ¬ U u u
  za : z ∈ A
  zb : z ∈ B
  only : ∀ u ∈ A, u ∈ B → u = z
  span : ∀ u, u ∈ A ∨ u ∈ B
  edges : ∀ u v, U u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)
  left : ∃ u ∈ A, u ≠ z
  right : ∃ v ∈ B, v ≠ z

end GPInterval.Rank

namespace GPInterval.Rank.Joint
open Finset Two

variable {V : Type*} {U D E : Arcs V} {A B : Finset V} {z a b c u : V} {m n : ℕ}

theorem flip (j : Joint U A B z) : Joint U B A z :=
  ⟨j.sym,j.loopless,j.zb,j.za,fun _ hb ha => j.only _ ha hb,
    fun v => (j.span v).symm,fun _ _ e => (j.edges _ _ e).symm,j.right,j.left⟩

theorem out (j : Joint U A B z) (ha : a ∈ A) (ne : a ≠ z) : a ∉ B :=
  fun hb => ne (j.only a ha hb)

theorem step (j : Joint U A B z) (ha : a ∈ A) (ne : a ≠ z) (e : U a u) : u ∈ A :=
  ((j.edges _ _ e).resolve_right fun h => j.out ha ne h.1).2

abbrev Reach (D : Arcs V) (u v : V) := ∃ n, Walk D n u v

theorem shortest (h : Reach D a b) : ∃ n, Geo D a b n := by
  classical
  exact ⟨Nat.find h,Nat.find_spec h,fun _ lt => Nat.find_min h lt⟩

theorem cross (j : Joint U A B z) (o : Orients U D)
    (ha : a ∈ A) (hb : b ∈ B) (p : Walk D n a b) :
    ∃ l r, l + r = n ∧ Walk D l a z ∧ Walk D r z b := by
  induction n generalizing a with
  | zero =>
    have eq : a = b := p
    subst b
    exact ⟨0,0,rfl,j.only _ ha hb,(j.only _ ha hb).symm⟩
  | succ n ih =>
    by_cases eq : a = z
    · subst a
      exact ⟨0,n+1,by omega,rfl,p⟩
    obtain ⟨u,e,w⟩ := p
    obtain ⟨l,r,len,h,k⟩ := ih (j.step ha eq ((o _ _).1 e)) w
    exact ⟨l+1,r,by omega,⟨u,e,h⟩,k⟩

theorem cross_geo (j : Joint U A B z) (o : Orients U D)
    (ha : a ∈ A) (hb : b ∈ B) (p : Geo D a z m) (q : Geo D z b n) :
    Geo D a b (m+n) := by
  refine ⟨Two.append p.1 q.1,?_⟩
  intro k lt w
  obtain ⟨l,r,len,h,t⟩ := j.cross o ha hb w
  have := le_of_not_gt fun low => p.2 l low h
  have := le_of_not_gt fun low => q.2 r low t
  omega

/-- A shortest walk with endpoints on one side stays there. -/
theorem no_middle (j : Joint U A B z) (o : Orients U D)
    (ha : a ∈ A) (ne : a ≠ z) (hb : b ∈ B) (hc : c ∈ B) : ¬ Between D b a c := by
  rintro ⟨l,r,p,q,least⟩
  obtain ⟨i,t,hl,f,g⟩ := j.flip.cross o hb ha p
  obtain ⟨s,k,hr,_,h⟩ := j.cross o ha hc q
  have : t ≠ 0 := by
    rintro rfl
    exact ne (Eq.symm g)
  exact least (i+k) (by omega) (Two.append f h)

theorem next_in (j : Joint U A B z) (o : Orients U D)
    (hb : b ∈ B) (hc : c ∈ B) (g : Geo D b c (n+1)) (e : D b u)
    (p : Walk D n u c) : u ∈ B := by
  by_contra out
  have hu := (j.span u).resolve_right out
  have ne := ne_of_mem_of_not_mem j.zb out
  exact j.no_middle o hu ne.symm hb hc ⟨1,n,⟨u,e,rfl⟩,p,fun k lt => g.2 k (by omega)⟩

/-- Retain a shortest walk when changing arcs only on the opposite side. -/
theorem keep (j : Joint U A B z) (o : Orients U D)
    (same : ∀ x ∈ B, ∀ y ∈ B, D x y ↔ E x y)
    (hb : b ∈ B) (hc : c ∈ B) (g : Geo D b c n) : Walk E n b c := by
  induction n generalizing b with
  | zero => exact g.1
  | succ n ih =>
    obtain ⟨u,e,p⟩ := geo_front g
    have hu := j.next_in o hb hc g e p.1
    exact ⟨u,(same _ hb _ hu).mp e,ih hu p⟩

theorem side_between (j : Joint U A B z) (o : Orients U D) (e : Orients U E)
    (same : ∀ x ∈ B, ∀ y ∈ B, D x y ↔ E x y)
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (bt : Between D a b c) :
    Between E a b c := by
  obtain ⟨m,n,p,q,g⟩ := geo_between bt
  refine ⟨m,n,j.keep o same ha hb p,j.keep o same hb hc q,?_⟩
  intro l lt w
  obtain ⟨k,h⟩ := shortest (show Reach E a c from ⟨l,w⟩)
  have := le_of_not_gt fun low => h.2 l low w
  exact g.2 k (by omega) (j.keep e (fun _ x _ y => (same _ x _ y).symm) ha hc h)

theorem from_z (j : Joint U A B z) (o : Orients U D)
    (ha : a ∈ A) (hb : b ∈ B) (bt : Between D a b c) : Between D z b c := by
  obtain ⟨m,n,p,q,g⟩ := bt
  obtain ⟨l,r,len,h,t⟩ := j.cross o ha hb p
  exact ⟨r,n,t,q,fun k lt w => g (l+k) (by omega) (Two.append h w)⟩

theorem to_z (j : Joint U A B z) (o : Orients U D)
    (ha : a ∈ A) (hc : c ∈ B) (bt : Between D b c a) : Between D b c z := by
  obtain ⟨m,n,p,q,g⟩ := bt
  obtain ⟨l,r,len,h,t⟩ := j.flip.cross o hc ha q
  exact ⟨m,l,p,h,fun k lt w => g (k+r) (by omega) (Two.append w t)⟩

theorem prepend (j : Joint U A B z) (o : Orients U D)
    (ha : a ∈ A) (hc : c ∈ B) (w : Reach D a z) (bt : Between D z b c) :
    Between D a b c := by
  obtain ⟨l,p⟩ := shortest w
  obtain ⟨m,n,q,t,g⟩ := geo_between bt
  exact ⟨l+m,n,Two.append p.1 q.1,t.1,fun k lt => (j.cross_geo o ha hc p g).2 k (by omega)⟩

theorem extend (j : Joint U A B z) (o : Orients U D)
    (ha : a ∈ A) (hb : b ∈ B) (bt : Between D b c z) (w : Reach D z a) :
    Between D b c a := by
  obtain ⟨l,p⟩ := shortest w
  obtain ⟨m,n,q,t,g⟩ := geo_between bt
  exact ⟨m,n+l,q.1,Two.append t.1 p.1,fun k lt => (j.flip.cross_geo o hb ha g p).2 k (by omega)⟩

end GPInterval.Rank.Joint
