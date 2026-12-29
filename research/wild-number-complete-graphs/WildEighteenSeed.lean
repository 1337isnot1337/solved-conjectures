import WildEighteenIncidence

/-!
# Avoiding the forbidden points of a transversal

In the first case the point in B is missed by f. This automatically
prevents closure at that point, leaving two possible closures and one
exceptional edge to exclude. In the second case three points in B
are excluded before the three possible closures.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z a b d : V} {A B D : Finset V} {e g f : C}

/-- When b is missed by f and f pairs a internally, we can choose
a point d paired into A by e and avoid the g-partner of b. -/
theorem chooseEighteenD (t : ThreeTeams z A B D) (ha : a ∈ A) (hb : b ∈ B)
    (size : (F.between D A e).card = 4) (root : b = F.mate f z)
    (fa : F.mate f a ∈ A) (g : C) :
    ∃ d ∈ D, F.mate e d ∈ A ∧ F.mate g b ≠ d ∧ F.CleanThree z a b d := by
  let bad : Finset V := {F.mate g b, F.mate (F.colour z a) b, F.mate (F.colour a b) z}
  have small : bad.card ≤ 3 := card_le_three
  obtain ⟨d,hd,ok⟩ := exists_mem_notMem_of_card_lt_card
    (show bad.card < (F.between D A e).card by omega)
  obtain ⟨hd,ed⟩ := mem_filter.mp hd
  have bd : b ≠ d := fun h => disjoint_left.mp t.bd (h ▸ hb) hd
  have ad : a ≠ d := fun h => disjoint_left.mp t.ad (h ▸ ha) hd
  have zd : z ≠ d := fun h => t.rootD (h.symm ▸ hd)
  simp only [bad,mem_insert,mem_singleton,not_or] at ok
  refine ⟨d,hd,ed,Ne.symm ok.1,?_,?_,?_⟩
  · exact fun eq => ok.2.1 ((F.edge _ _ _ bd).mp eq.symm).symm
  · intro eq
    rw [root,F.mate_colour] at eq
    exact disjoint_left.mp t.ad (((F.edge _ _ _ ad).mp eq.symm) ▸ fa) hd
  exact fun eq => ok.2.2 ((F.edge _ _ _ zd).mp eq).symm

/-- After excluding the point missed by f and the g- and f-partners
of d, at least four candidates remain in B. -/
theorem chooseEighteenB (t : ThreeTeams z A B D) (ha : a ∈ A) (hd : d ∈ D)
    (F : Factorization V C) (g f : C) :
    ∃ b ∈ B, b ≠ F.mate f z ∧ F.mate g d ≠ b ∧ F.mate f d ≠ b ∧
      F.CleanThree z a b d := by
  let exc : Finset V := {F.mate f z, F.mate g d, F.mate f d}
  let bad : Finset V := {F.mate (F.colour z a) d, F.mate (F.colour a d) z,
    F.mate (F.colour z d) a}
  have small : exc.card ≤ 3 := card_le_three
  have few : bad.card ≤ 3 := card_le_three
  have le := card_union_le exc bad
  have size := t.sizeB
  obtain ⟨b,hb,ok⟩ := exists_mem_notMem_of_card_lt_card (show (exc ∪ bad).card < B.card by omega)
  have bd : b ≠ d := fun h => disjoint_left.mp t.bd (h ▸ hb) hd
  have ab : a ≠ b := fun h => disjoint_left.mp t.ab (h ▸ ha) hb
  have zb : z ≠ b := fun h => t.rootB (h.symm ▸ hb)
  simp only [exc,bad,mem_union,mem_insert,mem_singleton,not_or] at ok
  refine ⟨b,hb,ok.1.1,Ne.symm ok.1.2.1,Ne.symm ok.1.2.2,?_,?_,?_⟩
  · intro eq
    rw [F.symm b d] at eq
    exact ok.2.1 ((F.edge _ _ _ bd.symm).mp eq.symm).symm
  · exact fun eq => ok.2.2.1 ((F.edge _ _ _ zb).mp eq).symm
  exact fun eq => ok.2.2.2 ((F.edge _ _ _ ab).mp eq.symm).symm

end WildFour.Factorization

/-!
## A clean transversal in both cases with three exceptions

The point chosen in D always has partners in A, B, B under e, g, f.
Choose the point in A from the two points paired into D in the
appropriate matching, avoiding the point missed by the other one.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z a b d x y : V} {A B D S : Finset V} {e g f c : C}

omit [DecidableEq V] in
private theorem spare_point (size : S.card = 2) (x : V) : ∃ y ∈ S, y ≠ x := by
  obtain ⟨y,hy,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset V).card < S.card by rw [card_singleton,size]; decide)
  exact ⟨y,hy,fun eq => ne (mem_singleton.mpr eq)⟩

omit [DecidableEq V] in
private theorem reverse_ne (h : F.mate c x ≠ y) : F.mate c y ≠ x := by
  intro eq
  exact h ((congrArg (F.mate c) eq).symm.trans (F.invol c y))

private theorem ordinary_partner (h : F.mate c x ∈ insert z S) (n : x ≠ F.mate c z) :
    F.mate c x ∈ S :=
  (mem_insert.mp h).resolve_left (reverse_ne n.symm)

private theorem not_home (t : ThreeTeams z A B D) (hx : x ∈ D) : x ∉ insert z A := by
  intro bad
  rcases mem_insert.mp bad with eq | ha
  · exact t.rootD (eq ▸ hx)
  exact disjoint_left.mp t.ad ha hx

private theorem avoid_from_D (t : ThreeTeams z A B D)
    (ha : a ∈ A) (hb : b ∈ B) (hd : d ∈ D)
    (ab : F.mate c a ∉ B) (da : F.mate c d ≠ a) (db : F.mate c d ≠ b) :
    F.Avoid18 a b d c := by
  have nab : a ≠ b := fun h => disjoint_left.mp t.ab (h ▸ ha) hb
  have nad : a ≠ d := fun h => disjoint_left.mp t.ad (h ▸ ha) hd
  have nbd : b ≠ d := fun h => disjoint_left.mp t.bd (h ▸ hb) hd
  refine ⟨fun eq => ab (((F.edge _ _ _ nab).mp eq).symm ▸ hb), ?_, ?_⟩
  · exact fun eq => reverse_ne da ((F.edge _ _ _ nad).mp eq)
  exact fun eq => reverse_ne db ((F.edge _ _ _ nbd).mp eq)

namespace ThreeOutliers

variable (h : F.ThreeOutliers z A B D e g f)
include h

private theorem along_D (hd : d ∈ D) (ed : F.mate e d ∈ A) :
    F.mate g d ∈ B ∧ F.mate f d ∈ B := by
  have ne := disjoint_left.mp h.teams.ab ed
  exact ((h.onD hd).resolve_right (fun bad => ne (bad.elim And.left And.left))).2

private theorem inside_B (hb : b ∈ B) (nb : b ≠ F.mate f z) :
    F.Interior18 B D b e g f := by
  rcases h.onB hb with ⟨eb,gb,fb⟩ | ⟨eb,gb,fb⟩ | ⟨eb,gb,fb⟩
  · have ne : b ≠ F.mate e z := fun eq => disjoint_left.mp h.teams.ab h.ea (eq ▸ hb)
    exact .inl ⟨ordinary_partner eb ne,gb,fb⟩
  · have ne : b ≠ F.mate g z := fun eq => disjoint_left.mp h.teams.ab h.ga (eq ▸ hb)
    exact .inr (.inl ⟨eb,ordinary_partner gb ne,fb⟩)
  exact .inr (.inr ⟨eb,gb,ordinary_partner fb nb⟩)

/-- Internal pair counts 1, 2, 0. Fix the point in B missed by f. -/
theorem seed_first (m : F.Full18 z A B D e g f 1 0) :
    ∃ a b d, F.Seed18 z A B D e g f 1 a b d := by
  have t := h.teams
  obtain ⟨a,hit,ne⟩ := spare_point (show (F.between A D g).card = 2 from m.2.1.ad) (F.mate e z)
  obtain ⟨ha,ga⟩ := mem_filter.mp hit
  have ng := not_home t ga
  have sig := ((h.onA ha).resolve_left (fun p => ng p.2.1)).resolve_right (fun p => ng p.2.1)
  have ea := ordinary_partner sig.1 ne
  have fa := ordinary_partner sig.2.2
    (show a ≠ F.mate f z from fun eq => disjoint_left.mp t.ab (eq ▸ ha) h.fb)
  let b := F.mate f z
  have hb : b ∈ B := h.fb
  have fb : F.mate f b = z := F.invol f z
  have nf : F.mate f b ∉ D := by rw [fb]; exact t.rootD
  have pair := ((h.onB hb).resolve_left (fun p => nf p.2.2)).resolve_left (fun p => nf p.2.2)
  have size : (F.between D A e).card = 4 := (F.between_symm _ _ _).trans m.1.ad
  obtain ⟨d,hd,ed,gbd,clean⟩ := chooseEighteenD t ha hb size rfl fa g
  obtain ⟨gd,fd⟩ := h.along_D hd ed
  have ade : F.mate e a ≠ d := fun eq => disjoint_left.mp t.ad (eq ▸ ea) hd
  have bdf : F.mate f b ≠ d := fun eq => t.rootD (fb ▸ eq.symm ▸ hd)
  refine ⟨a,b,d,ha,hb,hd,clean,?_,?_,?_,ed,gd,fd,fa,
    fun _ => ⟨ea,ga,pair.1,pair.2.1,fb⟩, by intro bad; contradiction⟩
  · exact avoid_from_D t ha hb hd (disjoint_left.mp t.ab ea) (reverse_ne ade)
      (fun eq => disjoint_left.mp t.ab (eq ▸ ed) hb)
  · exact avoid_from_D t ha hb hd (disjoint_left.mp t.bd.symm ga)
      (fun eq => disjoint_left.mp t.ab ha (eq ▸ gd)) (reverse_ne gbd)
  exact avoid_from_D t ha hb hd (disjoint_left.mp t.ab fa)
    (fun eq => disjoint_left.mp t.ab ha (eq ▸ fd)) (reverse_ne bdf)

/-- Internal pair counts 2, 2, 1. Avoid the e-partner of a when choosing d,
then choose b so that all three points have partners outside the seed. -/
theorem seed_second (m : F.Full18 z A B D e g f 2 1) :
    ∃ a b d, F.Seed18 z A B D e g f 2 a b d := by
  have t := h.teams
  obtain ⟨a,hit,ne⟩ := spare_point (show (F.between A D e).card = 2 from m.1.ad) (F.mate g z)
  obtain ⟨ha,ea⟩ := mem_filter.mp hit
  have ne' := not_home t ea
  have sig := ((h.onA ha).resolve_right (fun p => ne' (p.elim And.left And.left))).2
  have ga := ordinary_partner sig.1 ne
  have fa := ordinary_partner sig.2
    (show a ≠ F.mate f z from fun eq => disjoint_left.mp t.ab (eq ▸ ha) h.fb)
  have size : (F.between D A e).card = 2 := (F.between_symm _ _ _).trans m.1.ad
  obtain ⟨d,hit,nde⟩ := spare_point size (F.mate e a)
  obtain ⟨hd,ed⟩ := mem_filter.mp hit
  obtain ⟨gd,fd⟩ := h.along_D hd ed
  obtain ⟨b,hb,nb,gdb,fdb,clean⟩ := chooseEighteenB t ha hd F g f
  refine ⟨a,b,d,ha,hb,hd,clean,?_,?_,?_,ed,gd,fd,fa,
    by intro bad; contradiction, fun _ => ⟨ea,ga,h.inside_B hb nb⟩⟩
  · exact avoid_from_D t ha hb hd (disjoint_left.mp t.bd.symm ea) (reverse_ne nde.symm)
      (fun eq => disjoint_left.mp t.ab (eq ▸ ed) hb)
  · exact avoid_from_D t ha hb hd (disjoint_left.mp t.ab ga)
      (fun eq => disjoint_left.mp t.ab ha (eq ▸ gd)) gdb
  exact avoid_from_D t ha hb hd (disjoint_left.mp t.ab fa)
    (fun eq => disjoint_left.mp t.ab ha (eq ▸ fd)) fdb

end ThreeOutliers
end WildFour.Factorization

/-!
## Removing the seed from three exceptional matchings

For a colour avoiding all seed edges, each of the three deleted points
removes a separate pair or singleton. Record the location of its partner
and subtract those incidences from the full matching profile. The first
case uses the reversed cyclic order of the teams.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
    {z a b d x : V} {A B D : Finset V} {c e g f : C} {L : ThreeProfile}

/-- Indicators for the location of the partner of a seed point.
The last coordinate records the root. -/
private structure Location18 where
  inA : ℕ
  inB : ℕ
  inD : ℕ
  root : ℕ

private def location18 (z : V) (A B D : Finset V) (x : V) : Location18 :=
  ⟨if x ∈ A then 1 else 0, if x ∈ B then 1 else 0, if x ∈ D then 1 else 0,
    if x = z then 1 else 0⟩

private theorem atA18 (t : ThreeTeams z A B D) (hx : x ∈ A) :
    location18 z A B D x = ⟨1,0,0,0⟩ := by
  simp only [location18, ite_eq_left hx, ite_eq_right (disjoint_left.mp t.ab hx),
    ite_eq_right (disjoint_left.mp t.ad hx), ite_eq_right (show x ≠ z from
      fun eq => t.rootA (eq ▸ hx))]

private theorem atB18 (t : ThreeTeams z A B D) (hx : x ∈ B) :
    location18 z A B D x = ⟨0,1,0,0⟩ := by
  simp only [location18, ite_eq_left hx, ite_eq_right (disjoint_left.mp t.ab.symm hx),
    ite_eq_right (disjoint_left.mp t.bd hx), ite_eq_right (show x ≠ z from
      fun eq => t.rootB (eq ▸ hx))]

private theorem atD18 (t : ThreeTeams z A B D) (hx : x ∈ D) :
    location18 z A B D x = ⟨0,0,1,0⟩ := by
  simp only [location18, ite_eq_left hx, ite_eq_right (disjoint_left.mp t.ad.symm hx),
    ite_eq_right (disjoint_left.mp t.bd.symm hx), ite_eq_right (show x ≠ z from
      fun eq => t.rootD (eq ▸ hx))]

private theorem atRoot18 (t : ThreeTeams z A B D) :
    location18 z A B D z = ⟨0,0,0,1⟩ := by
  simp only [location18, ite_eq_right t.rootA, ite_eq_right t.rootB,
    ite_eq_right t.rootD, ite_true]

private def reduce18 (L : ThreeProfile) (a b d : Location18) : ThreeProfile :=
  ⟨L.aa - a.inA, L.bb - b.inB, L.dd - d.inD,
    L.ab - a.inB - b.inA, L.ad - a.inD - d.inA, L.bd - b.inD - d.inB,
    L.a - a.root, L.b - b.root, L.d - d.root⟩

private theorem internal18 {n : ℕ} (ha : a ∈ A) (full : (F.ends A c).card = 2*n) :
    (F.ends (A.erase a) c).card = 2 * (n - if F.mate c a ∈ A then 1 else 0) := by
  rw [F.ends_erase ha] at full
  by_cases h : F.mate c a ∈ A <;> simp only [h, ite_true, ite_false] at full ⊢ <;> omega

private theorem crossing18 {n : ℕ} (ha : a ∈ A) (hb : b ∈ B)
    (ne : a ≠ b) (avoid : F.colour a b ≠ c) (full : (F.between A B c).card = n) :
    (F.between (A.erase a) (B.erase b) c).card =
      n - (if F.mate c a ∈ B then 1 else 0) - (if F.mate c b ∈ A then 1 else 0) := by
  have eq := F.between_erase ha hb c
  rw [full, ite_eq_right (mt (F.edge c a b ne).mpr avoid)] at eq
  omega

private theorem singleton18 {n : ℕ} (ha : a ∈ A)
    (full : (if F.mate c z ∈ A then 1 else 0) = n) :
    (if F.mate c z ∈ A.erase a then 1 else 0) =
      n - (if F.mate c a = z then 1 else 0) := by
  have eq : F.mate c a = z ↔ F.mate c z = a :=
    ⟨fun h => (congrArg (F.mate c) h).symm.trans (F.invol c a),
     fun h => (congrArg (F.mate c) h).symm.trans (F.invol c z)⟩
  simp only [← full, eq]
  by_cases h : F.mate c z = a <;> simp [mem_erase, h, ha]

private theorem erase18 (t : ThreeTeams z A B D) (ha : a ∈ A) (hb : b ∈ B) (hd : d ∈ D)
    (avoid : F.Avoid18 a b d c) (m : F.ProfileMatches z A B D c L) :
    F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) c
      (reduce18 L (location18 z A B D (F.mate c a))
        (location18 z A B D (F.mate c b)) (location18 z A B D (F.mate c d))) := by
  have ab : a ≠ b := fun eq => disjoint_left.mp t.ab (eq ▸ ha) hb
  have ad : a ≠ d := fun eq => disjoint_left.mp t.ad (eq ▸ ha) hd
  have bd : b ≠ d := fun eq => disjoint_left.mp t.bd (eq ▸ hb) hd
  exact ⟨internal18 ha m.aa, internal18 hb m.bb, internal18 hd m.dd,
    crossing18 ha hb ab avoid.1 m.ab, crossing18 ha hd ad avoid.2.1 m.ad,
    crossing18 hb hd bd avoid.2.2 m.bd, singleton18 ha m.a, singleton18 hb m.b,
    singleton18 hd m.d⟩

private theorem swap18 (m : F.ProfileMatches z A B D c L) :
    F.ProfileMatches z B A D c ⟨L.bb,L.aa,L.dd,L.ab,L.bd,L.ad,L.b,L.a,L.d⟩ :=
  ⟨m.bb, m.aa, m.dd, (F.between_symm _ _ _).trans m.ab, m.bd, m.ad, m.b, m.a, m.d⟩

/-- The first signature uses the row order B,A,D. -/
theorem Seed18.profiles_first (s : F.Seed18 z A B D e g f 1 a b d)
    (t : ThreeTeams z A B D) (h : F.Full18 z A B D e g f 1 0) :
    F.ProfileMatches z (B.erase b) (A.erase a) (D.erase d) e ⟨2,0,0,0,2,3,0,1,0⟩ ∧
    F.ProfileMatches z (B.erase b) (A.erase a) (D.erase d) g ⟨1,2,0,0,3,1,0,1,0⟩ ∧
    F.ProfileMatches z (B.erase b) (A.erase a) (D.erase d) f ⟨0,2,0,0,5,1,0,0,0⟩ := by
  have pe := erase18 t s.ha s.hb s.hd s.ae h.1
  have pg := erase18 t s.ha s.hb s.hd s.ag h.2.1
  have pf := erase18 t s.ha s.hb s.hd s.af h.2.2
  obtain ⟨ea,ga,eb,gb,fb⟩ := s.first rfl
  rw [atA18 t ea, atD18 t eb, atA18 t s.ed] at pe
  rw [atD18 t ga, atD18 t gb, atB18 t s.gd] at pg
  rw [atA18 t s.fa, fb, atRoot18 t, atB18 t s.fd] at pf
  exact ⟨swap18 pe, swap18 pg, swap18 pf⟩

/-- The other three signatures use the row order A,B,D. The branches
correspond to the colour pairing b within its team, in order e,g,f. -/
theorem Seed18.profiles_second (s : F.Seed18 z A B D e g f 2 a b d)
    (t : ThreeTeams z A B D) (h : F.Full18 z A B D e g f 2 1) :
    (F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) e ⟨2,0,0,0,0,5,1,0,0⟩ ∧
     F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) g ⟨1,1,0,0,2,3,1,0,0⟩ ∧
     F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) f ⟨1,1,0,0,3,2,0,1,0⟩) ∨
    (F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) e ⟨2,1,0,0,0,4,1,0,0⟩ ∧
     F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) g ⟨1,0,0,0,2,4,1,0,0⟩ ∧
     F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) f ⟨1,1,0,0,3,2,0,1,0⟩) ∨
    (F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) e ⟨2,1,0,0,0,4,1,0,0⟩ ∧
     F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) g ⟨1,1,0,0,2,3,1,0,0⟩ ∧
     F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) f ⟨1,0,0,0,3,3,0,1,0⟩) := by
  have pe := erase18 t s.ha s.hb s.hd s.ae h.1
  have pg := erase18 t s.ha s.hb s.hd s.ag h.2.1
  have pf := erase18 t s.ha s.hb s.hd s.af h.2.2
  obtain ⟨ea,ga,loc⟩ := s.second rfl
  rw [atD18 t ea, atA18 t s.ed] at pe
  rw [atA18 t ga, atB18 t s.gd] at pg
  rw [atA18 t s.fa, atB18 t s.fd] at pf
  rcases loc with ⟨eb,gb,fb⟩ | ⟨eb,gb,fb⟩ | ⟨eb,gb,fb⟩
  · rw [atB18 t eb] at pe
    rw [atD18 t gb] at pg
    rw [atD18 t fb] at pf
    exact .inl ⟨pe,pg,pf⟩
  · rw [atD18 t eb] at pe
    rw [atB18 t gb] at pg
    rw [atD18 t fb] at pf
    exact .inr (.inl ⟨pe,pg,pf⟩)
  rw [atD18 t eb] at pe
  rw [atD18 t gb] at pg
  rw [atB18 t fb] at pf
  exact .inr (.inr ⟨pe,pg,pf⟩)

end WildFour.Factorization
