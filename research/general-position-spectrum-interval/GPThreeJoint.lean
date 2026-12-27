import GPThreeReroute

/-!
# Both middle stretches on one side

In the rotated order the first stretch has become a middle stretch.
A forced shortcut uses only one vertex of it. Its remaining vertices
therefore extend the short connector at p.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ}
    {I M N J C P : Finset V} {p q z y : V} {t : ℕ}

/-- Whichever of the two rotations occurred, the same set of
vertices supplies the two surviving triples. -/
private theorem rotated_loss (m : MissingDegree U t)
    (turn : (∃ s, ThreeCut U s M I N J p q z C) ∨ ∃ s, ThreeCut U s N M I J q p z C)
    (hy : y ∈ ({p,q,z} : Finset V)) (ne : p ≠ y)
    (path : ThreePath U P p y)
    (clean : ∀ v ∈ P, v ∈ ({p,q,z} : Finset V) → v = p ∨ v = y)
    (ext : ThreeExt U P (I \ P))
    (left : ContainsP3 U (((M ∪ J ∪ N) \ P) ∩ C))
    (right : ContainsP3 U (((M ∪ J ∪ N) \ P) \ C)) : ThreeLoss U P t := by
  rcases turn with ⟨_, sc⟩ | ⟨_, sc⟩
  · exact three_connector m sc (.inr ⟨rfl, rfl⟩) (by simp) hy ne path clean ext left right
  have eq : M ∪ J ∪ N = N ∪ J ∪ M := by
    ext v
    simp only [mem_union]
    tauto
  have swap : ({p,q,z} : Finset V) = {q,p,z} := insert_comm ..
  rw [eq] at left right
  rw [swap] at hy clean
  exact three_connector m sc (.inl ⟨rfl, rfl⟩) (by simp) hy ne path clean ext left right

/-- The shortcut in the first stretch can be used after moving
the same stretch to the interior of a Hamilton path. -/
theorem three_joint (m : MissingDegree U t) (sc : ThreeCut U r I M N J p q z C)
    (all : M ∪ N ⊆ C) (tm : ContainsP3 U M) (tn : ContainsP3 U N) : False := by
  obtain ⟨a,b,c,y,tr,ap,cy,name,⟨f,ord,link⟩,turn⟩ := three_reroute m sc all tm tn
  have hy : y ∈ ({p,q,z} : Finset V) := mem_insert_of_mem (by simpa using name)
  have hp : p ∈ ({p,q,z} : Finset V) := by simp
  have ne : p ≠ y := by
    have := sc.pq
    have := sc.qz
    rw [ne_eq, sc.eqr]
    rcases name with rfl | rfl <;> omega
  have mc : M ⊆ C := subset_union_left.trans all
  obtain ⟨u, hu, uc, edge, last⟩ :=
    (three_shortcuts m sc (.inl rfl) mc tm tr hp hy ne ap cy).1
  have ci := tr.2.2.1
  have cs := sc.ix _ ci
  have us : u ∉ ({p,q,z} : Finset V) := (mem_union.mp hu).elim (sc.mx _) (sc.nx _)
  have ui : u ∉ I := by
    simp only [mem_union, sc.mid, sc.nxt] at hu
    rw [sc.fst]
    have := sc.pq
    omega
  let Q : Finset V := {p,u,c,y}
  have size : Q.card = 4 := by
    have pu : p ≠ u := fun h => us (h ▸ hp)
    have pc : p ≠ c := fun h => cs (h ▸ hp)
    have uy : u ≠ y := fun h => us (h.symm ▸ hy)
    have diff : u ≠ c := fun h => ui (h.symm ▸ ci)
    have cy' : c ≠ y := fun h => cs (h.symm ▸ hy)
    simp [Q, pu, pc, ne, uy, diff, cy']
  have path : ThreePath U Q p y := threePath_four m.sym size edge last cy
  have clean (v) (h : v ∈ Q) (vs : v ∈ ({p,q,z} : Finset V)) : v = p ∨ v = y := by
    simp only [Q, mem_insert, mem_singleton] at h
    rcases h with h | rfl | rfl | h
    · exact .inl h
    · exact (us vs).elim
    · exact (cs vs).elim
    exact .inr h
  have ext : ThreeExt U Q (I \ Q) := by
    have rem : I \ Q = I.erase c := by
      ext v
      by_cases h : v ∈ I
      · have vp : v ≠ p := fun e => sc.ix v h (e.symm ▸ hp)
        have vu : v ≠ u := fun e => ui (e ▸ h)
        have vy : v ≠ y := fun e => sc.ix v h (e.symm ▸ hy)
        simp [Q, h, vp, vu, vy]
      simp [h]
    have dis : Disjoint Q (I.erase c) := by rw [← rem]; exact disjoint_sdiff
    rw [rem]
    exact ThreePath.extend m.sym path ord dis link
  have keep (v) (h : v ∈ M ∪ J ∪ N) (vu : v ≠ u) : v ∈ (M ∪ J ∪ N) \ Q := by
    refine mem_sdiff.mpr ⟨h, ?_⟩
    have vs : v ∉ ({p,q,z} : Finset V) :=
      (mem_union.mp h).elim (fun w => (mem_union.mp w).elim (sc.mx _) (sc.jx _)) (sc.nx _)
    have vp : v ≠ p := fun e => vs (e.symm ▸ hp)
    have vy : v ≠ y := fun e => vs (e.symm ▸ hy)
    have vc : v ≠ c := by
      have := sc.pq
      have := sc.qz
      simp only [mem_union, sc.mid, sc.nxt, sc.lst] at h
      rw [sc.fst] at ci
      rw [ne_eq, sc.eqr]
      omega
    simp [Q, vp, vu, vc, vy]
  have left : ContainsP3 U (((M ∪ J ∪ N) \ Q) ∩ C) := by
    by_cases h : u ∈ M
    · refine three_subpath ?_ tn
      intro v hv
      have vu : v ≠ u := by
        rw [sc.nxt] at hv
        rw [sc.mid] at h
        rw [ne_eq, sc.eqr]
        omega
      exact mem_inter.mpr ⟨keep _ (mem_union_right _ hv) vu, all (mem_union_right _ hv)⟩
    refine three_subpath ?_ tm
    intro v hv
    exact mem_inter.mpr ⟨keep _ (mem_union_left _ (mem_union_left _ hv))
      (fun e => h (e ▸ hv)), mc hv⟩
  have right : ContainsP3 U (((M ∪ J ∪ N) \ Q) \ C) := by
    refine three_subpath ?_ sc.right
    intro v hv
    have nn := disjoint_left.mp sc.cj hv
    exact mem_sdiff.mpr ⟨keep _ (mem_union_left _ (mem_union_right _ hv))
      (fun e => nn (e.symm ▸ uc)), nn⟩
  have loss := rotated_loss m turn hy ne path clean ext left right
  obtain ⟨_, step, h, l, _⟩ := path
  exact short_bound m loss (.inr ⟨size.le, (clique_or_path m.sym ⟨_, step⟩).resolve_left
    (fun cl => three_independent m sc hp hy (cl p h y l ne))⟩)

end GPInterval.Rank.Pair
