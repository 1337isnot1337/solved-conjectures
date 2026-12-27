import GPThreeContacts

/-!
# One middle stretch on each side

Two forced shortcuts land in the same middle stretch K. Deleting either
of their intermediate vertices must destroy every induced three-vertex
path in K. This confines every separator contact of K, and then of the
first stretch, to the same two vertices.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ}
    {I M N J C K : Finset V} {p q z a b c x y : V} {t : ℕ}

private theorem middle_contacts (m : MissingDegree U t) (sc : ThreeCut U r I M N J p q z C)
    (k : K = M ∨ K = N) (kc : K ⊆ C) (tk : ContainsP3 U K)
    (only : ∀ v ∈ M ∪ N, v ∈ C → v ∈ K) (tr : ThreeTriple U I a b c)
    (hx : x ∈ ({p,q,z} : Finset V)) (hy : y ∈ ({p,q,z} : Finset V))
    (xy : x ≠ y) (ax : U a x) (cy : U c y) :
    ∀ w ∈ K, ∀ d ∈ ({p,q,z} : Finset V), U w d → d = x ∨ d = y := by
  obtain ⟨⟨u, um, uc, xu, edge⟩, ⟨v, vm, vc, av, vy⟩⟩ :=
    three_shortcuts m sc k kc tk tr hx hy xy ax cy
  have uk := only u um uc
  have vk := only v vm vc
  have ux := (m.sym _ _).mp xu
  have dis := sc.first_disjoint k
  have close (w) (hw : w ∈ K) (d) (hd : d ∈ ({p,q,z} : Finset V)) (wd : U w d)
      (r) (hr : r ∈ K) (s) (hs : s ∈ ({p,q,z} : Finset V)) (rs : U r s)
      (eq : w = r ∨ U w r) : d = s :=
    three_nearby m sc k kc (mem_union_right _ hw) (mem_union_right _ hr) eq
      hd hs wd rs subset_union_left (disjoint_right.mp dis hw) (disjoint_right.mp dis hr) sc.left
  have uv : u ≠ v := fun eq => xy (close u uk x hx ux v vk y hy vy (.inl eq))
  have path : HasPath U K := k.elim (fun eq => eq.symm ▸ sc.mid_path) (fun eq => eq.symm ▸ sc.nxt_path)
  intro w hw d hd wd
  by_contra! bad
  have wu := mt (close w hw d hd wd u uk x hx ux) bad.1
  have wv := mt (close w hw d hd wd v vk y hy vy) bad.2
  obtain ⟨l, f, g, ⟨hl,hf,hg,lf,fg,lg,miss⟩, pos⟩ := path_triple_at m.sym path tk hw
  let T : Finset V := {l,f,g}
  have sub : T ⊆ K := by simp [T, insert_subset_iff, hl, hf, hg]
  have keep : ContainsP3 U T := ⟨l, by simp [T], f, by simp [T], g, by simp [T], lf, fg, lg, miss⟩
  have away (w) (hw : w ∈ I) : w ∉ T := fun h => disjoint_left.mp dis hw (sub h)
  have ut : u ∈ T := by
    by_contra absent
    exact xy (three_nearby m sc k kc (mem_union_right _ uk) (mem_union_left _ tr.2.2.1)
      (.inr edge) hx hy ux cy (sub.trans subset_union_right) absent (away _ tr.2.2.1) keep)
  have vt : v ∈ T := by
    by_contra absent
    exact xy (three_nearby m sc k kc (mem_union_left _ tr.1) (mem_union_right _ vk)
      (.inr av) hx hy ax vy (sub.trans subset_union_right) (away _ tr.1) absent keep)
  simp only [T, mem_insert, mem_singleton] at ut vt
  have fl := (m.sym _ _).mp lf
  rcases pos with rfl | rfl
  · have end_eq (s : V) (h : s = w ∨ s = f ∨ s = g) (no : ¬ (w = s ∨ U w s)) : s = g := by
      rcases h with rfl | rfl | h
      · exact (no (.inl rfl)).elim
      · exact (no (.inr lf)).elim
      exact h
    exact uv ((end_eq _ ut wu).trans (end_eq _ vt wv).symm)
  rcases ut with rfl | rfl | rfl
  · exact wu (.inr fl)
  · exact wu (.inl rfl)
  exact wu (.inr fg)

/-- Every separator contact on the first stretch also appears on
the middle stretch via the shortcut at that endpoint. -/
private theorem all_contacts (m : MissingDegree U t) (sc : ThreeCut U r I M N J p q z C)
    (k : K = M ∨ K = N) (kc : K ⊆ C) (tk : ContainsP3 U K)
    (only : ∀ v ∈ M ∪ N, v ∈ C → v ∈ K)
    (middle : ∀ w ∈ K, ∀ d ∈ ({p,q,z} : Finset V), U w d → d = x ∨ d = y) :
    ∀ w ∈ I ∪ K, ∀ d ∈ ({p,q,z} : Finset V), U w d → d = x ∨ d = y := by
  intro w hw d hd wd
  rcases mem_union.mp hw with wi | wk
  · obtain ⟨a, b, c, tr, pos⟩ := path_triple_at m.sym sc.fst_path sc.left wi
    obtain ⟨s, hs, l, hl, sl, as', cl, first, mid, _⟩ := three_ends m sc k kc tk tr
    obtain ⟨⟨u, um, uc, su, _⟩, _⟩ := three_shortcuts m sc k kc tk tr hs hl sl as' cl
    rcases pos with rfl | rfl
    · rw [first d hd wd]
      exact middle u (only u um uc) s hs ((m.sym _ _).mp su)
    exact (mid d hd wd).elim
  exact middle w wk d hd wd

/-- If precisely one middle stretch is on the first side, all its
outside neighbours lie in a separating pair. -/
theorem three_split (m : MissingDegree U t) (sc : ThreeCut U r I M N J p q z C)
    (k : K = M ∨ K = N) (kc : K ⊆ C) (tk : ContainsP3 U K)
    (only : ∀ v ∈ M ∪ N, v ∈ C → v ∈ K) : False := by
  obtain ⟨a, ha, b, hb, c, hc, ed⟩ := sc.left
  have tr : ThreeTriple U I a b c := ⟨ha, hb, hc, ed⟩
  obtain ⟨x, hx, y, hy, xy, ax, cy, _⟩ := three_ends m sc k kc tk tr
  have middle := middle_contacts m sc k kc tk only tr hx hy xy ax cy
  have all := all_contacts m sc k kc tk only middle
  let H := (univ.erase x).erase y
  have incl : I ∪ K ⊆ C := union_subset sc.ci kc
  have valid (v) (vs : v ∉ ({p,q,z} : Finset V)) : v ∈ H :=
    mem_erase.mpr ⟨fun eq => vs (eq.symm ▸ hy),
      mem_erase.mpr ⟨fun eq => vs (eq.symm ▸ hx), mem_univ _⟩⟩
  have closed (v) (hv : v ∈ I ∪ K) (w) (hw : w ∈ H) (vw : U v w) : w ∈ I ∪ K := by
    have ws : w ∉ ({p,q,z} : Finset V) := fun h =>
      (all v hv w h vw).elim (ne_of_mem_erase (mem_of_mem_erase hw)) (ne_of_mem_erase hw)
    have wc := (sc.split v (sc.restricted_side k v hv) w ws vw).mp (incl hv)
    by_cases wi : w ∈ I
    · exact mem_union_left _ wi
    exact mem_union_right _ (only w (sc.in_middle wc ws wi) wc)
  obtain ⟨d, hd, _⟩ := sc.right
  have cut : DisconnectedOn U H := by
    refine ⟨↑(I ∪ K), a, valid a (sc.ix _ ha), d, valid d (sc.jx _ hd),
      mem_union_left _ ha, fun h => disjoint_left.mp sc.cj hd (incl h), ?_⟩
    intro v hv w hw edge
    exact ⟨fun here => closed v here w hw edge, fun here => closed w here v hv ((m.sym _ _).mp edge)⟩
  exact m.miss ((two_cut_spectrum U m.sym m.loopless ⟨_, sc.ord⟩ x y xy cut t).mpr
    ⟨by have := m.low; omega, m.high.le⟩)

end GPInterval.Rank.Pair
