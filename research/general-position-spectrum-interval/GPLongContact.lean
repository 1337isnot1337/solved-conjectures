import GPConnectedTerminal
import GPDegreeDefs
import GPEndpointUpper
import GPPairClique

/-!
# A contact between the two ends of a spanning path

The vertex after the first incomplete prefix meets the opposite clique.
Make it a sink on both sides. The common sink gives transitivity on the
whole terminal set, and its contact connects the two sides.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [DecidableEq V] {U : Arcs V} {C D : Finset V}
  {a y v z : V}

/-- Assigning y to either side gives the full cardinality, so the
anchored capacity of the combined set is also full. -/
private theorem shared_sink (sym : ∀ u v, U u v ↔ U v u)
    (dis : Disjoint (insert y C) D) (sep : ∀ b ∈ C, ∀ c ∈ D, ¬ U b c) (yc : y ∉ C)
    (left : Anchored U y (insert y C)) (right : Anchored U y (insert y D)) :
    ∃ E, Orients U E ∧ TransitiveOn E (insert y C ∪ D) := by
  obtain ⟨yd, cd⟩ := disjoint_insert_left.mp dis
  have l := anchored_le (Subset.refl _) left
  have r := anchored_le (Subset.refl _) right
  rw [card_insert_of_notMem yc] at l
  rw [card_insert_of_notMem yd] at r
  obtain ⟨E, o, tr, _⟩ := left
  have lc := trans_bound o (Subset.refl C)
    (show TransitiveOn E C from fun u hu v hv w hw =>
      tr u (mem_insert_of_mem hu) v (mem_insert_of_mem hv) w (mem_insert_of_mem hw))
  obtain ⟨F, of', tf, _⟩ := right
  have rd := trans_bound of' (Subset.refl D)
    (show TransitiveOn F D from fun u hu v hv w hw =>
      tf u (mem_insert_of_mem hu) v (mem_insert_of_mem hv) w (mem_insert_of_mem hw))
  obtain ⟨S, sub, ⟨G, og, tg, _⟩, size⟩ := anchored_max o y (insert y C ∪ D)
  have all : S = insert y C ∪ D := by
    apply eq_of_subset_of_card_le sub
    rw [size, card_union_of_disjoint dis, card_insert_of_notMem yc, insert_union]
    rcases assign_endpoint sym o cd sep yc yd with h | h <;> omega
  exact ⟨G, og, all ▸ tg⟩

/-- A set with no crossing edge is constant along each clique and
the links from the first clique to a, from a to y and from y to D. -/
private theorem contact_connected (sym : ∀ u v, U u v ↔ U v u)
    (cl : Clique U C) (dl : Clique U D) (ay : U a y)
    (hv : v ∈ C) (av : U a v) (meet : ∃ d ∈ D, U y d) :
    let H := insert y (insert a C) ∪ D
    ∀ A ⊆ H, A.Nonempty → A ≠ H → ∃ x ∈ A, ∃ z ∈ H, z ∉ A ∧ U x z := by
  intro H A sub non ne
  by_contra none
  have same {x z : V} (hx : x ∈ H) (hz : z ∈ H) (xz : U x z) : x ∈ A ↔ z ∈ A :=
    ⟨fun h => by_contra fun out => none ⟨x, h, z, hz, out, xz⟩,
     fun h => by_contra fun out => none ⟨z, h, x, hx, out, (sym _ _).mp xz⟩⟩
  obtain ⟨d, hd, yd⟩ := meet
  have aH : a ∈ H := mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))
  have yH : y ∈ H := mem_union_left _ (mem_insert_self _ _)
  have vH : v ∈ H := mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hv))
  have dH : d ∈ H := mem_union_right _ hd
  have go (x : V) (hx : x ∈ H) : y ∈ A ↔ x ∈ A := by
    rcases mem_union.mp hx with l | r
    · rcases mem_insert.mp l with rfl | l
      · exact Iff.rfl
      refine (same aH yH ay).symm.trans ?_
      rcases mem_insert.mp l with rfl | c
      · exact Iff.rfl
      refine (same aH vH av).trans ?_
      by_cases eq : v = x
      · rw [eq]
      exact same vH hx (cl v hv x c eq)
    refine (same yH dH yd).trans ?_
    by_cases eq : d = x
    · rw [eq]
    exact same dH hx (dl d hd x r eq)
  obtain ⟨u, hu⟩ := non
  exact ne (Subset.antisymm sub fun x hx => (go x hx).mp ((go u (sub hu)).mpr hu))

variable [Fintype V] {t : ℕ}

/-- The extra vertex y misses a neighbour of a in the first clique
and meets the second clique. The disjoint nonedges az and vd keep
the terminal set incomplete after any one deletion. -/
theorem cross_contact (m : MissingDegree U t)
    (path : HasPath U (univ \ (insert y (insert a C) ∪ D)))
    (cl : Clique U C) (dl : Clique U D) (dis : Disjoint (insert y (insert a C)) D)
    (sep : ∀ b ∈ insert a C, ∀ c ∈ D, ¬ U b c)
    (ac : a ∉ C) (yc : y ∉ C) (ay : U a y)
    (hv : v ∈ C) (av : U a v) (hz : z ∈ C) (az : ¬ U a z)
    (vy : ¬ U v y) (meet : ∃ d ∈ D, U y d) (big : 5 ≤ (insert y (insert a C) ∪ D).card) :
    ∃ E, Orients U E ∧ score E = (insert y (insert a C) ∪ D).card := by
  have ne : a ≠ y := fun eq => m.loopless y (eq ▸ ay)
  obtain ⟨L, ol, tl, sl⟩ := clique_two_sink m.sym m.loopless cl a y ac yc ne
  rw [insert_comm a y] at tl sl
  have right : Anchored U y (insert y D) := by
    obtain ⟨R, or', tr, sr⟩ := two_orientation (v := y) (H := insert y D)
      (C := D) (D := ∅) m.sym m.loopless (fun _ => by simp) dl (by simp) (by simp)
    exact ⟨R, or', tr, fun _ => sr⟩
  refine connected_terminal m.sym m.loopless path big (contact_connected m.sym cl dl ay hv av meet)
    (shared_sink m.sym dis sep (by simp [yc, ne.symm]) ⟨L, ol, tl, fun _ => sl⟩ right) ?_ ?_
  · obtain ⟨d, hd, _⟩ := meet
    intro x hx
    rcases mem_union.mp hx with l | r
    · rcases mem_insert.mp l with rfl | l
      · exact ⟨v, mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hv)),
          fun h => yc (h.symm ▸ hv), fun h => vy ((m.sym _ _).mp h)⟩
      exact ⟨d, mem_union_right _ hd, fun h =>
        disjoint_left.mp dis (mem_insert_of_mem l) (h.symm ▸ hd), sep x l d hd⟩
    exact ⟨a, mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _)),
      fun h => disjoint_left.mp dis (mem_insert_of_mem (mem_insert_self _ _)) (h ▸ r),
      fun h => sep a (mem_insert_self _ _) x r ((m.sym _ _).mp h)⟩
  obtain ⟨d, hd, _⟩ := meet
  intro x _ complete
  have va : v ≠ a := fun h => ac (h ▸ hv)
  have vz : v ≠ z := fun h => az (h ▸ av)
  have vl : v ∈ insert y (insert a C) := mem_insert_of_mem (mem_insert_of_mem hv)
  have vd : v ≠ d := fun h => disjoint_left.mp dis vl (h.symm ▸ hd)
  by_cases hit : x = a ∨ x = z
  · have vx : v ≠ x := fun h => hit.elim (fun e => va (h.trans e)) (fun e => vz (h.trans e))
    have xl : x ∈ insert y (insert a C) := by
      rcases hit with rfl | rfl
      · exact mem_insert_of_mem (mem_insert_self _ _)
      exact mem_insert_of_mem (mem_insert_of_mem hz)
    have dx : d ≠ x := fun eq => disjoint_left.mp dis xl (eq ▸ hd)
    exact sep v (mem_insert_of_mem hv) d hd (complete v (mem_erase.mpr ⟨vx, mem_union_left _ vl⟩)
      d (mem_erase.mpr ⟨dx, mem_union_right _ hd⟩) vd)
  obtain ⟨xa, xz⟩ := not_or.mp hit
  exact az (complete a
    (mem_erase.mpr ⟨Ne.symm xa, mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))⟩)
    z (mem_erase.mpr ⟨Ne.symm xz, mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hz))⟩)
    (fun h => ac (h.symm ▸ hz)))

end GPInterval.Rank.Pair
