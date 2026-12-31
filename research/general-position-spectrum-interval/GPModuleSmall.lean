import GPModuleMove

/-!
# Counting the selections on two ordered paths

If both paths contribute two vertices, the selected ranks on the
first path must straddle its first contact. A rank after the contact
excludes two selections on the second path. The same count applies
after an endpoint move once the changed endpoint is set aside.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D E : Arcs V}
  {A B : Finset V} {r s : V → ℕ} {L R w f h v : V}

private theorem module_split (c : ModuleCut U A B) (S : Finset V) :
    (S ∩ A).card + (S ∩ B).card = S.card := by
  rw [← card_union_of_disjoint (c.dis.mono inter_subset_right inter_subset_right),
    ← inter_union_distrib_left, c.cover, inter_univ]

omit [Fintype V] [DecidableEq V] in
private theorem module_pair {X Y : Finset V} (ord : PathOrder U A r) (sub : X ⊆ A)
    (cross : ∀ a ∈ X, ∀ c ∈ X, ∀ _ ∈ Y, r a < r c → r a < r w ∧ r w < r c)
    (two : 2 ≤ X.card) (hit : Y.Nonempty) :
    ∃ a ∈ X, ∃ c ∈ X, r a < r w ∧ r w < r c := by
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp two
  obtain ⟨b, hb⟩ := hit
  have diff : r x ≠ r y := fun e => ne (ord.inj x (sub hx) y (sub hy) e)
  rcases lt_or_gt_of_ne diff with xy | yx
  · exact ⟨x, hx, y, hy, cross x hx y hy b hb xy⟩
  exact ⟨y, hy, x, hx, cross y hy x hx b hb yx⟩

omit [Fintype V] [DecidableEq V] in
private theorem module_count {X Y : Finset V} (ord : PathOrder U A r) (sub : X ⊆ A)
    (left : X.card ≤ 2) (right : Y.card ≤ 2)
    (cross : ∀ a ∈ X, ∀ c ∈ X, ∀ _ ∈ Y, r a < r c → r a < r w ∧ r w < r c)
    (late : ∀ c ∈ X, r w ≤ r c → Y.card ≤ 1) :
    X.card + Y.card ≤ 3 := by
  by_contra! many
  obtain ⟨_, _, c, hc, _, after⟩ := module_pair ord sub cross (by omega) (card_pos.mp (by omega))
  have := late c hc after.le
  omega

/-- The orientation with a single exceptional crossing has score at most three. -/
theorem ModuleArc.small (d : ModuleArc U D A B r s L R w f h) : score D ≤ 3 := by
  obtain ⟨S, gen, eq⟩ := score_max D
  obtain ⟨left, right, cross, late⟩ := d.base_pairs gen
  rw [← eq, ← module_split d.toModuleCut S]
  exact module_count d.left inter_subset_right left right cross late

/-- In a four-point selection after the move, the endpoint, one vertex
of B and two vertices straddling the first contact are all required. -/
theorem module_reduce (d : ModuleArc U D A B r s L R w f h) (small : score D ≤ 2)
    (mv : ModuleMove U D E v)
    (cases : (v = L ∧ (∀ x, ¬ E L x) ∧ Between D w R L) ∨
      (v = R ∧ ∀ a ∈ A, ∀ b ∈ B, a ≠ R → ¬ Between D b R a))
    (big : 4 ≤ score E) :
    ∃ a ∈ A, ∃ c ∈ A, ∃ b ∈ B,
      a ≠ v ∧ c ≠ v ∧ r a < r w ∧ r w < r c ∧ General E {v, a, c, b} := by
  obtain ⟨S, gen, eq⟩ := score_max E
  obtain ⟨left, right, cross, late, last⟩ := d.move_pairs small mv cases gen
  have sub : S ∩ A.erase v ⊆ A := inter_subset_right.trans (erase_subset _ _)
  have few := module_count d.left sub left right cross late
  have total := module_split d.toModuleCut S
  -- Without the endpoint, the two paths still contribute at most three.
  have hv : v ∈ S ∩ A := by
    by_contra out
    rw [inter_erase, erase_eq_of_notMem out] at few
    omega
  have sv := (mem_inter.mp hv).1
  have size : (S ∩ A.erase v).card = (S ∩ A).card - 1 := by
    rw [inter_erase, card_erase_of_mem hv]
  -- A fourth point requires two more in A and exactly one in B.
  have := last sv (card_pos.mp (by omega))
  have hit : (S ∩ B).Nonempty := card_pos.mp (by omega)
  obtain ⟨a, sa, c, sc, before, after⟩ := module_pair d.left sub cross (by omega) hit
  obtain ⟨b, sb⟩ := hit
  obtain ⟨as', av⟩ := mem_inter.mp sa
  obtain ⟨cs, cv⟩ := mem_inter.mp sc
  obtain ⟨bs, hb⟩ := mem_inter.mp sb
  refine ⟨a, sub sa, c, sub sc, b, hb, (mem_erase.mp av).1, (mem_erase.mp cv).1, before, after, ?_⟩
  have inc : ({v, a, c, b} : Finset V) ⊆ S := by
    simp only [insert_subset_iff, singleton_subset_iff, sv, as', cs, bs, and_self]
  exact fun x hx y hy z hz => gen x (inc hx) y (inc hy) z (inc hz)

/-- A score of two with the new source or sink would give a Hamilton path. -/
theorem module_move_lower (d : ModuleArc U D A B r s L R w f h)
    (mv : ModuleMove U D E v) (endp : v = L ∨ v = R) : 3 ≤ score E := by
  by_contra! low
  have edge : ∃ u, U v u := by
    have := d.mid
    have := d.rR
    rcases endp with ev | ev
    · obtain ⟨u, hu, eq⟩ := d.left.onto (r L + 1) (by omega)
      exact ⟨u, ev.symm ▸ d.left.next L d.hL u hu eq.symm⟩
    obtain ⟨u, hu, eq⟩ := d.left.onto (r R - 1) (by omega)
    exact ⟨u, ev.symm ▸ (d.sym u R).mp (d.left.next u hu R d.hR (by omega))⟩
  obtain ⟨u, vu⟩ := edge
  obtain ⟨p, path, _⟩ := extreme_geodesic_path d.sym mv.o (by omega) vu mv.extreme.symm
  exact d.nontrace ⟨p, path⟩

end GPInterval.Rank.Pair.Top
