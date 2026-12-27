import GPGeoDefs

/-! # Keeping the exterior path and one incoming edge fixed -/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D E : Arcs V}
    {H W K S : Finset V} {e u : V}

theorem geo_keep (s : Bip.State U H D) (o : Orients U E)
    (same : ∀ a b, b ∉ H → (E a b ↔ D a b)) : Bip.State U H E := by
  obtain ⟨r, ord, rank⟩ := s.rank
  refine ⟨o, r, ord, rank.lt, rank.onto, ?_, ?_⟩
  · intro x hx y hy eq
    exact (same x y (mem_sdiff.mp hy).2).mpr (rank.next x hx y hy eq)
  · intro x y hy arc
    exact rank.step x y hy ((same x y (mem_sdiff.mp hy).2).mp arc)

/-- Moving one selected vertex of W to a sink preserves the lower bound. -/
theorem geo_sink (g : GeoCut U W K e u) (h : GeoHigh U W K e u D)
    (gen : General D S) (big : anchoredCap U e (insert e W) + K.card < S.card)
    {w : V} (hw : w ∈ S ∩ W) :
    ∃ E, GeoHigh U W K e u E ∧ Outside D E w ∧ ∀ a, ¬ E w a := by
  obtain ⟨ws, ww⟩ := mem_inter.mp hw
  obtain ⟨E, oe, out, src, fresh⟩ := Track.make_source U (Bip.rev D) g.sym
    (Bip.orients_rev g.sym h.cut.o) w S (Bip.general_rev gen) ws
  have same : Outside D (Bip.rev E) w := fun x y xw yw => out y x yw xw
  have wu : u ≠ w := fun eq => disjoint_left.mp g.dis ww (eq ▸ g.uk)
  have we : e ≠ w := fun eq => g.ew (eq.symm ▸ ww)
  refine ⟨Bip.rev E, ⟨geo_keep h.cut (Bip.orients_rev g.sym oe) ?_,
    (same u e wu we).mp h.edge, ?_⟩, same, src⟩
  · intro a b hb
    have wh : w ∈ insert e (W ∪ K) := mem_insert_of_mem (mem_union_left _ ww)
    by_cases aw : a = w
    · subst a
      exact iff_of_false (src b) (fun arc => hb (h.cut.closed wh arc))
    exact (same a b aw (fun eq => hb (eq.symm ▸ wh))).symm
  · have := score_bound (Bip.rev E) _ (Bip.general_rev fresh)
    have := card_erase_add_one ws
    omega

end GPInterval.Rank.Pair
