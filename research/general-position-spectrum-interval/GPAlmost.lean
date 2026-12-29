import GPAlmostFinish
import GPAlmostIsolated
import GPApexLeaf

/-!
# A path through all but one vertex

Every score from three to the transitive capacity is attained. This
gives the interval property without needing to characterize score two.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If deleting z leaves a spanning path, every score between three
and the maximum induced comparability order occurs. -/
theorem omitted_vertex_band (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (z : V) (path : HasPath U (univ \ {z}))
    (t : ℕ) (lo : 3 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t := by
  classical
  by_cases isol : ∀ v, ¬ U z v
  · exact omitted_isolated_band U sym loopless z isol path t lo hi
  obtain ⟨a, za⟩ := not_forall_not.mp isol
  by_contra bad
  have miss : Bip.Missing U t := fun D o eq => bad ⟨D, o, eq⟩
  obtain ⟨r, ord⟩ := path
  obtain ⟨X, P, e, x, p, ctx, _⟩ := Pair.Top.leaf_path sym loopless rfl ord za lo hi miss
  obtain ⟨v, hv, zv⟩ := ctx.hit
  obtain ⟨c, hc, max⟩ :=
    exists_max_image (P.filter (U z)) r ⟨v, mem_filter.mpr ⟨hv, zv⟩⟩
  obtain ⟨pc, zc⟩ := mem_filter.mp hc
  have last : Pair.Top.LastHit U P r z c :=
    ⟨pc, zc, fun j hj zj => max j (mem_filter.mpr ⟨hj, zj⟩)⟩
  suffices leaf : ∀ v, U z v → v = c from
    bad (omitted_leaf_band U sym loopless z c zc leaf ⟨r, ord⟩ t lo hi)
  intro q zq
  have hq : q ∈ P := by
    rw [ctx.cover]
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro h
    rcases mem_insert.mp h with eq | hX
    · exact loopless z (eq ▸ zq)
    exact ctx.anti _ hX zq
  rcases (last.last q hq zq).eq_or_lt with eq | lt
  · exact ctx.ord.inj q hq c pc eq
  exact (Pair.Top.almost_finish ctx last hq zq lt).elim

/-- The interval conjecture holds whenever a single vertex can be
deleted to leave a graph with a Hamilton path. -/
theorem omitted_vertex_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (z : V) (path : HasPath U (univ \ {z})) : Interval U := by
  intro D E od oe t lo hi
  obtain ⟨S, g, size⟩ := score_max E
  by_cases small : t ≤ 2
  · obtain ⟨T, _, card⟩ := exists_subset_card_eq (hi.trans_eq size.symm)
    have gen : General D T := by
      intro u hu v hv w hw uv vw uw
      exact ((card.trans_le small).not_gt
        (two_lt_card_iff.mpr ⟨u, v, w, hu, hv, hw, uv, uw, vw⟩)).elim
    exact ⟨D, od, le_antisymm lo (card.symm.trans_le (score_bound D _ gen))⟩
  exact omitted_vertex_band U sym loopless z path t (by omega)
    ((hi.trans_eq size.symm).trans (cap_upper U E oe univ S (subset_univ _) g))

end GPInterval.Rank
