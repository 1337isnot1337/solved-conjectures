import GPGeoSeed
import GPGeoWeights
import GPGeoRaise
import GPGeoRank
import GPGeoEnd

/-! # A clique attached to the rest of a terminal set at one vertex -/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {W K : Finset V} {e u : V}

/-- The attachment e meets a clique K and separates it from W. We need
an induced three-vertex path in W. On the other side, e either sees all
of W or starts an induced three-vertex path going into W. -/
theorem geo_cut (g : GeoCut U W K e u) (cl : Clique U K)
    (path : HasPath U (univ \ insert e (W ∪ K))) (p3 : ContainsP3 U W)
    (contact : (∀ x ∈ W, U e x) ∨
      ∃ v ∈ W, ∃ z ∈ W, U e v ∧ U v z ∧ ¬ U e z) :
    ∃ D, Orients U D ∧ score D = cap U (insert e (W ∪ K)) := by
  have capacity : cap U (insert e (W ∪ K)) = anchoredCap U e (insert e W) + K.card :=
    le_antisymm
      (dual_ceiling g.sym g.loopless g.dis g.sep g.ek ⟨u, g.uk, g.adj⟩)
      (dual_floor g.sym g.loopless g.dis g.sep g.ew g.ek cl)
  rw [capacity]
  by_contra absent
  have miss : Bip.Missing U (anchoredCap U e (insert e W) + K.card) :=
    fun D o eq => absent ⟨D, o, eq⟩
  obtain ⟨D, h, out⟩ : ∃ D, GeoHigh U W K e u D ∧ ∀ x ∈ W, U e x → D e x := by
    rcases geo_best g miss (geo_seed g cl path) with good | ⟨v, vw, P, has, high, best, step⟩
    · exact good
    exact (geo_raise g miss vw P has high best step).elim
  rcases contact with all | ⟨v, vw, z, zw, ev, vz, ez⟩
  · exact geo_universal g miss h out p3 all
  obtain ⟨E, S, he, send, gen, big, cross, early, zfirst, vfirst⟩ :=
    geo_final_order g miss h out v zw ez
  exact geo_end g he gen big vw zw (send v vw ev) vz ez
    (fun x hx => send x (inter_subset_right hx)) cross early zfirst vfirst

end GPInterval.Rank.Pair
