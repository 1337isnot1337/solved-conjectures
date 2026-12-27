import GPGeoDefs

/-!
# Appending two vertices after the shortest-path optimization

The selected neighbours and non-neighbours of the attachment have no
edges across. We first append v as a source, then the attachment as
a sink. A geodesic of length two from v rules out the only remaining
obstruction to the first step.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V}
    {W K S T : Finset V} {e u v : V}

omit [Fintype V] in
private theorem append_pair (g : GeoCut U W K e u) (o : Orients U D)
    (vw : v ∈ W) (ve : U v e) (vt : v ∉ T)
    (sub : T ⊆ W) (tr : TransitiveOn D T)
    (sep : ∀ n ∈ T, U e n → ∀ r ∈ T, ¬ U e r → ¬ U n r)
    (pred : ∀ x ∈ T, U v x → ∀ y ∈ T, D x y → U v y) :
    T.card + 2 ≤ anchoredCap U e (insert e W) := by
  have rev : TransitiveOn (Bip.rev D) T :=
    fun a ha b hb c hc ab bc => tr c hc b hb a ha bc ab
  obtain ⟨F, of', tf, same, sink⟩ :=
    insert_sink g.sym g.loopless (Bip.orients_rev g.sym o) rev v (by
      intro a ha _ b hb ab bv
      exact (g.sym _ _).mp (pred b hb ((g.sym _ _).mp bv) a ha ab))
  have back : TransitiveOn (Bip.rev F) (insert v T) :=
    fun a ha b hb c hc ab bc => tf c hc b hb a ha bc ab
  obtain ⟨E, oe, te, _, last⟩ :=
    insert_sink g.sym g.loopless (Bip.orients_rev g.sym of') back e (by
      intro a ha _ b hb ab be
      rcases mem_insert.mp ha with rfl | at'
      · exact ve
      rcases mem_insert.mp hb with rfl | bt
      · exact (sink _ ab).elim
      have av : a ≠ v := fun eq => vt (eq ▸ at')
      have bv : b ≠ v := fun eq => vt (eq ▸ bt)
      have edge : D a b := (same b a bv av).mpr ab
      by_contra no
      exact sep b bt ((g.sym _ _).mp be) a at' (fun ea => no ((g.sym _ _).mp ea))
        ((g.sym _ _).mp ((o a b).1 edge)))
  have inside := insert_subset vw sub
  have et : e ∉ insert v T := fun h => g.ew (inside h)
  have bound := anchored_le (insert_subset_insert e inside)
    (show Anchored U e (insert e (insert v T)) from ⟨E, oe, te, fun _ x _ => last x⟩)
  rw [card_insert_of_notMem et, card_insert_of_notMem vt] at bound
  exact bound

omit [Fintype V] [DecidableEq V] in
private theorem short_pair {x y : V} (o : Orients U D) (vw : v ∈ W) (xw : x ∈ W)
    (yw : y ∈ W) (vx : D v x) (xy : D x y) (no : ¬ U v y) :
    Between (restricted D W) v x y := by
  refine ⟨1, 1, ⟨x, ⟨vx, vw, xw⟩, rfl⟩, ⟨y, ⟨xy, xw, yw⟩, rfl⟩, ?_⟩
  intro k hk path
  have lt : k = 0 ∨ k = 1 := by omega
  rcases lt with rfl | rfl
  · have eq : v = y := path
    exact (o v x).2.1 vx (eq.symm ▸ xy)
  · obtain ⟨z, edge, tail⟩ := path
    have eq : z = y := tail
    exact no (eq ▸ (o v z).1 edge.1)

/-- Every selected vertex off the neighbourhood of e can be made a sink
without changing the preferred arcs. The geodesic condition on these
vertices supplies the order needed to add v as a source. -/
theorem geo_extend (g : GeoCut U W K e u) (h : GeoHigh U W K e u D)
    (gen : General D S) (vw : v ∈ W) (ve : D v e) (vs : v ∉ S)
    (sep : ∀ n ∈ S ∩ W, U e n → ∀ r ∈ S ∩ W, ¬ U e r → ¬ U n r)
    (cross : ∀ r ∈ S ∩ W, ¬ U e r → ∀ n ∈ W, U e n → ¬ D r n)
    (first : ∀ x ∈ S ∩ W, U e x → U v x → ∀ y ∈ S ∩ W, U e y → D x y → U v y)
    (avoid : ∀ x ∈ S ∩ W, ¬ U e x → ∀ y ∈ W, v ≠ x → x ≠ y → v ≠ y →
      ¬ Between (restricted D W) v x y) :
    (S ∩ W).card + 2 ≤ anchoredCap U e (insert e W) := by
  have o := h.cut.o
  have tr := general_transitive o gen
  have ev := (g.sym _ _).mp ((o v e).1 ve)
  refine append_pair g o vw ((o v e).1 ve) (fun hv => vs (inter_subset_left hv))
    inter_subset_right (fun a ha b hb c hc =>
      tr a (inter_subset_left ha) b (inter_subset_left hb) c (inter_subset_left hc)) sep ?_
  intro x hx vx y hy xy
  by_cases ex : U e x
  · by_cases ey : U e y
    · exact first x hx ex vx y hy ey xy
    exact (sep x hx ex y hy ey ((o x y).1 xy)).elim
  have edge := ((o v x).2.2 vx).resolve_right (cross x hx ex v vw ev)
  have neq : x ≠ y := fun eq => (o x y).2.1 xy (eq ▸ xy)
  by_contra no
  exact avoid x hx ex y (inter_subset_right hy) (fun eq => vs (eq.symm ▸ inter_subset_left hx))
    neq (fun eq => vs (eq.symm ▸ inter_subset_left hy))
    (short_pair o vw (inter_subset_right hx) (inter_subset_right hy) edge xy no)

end GPInterval.Rank.Pair
