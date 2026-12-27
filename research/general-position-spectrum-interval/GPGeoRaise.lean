import GPGeoMoves
import GPGeoCross
import GPGeoPotential
import GPGeoReversal
import GPGeoExtend

/-!
# Reversing one more edge at the attachment

A selected vertex in W off the neighbourhood of e can be made a sink
without disturbing any earlier count. The shortest-path potential then
protects the suffix of every geodesic using the reversed edge.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V}
    {W K S : Finset V} {e u v : V}

private theorem reverse_high (g : GeoCut U W K e u) (h : GeoHigh U W K e u D)
    (gen : General D S) (big : anchoredCap U e (insert e W) + K.card < S.card)
    (vw : v ∈ W) (ve : D v e) (vs : v ∉ S) (es : e ∈ S)
    (clean : ∀ x ∈ S ∩ W, ∀ y ∈ W, v ≠ x → x ≠ y → v ≠ y →
      ¬ Between (restricted D W) v x y) :
    GeoHigh U W K e u (Flip.reverse D v e) := by
  have exit (x) (hx : x ∈ W) (y) (xy : D x y) : y = e ∨ y ∈ W := by
    have inside := h.cut.closed (mem_insert_of_mem (mem_union_left K hx)) xy
    exact (mem_insert.mp inside).imp_right fun hy =>
      (mem_union.mp hy).resolve_right fun yk => g.sep x hx y yk ((h.cut.o x y).1 xy)
  have kept := geo_reversal gen es vs vw g.ew exit clean
  have uv : u ≠ v := fun eq => disjoint_left.mp g.dis vw (eq ▸ g.uk)
  refine ⟨geo_keep h.cut (Flip.orients h.cut.o g.sym ve) ?_, .inl ⟨h.edge, .inl uv⟩, ?_⟩
  · intro a b hb
    have be : b ≠ e := fun eq => hb (eq.symm ▸ mem_insert_self ..)
    have bv : b ≠ v := fun eq => hb (eq.symm ▸ mem_insert_of_mem (mem_union_left K vw))
    exact ⟨fun edge => (edge.resolve_right fun z => bv z.2).1,
      fun edge => .inl ⟨edge, .inr be⟩⟩
  · have := score_bound _ _ kept
    have := card_erase_add_one es
    omega

/-- The alternative in which one edge still points into e is impossible. -/
theorem geo_raise (g : GeoCut U W K e u)
    (miss : Bip.Missing U (anchoredCap U e (insert e W) + K.card))
    (vw : v ∈ W) (P : Arcs V → Prop) (has : ∃ D, P D)
    (high : ∀ D, P D → GeoHigh U W K e u D ∧ D v e)
    (best : ∀ D, P D → ∀ E, GeoHigh U W K e u E → E e v →
      (∀ x ∈ W, D e x → E e x) → False)
    (step : ∀ D, P D → ∀ S, General D S → anchoredCap U e (insert e W) + K.card < S.card →
        (∀ x ∈ S ∩ W, U e x → D e x) ∧
        (∀ r ∈ S ∩ W, ¬ U e r → ∀ n ∈ W, U e n → ¬ D r n) ∧
        (∀ x ∈ S ∩ W, U e x → U v x → D v x) ∧
        (∀ x ∈ S ∩ W, U e x → U v x → ∀ y ∈ S ∩ W, U e y → D x y → U v y) ∧
        (∀ w ∈ S ∩ W, ¬ U e w → ∃ E, P E ∧ Outside D E w ∧ ∀ a, ¬ E w a)) :
    False := by
  obtain ⟨D, pd, chosen⟩ := geo_potential W v P has
  obtain ⟨h, ve⟩ := high D pd
  obtain ⟨S, gen, size⟩ := score_max D
  have big : anchoredCap U e (insert e W) + K.card < S.card :=
    size.symm ▸ lt_of_le_of_ne h.high (miss D h.cut.o).symm
  obtain ⟨out, cross, _, first, sink⟩ := step D pd S gen big
  have vs : v ∉ S := fun hv => (h.cut.o v e).2.1 ve
    (out v (mem_inter.mpr ⟨hv, vw⟩) ((g.sym _ _).mp ((h.cut.o v e).1 ve)))
  have avoid : ∀ x ∈ S ∩ W, ¬ U e x → ∀ y ∈ W, v ≠ x → x ≠ y → v ≠ y →
      ¬ Between (restricted D W) v x y := by
    intro x hx ex
    obtain ⟨E, pe, same, stay⟩ := sink x hx ex
    exact chosen x (inter_subset_right hx) E pe same stay
  have sep := geo_cross g h gen big out cross
  have small := geo_extend g h gen vw ve vs sep cross first avoid
  obtain ⟨_, es, _, away⟩ := geo_count g h gen big out small
  have more := reverse_high g h gen big vw ve vs es (fun x hx => avoid x hx (away x hx))
  have ev : e ≠ v := fun eq => g.ew (eq.symm ▸ vw)
  exact best D pd _ more (.inr ⟨rfl, rfl⟩) (fun x _ ex => .inl ⟨ex, .inl ev⟩)

end GPInterval.Rank.Pair
