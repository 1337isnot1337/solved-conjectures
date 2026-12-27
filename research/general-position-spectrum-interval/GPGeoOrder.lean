import GPGeoMoves
import GPGeoCross

/-! # A final prescribed order on the side beyond an attachment -/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V}
    {W K S : Finset V} {e u : V}

/-- Once all edges from e into W point away from e, sink moves in W
preserve these edges. Every selected vertex receives its arcs from
earlier vertices, even from those that are absent from the set. -/
theorem geo_order (g : GeoCut U W K e u)
    (miss : Bip.Missing U (anchoredCap U e (insert e W) + K.card))
    (h : GeoHigh U W K e u D) (out : ∀ x ∈ W, U e x → D e x)
    (r : V → ℕ) (inj : ∀ x ∈ W, ∀ y ∈ W, r x = r y → x = y) :
    ∃ E S, GeoHigh U W K e u E ∧ (∀ x ∈ W, U e x → E e x) ∧ General E S ∧
      anchoredCap U e (insert e W) + K.card < S.card ∧
      ∀ x ∈ S ∩ W, ∀ y ∈ W, E x y → r x < r y := by
  let P (E : Arcs V) := GeoHigh U W K e u E ∧ ∀ x ∈ W, U e x → E e x
  obtain ⟨E, ⟨he, send⟩, best⟩ :=
    extremal U g.sym W r inj P ⟨D, h, out⟩ (fun _ p => p.1.cut.o)
  obtain ⟨S, gen, size⟩ := score_max E
  have big : anchoredCap U e (insert e W) + K.card < S.card :=
    size.symm ▸ lt_of_le_of_ne he.high (miss E he.cut.o).symm
  refine ⟨E, S, he, send, gen, big, ?_⟩
  intro x hx
  obtain ⟨F, hf, same, sink⟩ := geo_sink g he gen big hx
  have fixed (y) (hy : y ∈ W) (ey : U e y) : F e y := by
    by_cases yx : y = x
    · subst y
      exact ((hf.cut.o e x).2.2 ey).resolve_right (sink _)
    have ex : e ≠ x := fun eq => g.ew (eq.symm ▸ inter_subset_right hx)
    exact (same e y ex yx).mp (send y hy ey)
  exact best x (inter_subset_right hx) F ⟨hf, fixed⟩ same
    (fun y edge => ((hf.cut.o y x).2.2 edge).resolve_right (sink _))

/-- The universal case needs only one ordinary excluding order on W. -/
theorem geo_universal (g : GeoCut U W K e u)
    (miss : Bip.Missing U (anchoredCap U e (insert e W) + K.card))
    (h : GeoHigh U W K e u D) (out : ∀ x ∈ W, U e x → D e x)
    (p3 : ContainsP3 U W) (all : ∀ x ∈ W, U e x) : False := by
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, no⟩ := p3
  obtain ⟨r, inj, small⟩ := excluding_order U g.sym g.loopless W ha hb hc ab bc ac no
  obtain ⟨E, S, he, send, gen, big, fwd⟩ := geo_order g miss h out r inj
  have tr := general_transitive he.cut.o gen
  have strict := small (S ∩ W) inter_subset_right E he.cut.o
    (fun x hx y hy z hz => tr x (inter_subset_left hx) y (inter_subset_left hy)
      z (inter_subset_left hz))
    (fun x hx y hy => fwd x hx y (inter_subset_right hy))
  obtain ⟨T, F, sub, of', tf, size⟩ := cap_attained U E he.cut.o W
  obtain ⟨L, ol, tl, _, sink⟩ := insert_sink g.sym g.loopless of' tf e
    (fun x hx _ _ _ _ _ => (g.sym _ _).mp (all x (sub hx)))
  have bound := anchored_le (insert_subset_insert e sub)
    (show Anchored U e (insert e T) from ⟨L, ol, tl, fun _ x _ => sink x⟩)
  rw [card_insert_of_notMem (fun et => g.ew (sub et)), size] at bound
  obtain ⟨_, _, eq, none⟩ := geo_count g he gen big
    (fun x hx => send x (inter_subset_right hx)) (by omega)
  have empty : S ∩ W = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx => none x hx (all x (inter_subset_right hx))
  have pair : ({a, c} : Finset V).card ≤ cap U W := by
    apply trans_bound he.cut.o (insert_subset ha (singleton_subset_iff.mpr hc))
    intro x hx y hy z _ xy
    have edge := (he.cut.o x y).1 xy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (g.loopless _ edge).elim
    · exact (no edge).elim
    · exact (no ((g.sym _ _).mp edge)).elim
    · exact (g.loopless _ edge).elim
  rw [card_pair ac] at pair
  rw [empty, card_empty] at eq
  omega

end GPInterval.Rank.Pair
