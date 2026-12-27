import GPGeoMoves

/-! # Refining the family of high orientations by preferred arcs -/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {U D E : Arcs V}

/-- Retain all arcs of D that are preferred by T. -/
private def Retains (T D E : Arcs V) : Prop :=
  ∀ a b, T a b → D a b → E a b

/-- Freeze the pattern of preferred arcs of a maximizer. Any admissible
change that retains those arcs stays in the family and adds no such arc. -/
private theorem freeze_arcs [Fintype V] {P : Arcs V → Prop} (T : Arcs V)
    (ex : ∃ D, P D) :
    ∃ Q : Arcs V → Prop, (∃ D, Q D) ∧ (∀ D, Q D → P D) ∧
      (∀ D E, Q D → Q E → Retains T D E) ∧
      ∀ D E, Q D → P E → Retains T D E → Q E ∧ Retains T E D := by
  classical
  let arcs (D : Arcs V) := ((univ : Finset V) ×ˢ (univ : Finset V)).filter fun p => T p.1 p.2 ∧ D p.1 p.2
  have sub (D E : Arcs V) : Retains T D E ↔ arcs D ⊆ arcs E := by
    constructor
    · rintro h ⟨a, b⟩ hp
      obtain ⟨ab, d⟩ := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, ab, h a b ab d⟩
    · intro h a b ab d
      exact (mem_filter.mp (h (show (a,b) ∈ arcs D from
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, ab, d⟩))).2.2
  obtain ⟨A, pa⟩ := ex
  obtain ⟨F, pf, best⟩ := exists_max_image (univ.filter P) (fun D => (arcs D).card)
    ⟨A, mem_filter.mpr ⟨mem_univ _, pa⟩⟩
  refine ⟨fun D => P D ∧ arcs D = arcs F, ⟨F, (mem_filter.mp pf).2, rfl⟩,
    fun _ h => h.1, ?_, ?_⟩
  · intro D E hd he
    exact (sub D E).mpr (hd.2.trans he.2.symm).subset
  intro D E hd he keep
  have le := (sub D E).mp keep
  rw [hd.2] at le
  have eq := eq_of_subset_of_card_le le (best E (mem_filter.mpr ⟨mem_univ _, he⟩))
  exact ⟨⟨he, eq.symm⟩, (sub E D).mpr (hd.2.trans eq).symm.subset⟩

private theorem retain_at_sink {T : Arcs V} {w : V} (o : Orients U D) (oe : Orients U E)
    (out : Outside D E w) (sink : ∀ a, ¬ E w a) (no : ∀ a b, T a b → a ≠ w) :
    Retains T D E := by
  intro a b pref d
  by_cases bw : b = w
  · subst b
    exact ((oe a w).2.2 ((o a w).1 d)).resolve_right (sink a)
  exact (out a b (no _ _ pref) bw).mp d

variable [Fintype V] [DecidableEq V] {W K : Finset V} {e u : V}

/-- First freeze the arcs from e into W. If v still points into e, freeze
the arcs inside its e-neighbourhood from non-neighbours of v (including v)
to neighbours of v, then those from neighbours of e to non-neighbours.
The last family allows further choices while retaining all three patterns. -/
theorem geo_best (g : GeoCut U W K e u)
    (_miss : Bip.Missing U (anchoredCap U e (insert e W) + K.card))
    (seed : ∃ D, GeoHigh U W K e u D) :
    (∃ D, GeoHigh U W K e u D ∧ ∀ x ∈ W, U e x → D e x) ∨
    ∃ v ∈ W, ∃ P : Arcs V → Prop, (∃ D, P D) ∧
      (∀ D, P D → GeoHigh U W K e u D ∧ D v e) ∧
      (∀ D, P D → ∀ E, GeoHigh U W K e u E → E e v →
        (∀ x ∈ W, D e x → E e x) → False) ∧
      ∀ D, P D → ∀ S, General D S → anchoredCap U e (insert e W) + K.card < S.card →
        (∀ x ∈ S ∩ W, U e x → D e x) ∧
        (∀ r ∈ S ∩ W, ¬ U e r → ∀ n ∈ W, U e n → ¬ D r n) ∧
        (∀ x ∈ S ∩ W, U e x → U v x → D v x) ∧
        (∀ x ∈ S ∩ W, U e x → U v x → ∀ y ∈ S ∩ W, U e y → D x y → U v y) ∧
        (∀ w ∈ S ∩ W, ¬ U e w → ∃ E, P E ∧ Outside D E w ∧ ∀ a, ¬ E w a) := by
  classical
  let initial : Arcs V := fun a b => a = e ∧ b ∈ W
  obtain ⟨P, exP, high, same, first⟩ := freeze_arcs initial seed
  obtain ⟨F, pf⟩ := exP
  by_cases all : ∀ x ∈ W, U e x → F e x
  · exact Or.inl ⟨F, high F pf, all⟩
  push Not at all
  obtain ⟨v, vw, ev, no⟩ := all
  have incoming (D : Arcs V) (pd : P D) : D v e :=
    ((high D pd).cut.o e v).2.2 ev |>.resolve_left
      (fun d => no (same D F pd pf e v ⟨rfl, vw⟩ d))
  let N (a : V) := a ∈ W ∧ U e a
  let inside : Arcs V := fun a b => N a ∧ ¬ U v a ∧ N b ∧ U v b
  let cross : Arcs V := fun a b => N a ∧ b ∈ W ∧ ¬ U e b
  obtain ⟨Q, exQ, subP, _, second⟩ := freeze_arcs inside ⟨F, pf⟩ (P := P)
  obtain ⟨L, exL, subQ, _, third⟩ := freeze_arcs cross exQ
  refine Or.inr ⟨v, vw, L, exL, ?_, ?_, ?_⟩
  · intro D ld
    have pd := subP D (subQ D ld)
    exact ⟨high D pd, incoming D pd⟩
  · intro D ld E he edge keep
    have pd := subP D (subQ D ld)
    have held : Retains initial D E := by
      rintro _ x ⟨rfl, xw⟩
      exact keep x xw
    exact ((high D pd).cut.o v e).2.1 (incoming D pd)
      ((first D E pd he held).2 e v ⟨rfl, vw⟩ edge)
  intro D ld S gen big
  have qd := subQ D ld
  have pd := subP D qd
  have hd := high D pd
  have move (w) (hw : w ∈ S ∩ W) :
      ∃ E, P E ∧ Outside D E w ∧ (∀ a, ¬ E w a) ∧ Retains initial E D := by
    obtain ⟨E, he, out, sink⟩ := geo_sink g hd gen big hw
    have held : Retains initial D E := by
      apply retain_at_sink hd.cut.o he.cut.o out sink
      rintro _ _ ⟨rfl, _⟩ rfl
      exact g.ew (mem_inter.mp hw).2
    obtain ⟨pe, back⟩ := first D E pd he held
    exact ⟨E, pe, out, sink, back⟩
  have move' (w) (hw : w ∈ S ∩ W) (safe : U e w → U v w) :
      ∃ E, Q E ∧ Outside D E w ∧ (∀ a, ¬ E w a) ∧ Retains inside E D := by
    obtain ⟨E, pe, out, sink, _⟩ := move w hw
    have held : Retains inside D E := by
      apply retain_at_sink hd.cut.o (high E pe).cut.o out sink
      rintro _ _ ⟨na, va, _⟩ rfl
      exact va (safe na.2)
    obtain ⟨qe, back⟩ := second D E qd pe held
    exact ⟨E, qe, out, sink, back⟩
  have move'' (w) (hw : w ∈ S ∩ W) (ew : ¬ U e w) :
      ∃ E, L E ∧ Outside D E w ∧ (∀ a, ¬ E w a) ∧ Retains cross E D := by
    obtain ⟨E, qe, out, sink, _⟩ := move' w hw (fun en => (ew en).elim)
    have held : Retains cross D E := by
      apply retain_at_sink hd.cut.o (high E (subP E qe)).cut.o out sink
      rintro _ _ ⟨na, _⟩ rfl
      exact ew na.2
    obtain ⟨le, back⟩ := third D E ld qe held
    exact ⟨E, le, out, sink, back⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx ex
    obtain ⟨E, pe, _, sink, back⟩ := move x hx
    exact back e x ⟨rfl, (mem_inter.mp hx).2⟩
      ((((high E pe).cut.o e x).2.2 ex).resolve_right (sink e))
  · intro r hr er n nw en rn
    obtain ⟨E, le, _, sink, back⟩ := move'' r hr er
    have oe := (high E (subP E (subQ E le))).cut.o
    have nr := (g.sym r n).mp ((hd.cut.o r n).1 rn)
    exact (hd.cut.o r n).2.1 rn (back n r ⟨⟨nw, en⟩, (mem_inter.mp hr).2, er⟩
      (((oe n r).2.2 nr).resolve_right (sink n)))
  · intro x hx ex vx
    obtain ⟨E, qe, _, sink, back⟩ := move' x hx (fun _ => vx)
    have oe := (high E (subP E qe)).cut.o
    exact back v x ⟨⟨vw, ev⟩, g.loopless v, ⟨(mem_inter.mp hx).2, ex⟩, vx⟩
      (((oe v x).2.2 vx).resolve_right (sink v))
  · intro x hx ex vx y hy ey xy
    by_contra vy
    obtain ⟨E, qe, _, sink, back⟩ := move' x hx (fun _ => vx)
    have oe := (high E (subP E qe)).cut.o
    have yx := (g.sym x y).mp ((hd.cut.o x y).1 xy)
    exact (hd.cut.o x y).2.1 xy
      (back y x ⟨⟨(mem_inter.mp hy).2, ey⟩, vy, ⟨(mem_inter.mp hx).2, ex⟩, vx⟩
        (((oe y x).2.2 yx).resolve_right (sink y)))
  · intro w hw ew
    obtain ⟨E, le, out, sink, _⟩ := move'' w hw ew
    exact ⟨E, le, out, sink⟩

end GPInterval.Rank.Pair
