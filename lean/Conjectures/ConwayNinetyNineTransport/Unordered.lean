import Conjectures.ConwayNinetyNineTransport.Exceptional

/-!
# Edge transport in a Conway 99-graph: unordered edges

The 693 edges form one class under passage to the opposite side of a four-cycle.
-/

namespace ConwayNinetyNineTransport

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- An edge set closed under opposite-edge moves is empty or everything. -/
theorem all_or_none (h : G.IsSRGWith 99 14 1 2) (T : Transp G H) :
    (∀ x y, G.Adj x y → H.Adj x y) ∨ (∀ x y, ¬ H.Adj x y) := by
  have hne : (univ : Finset V).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, card_V h]; norm_num
  obtain ⟨x, -, hx⟩ := Finset.exists_min_image univ (fun v => deg H v) hne
  obtain ⟨y, -, hy⟩ := Finset.exists_max_image univ (fun v => deg H v) hne
  replace hx := fun v => hx v (Finset.mem_univ v)
  replace hy := fun v => hy v (Finset.mem_univ v)
  have hxy := hx y
  have h2 := level_two h T y x
  have h0 := deg_nonneg (H := H) x
  have h14 := deg_le h T y
  obtain e | e | e : deg H y = deg H x ∨ deg H y = deg H x + 1 ∨ deg H y = deg H x + 2 := by
    omega
  · have hc : ∀ v, deg H v = deg H x := fun v => by have := hx v; have := hy v; omega
    have hd := fourteen_dvd h T
    simp_rw [hc] at hd
    rw [Finset.sum_const, Finset.card_univ, card_V h, nsmul_eq_mul] at hd
    obtain e0 | e0 : deg H x = 0 ∨ deg H x = 14 := by push_cast at hd; omega
    · right
      intro a b hab
      have := ind_le_deg (H := H) a b
      rw [ind_pos hab, hc, e0] at this
      omega
    · left
      intro a b hab
      by_contra hn
      have := ind_le_deg (H := G \ H) a b
      rw [ind_pos (show (G \ H).Adj a b from ⟨hab, hn⟩), T.deg_compl h, hc, e0] at this
      omega
  · exfalso
    have hl : ∀ v, deg H v = deg H x ∨ deg H v = deg H x + 1 := fun v => by
      have := hx v; have := hy v; omega
    by_cases hm : deg H x ≤ 6
    · exact two_levels h T _ h0 hm hl x y rfl e
    · refine two_levels h T.compl (13 - deg H x) (by omega) (by omega) (fun v => ?_) y x ?_ ?_
      · rw [T.deg_compl h]; have := hl v; omega
      · rw [T.deg_compl h]; omega
      · rw [T.deg_compl h]; omega
  · exfalso
    by_cases hm : deg H x ≤ 6
    · obtain ⟨a, b, c⟩ := three_levels h T _ hm hx (fun v => by have := hy v; omega) x y rfl e
      exact Exc.false (x := x) ⟨h, T, a, b, c⟩
    · obtain ⟨a, b, c⟩ := three_levels h T.compl (12 - deg H x) (by omega)
        (fun v => by rw [T.deg_compl h]; have := hy v; omega)
        (fun v => by rw [T.deg_compl h]; have := hx v; omega) y x
        (by rw [T.deg_compl h]; omega) (by rw [T.deg_compl h]; omega)
      exact Exc.false (x := y) ⟨h, T.compl, a, b, c⟩

/-- All edges of a Conway 99-graph communicate under opposite-edge moves across four-cycles. -/
theorem edgeTransport_connected (h : G.IsSRGWith 99 14 1 2) : (edgeTransport G).Connected := by
  classical
  have hne : Nonempty V := by
    rw [← Fintype.card_pos_iff, card_V h]; norm_num
  obtain ⟨a⟩ := hne
  have hab : ∃ b, G.Adj a b := by
    have : 0 < G.degree a := by rw [h.regular a]; norm_num
    exact (G.degree_pos_iff_exists_adj a).1 this
  obtain ⟨b, hab⟩ := hab
  set e₀ : G.edgeSet := ⟨s(a, b), hab⟩ with he₀
  let K : SimpleGraph V :=
    { Adj := fun x y => ∃ e : G.edgeSet, (e : Sym2 V) = s(x, y) ∧ (edgeTransport G).Reachable e₀ e
      symm := ⟨fun x y ⟨e, h1, h2⟩ => ⟨e, h1.trans Sym2.eq_swap, h2⟩⟩
      loopless := ⟨fun x ⟨e, h1, _⟩ => by
        have := e.2; rw [h1] at this; exact G.irrefl this⟩ }
  have T : Transp G K := by
    refine ⟨?_, ?_⟩
    · rintro x y ⟨e, h1, -⟩
      have := e.2; rw [h1] at this; exact this
    · rintro x y z w s ⟨e, h1, h2⟩
      refine ⟨⟨s(w, z), s.zw.symm⟩, rfl, h2.trans (SimpleGraph.Adj.reachable ?_)⟩
      exact ⟨x, y, z, w, s, h1, Sym2.eq_swap⟩
  have key : ∀ e, (edgeTransport G).Reachable e₀ e := by
    rcases all_or_none h T with q | q
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨e, h1, h2⟩ := q x y he
        have : e = ⟨s(x, y), he⟩ := Subtype.ext h1
        rwa [this] at h2
    · exact absurd ⟨e₀, rfl, SimpleGraph.Reachable.refl _⟩ (q a b)
  have : Nonempty G.edgeSet := ⟨e₀⟩
  exact ⟨fun e e' => (key e).symm.trans (key e')⟩

omit [DecidableEq V] in
/-- A Conway 99-graph has 693 edges. -/
theorem card_edges (h : G.IsSRGWith 99 14 1 2) : G.edgeFinset.card = 693 := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 : ∑ v, G.degree v = 99 * 14 := by
    rw [Finset.sum_congr rfl fun v _ => h.regular v]; simp [card_V h]
  omega

end ConwayNinetyNineTransport
