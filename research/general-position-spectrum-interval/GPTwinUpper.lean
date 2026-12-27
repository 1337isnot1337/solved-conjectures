import GPTwinUpperCore
import GPPairEnds

/-!
# Scores above the capacity outside a clique of true twins

Use the clique expansion at full size to bound the outside part of every
transitive set meeting the clique. Varying the tournament on the clique
then gives exact scores. The first score above the outside capacity may
require an additional selected-vertex move.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D E : Arcs V} {X : Finset V}

omit [Fintype V] in
/-- A new source outside X cannot occur on a walk starting in X.
The orientation and the score inside X are unchanged. -/
private theorem preserve {x : V} (hx : x ∉ X) (same : Outside D E x)
    (src : ∀ v, ¬ E v x) (internal : TwinInternal D X) :
    TwinInternal E X ∧ scoreOn E X = scoreOn D X := by
  have ne {a : V} (h : a ∈ X) : a ≠ x := fun e => hx (e ▸ h)
  have eq : restricted E X = restricted D X := by
    funext a b
    apply propext
    by_cases ha : a ∈ X
    · by_cases hb : b ∈ X
      · simp only [restricted, same a b (ne ha) (ne hb)]
      simp [restricted, hb]
    simp [restricted, ha]
  refine ⟨?_, by unfold scoreOn; rw [eq]⟩
  intro a ha b hb n walk
  rw [eq]
  have out : Outside E D x := fun u v hu hv => (same _ _ hu hv).symm
  exact internal _ ha _ hb n (Track.source_walk out src (ne ha) walk)

/-- Force the excluding order on the outside vertices. We maximize on
the reversed orientation, as in global_order, so the permitted moves
are source moves in the original orientation. -/
private theorem first_above (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (p3 : ContainsP3 U (univ \ X)) (o : Orients U D) (internal : TwinInternal D X)
    (count : scoreOn D X = 2) (hi : cap U (univ \ X) + 1 ≤ score D) :
    ∃ E, Orients U E ∧ score E = cap U (univ \ X) + 1 := by
  by_contra miss
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, no⟩ := p3
  obtain ⟨r, inj, exclude⟩ := excluding_order U sym loopless _ ha hb hc ab bc ac no
  let W := univ \ X
  let op : Arcs V → Arcs V := fun F u v => F v u
  let P (F : Arcs V) := Orients U (op F) ∧ TwinInternal (op F) X ∧ scoreOn (op F) X = 2 ∧
    cap U W + 1 ≤ score (op F)
  have orient (F : Arcs V) (h : P F) : Orients U F := by
    intro u v
    exact ⟨fun e => (sym v u).mp ((h.1 v u).1 e), (h.1 v u).2.1,
      fun e => ((h.1 u v).2.2 e).symm⟩
  obtain ⟨F, valid, best⟩ := extremal U sym W r inj P ⟨op D, o, internal, count, hi⟩ orient
  obtain ⟨S, g, size⟩ := score_max (op F)
  have high : cap U W + 1 < S.card := by
    rw [size]
    exact valid.2.2.2.lt_of_ne fun eq => miss ⟨_, valid.1, eq.symm⟩
  have tr := general_transitive valid.1 g
  have sub : S \ X ⊆ W := sdiff_subset_sdiff_left _ (subset_univ _)
  have small : (S \ X).card < cap U W := by
    refine exclude _ sub F (orient F valid) (fun u hu v hv w hw uv vw =>
      tr w (sdiff_subset hw) v (sdiff_subset hv) u (sdiff_subset hu) vw uv) ?_
    intro x hx y hy
    obtain ⟨G, og, out, src, keep⟩ :=
      Track.make_source U (op F) sym valid.1 x S g (sdiff_subset hx)
    obtain ⟨inside, fixed⟩ := preserve (mem_sdiff.mp hx).2 out src valid.2.1
    have big : cap U W + 1 ≤ score G := by
      have := score_bound G _ keep
      have := card_erase_add_one (sdiff_subset hx : x ∈ S)
      omega
    apply best x (sub hx) (op G) ⟨og, inside, fixed.trans valid.2.2.1, big⟩
      (fun u v hu hv => out v u hv hu) _ y (sub hy)
    exact fun v adj => ((og x v).2.2 ((sym v x).mp adj)).resolve_right (src v)
  have cliqueBound := (valid.2.1.bound g).trans_eq valid.2.2.1
  have := card_inter_add_card_sdiff S X
  omega

private theorem upper_of (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (cl : Clique U X) (hom : ∀ a ∈ X, ∀ b ∈ X, ∀ y, y ∉ X → (U a y ↔ U b y))
    (big : 2 ≤ X.card) (test : ContainsP3 U (univ \ X) ∨ cap U univ < Fintype.card V) (t : ℕ)
    (lo : cap U (univ \ X) < t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t := by
  -- Expanding to the full clique bounds the outside part of any
  -- transitive set that meets X, even if its original arcs differ.
  have full {F : Arcs V} {S : Finset V} (o : Orients U F) (tr : TransitiveOn F S)
      (meet : (S ∩ X).Nonempty) : (S \ X).card + X.card ≤ cap U univ := by
    obtain ⟨E, oe, _, _, bound⟩ := twin_expand sym loopless cl hom o tr meet _ big le_rfl
    obtain ⟨R, g, sz⟩ := score_max E
    exact (bound.trans_eq sz.symm).trans (cap_upper U E oe _ _ (subset_univ _) g)
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  obtain ⟨T, F, _, of', tr, size⟩ := cap_attained U D o univ
  have outside {S : Finset V} (h : ¬ (S ∩ X).Nonempty) : S ⊆ univ \ X :=
    fun v hv => mem_sdiff.mpr ⟨mem_univ _, fun hx => h ⟨v, mem_inter.mpr ⟨hv, hx⟩⟩⟩
  have meet : (T ∩ X).Nonempty := by
    by_contra h
    have := trans_bound of' (outside h) tr
    omega
  have exactSize : (T \ X).card + X.card = cap U univ := by
    have := full of' tr meet
    have := card_inter_add_card_sdiff T X
    have : (T ∩ X).card ≤ X.card := card_le_card inter_subset_right
    omega
  have upper : (T \ X).card ≤ cap U (univ \ X) :=
    trans_bound of' (sdiff_subset_sdiff_left _ (subset_univ _))
      (fun _ ha _ hb _ hc => tr _ (sdiff_subset ha) _ (sdiff_subset hb) _ (sdiff_subset hc))
  by_cases gap : (T \ X).card + 2 ≤ t
  · obtain ⟨E, oe, internal, count, bound⟩ :=
      twin_expand sym loopless cl hom of' tr meet (t - (T \ X).card) (by omega) (by omega)
    refine ⟨E, oe, le_antisymm ?_ (by omega)⟩
    obtain ⟨S, g, sz⟩ := score_max E
    by_cases hit : (S ∩ X).Nonempty
    · have := full oe (general_transitive oe g) hit
      have := (internal.bound g).trans_eq count
      have := card_inter_add_card_sdiff S X
      omega
    have := cap_upper U E oe _ _ (outside hit) g
    omega
  obtain ⟨E, oe, internal, count, bound⟩ :=
    twin_expand sym loopless cl hom of' tr meet 2 le_rfl big
  -- In the remaining case the selected outside part has full outside
  -- capacity. If all vertices outside X induced a disjoint union of
  -- cliques, the whole graph would attain its order.
  have p3 : ContainsP3 U (univ \ X) := by
    rcases test with h | deficit
    · exact h
    by_contra none
    obtain ⟨L, ol, _, step⟩ := key_order sym loopless (fun _ => 0)
    have tl : TransitiveOn L (univ \ X) := by
      intro a ha b hb c hc ab bc
      obtain ⟨ac, short⟩ := step _ _ _ ab bc
      exact short (by_contra fun h =>
        none ⟨a, ha, b, hb, c, hc, (ol _ _).1 ab, (ol _ _).1 bc, ac, h⟩)
    have := trans_bound ol (Subset.refl _) tl
    have total := card_sdiff_add_card_eq_card (subset_univ X)
    rw [card_univ] at total
    omega
  rw [show t = cap U (univ \ X) + 1 by omega]
  exact first_above sym loopless p3 oe internal count (by omega)

/-- For a clique of true twins with an induced three-vertex path
outside it, every score above the capacity of the outside vertices is
attained. There is no traceability hypothesis in this upper range. -/
theorem twin_upper (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (cl : Clique U X) (hom : ∀ a ∈ X, ∀ b ∈ X, ∀ y, y ∉ X → (U a y ↔ U b y))
    (big : 2 ≤ X.card) (p3 : ContainsP3 U (univ \ X)) (t : ℕ)
    (lo : cap U (univ \ X) < t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t :=
  upper_of sym loopless cl hom big (.inl p3) t lo hi

/-- A strict deficit in the capacity of the full graph also suffices,
without assumptions on the graph induced outside the clique. -/
theorem twin_upper_gap (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (cl : Clique U X) (hom : ∀ a ∈ X, ∀ b ∈ X, ∀ y, y ∉ X → (U a y ↔ U b y))
    (big : 2 ≤ X.card) (gap : cap U univ < Fintype.card V) (t : ℕ)
    (lo : cap U (univ \ X) < t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t :=
  upper_of sym loopless cl hom big (.inr gap) t lo hi

end GPInterval.Rank.Pair
