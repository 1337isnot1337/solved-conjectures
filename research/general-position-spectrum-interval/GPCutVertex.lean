import GPExtraClique
import GPInducedSide
import GPSinkGlue
import GPCliqueCut

/-!
# Orientation spectra of traceable graphs with a cut vertex

Each component left by deleting a cut vertex is an end of a Hamilton path.
For two noncomplete ends, the shortest noncomplete prefixes supply both
induced paths for the upper range and overlapping intervals of scores for
the sink construction. A complete end is handled separately.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ}

private def CompleteOn (U : Arcs V) (H : Finset V) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, a ≠ b → U a b

/-- The first noncomplete prefix is a clique with one extra vertex.
It admits a transitive orientation and contains an induced path. -/
private theorem first_noncomplete (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r) {i : ℕ}
    (size : i ≤ Fintype.card V) (inc : ¬ CompleteOn U (front r i)) :
    ∃ k, 3 ≤ k ∧ k ≤ i ∧ ContainsP3 U (front r k) ∧ cap U (front r k) ≤ k ∧
      ∃ D, Orients U D ∧ TransitiveOn D (front r k) := by
  classical
  have ex : ∃ k, ¬ CompleteOn U (front r k) := ⟨i, inc⟩
  let k := Nat.find ex
  have ki : k ≤ i := Nat.find_min' ex inc
  have kd := ki.trans size
  have p : ContainsP3 U (front r k) :=
    (clique_or_path sym ⟨_, front_order ord k kd⟩).resolve_left (Nat.find_spec ex)
  have lo : 3 ≤ k := by
    obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, _⟩ := p
    have ab' : a ≠ b := by rintro rfl; exact loopless _ ab
    have bc' : b ≠ c := by rintro rfl; exact loopless _ bc
    have sub : ({a,b,c} : Finset V) ⊆ front r k := by simp [insert_subset_iff, ha, hb, hc]
    simpa [ab', bc', ac] using (card_le_card sub).trans_eq (card_front ord k kd)
  obtain ⟨v, _, hv⟩ := ord.onto (k-1) (by rw [card_univ]; omega)
  have split : front r k = insert v (front r (k-1)) := by
    ext x
    have same : x = v ↔ r x = r v := ⟨congrArg r, ord.inj x (mem_univ _) v (mem_univ _)⟩
    rw [mem_insert, mem_front, mem_front, same]
    omega
  have cl : CompleteOn U (front r (k-1)) :=
    not_not.mp (Nat.find_min ex (show k-1 < k by omega))
  obtain ⟨D, o, tr⟩ := clique_add_transitive U sym loopless _ cl v
    (by rw [mem_front, hv]; exact lt_irrefl _)
  obtain ⟨_, _, sub, _, _, sz⟩ := cap_attained U D o (front r k)
  exact ⟨k, lo, ki, p, sz.symm.trans_le ((card_le_card sub).trans_eq (card_front ord k kd)),
    D, o, by rwa [split]⟩

/-- With a complete terminal component, the same component together
with the cut vertex supplies a comparable suffix. -/
private theorem clique_low (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r) (z : V)
    (cl : CompleteOn U (front (reverseRank r) (reverseRank r z)))
    (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ reverseRank r z + 1) :
    ∃ D, Orients U D ∧ score D = t := by
  let H := front (reverseRank r) (reverseRank r z)
  have hz : z ∉ H := fun h => lt_irrefl _ (mem_front.mp h)
  have lt (v : V) : r v < Fintype.card V := by simpa using ord.lt v (mem_univ _)
  have size : (insert z H).card = reverseRank r z + 1 := by
    rw [card_insert_of_notMem hz, card_front (reverse_order sym ord) _ (by unfold reverseRank; omega)]
  refine suffix_comparability_band U sym loopless ord (insert z H) ?_
    (clique_add_transitive U sym loopless H cl z hz) t lo (by rwa [size])
  intro x
  have same : x = z ↔ r x = r z := ⟨congrArg r, ord.inj x (mem_univ _) z (mem_univ _)⟩
  have := lt x
  have := lt z
  rw [size, mem_insert, mem_front, same]
  unfold reverseRank
  omega

private theorem clique_end (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r) (z : V)
    (lj : 1 ≤ reverseRank r z)
    (sep : ∀ x ∈ front r (r z), ∀ y ∈ front (reverseRank r) (reverseRank r z), ¬ U x y)
    (cl : CompleteOn U (front (reverseRank r) (reverseRank r z)))
    (t : ℕ) (lo : 2 ≤ t)
    (hi : t ≤ cap U (front r (r z)) + cap U (front (reverseRank r) (reverseRank r z))) :
    ∃ D, Orients U D ∧ score D = t := by
  by_cases low : t ≤ reverseRank r z + 1
  · exact clique_low sym loopless ord z cl t lo low
  rw [clique_cap sym loopless cl, card_front (reverse_order sym ord) _ (by unfold reverseRank; omega)]
    at hi
  exact clique_cut_band U sym loopless ord z lj sep cl t (by omega) hi

/-- Two adjacent decompositions of a missing target force all four
side orientations to admit a maximum set extendible by the sink.
Crossing the lower two choices then attains the target. -/
private theorem sink_low {A B : Finset V} {a b : ℕ}
    (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u) (z : V)
    (dis : Disjoint A B) (cover : A ∪ B = univ.erase z)
    (sep : ∀ x ∈ A, ∀ y ∈ B, ¬ U x y) (la : 3 ≤ a) (lb : 3 ≤ b)
    (left : ∀ s, 2 ≤ s → s ≤ a → ∃ D, Orients U D ∧ scoreOn D A = s)
    (right : ∀ s, 2 ≤ s → s ≤ b → ∃ D, Orients U D ∧ scoreOn D B = s)
    (t : ℕ) (lo : 5 ≤ t) (hi : t < a+b) : ∃ D, Orients U D ∧ score D = t := by
  classical
  let s := min (a-1) (t-3)
  let q := t-s
  have hs : 2 ≤ s ∧ s+1 ≤ a := by unfold s; omega
  have hq : 3 ≤ q ∧ q ≤ b := by unfold q s; omega
  obtain ⟨D, od, d⟩ := left s hs.1 (by omega)
  obtain ⟨D', od', d'⟩ := left (s+1) (by omega) hs.2
  obtain ⟨E, oe, e⟩ := right q (by omega) hq.2
  obtain ⟨E', oe', e'⟩ := right (q-1) (by omega) (by omega)
  have sum : s + q = t := by unfold q; omega
  have glue := sink_glue U sym loopless z A B dis cover sep
  by_contra missing
  have force (F G : Arcs V) (of' : Orients U F) (og : Orients U G)
      (sz : scoreOn F A + scoreOn G B = t) : sinkBonus U F A z ∧ sinkBonus U G B z := by
    by_contra no
    obtain ⟨H, oh, eq⟩ := glue F G of' og
    exact missing ⟨H, oh, by rwa [ite_eq_right no, Nat.add_zero, sz] at eq⟩
  have good := (force D E od oe (by omega)).1
  have good' := (force D' E' od' oe' (by omega)).2
  obtain ⟨H, oh, eq⟩ := glue D E' od oe'
  rw [ite_eq_left ⟨good, good'⟩] at eq
  exact missing ⟨H, oh, by omega⟩

/-- Every traceable finite simple graph with a cut vertex attains exactly
the integer scores from two through its transitive capacity. -/
theorem cut_vertex_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (cut : ∃ z, DisconnectedOn U (univ.erase z)) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  obtain ⟨r, ord⟩ := path
  obtain ⟨z, cut⟩ := cut
  have rev := reverse_order sym ord
  have lt (x : V) : r x < Fintype.card V := by simpa using ord.lt x (mem_univ _)
  have span : r z + reverseRank r z + 1 = Fintype.card V := by
    have := lt z
    unfold reverseRank
    omega
  let A := front r (r z)
  let B := front (reverseRank r) (reverseRank r z)
  have cover : A ∪ B = univ.erase z := by
    ext x
    have same : x = z ↔ r x = r z := ⟨congrArg r, ord.inj x (mem_univ _) z (mem_univ _)⟩
    have := lt x
    have := lt z
    simp only [A, B, mem_union, mem_front, mem_erase, mem_univ, and_true, Ne, same, reverseRank]
    omega
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    have := mem_front.mp hx
    have h := mem_front.mp hy
    unfold reverseRank at h
    omega
  rw [← cover] at cut
  obtain ⟨left, right, sep⟩ := split_paths ⟨_, front_order ord (r z) (by omega)⟩
    ⟨_, front_order rev (reverseRank r z) (by omega)⟩ cut
  have li := (card_pos.mpr left).trans_eq (card_front ord _ (by omega))
  have lj := (card_pos.mpr right).trans_eq (card_front rev _ (by omega))
  obtain ⟨bounds, _, top, _⟩ :=
    Track.traceable_no_consecutive U sym loopless ⟨_, ord⟩ (by omega)
  constructor
  · rintro ⟨D, o, rfl⟩
    exact bounds D o
  rintro ⟨lo, hi⟩
  by_cases max : t = cap U univ
  · rwa [max]
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  have growth := cap_growth U D o _ univ (subset_univ (A ∪ B))
  rw [anticomplete_cap sym o dis sep, card_sdiff_of_subset (subset_univ _), card_univ,
    card_union_of_disjoint dis, card_front ord _ (by omega), card_front rev _ (by omega)] at growth
  have bound : t ≤ cap U A + cap U B := by omega
  by_cases cr : CompleteOn U B
  · exact clique_end sym loopless ord z lj sep cr t lo bound
  by_cases cl : CompleteOn U A
  · have back : reverseRank (reverseRank r) = r := by
      funext x
      have := lt x
      unfold reverseRank
      omega
    refine clique_end sym loopless rev z ?_ ?_ ?_ t lo ?_ <;> rw [back]
    · exact li
    · exact fun x hx y hy h => sep y hy x hx ((sym x y).mp h)
    · exact cl
    rw [add_comm]
    exact bound
  obtain ⟨a, la, ai, pa, ca, oa⟩ := first_noncomplete sym loopless ord (lt z).le cl
  obtain ⟨b, lb, bj, pb, cb, ob⟩ := first_noncomplete sym loopless rev
    (show reverseRank r z ≤ Fintype.card V by omega) cr
  by_cases low : t ≤ 4
  · exact traceable_through_four U sym loopless ⟨_, ord⟩ t lo (le_min low (by omega))
  by_cases mid : t < a+b
  · exact sink_low sym loopless z dis cover sep la lb
      (induced_side U sym loopless ord _ _ ai (by omega) oa)
      (induced_side U sym loopless rev _ _ bj (by omega) ob) t (by omega) mid
  exact anticomplete_band U sym loopless ord (by omega) sep ai bj pa pb t (by omega) bound

/-- The interval formulation of the cut-vertex result. -/
theorem cut_vertex_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (cut : ∃ z, DisconnectedOn U (univ.erase z)) : Interval U := by
  intro D E od oe t lo hi
  have spec := cut_vertex_spectrum U sym loopless path cut
  exact (spec t).mpr ⟨((spec _).mp ⟨D, od, rfl⟩).1.trans lo,
    hi.trans ((spec _).mp ⟨E, oe, rfl⟩).2⟩

end GPInterval.Rank
