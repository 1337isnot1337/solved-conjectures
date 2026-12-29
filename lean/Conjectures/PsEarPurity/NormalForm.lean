import Conjectures.PsEarPurity.Boxes

/-!
# Ear decompositions with padded blocks

Blocks with one vertex contribute only the empty face to a join of boundaries. Each piece of an ear
decomposition can therefore be written with blocks that partition the vertex set `W` of the whole
complex. All pieces then have the same number `|W| - d` of boundary blocks.
-/

namespace PsEarPurity

open Finset Polynomial

variable {V : Type*} [DecidableEq V]

theorem joinBoundaries_singleton_cons (x : V) (L : List (Finset V)) :
    joinBoundaries ({x} :: L) = joinBoundaries L := by
  have h : simplexBoundary ({x} : Finset V) = {∅} := by
    ext s
    simp [simplexBoundary, ssubset_singleton_iff]
  ext s
  simp [joinBoundaries, h, mem_join]

/-- Blocks with one vertex can be removed. -/
theorem exists_strip (L : List (Finset V)) (h : Blocks L) :
    ∃ L', Blocks L' ∧ joinBoundaries L' = joinBoundaries L ∧ rank L' = rank L ∧
      verts L' ⊆ verts L ∧ (∀ B ∈ L', B ∈ L) ∧ ∀ B ∈ L', 2 ≤ #B := by
  induction L with
  | nil => exact ⟨[], h, rfl, rfl, Subset.rfl, by simp, by simp⟩
  | cons B L ih =>
    obtain ⟨L', h1, h2, h3, h4, h5, h6⟩ := ih h.tail
    by_cases hB : 2 ≤ #B
    · refine ⟨B :: L', ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using ⟨h.head, h1.1⟩
      · exact List.pairwise_cons.2 ⟨fun C hC => h.disj (h5 C hC), h1.2⟩
      · simp only [joinBoundaries, h2]
      · simp only [rank, List.map_cons, List.sum_cons] at h3 ⊢
        rw [h3]
      · exact union_subset_union_right h4
      · intro C hC
        rcases List.mem_cons.1 hC with rfl | hC
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h5 C hC)
      · simpa using ⟨hB, h6⟩
    · have h7 := h.head.card_pos
      obtain ⟨x, rfl⟩ := card_eq_one.1 (by omega : #B = 1)
      refine ⟨L', h1, by rw [h2, joinBoundaries_singleton_cons], ?_,
        h4.trans subset_union_right, fun C hC => List.mem_cons_of_mem _ (h5 C hC), h6⟩
      simpa [rank] using h3

/-- Blocks with one vertex can be added until the blocks cover `W` outside `U`. -/
theorem exists_pad (U W : Finset V) (n : ℕ) : ∀ L : List (Finset V), Blocks L →
    Disjoint U (verts L) → U ∪ verts L ⊆ W → #(W \ (U ∪ verts L)) = n →
    ∃ L', Blocks L' ∧ joinBoundaries L' = joinBoundaries L ∧ rank L' = rank L ∧
      Disjoint U (verts L') ∧ U ∪ verts L' = W := by
  induction n with
  | zero =>
    intro L h1 h2 h3 h4
    exact ⟨L, h1, rfl, rfl, h2,
      Subset.antisymm h3 (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h4))⟩
  | succ n ih =>
    intro L h1 h2 h3 h4
    obtain ⟨x, hx⟩ : (W \ (U ∪ verts L)).Nonempty := card_pos.1 (by omega)
    simp only [mem_sdiff, mem_union, not_or] at hx
    have a1 : Blocks ({x} :: L) := ⟨by simpa using h1.1, List.pairwise_cons.2
      ⟨fun C hC => disjoint_singleton_left.2 fun hxC => hx.2.2 (mem_verts.2 ⟨C, hC, hxC⟩), h1.2⟩⟩
    have a2 : Disjoint U (verts ({x} :: L)) := by
      rw [verts_cons, disjoint_union_right]
      exact ⟨disjoint_singleton_right.2 hx.2.1, h2⟩
    have a3 : U ∪ verts ({x} :: L) ⊆ W := by
      rw [verts_cons, union_left_comm]
      exact union_subset (singleton_subset_iff.2 hx.1) h3
    have a4 : #(W \ (U ∪ verts ({x} :: L))) = n := by
      have h9 : W \ (U ∪ verts ({x} :: L)) = (W \ (U ∪ verts L)).erase x := by
        ext y
        simp only [verts_cons, mem_sdiff, mem_union, mem_singleton, mem_erase]
        tauto
      rw [h9, card_erase_of_mem (by simp [hx]), h4, Nat.add_sub_cancel]
    obtain ⟨L', h5, h6, h7, h8⟩ := ih _ a1 a2 a3 a4
    exact ⟨L', h5, by rw [h6, joinBoundaries_singleton_cons], by rw [h7]; simp [rank], h8⟩

/-- The ball with core `U` and boundary blocks `L`. -/
abbrev ball (U : Finset V) (L : List (Finset V)) : Finset (Finset V) :=
  join (simplex U) (joinBoundaries L)

/-- An ear decomposition whose pieces are written with blocks that partition `W`. The sphere has the
blocks `L0`, the index counts the balls, and `Q` holds for the boundary of each ball. -/
inductive Ears (W : Finset V) (L0 : List (Finset V)) (Q : Finset (Finset V) → Prop) :
    ℕ → Finset (Finset V) → Prop
  | base : Ears W L0 Q 0 (joinBoundaries L0)
  | step {t : ℕ} {Δ : Finset (Finset V)} {U : Finset V} {L : List (Finset V)}
      (h : Ears W L0 Q t Δ) (hB : Blocks (U :: L)) (hW : verts (U :: L) = W)
      (hl : L.length = L0.length) (hbd : ∀ s ∈ ball U L, s ∈ Δ ↔ ¬ U ⊆ s)
      (hQ : Q (join (simplexBoundary U) (joinBoundaries L))) : Ears W L0 Q (t + 1) (Δ ∪ ball U L)

theorem subset_vertices {Δ : Finset (Finset V)} {s : Finset V} (h : s ∈ Δ) : s ⊆ vertices Δ :=
  fun _ hx => mem_biUnion.2 ⟨s, h, hx⟩

/-- A PS sphere in padded form. -/
theorem IsPSSphere.pad {d : ℕ} {S : Finset (Finset V)} (h : IsPSSphere d S) {W : Finset V}
    (hW : vertices S ⊆ W) :
    ∃ L, Blocks L ∧ verts L = W ∧ S = joinBoundaries L ∧ #W = d + L.length := by
  obtain ⟨L, h1, rfl, h3⟩ := h
  rw [isPureComplex_joinBoundaries h1] at h3
  obtain ⟨L1, a1, a2, a3, -, -, a6⟩ := exists_strip L h1
  have h4 : verts L1 ⊆ W := by
    refine Subset.trans (fun x hx => ?_) hW
    refine subset_vertices (s := {x}) ?_ (mem_singleton_self x)
    rw [← a2, mem_joinBoundaries a1]
    refine ⟨singleton_subset_iff.2 hx, fun B hB hBx => ?_⟩
    have := (a6 B hB).trans (card_le_card hBx)
    simp at this
  obtain ⟨L', b1, b2, b3, -, b5⟩ := exists_pad ∅ W _ L1 a1 (by simp) (by simpa using h4) rfl
  rw [empty_union] at b5
  refine ⟨L', b1, b5, by rw [b2, a2], ?_⟩
  rw [← b5, card_verts b1, b3, a3, h3]

/-- A PS ball in padded form. -/
theorem IsPSBall.pad {d : ℕ} {E bd : Finset (Finset V)} (h : IsPSBall d E bd) {W : Finset V}
    (hW : vertices E ⊆ W) :
    ∃ U L, Blocks (U :: L) ∧ verts (U :: L) = W ∧ E = ball U L ∧
      bd = join (simplexBoundary U) (joinBoundaries L) ∧ #W = d + L.length := by
  obtain ⟨U, L, h1, rfl, rfl, h3⟩ := h
  rw [isPureComplex_ball h1] at h3
  obtain ⟨L1, a1, a2, a3, a4, a5, a6⟩ := exists_strip L h1.tail
  have h5 : Blocks (U :: L1) := ⟨by simpa using ⟨h1.head, a1.1⟩,
    List.pairwise_cons.2 ⟨fun C hC => h1.disj (a5 C hC), a1.2⟩⟩
  have h4 : U ∪ verts L1 ⊆ W := by
    refine Subset.trans (fun x hx => ?_) hW
    refine subset_vertices (s := {x}) ?_ (mem_singleton_self x)
    rw [← a2, mem_ball h5]
    refine ⟨singleton_subset_iff.2 hx, fun B hB hBx => ?_⟩
    have := (a6 B hB).trans (card_le_card hBx)
    simp at this
  obtain ⟨L', b1, b2, b3, b4, b5⟩ := exists_pad U W _ L1 a1 h5.disj_verts h4 rfl
  have h6 : Blocks (U :: L') := ⟨by simpa using ⟨h1.head, b1.1⟩, List.pairwise_cons.2
    ⟨fun C hC => b4.mono_right (subset_verts hC), b1.2⟩⟩
  refine ⟨U, L', h6, b5, by rw [ball, b2, a2], by rw [b2, a2], ?_⟩
  rw [← b5, card_union_of_disjoint b4, card_verts b1, b3, a3]
  omega

/-- Every ear decomposition has a padded form on the vertex set of the complex. -/
theorem IsEarDecomposition.ears {d t : ℕ} {P : ℕ → Finset (Finset V)} {Δ : Finset (Finset V)}
    (h : IsEarDecomposition d t P Δ) (Q : Finset (Finset V) → Prop)
    (hQ : ∀ j, 1 ≤ j → j ≤ t → Q (P j ∩ (range j).biUnion P)) :
    ∃ L0, Blocks L0 ∧ verts L0 = vertices Δ ∧ #(vertices Δ) = d + L0.length ∧
      P 0 = joinBoundaries L0 ∧ Ears (vertices Δ) L0 Q t Δ := by
  have hv : ∀ j ≤ t, vertices (P j) ⊆ vertices Δ := by
    intro j hj x hx
    obtain ⟨s, hs, hxs⟩ := mem_biUnion.1 hx
    refine mem_biUnion.2 ⟨s, ?_, hxs⟩
    rw [h.union]
    exact mem_biUnion.2 ⟨j, mem_range.2 (by omega), hs⟩
  obtain ⟨L0, h1, h2, h3, h4⟩ := h.sphere.pad (hv 0 (Nat.zero_le _))
  refine ⟨L0, h1, h2, h4, h3, ?_⟩
  have key : ∀ k ≤ t, Ears (vertices Δ) L0 Q k ((range (k + 1)).biUnion P) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa [h3] using Ears.base (W := vertices Δ) (L0 := L0) (Q := Q)
    | succ k ih =>
      intro hk
      obtain ⟨U, L, a1, a2, a3, a4, a5⟩ := (h.ball (k + 1) (by omega) hk).pad (hv _ hk)
      have h5 := hQ (k + 1) (by omega) hk
      rw [a4] at h5
      have h6 := Ears.step (ih (by omega)) a1 a2 (by omega) (fun s hs => ?_) h5
      · rwa [range_add_one, biUnion_insert, union_comm, a3]
      · rw [← a3] at hs
        have h7 := mem_ballBoundary a1 (s := s)
        rw [← a4, mem_inter, ← show P (k + 1) = join (simplex U) (joinBoundaries L) from a3] at h7
        tauto
  have h8 := key t le_rfl
  rwa [← h.union] at h8

section Facts

variable {W : Finset V} {L0 : List (Finset V)} {Q : Finset (Finset V) → Prop} {t d : ℕ}
  {Δ : Finset (Finset V)}

theorem rank_of_card {U : Finset V} {L : List (Finset V)} (hB : Blocks (U :: L))
    (hW : verts (U :: L) = W) (hl : L.length = L0.length) (hd : #W = d + L0.length) :
    #U + rank L = d := by
  rw [← hW, verts_cons, card_union_of_disjoint hB.disj_verts, card_verts hB.tail] at hd
  omega

theorem Ears.card_le (h : Ears W L0 Q t Δ) (h0 : Blocks L0) (hW : verts L0 = W)
    (hd : #W = d + L0.length) : ∀ s ∈ Δ, s ⊆ W ∧ #s ≤ d := by
  induction h with
  | base =>
    intro s hs
    refine ⟨hW ▸ ((mem_joinBoundaries h0).1 hs).1, ?_⟩
    have := card_le_rank h0 hs
    rw [← hW, card_verts h0] at hd
    omega
  | step h hB hW' hl _ _ ih =>
    intro s hs
    rcases mem_union.1 hs with hs | hs
    · exact ih s hs
    · refine ⟨hW' ▸ ((mem_ball hB).1 hs).1, ?_⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_join.1 hs
      have h1 := card_le_card (mem_powerset.1 ha)
      have h2 := card_le_rank hB.tail hb
      have h3 := rank_of_card hB hW' hl hd
      exact (card_union_le _ _).trans (by omega)

/-- The initial sphere is contained in the complex. -/
theorem Ears.sphere_subset (h : Ears W L0 Q t Δ) : joinBoundaries L0 ⊆ Δ := by
  induction h with
  | base => exact Subset.rfl
  | step _ _ _ _ _ _ ih => exact ih.trans subset_union_left

theorem hPoly_sphere (h0 : Blocks L0) (hW : verts L0 = W) (hd : #W = d + L0.length) :
    hPoly d (joinBoundaries L0) = (L0.map fun B => br #B).prod := by
  rw [← hPoly_joinBoundaries h0]
  congr 1
  rw [← hW, card_verts h0] at hd
  omega

/-- A ball adds the contribution of the faces that contain its core. -/
theorem hPoly_union_ball {U : Finset V} {L : List (Finset V)} (hB : Blocks (U :: L))
    (hr : #U + rank L = d) (hbd : ∀ s ∈ ball U L, s ∈ Δ ↔ ¬ U ⊆ s) :
    hPoly d (Δ ∪ ball U L) = hPoly d Δ + X ^ #U * (L.map fun B => br #B).prod := by
  rw [← hPoly_interior hB, hr, hPoly, hPoly, hPoly, ← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext s
    simp only [mem_union, mem_filter]
    have := hbd s
    tauto
  · rw [Finset.disjoint_left]
    intro s hs hs'
    rw [mem_filter] at hs'
    exact (hbd s hs'.1).1 hs hs'.2

theorem hPoly_step {U : Finset V} {L : List (Finset V)} (hB : Blocks (U :: L))
    (hW : verts (U :: L) = W) (hl : L.length = L0.length) (hd : #W = d + L0.length)
    (hbd : ∀ s ∈ ball U L, s ∈ Δ ↔ ¬ U ⊆ s) :
    hPoly d (Δ ∪ ball U L) = hPoly d Δ + X ^ #U * (L.map fun B => br #B).prod :=
  hPoly_union_ball hB (rank_of_card hB hW hl hd) hbd

/-- A set disjoint from the boundary blocks is a face of the ball. -/
theorem mem_ball_of_subset_core {U : Finset V} {L : List (Finset V)} (hB : Blocks (U :: L))
    {s : Finset V} (hs : s ⊆ U) : s ∈ ball U L := by
  refine (mem_ball hB).2 ⟨hs.trans subset_union_left, fun C hC hCs => ?_⟩
  obtain ⟨x, hx⟩ := hB.tail.1 C hC
  exact Finset.disjoint_left.1 (hB.disj hC) (hs (hCs hx)) hx

theorem core_notMem {U : Finset V} {L : List (Finset V)} (hB : Blocks (U :: L))
    (hbd : ∀ s ∈ ball U L, s ∈ Δ ↔ ¬ U ⊆ s) : U ∉ Δ := fun h =>
  (hbd U (mem_ball_of_subset_core hB Subset.rfl)).1 h Subset.rfl

/-- The core is a minimal nonface of the earlier pieces. -/
theorem core_eq {U : Finset V} {L : List (Finset V)} (hB : Blocks (U :: L))
    (hbd : ∀ s ∈ ball U L, s ∈ Δ ↔ ¬ U ⊆ s) {N : Finset V} (hN : N ⊆ U) (hN' : N ∉ Δ) : N = U := by
  by_contra hne
  exact hN' ((hbd N (mem_ball_of_subset_core hB hN)).2 fun h => hne (Subset.antisymm hN h))

/-- A nonface of the earlier pieces that does not contain the core contains a boundary block. -/
theorem exists_block_subset {U : Finset V} {L : List (Finset V)} (hB : Blocks (U :: L))
    (hW : verts (U :: L) = W) (hbd : ∀ s ∈ ball U L, s ∈ Δ ↔ ¬ U ⊆ s) {N : Finset V} (hNW : N ⊆ W)
    (hN : N ∉ Δ) (hU : ¬ U ⊆ N) : ∃ C ∈ L, C ⊆ N := by
  by_contra h
  push Not at h
  exact hN ((hbd N ((mem_ball hB).2 ⟨hW ▸ hNW, h⟩)).2 hU)

end Facts

end PsEarPurity
