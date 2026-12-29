import Conjectures.PsEarPurity.NormalForm
import Mathlib.Data.Fintype.EquivFin

/-!
# Balls whose boundaries lie in the initial sphere

One variable is used for each block of the initial sphere. The sphere gives a box, and each ball
adds a box that leaves the first one only in the direction of its own core.
-/

namespace PsEarPurity

open Finset Polynomial

variable {V : Type*} [DecidableEq V]

/-- The blocks of a list as a type of variables. -/
abbrev Var (L : List (Finset V)) : Type _ := {B // B ∈ L.toFinset}

theorem card_var {L : List (Finset V)} (h : Blocks L) : Fintype.card (Var L) = L.length := by
  rw [Fintype.card_coe, List.toFinset_card_of_nodup h.nodup]

theorem prod_var {L : List (Finset V)} (h : Blocks L) {R : Type*} [CommMonoid R]
    (f : Finset V → R) : ∏ i : Var L, f i.1 = (L.map f).prod := by
  rw [← List.prod_toFinset f h.nodup, ← prod_coe_sort L.toFinset f]

theorem sum_var {L : List (Finset V)} (h : Blocks L) {R : Type*} [AddCommMonoid R]
    (f : Finset V → R) : ∑ i : Var L, f i.1 = (L.map f).sum := by
  rw [← List.sum_toFinset f h.nodup, ← sum_coe_sort L.toFinset f]

/-- If every block of `L0` other than `U` contains a block of `L`, and both lists have the same
length, then the blocks correspond so that each block other than `U` contains its partner. -/
theorem exists_matching {L0 L : List (Finset V)} (h0 : Blocks L0) (hL : Blocks L)
    (hl : L.length = L0.length) (U : Finset V) (h : ∀ B ∈ L0, B ≠ U → ∃ C ∈ L, C ⊆ B) :
    ∃ e : Var L0 ≃ Var L, ∀ B, B.1 ≠ U → (e B).1 ⊆ B.1 := by
  choose! f hf hfB using h
  have hc : Fintype.card (Var L0) = #L.toFinset := by
    rw [card_var h0, List.toFinset_card_of_nodup hL.nodup, hl]
  have h1 : (univ.filter fun B : Var L0 => B.1 ≠ U).image (fun B => f B.1) ⊆ L.toFinset := by
    intro C hC
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hC
    exact List.mem_toFinset.2 (hf B.1 (List.mem_toFinset.1 B.2) (mem_filter.1 hB).2)
  have h2 : Set.InjOn (fun B : Var L0 => f B.1) (univ.filter fun B : Var L0 => B.1 ≠ U) := by
    intro B hB B' hB' e
    have hB := (mem_filter.1 hB).2
    have hB' := (mem_filter.1 hB').2
    have m1 := List.mem_toFinset.1 B.2
    have m2 := List.mem_toFinset.1 B'.2
    obtain ⟨x, hx⟩ := hL.1 _ (hf _ m1 hB)
    refine Subtype.ext (h0.eq_of_mem m1 m2 (hfB _ m1 hB hx) (hfB _ m2 hB' ?_))
    exact (show f B.1 = f B'.1 from e) ▸ hx
  obtain ⟨g, hg⟩ := exists_equiv_extend_of_card_eq hc h1 h2
  refine ⟨g, fun B hB => ?_⟩
  rw [hg B (mem_filter.2 ⟨mem_univ _, hB⟩)]
  exact hfB _ (List.mem_toFinset.1 B.2) hB

theorem card_blocks_sum {W : Finset V} {L : List (Finset V)} (h : Blocks L) (hW : verts L = W) :
    ∑ i : Var L, #i.1 = #W := by
  rw [sum_var h fun B => #B, ← card_verts_sum h, hW]

section Main

variable {W : Finset V} {L0 : List (Finset V)} {t d : ℕ} {Δ : Finset (Finset V)}

/-- If the boundary of a ball lies in the sphere, its core is a block of the sphere. -/
theorem core_mem_of_boundary {U : Finset V} {L : List (Finset V)} (h0 : Blocks L0)
    (hW0 : verts L0 = W) (hB : Blocks (U :: L)) (hW : verts (U :: L) = W)
    (hU : U ∉ joinBoundaries L0)
    (hQ : join (simplexBoundary U) (joinBoundaries L) ⊆ joinBoundaries L0) : U ∈ L0 := by
  have h1 : U ⊆ verts L0 := by
    rw [hW0, ← hW]
    exact subset_union_left
  rw [mem_joinBoundaries h0] at hU
  push Not at hU
  obtain ⟨B, hBL, hBU⟩ := hU h1
  by_cases hne : B = U
  · exact hne ▸ hBL
  · have h2 := hQ ((mem_ballBoundary hB).2 ⟨mem_ball_of_subset_core hB hBU,
      fun h => hne (Subset.antisymm hBU h)⟩)
    exact absurd Subset.rfl (((mem_joinBoundaries h0).1 h2).2 B hBL)

/-- If the boundary of a ball lies in the sphere, every other block of the sphere contains a
boundary block of the ball. -/
theorem exists_matching_of_boundary {U : Finset V} {L : List (Finset V)} (h0 : Blocks L0)
    (hW0 : verts L0 = W) (hB : Blocks (U :: L)) (hW : verts (U :: L) = W)
    (hl : L.length = L0.length) (hU : U ∈ L0)
    (hQ : join (simplexBoundary U) (joinBoundaries L) ⊆ joinBoundaries L0) :
    ∃ e : Var L0 ≃ Var L, ∀ B, B.1 ≠ U → (e B).1 ⊆ B.1 := by
  refine exists_matching h0 hB.tail hl U fun B hBL hne => ?_
  by_contra hcon
  push Not at hcon
  have h1 : B ∈ ball U L := (mem_ball hB).2 ⟨hW ▸ hW0 ▸ subset_verts hBL, hcon⟩
  have h2 : ¬ U ⊆ B := fun h => by
    obtain ⟨x, hx⟩ := hB.head
    exact hne (h0.eq_of_mem hBL hU (h hx) hx)
  exact absurd Subset.rfl (((mem_joinBoundaries h0).1
    (hQ ((mem_ballBoundary hB).2 ⟨h1, h2⟩))).2 B hBL)

/-- The union of the boxes of the sphere and of the balls. -/
theorem Ears.exists_boxes (h : Ears W L0 (· ⊆ joinBoundaries L0) t Δ) (h0 : Blocks L0)
    (hW0 : verts L0 = W) (hd : #W = d + L0.length) :
    ∃ (Bs : Set (Var L0 → ℕ)) (M : Finset (Var L0 → ℕ)),
      (∀ v, v ∈ M ↔ ∃ b ∈ Bs, v ∈ box b) ∧
      (∀ b ∈ Bs, (∀ i, 0 < b i) ∧ ∑ i, b i = d + Fintype.card (Var L0)) ∧
      gf M = hPoly d Δ ∧ (fun B => #B.1) ∈ Bs ∧ ∀ b ∈ Bs, ∀ B, B.1 ∉ Δ → b B ≤ #B.1 := by
  induction h with
  | base =>
    refine ⟨{fun B => #B.1}, box fun B => #B.1, by simp, ?_, ?_, Set.mem_singleton _, ?_⟩
    · rintro b rfl
      refine ⟨fun B => (h0.1 _ (List.mem_toFinset.1 B.2)).card_pos, ?_⟩
      rw [card_blocks_sum h0 hW0, hd, card_var h0]
    · rw [gf_box, hPoly_sphere h0 hW0 hd, prod_var h0 fun B => br #B]
    · rintro b rfl B _
      exact le_rfl
  | @step t Δ U L h hB hW hl hbd hQ ih =>
    obtain ⟨Bs, M, h1, h2, h3, h4, h5⟩ := ih
    have hUΔ : U ∉ Δ := core_notMem hB hbd
    have hU : U ∈ L0 := core_mem_of_boundary h0 hW0 hB hW (fun h' => hUΔ (h.sphere_subset h')) hQ
    obtain ⟨e, he⟩ := exists_matching_of_boundary h0 hW0 hB hW hl hU hQ
    let u : Var L0 := ⟨U, List.mem_toFinset.2 hU⟩
    let c : Var L0 → ℕ := fun B => if B = u then #U + #(e B).1 else #(e B).1
    have hcu : c u = #U + #(e u).1 := ite_eq_left rfl
    have hcB : ∀ B, B ≠ u → c B = #(e B).1 := fun B hB => ite_eq_right hB
    have hcle : ∀ B, B ≠ u → c B ≤ #B.1 := fun B hB => by
      rw [hcB B hB]
      exact card_le_card (he B fun h => hB (Subtype.ext h))
    have hpos : ∀ B, 0 < #(e B).1 := fun B =>
      (hB.tail.1 _ (List.mem_toFinset.1 (e B).2)).card_pos
    have hMlt : ∀ v ∈ M, v u < #U := by
      intro v hv
      obtain ⟨b, hb, hvb⟩ := (h1 v).1 hv
      exact (mem_box.1 hvb u).trans_le (h5 b hb u hUΔ)
    refine ⟨insert c Bs, M ∪ box c, ?_, ?_, ?_, Set.mem_insert_of_mem _ h4, ?_⟩
    · intro v
      simp only [mem_union, h1, Set.mem_insert_iff, exists_eq_or_imp]
      exact or_comm
    · intro b hb
      rcases Set.mem_insert_iff.1 hb with rfl | hb
      · refine ⟨fun B => ?_, ?_⟩
        · by_cases hBu : B = u
          · rw [hBu, hcu]
            exact Nat.add_pos_right _ (hpos _)
          · rw [hcB B hBu]
            exact hpos B
        · have h6 : ∀ B, c B = (if B = u then #U else 0) + #(e B).1 := by
            intro B
            simp only [c]
            split_ifs <;> simp
          rw [sum_congr rfl fun B _ => h6 B, sum_add_distrib, sum_ite_eq' univ u,
            e.sum_comp fun C : Var L => #C.1, sum_var hB.tail fun C => #C,
            ← card_verts_sum hB.tail, card_var h0, ← hd, ← hW, verts_cons,
            card_union_of_disjoint hB.disj_verts]
          simp
      · exact h2 b hb
    · have h6 : M ∪ box c = M ∪ {v ∈ box c | #U ≤ v u} := by
        ext v
        simp only [mem_union, mem_filter]
        constructor
        · rintro (hv | hv)
          · exact Or.inl hv
          · by_cases hvu : #U ≤ v u
            · exact Or.inr ⟨hv, hvu⟩
            · refine Or.inl ((h1 v).2 ⟨_, h4, mem_box.2 fun B => ?_⟩)
              by_cases hBu : B = u
              · subst hBu
                exact not_le.1 hvu
              · exact (mem_box.1 hv B).trans_le (hcle B hBu)
        · tauto
      rw [h6, gf_union, h3, hPoly_step hB hW hl hd hbd, gf_box_ge hcu]
      · congr 2
        rw [← prod_var hB.tail fun C => br #C, ← e.prod_comp fun C : Var L => br #C.1,
          ← mul_prod_erase univ _ (mem_univ u)]
        congr 1
        exact prod_congr rfl fun B hB => by rw [hcB B (ne_of_mem_erase hB)]
      · rw [Finset.disjoint_left]
        intro v hv hv'
        exact absurd (hMlt v hv) (not_lt.2 (mem_filter.1 hv').2)
    · intro b hb B hBΔ
      rw [mem_union, not_or] at hBΔ
      rcases Set.mem_insert_iff.1 hb with rfl | hb
      · refine hcle B ?_
        rintro rfl
        exact hBΔ.2 (mem_ball_of_subset_core hB Subset.rfl)
      · exact h5 b hb B hBΔ.1

theorem Ears.isPureOSequence (h : Ears W L0 (· ⊆ joinBoundaries L0) t Δ) (h0 : Blocks L0)
    (hW0 : verts L0 = W) (hd : #W = d + L0.length) : IsPureOSequence d (hVector d Δ) := by
  obtain ⟨Bs, M, h1, h2, h3, h4, -⟩ := h.exists_boxes h0 hW0 hd
  refine (isPure_of_boxes Bs ⟨_, h4⟩ h1 h2).isPureOSequence fun j hj => ?_
  rw [h3, coeff_hPoly (fun s hs => (h.card_le h0 hW0 hd s hs).2) hj]

end Main

/-- **Boundaries in the sphere.** If the boundary of every ball of a PS ear decomposition lies in
the initial sphere, then the h-vector is a pure O-sequence. The number of balls is arbitrary. -/
theorem isPureOSequence_of_boundaries_in_sphere {d t : ℕ} {P : ℕ → Finset (Finset V)}
    {Δ : Finset (Finset V)} (h : IsEarDecomposition d t P Δ)
    (hbd : ∀ j, 1 ≤ j → j ≤ t → ∀ bd, IsPSBall d (P j) bd → bd ⊆ P 0) :
    IsPureOSequence d (hVector d Δ) := by
  obtain ⟨L0, h1, h2, h3, h4, h5⟩ := h.ears (· ⊆ P 0) fun j hj hjt =>
    hbd j hj hjt _ (h.ball j hj hjt)
  rw [h4] at h5
  exact h5.isPureOSequence h1 h2 h3

/-- With at most one ball after the initial sphere the h-vector is a pure O-sequence. -/
theorem HasEars.isPureOSequence_of_le_one {d t : ℕ} {Δ : Finset (Finset V)} (h : HasEars d t Δ)
    (ht : t ≤ 1) : IsPureOSequence d (hVector d Δ) := by
  obtain ⟨P, h⟩ := h
  refine isPureOSequence_of_boundaries_in_sphere h fun j hj hjt bd hbd => ?_
  obtain rfl : j = 1 := by omega
  rw [hbd.boundary_unique (h.ball 1 hj hjt)]
  simp

end PsEarPurity
