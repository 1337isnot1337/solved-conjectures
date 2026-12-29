import Conjectures.PathwidthFourBlowups.Sweep
import Mathlib.Data.Sym.Card

/-!
# Subdivided complete graphs

The third remark of the written proof: Lemma 2 fails for complete graphs whose edges are subdivided
once, although these graphs have separators of order `O(√m)`.
-/

namespace PathwidthFourBlowups

open Finset
open scoped Classical

/-- The complete graph on `p` vertices with every edge subdivided once.  The original vertices are
`inl i`, and the vertex on the edge `e` is `inr e`. -/
def subdividedComplete (p : ℕ) : SimpleGraph (Fin p ⊕ {e : Sym2 (Fin p) // ¬ e.IsDiag}) where
  Adj x y := (∃ i e, x = .inl i ∧ y = .inr e ∧ i ∈ e.1) ∨ ∃ i e, y = .inl i ∧ x = .inr e ∧ i ∈ e.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by rintro x (⟨i, e, rfl, h, -⟩ | ⟨i, e, rfl, h, -⟩) <;> simp at h⟩

lemma card_subdividedComplete (p : ℕ) :
    Fintype.card (Fin p ⊕ {e : Sym2 (Fin p) // ¬ e.IsDiag}) = p * (p + 1) / 2 := by
  have h1 := Sym2.card_subtype_not_diag (α := Fin p)
  rw [Fintype.card_fin] at h1
  rw [Fintype.card_sum, Fintype.card_fin]
  have h2 : (p + 1).choose 2 = p + p.choose 2 := by
    rw [Nat.choose_succ_succ' p 1, Nat.choose_one_right]
  rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm] at h2
  rw [h2]
  convert congrArg (p + ·) h1

/-- Every edge has an original vertex as an end.  So no edge is left after the deletion of the `p`
original vertices. -/
lemma subdividedComplete_adj_isLeft {p : ℕ} {x y : Fin p ⊕ {e : Sym2 (Fin p) // ¬ e.IsDiag}}
    (h : (subdividedComplete p).Adj x y) : x.isLeft ∨ y.isLeft := by
  rcases h with ⟨i, e, rfl, -, -⟩ | ⟨i, e, rfl, -, -⟩
  exacts [.inl rfl, .inr rfl]

/-- Let `Z` be a set of vertices.  If `W` contains the original vertices in `Z` and the ends of the
subdivided edges in `Z`, then `|Z| ≤ |W|²`. -/
lemma card_le_sq_of_ends {p : ℕ} (Z : Finset (Fin p ⊕ {e : Sym2 (Fin p) // ¬ e.IsDiag}))
    (W : Finset (Fin p)) (h1 : ∀ i, .inl i ∈ Z → i ∈ W) (h2 : ∀ e, .inr e ∈ Z → ∀ i ∈ e.1, i ∈ W) :
    Z.card ≤ W.card ^ 2 := by
  have hsub : Z ⊆ (W ×ˢ W).image fun x =>
      if h : (s(x.1, x.2)).IsDiag then .inl x.1 else .inr ⟨s(x.1, x.2), h⟩ := by
    rintro (i | ⟨e, he⟩) hz
    · exact mem_image.2 ⟨(i, i), mem_product.2 ⟨h1 i hz, h1 i hz⟩, by simp⟩
    · induction e using Sym2.ind with
      | _ i j =>
        refine mem_image.2 ⟨(i, j), mem_product.2 ⟨h2 _ hz i ?_, h2 _ hz j ?_⟩, ?_⟩
        · exact Sym2.mem_mk_left i j
        · exact Sym2.mem_mk_right i j
        · exact dite_eq_right he
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_product, sq]

/-- **Remark 3.**  For every constant `C`, the conclusion of Lemma 2 fails for `T = 3` and all large
subdivided complete graphs. -/
theorem not_hasSeparators_subdividedComplete (C : ℝ) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, ¬ HasSeparators (subdividedComplete p) C 3 := by
  obtain ⟨D, hCD, hD⟩ : ∃ D : ℝ, C ≤ D ∧ 1 ≤ D := ⟨max C 1, le_max_left _ _, le_max_right _ _⟩
  refine ⟨⌈1000 * D⌉₊, fun p hp => ?_⟩
  rintro ⟨X, pos, hX, hS, h0, hT, hord⟩
  have hp' : 1000 * D ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast hp)
  obtain ⟨m, hm⟩ : ∃ m, m = Fintype.card (Fin p ⊕ {e : Sym2 (Fin p) // ¬ e.IsDiag}) := ⟨_, rfl⟩
  have hm2 : 2 * m = p * (p + 1) := by
    rw [hm, card_subdividedComplete, Nat.mul_div_cancel' (Nat.even_mul_succ_self p).two_dvd]
  have hm2' : (2 : ℝ) * m = p * (p + 1) := by exact_mod_cast hm2
  rw [← hm] at hS h0 hT
  have hX9 : (X.card : ℝ) ≤ 9 * D := by norm_num at hX; linarith
  -- the original vertices in `X`, before `S_2` and after `S_2`
  let X' : Finset (Fin p) := univ.filter fun i => .inl i ∈ X
  let A : Finset (Fin p) := univ.filter fun i => .inl i ∉ X ∧ pos (.inl i) < 3
  let B : Finset (Fin p) := univ.filter fun i => .inl i ∉ X ∧ 3 < pos (.inl i)
  have hX' : X'.card ≤ X.card :=
    card_le_card_of_injOn .inl (fun i hi => (mem_filter.1 (mem_coe.1 hi)).2) Sum.inl_injective.injOn
  have hadj : ∀ i (e : {e : Sym2 (Fin p) // ¬ e.IsDiag}), i ∈ e.1 →
      (subdividedComplete p).Adj (.inl i) (.inr e) := fun i e h => .inl ⟨i, e, rfl, rfl, h⟩
  -- a large set of vertices on one side has many original vertices
  have hside : ∀ (Z : Finset (Fin p ⊕ {e : Sym2 (Fin p) // ¬ e.IsDiag})) (W : Finset (Fin p)),
      (m : ℝ) / 8 - X.card ≤ Z.card → (∀ i, .inl i ∈ Z → i ∈ W ∪ X') →
      (∀ e, .inr e ∈ Z → ∀ i ∈ e.1, i ∈ W ∪ X') → (p : ℝ) / 10 ≤ W.card := by
    intro Z W hZ h1 h2
    have h3 : (Z.card : ℝ) ≤ ((W ∪ X').card : ℝ) ^ 2 := by
      exact_mod_cast card_le_sq_of_ends Z (W ∪ X') h1 h2
    have h4 : ((W ∪ X').card : ℝ) ≤ W.card + 9 * D := by
      have : ((W ∪ X').card : ℝ) ≤ W.card + X'.card := by exact_mod_cast card_union_le _ _
      have : (X'.card : ℝ) ≤ X.card := by exact_mod_cast hX'
      linarith
    by_contra! hlt
    have h5 : ((W ∪ X').card : ℝ) ≤ p / 5 := by linarith
    have h6 : ((W ∪ X').card : ℝ) ^ 2 ≤ (p / 5) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h5 2
    nlinarith
  -- the vertices of `P_0` and of `P_T`
  have hcount : ∀ q : ℕ, ((univ.filter fun v => v ∉ X ∧ pos v ≠ q).card : ℝ) ≤ 7 / 8 * m →
      (m : ℝ) / 8 - X.card ≤ (univ.filter fun v => v ∉ X ∧ pos v = q).card := by
    intro q hq
    have h1 : (univ : Finset (Fin p ⊕ {e : Sym2 (Fin p) // ¬ e.IsDiag})) ⊆ X ∪
        (univ.filter fun v => v ∉ X ∧ pos v ≠ q) ∪ (univ.filter fun v => v ∉ X ∧ pos v = q) := by
      intro v _
      simp only [mem_union, mem_filter, mem_univ, true_and]
      tauto
    have h2 := (card_le_card h1).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    rw [card_univ, ← hm] at h2
    have h3 : (m : ℝ) ≤ X.card + (univ.filter fun v => v ∉ X ∧ pos v ≠ q).card +
        (univ.filter fun v => v ∉ X ∧ pos v = q).card := by exact_mod_cast h2
    linarith
  have hA : (p : ℝ) / 10 ≤ A.card := by
    refine hside _ A (hcount 0 (by convert h0)) (fun i hi => ?_) fun e he i hi => ?_
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hi
      exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1, by omega⟩)
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 he
      by_cases hiX : .inl i ∈ X
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hiX⟩)
      · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, hiX, ?_⟩)
        by_contra hge
        exact hord.sep 0 (by omega) _ h1 _ hiX (by omega) (by omega) (hadj i e hi).symm
  have hB : (p : ℝ) / 10 ≤ B.card := by
    refine hside _ B (hcount (2 * 3) (by convert hT)) (fun i hi => ?_) fun e he i hi => ?_
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hi
      exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1, by omega⟩)
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 he
      by_cases hiX : .inl i ∈ X
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hiX⟩)
      · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, hiX, ?_⟩)
        by_contra hge
        exact hord.sep 2 (by omega) _ hiX _ h1 (by omega) (by omega) (hadj i e hi)
  -- the vertices on the edges between `A` and `B`
  have hAB : A.card * B.card ≤ (X ∪ univ.filter fun v => v ∉ X ∧ pos v = 2 * 1 + 1).card := by
    rw [← card_product]
    have hne : ∀ x ∈ A ×ˢ B, ¬ (s(x.1, x.2)).IsDiag := fun x hx h => by
      obtain ⟨h1, h2⟩ := mem_product.1 hx
      have h3 := (mem_filter.1 h1).2.2
      have h4 := (mem_filter.1 h2).2.2
      rw [Sym2.mk_isDiag_iff.1 h] at h3
      omega
    refine card_le_card_of_injOn
      (fun x => if h : (s(x.1, x.2)).IsDiag then .inl x.1 else .inr ⟨s(x.1, x.2), h⟩) ?_ ?_
    · intro x hx
      have hx := mem_coe.1 hx
      obtain ⟨h1, h2⟩ := mem_product.1 hx
      obtain ⟨-, h3, h4⟩ := mem_filter.1 h1
      obtain ⟨-, h5, h6⟩ := mem_filter.1 h2
      simp only [hne x hx, dite_false, mem_coe, mem_union, mem_filter, mem_univ, true_and]
      by_cases hX : .inr ⟨s(x.1, x.2), hne x hx⟩ ∈ X
      · exact .inl hX
      · refine .inr ⟨hX, ?_⟩
        have h7 := hord.sep 1 (by omega) _ h3 _ hX (by omega)
        have h8 := fun h => hord.sep 1 (by omega) _ hX _ h5 h (by omega)
        by_contra hne3
        rcases lt_or_gt_of_ne hne3 with h9 | h9
        · exact h8 h9 (hadj _ _ (Sym2.mem_mk_right _ _)).symm
        · exact h7 h9 (hadj _ _ (Sym2.mem_mk_left _ _))
    · intro x hx y hy hxy
      have hx := mem_coe.1 hx
      have hy := mem_coe.1 hy
      simp only [hne x hx, hne y hy, dite_false, Sum.inr.injEq, Subtype.mk.injEq] at hxy
      rcases Sym2.eq_iff.1 hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · have h3 := (mem_filter.1 (mem_product.1 hx).1).2.2
        have h4 := (mem_filter.1 (mem_product.1 hy).2).2.2
        rw [h1] at h3
        omega
  have h1 : (A.card : ℝ) * B.card ≤
      X.card + (univ.filter fun v => v ∉ X ∧ pos v = 2 * 1 + 1).card := by
    exact_mod_cast hAB.trans (card_union_le _ _)
  have h2 : ((univ.filter fun v => v ∉ X ∧ pos v = 2 * 1 + 1).card : ℝ) ≤ C * √m := by
    convert hS 1 (by omega)
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h3 : √(m : ℝ) ≤ p := by
    rw [Real.sqrt_le_left hp0]
    nlinarith
  have h4 : C * √(m : ℝ) ≤ D * p := mul_le_mul hCD h3 (Real.sqrt_nonneg _) (by linarith)
  have h5 : (p : ℝ) / 10 * (p / 10) ≤ A.card * B.card :=
    mul_le_mul hA hB (by positivity) (Nat.cast_nonneg _)
  have h6 := mul_le_mul_of_nonneg_right hp' hp0
  have h7 : D * 2 ≤ D * p := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

end PathwidthFourBlowups
