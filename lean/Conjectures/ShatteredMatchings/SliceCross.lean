import Conjectures.ShatteredMatchings.SliceColumns

/-!
# Crossing transversals for families of sets of half the size

The deterministic part of the bound for families of `n / 2`-element sets.
-/

namespace ShatteredMatchings

open Finset

variable {X : Type*} [Fintype X] [LinearOrder X] {r k L : ℕ}

/-- The largest value of a column. -/
def topVal (L : ℕ) [NeZero L] : Fin L := ⟨L - 1, Nat.sub_lt (Nat.pos_of_neZero L) one_pos⟩

/-- The smallest value of a column. -/
def botVal (L : ℕ) [NeZero L] : Fin L := ⟨0, Nat.pos_of_neZero L⟩

lemma le_topVal [NeZero L] (v : Fin L) : v ≤ topVal L := by
  rw [Fin.le_def]; simp only [topVal]; omega

lemma botVal_le [NeZero L] (v : Fin L) : botVal L ≤ v := by
  rw [Fin.le_def]; simp [botVal]

lemma IsMin.le {l : Lab X r k} {w : X → Fin L} {x x' : X} (h : IsMin l w x)
    (h' : l.1 x' = l.1 x) : w x ≤ w x' := by
  by_cases hne : x' = x
  · rw [hne]
  · rcases h x' h' hne with h | h
    · exact h.le
    · exact h.1.le

/-- Smallest elements with the largest value belong to blocks with two elements of that value. -/
lemma card_mins_top_le [NeZero L] (hr : 2 ≤ r) (l : Lab X r k) (w : X → Fin L) :
    #{x ∈ mins l w | w x = topVal L} ≤ #{i | 2 ≤ #{x ∈ l.block i | w x = topVal L}} := by
  classical
  have h := card_mins_inter_le l w {x | w x = topVal L}
    (fun i => 2 ≤ #{x ∈ l.block i | w x = topVal L}) fun i x hx hxC hm => by
      have hall : ({x ∈ l.block i | w x = topVal L} : Finset X) = l.block i := by
        refine filter_true_of_mem fun x' hx' => le_antisymm (le_topVal _) ?_
        rw [← (mem_filter.1 hxC).2]
        exact hm.le ((Lab.mem_block.1 hx').trans (Lab.mem_block.1 hx).symm)
      rw [hall, l.card_block]; exact hr
  simpa using h

/-- Elements with the smallest value that are not smallest in their blocks belong to blocks with
two elements of that value. -/
lemma card_rest_bot_le [NeZero L] (hr : 1 ≤ r) (l : Lab X r k) (w : X → Fin L) :
    #{x ∈ rest l w | w x = botVal L} ≤ #{i | 2 ≤ #{x ∈ l.block i | w x = botVal L}} * r := by
  classical
  refine (card_le_card (t := ({i | 2 ≤ #{x ∈ l.block i | w x = botVal L}} : Finset (Fin k)).biUnion
    l.block) fun x hx => ?_).trans (card_biUnion_le_card_mul _ _ _ fun i _ => (l.card_block i).le)
  obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
  obtain ⟨hs, hnm⟩ := mem_rest.1 hx1
  obtain ⟨i, hi⟩ := Lab.mem_supp.1 hs
  obtain ⟨x0, h0, hm⟩ := exists_isMin hr l w i
  have h1 : w x0 = botVal L := le_antisymm
    (hx2 ▸ hm.le ((Lab.mem_block.1 hi).trans (Lab.mem_block.1 h0).symm)) (botVal_le _)
  refine mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_univ _, ?_⟩, hi⟩
  exact one_lt_card.2 ⟨x, mem_filter.2 ⟨hi, hx2⟩, x0, mem_filter.2 ⟨h0, h1⟩,
    fun h => hnm (h ▸ hm)⟩

lemma card_split (l : Lab X r k) (w w' : X → Fin L) (u v : Fin L) :
    #{x ∈ {x ∈ l.supp | w' x = v} | w x = u} =
      #{x ∈ {x ∈ mins l w | w x = u} | w' x = v} + #{x ∈ {x ∈ rest l w | w x = u} | w' x = v} := by
  classical
  rw [← card_filter_add_card_filter_not
    (s := ({x ∈ {x ∈ l.supp | w' x = v} | w x = u} : Finset X)) (fun x => IsMin l w x)]
  congr 2
  · ext x; simp only [mem_filter, mem_mins]; tauto
  · ext x; simp only [mem_filter, mem_rest]; tauto

/-- If the parameters satisfy the stated inequalities, there are columns for all labelled systems
such that for any two systems the transversals or their complements in the systems intersect. -/
theorem exists_crossing_columns_slice [NeZero L] [Nonempty X] {m : ℕ} {ε g S : ℝ} (hr : 2 ≤ r)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h1 : (1 + 3 * ε + 4 * r / L) * Fintype.card X ≤ 2 * (r * k : ℕ))
    (h2 : (1 + 5 * ε + (2 * r + 2 * r ^ 2) / L) * Fintype.card X < (r * k : ℕ) * (1 + S))
    (hS : S ≤ (∑ v : Fin L, max (qRest r L v) (qMin r L v)) / L)
    (hp : 4 * L ^ 2 * Real.exp (-(rate r L ε * Fintype.card X)) ≤ Real.exp (-g))
    (hm : 3 ≤ m)
    (hg : Fintype.card X * Real.log (Fintype.card X) + 12 * (m : ℝ) ^ 2 + 1 ≤ g * m) :
    ∃ c : Lab X r k → X → Fin L, ∀ l l', ¬ Disjoint (rest l (c l)) (rest l' (c l')) ∨
      ¬ Disjoint (mins l (c l)) (mins l' (c l')) := by
  classical
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_neZero L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.pos_of_neZero L
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hcard : (Fintype.card (Lab X r k) : ℝ) ≤
      Real.exp (Fintype.card X * Real.log (Fintype.card X)) := by
    refine (Nat.cast_le.2 (card_lab_le hr)).trans (le_of_eq ?_)
    rw [Real.exp_nat_mul, Real.exp_log hn]; push_cast; rfl
  obtain ⟨c, hc1, hc2⟩ := selection (ZBadS (X := X) (L := L) (r := r) (k := k) ε)
    (EBadS ε) hm (g := g) hcard
    (fun l => (pr_zBadS_le (by omega) hε hε1 l).trans (le_trans (by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      nlinarith) hp))
    (fun l j => (pr_eBadS_le (by omega) hε hε1 l j).trans hp) hg
  refine ⟨c, ?_⟩
  set n : ℝ := (Fintype.card X : ℝ) with hn_def
  set K : ℝ := ((r * k : ℕ) : ℝ) with hK
  -- consequences of the choice of a column that is not bad
  have hmT : ∀ l, (#{x ∈ mins l (c l) | c l x = topVal L} : ℝ) ≤ 2 * r * n / L ^ 2 := by
    intro l
    have h := hc1 l
    simp only [ZBadS, not_or, not_exists, not_le] at h
    have h3 : (#{x ∈ mins l (c l) | c l x = topVal L} : ℝ) ≤ _ :=
      Nat.cast_le.2 (card_mins_top_le hr l (c l))
    refine h3.trans ((h.2.1 (topVal L)).le.trans (le_of_eq (by ring)))
  have hrB : ∀ l, (#{x ∈ rest l (c l) | c l x = botVal L} : ℝ) ≤ 2 * r ^ 2 * n / L ^ 2 := by
    intro l
    have h := hc1 l
    simp only [ZBadS, not_or, not_exists, not_le] at h
    have h3 : (#{x ∈ rest l (c l) | c l x = botVal L} : ℝ) ≤ _ :=
      Nat.cast_le.2 (card_rest_bot_le (by omega) l (c l))
    push_cast at h3
    refine h3.trans ((mul_le_mul_of_nonneg_right (h.2.1 (botVal L)).le hr0.le).trans
      (le_of_eq (by ring)))
  have hdiff : ∀ l l', ¬ ZBadS ε l' (c l) → ¬ EBadS ε l (c l) (c l') →
      ¬ EBadS ε l' (c l') (c l) → ¬ Disjoint (rest l (c l)) (rest l' (c l')) ∨
        ¬ Disjoint (mins l (c l)) (mins l' (c l')) := by
    intro l l' hZ hE hE'
    by_contra hcon
    push Not at hcon
    obtain ⟨hdR, hdM⟩ := hcon
    set w := c l
    set w' := c l'
    simp only [EBadS, not_or, not_exists, not_le, not_and] at hE hE'
    obtain ⟨hE1, -⟩ := hE
    obtain ⟨-, hE2, hE3, hE4⟩ := hE'
    -- two disjoint subsets of a cell
    have hcell : ∀ (A B : Finset X) (u v : Fin L), Disjoint A B →
        (#{x ∈ {x ∈ A | w x = u} | w' x = v} : ℝ) + #{x ∈ {x ∈ B | w x = u} | w' x = v} ≤
          (1 + 2 * ε) * n / L ^ 2 := by
      intro A B u v hAB
      have hd : Disjoint ({x ∈ {x ∈ A | w x = u} | w' x = v} : Finset X)
          {x ∈ {x ∈ B | w x = u} | w' x = v} :=
        disjoint_of_subset_left ((filter_subset _ _).trans (filter_subset _ _))
          (disjoint_of_subset_right ((filter_subset _ _).trans (filter_subset _ _)) hAB)
      have h3 : #{x ∈ {x ∈ A | w x = u} | w' x = v} + #{x ∈ {x ∈ B | w x = u} | w' x = v} ≤
          #{x ∈ {x | w x = u} | w' x = v} := by
        rw [← card_union_of_disjoint hd]
        refine card_le_card fun x hx => ?_
        simp only [mem_union, mem_filter, mem_univ, true_and] at hx ⊢
        tauto
      have h4 := hE4 (v, u) hZ
      have h5 : (#{x ∈ {x ∈ A | w x = u} | w' x = v} : ℝ) +
          #{x ∈ {x ∈ B | w x = u} | w' x = v} ≤ #{x ∈ {x | w x = u} | w' x = v} := by
        exact_mod_cast h3
      refine h5.trans (h4.le.trans (le_of_eq ?_))
      rw [← hn_def]; ring
    have hrow : ∀ v : Fin L, (#{x ∈ l.supp | w' x = v} : ℝ) / L +
        K * max (qRest r L v) (qMin r L v) / L ^ 2 ≤ (1 + 5 * ε) * n / L ^ 2 +
          #{x ∈ {x ∈ mins l w | w x = topVal L} | w' x = v} +
          #{x ∈ {x ∈ rest l w | w x = botVal L} | w' x = v} := by
      intro v
      have ht := hE1 (topVal L, v)
      have hb := hE1 (botVal L, v)
      dsimp only at ht hb
      rw [card_split] at ht hb
      push_cast at ht hb
      have e1 : ({x ∈ {x ∈ l'.supp | w x = topVal L} | w' x = v ∧ ¬ IsMin l' w' x} : Finset X) =
          {x ∈ {x ∈ rest l' w' | w x = topVal L} | w' x = v} := by
        ext x; simp only [mem_filter, mem_rest]; tauto
      have e2 : ({x ∈ {x ∈ l'.supp | w x = botVal L} | w' x = v ∧ IsMin l' w' x} : Finset X) =
          {x ∈ {x ∈ mins l' w' | w x = botVal L} | w' x = v} := by
        ext x; simp only [mem_filter, mem_mins]; tauto
      have h3 := hE2 (v, topVal L) hZ
      have h4 := hE3 (v, botVal L) hZ
      dsimp only at h3 h4
      rw [e1, ← hn_def, ← hK] at h3
      rw [e2, ← hn_def, ← hK] at h4
      rw [← hn_def] at ht hb
      have h5 := hcell _ _ (topVal L) v hdR
      have h6 := hcell _ _ (botVal L) v hdM
      have hx1 : (0 : ℝ) ≤ #{x ∈ {x ∈ mins l w | w x = topVal L} | w' x = v} := Nat.cast_nonneg _
      have hx2 : (0 : ℝ) ≤ #{x ∈ {x ∈ rest l w | w x = botVal L} | w' x = v} := Nat.cast_nonneg _
      rcases max_cases (qRest r L v) (qMin r L v) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]
        have : (1 + 5 * ε) * n / L ^ 2 = (1 + 2 * ε) * n / L ^ 2 + ε * n / L ^ 2 +
            (K * qRest r L v / L ^ 2 - ((K * qRest r L v - ε * n) / L ^ 2 - ε * n / L ^ 2)) := by
          ring
        linarith
      · rw [h]
        have : (1 + 5 * ε) * n / L ^ 2 = (1 + 2 * ε) * n / L ^ 2 + ε * n / L ^ 2 +
            (K * qMin r L v / L ^ 2 - ((K * qMin r L v - ε * n) / L ^ 2 - ε * n / L ^ 2)) := by
          ring
        linarith
    have hfib : ∀ C : Finset X, ∑ v : Fin L, (#{x ∈ C | w' x = v} : ℝ) = #C := by
      intro C
      rw [card_eq_sum_card_fiberwise (f := w') (t := univ) (fun x _ => by simp)]
      push_cast; rfl
    have hsum := sum_le_sum fun v (_ : v ∈ (univ : Finset (Fin L))) => hrow v
    simp only [sum_add_distrib, ← sum_div, ← mul_sum] at hsum
    rw [hfib, hfib, hfib, l.card_supp, ← hK] at hsum
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have h3 := hmT l
    have h4 := hrB l
    set M := ∑ v : Fin L, max (qRest r L v) (qMin r L v)
    have hK0 : 0 ≤ K := Nat.cast_nonneg _
    have h5 : K * (1 + S) / L ≤ K / L + K * M / L ^ 2 := by
      calc K * (1 + S) / L ≤ K * (1 + M / L) / L := by gcongr
        _ = _ := by field_simp
    have h6 : (1 + 5 * ε + (2 * r + 2 * r ^ 2) / L) * n / L < K * (1 + S) / L :=
      div_lt_div_of_pos_right h2 hL
    have h7 : (1 + 5 * ε + (2 * r + 2 * r ^ 2) / L) * n / L =
        (1 + 5 * ε) * (L * n) / L ^ 2 + 2 * r * n / L ^ 2 + 2 * r ^ 2 * n / L ^ 2 := by
      field_simp; ring
    linarith
  intro l l'
  by_cases hll : c l = c l'
  · left
    intro hd
    have key : ∀ l, K / L - ε * n / L - 2 * r * n / L ^ 2 <
        #{x ∈ rest l (c l) | c l x = topVal L} := by
      intro l
      have h := hc1 l
      simp only [ZBadS, not_or, not_exists, not_le] at h
      have h3 := h.1 (topVal L)
      have h4 := hmT l
      have h5 : #{x ∈ l.supp | c l x = topVal L} =
          #{x ∈ mins l (c l) | c l x = topVal L} + #{x ∈ rest l (c l) | c l x = topVal L} := by
        rw [← card_filter_add_card_filter_not
          (s := ({x ∈ l.supp | c l x = topVal L} : Finset X)) (fun x => IsMin l (c l) x)]
        congr 2
        · ext x; simp only [mem_filter, mem_mins]; tauto
        · ext x; simp only [mem_filter, mem_rest]; tauto
      rw [h5] at h3
      push_cast at h3
      rw [← hn_def] at h3
      have : K / L = r * k / L := by rw [hK]; push_cast; rfl
      linarith
    have h3 := key l
    have h4 := key l'
    rw [← hll] at h4 hd
    have h5 : #{x ∈ rest l (c l) | c l x = topVal L} + #{x ∈ rest l' (c l) | c l x = topVal L} ≤
        #{x | c l x = topVal L} := by
      rw [← card_union_of_disjoint (disjoint_of_subset_left (filter_subset _ _)
        (disjoint_of_subset_right (filter_subset _ _) hd))]
      refine card_le_card fun x hx => ?_
      simp only [mem_union, mem_filter, mem_univ, true_and] at hx ⊢
      tauto
    have h6 : (#{x ∈ rest l (c l) | c l x = topVal L} : ℝ) +
        #{x ∈ rest l' (c l) | c l x = topVal L} ≤ #{x | c l x = topVal L} := by
      exact_mod_cast h5
    have h := hc1 l
    simp only [ZBadS, not_or, not_exists, not_le] at h
    have h7 := h.2.2 (topVal L)
    rw [← hn_def] at h7
    have h8 := div_le_div_of_nonneg_right h1 hL.le
    have h9 : (1 + 3 * ε + 4 * r / L) * n / L =
        n / L + ε * n / L + 2 * (ε * n / L) + 2 * (2 * r * n / L ^ 2) := by
      field_simp; ring
    have h10 : 2 * K / L = 2 * (K / L) := by ring
    linarith
  · obtain ⟨h3, h4, h5 | h5⟩ := hc2 l l' hll
    · rw [disjoint_comm, disjoint_comm (a := mins l (c l))]
      exact hdiff l' l h5 h4 h3
    · exact hdiff l l' h5 h3 h4

end ShatteredMatchings
