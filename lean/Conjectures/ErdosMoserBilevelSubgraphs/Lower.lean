import Conjectures.ErdosMoserBilevelSubgraphs.Descent
import Conjectures.ErdosMoserBilevelSubgraphs.Numerics

/-!
# The sharp lower bound (Section 5)
-/

namespace ErdosMoserBilevelSubgraphs

open Finset Real Filter
open scoped Classical

/-! ### Parameters -/

noncomputable def Lp (h : ℝ) : ℕ := ⌈1000 * h ^ 2⌉₊
noncomputable def Tp (h : ℝ) : ℕ := ⌈2 * h⌉₊
noncomputable def rp (h : ℝ) : ℕ := ⌊h / (6 * log h)⌋₊
noncomputable def Dp (h : ℝ) : ℝ := h - log (Lp h)

noncomputable def Klam : ℝ := log (12 / (1 - exp (-(1 / 600))))
/-- The constant in the error term `O(X²/h)`. -/
noncomputable def E0 : ℝ := 6 + 6 * (50 + 100 * Klam)

structure Large (h : ℝ) : Prop where
  big : 10 ^ 6 ≤ h
  log_le : 1000 * log h ≤ h
  exp_ge : 10 ^ 12 * h ^ 12 ≤ exp h
  E : E0 ≤ h

theorem eventually_large : ∀ᶠ h : ℝ in atTop, Large h := by
  filter_upwards [eventually_ge_atTop (10 ^ 6 : ℝ), eventually_log_le 1000,
    eventually_pow_le_exp (10 ^ 12) 12, eventually_ge_atTop E0] with h h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem Klam_nonneg : 0 ≤ Klam := by
  have h1 : exp (-(1 / 600 : ℝ)) < 1 := exp_lt_one_iff.2 (by norm_num)
  have h2 := exp_pos (-(1 / 600 : ℝ))
  refine log_nonneg ?_
  rw [le_div_iff₀ (by linarith)]
  linarith

section Params

variable {h : ℝ} (hl : Large h)
include hl

theorem Large.pos : 0 < h := lt_of_lt_of_le (by norm_num) hl.big

theorem Large.one_le_log : 1 ≤ log h := by
  rw [le_log_iff_exp_le hl.pos]
  have := exp_one_lt_d9
  have := hl.big
  linarith

theorem Large.L_bounds : 1000 * h ^ 2 ≤ Lp h ∧ (Lp h : ℝ) ≤ 1001 * h ^ 2 := by
  refine ⟨Nat.le_ceil _, ?_⟩
  have h1 := Nat.ceil_lt_add_one (a := 1000 * h ^ 2) (by positivity)
  have h2 : (1 : ℝ) ≤ h ^ 2 := one_le_pow₀ (le_trans (by norm_num) hl.big)
  unfold Lp; linarith

theorem Large.T_bounds : 2 * h ≤ Tp h ∧ (Tp h : ℝ) ≤ 2 * h + 1 := by
  refine ⟨Nat.le_ceil _, ?_⟩
  exact (Nat.ceil_lt_add_one (by have := hl.pos; positivity)).le

theorem Large.log_L : 0 ≤ log (Lp h) ∧ log (Lp h) ≤ log 1001 + 2 * log h ∧
    log 1001 ≤ 7 := by
  have hb := hl.L_bounds
  have h1 : (1 : ℝ) ≤ h ^ 2 := one_le_pow₀ (le_trans (by norm_num) hl.big)
  have hL : (1 : ℝ) ≤ Lp h := by linarith
  refine ⟨log_nonneg hL, ?_, ?_⟩
  · refine (log_le_log (by linarith) hb.2).trans_eq ?_
    rw [log_mul (by norm_num) (by have := hl.pos; positivity), log_pow]
    norm_num
  · rw [log_le_iff_le_exp (by norm_num)]
    have h2 : (2.7 : ℝ) ^ 7 ≤ exp 1 ^ 7 := by
      gcongr; have := exp_one_gt_d9; linarith
    rw [← exp_nat_mul] at h2
    norm_num at h2 ⊢
    linarith

theorem Large.D_bounds : 0.98 * h ≤ Dp h ∧ Dp h ≤ h := by
  have h1 := hl.log_L
  have h2 := hl.log_le
  have h3 := hl.big
  unfold Dp
  constructor <;> linarith [h1.1, h1.2.1, h1.2.2]

theorem Large.r_bounds : 100 ≤ rp h ∧ (rp h : ℝ) * log h ≤ h / 6 ∧ (rp h : ℝ) ≤ h / 6 := by
  have h1 := hl.one_le_log
  have h2 := hl.log_le
  have h3 := hl.pos
  have h4 : (rp h : ℝ) ≤ h / (6 * log h) := Nat.floor_le (by positivity)
  have h5 : (rp h : ℝ) * log h ≤ h / 6 := by
    have := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ log h)
    refine this.trans_eq ?_
    field_simp
  refine ⟨?_, h5, le_trans ?_ h5⟩
  · refine Nat.le_floor ?_
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1

theorem Large.T_le : (Tp h : ℝ) ≤ 3 * h := by
  have := hl.T_bounds.2
  have := hl.big
  linarith

theorem Large.T_lt_L : Tp h < Lp h ∧ 900 * h ^ 2 ≤ (Lp h : ℝ) - Tp h := by
  have h1 := hl.T_le
  have h2 := hl.L_bounds.1
  have h3 := hl.big
  have h4 : 900 * h ^ 2 ≤ (Lp h : ℝ) - Tp h := by nlinarith
  refine ⟨?_, h4⟩
  have : (Tp h : ℝ) < Lp h := by nlinarith
  exact_mod_cast this

theorem Large.r_le_T : rp h ≤ Tp h := by
  have : (rp h : ℝ) ≤ Tp h := by
    have := hl.r_bounds.2.2
    have := hl.T_bounds.1
    have := hl.pos
    linarith
  exact_mod_cast this

theorem Large.pow_le {k : ℕ} (hk : k ≤ 12) {C : ℝ} (hC : C ≤ 10 ^ 12) : C * h ^ k ≤ exp h := by
  refine le_trans ?_ hl.exp_ge
  have h1 : (1 : ℝ) ≤ h := le_trans (by norm_num) hl.big
  exact mul_le_mul hC (pow_le_pow_right₀ h1 hk) (by have := hl.pos; positivity) (by norm_num)

/-- The reserve is small: `TL ≤ 3003 h³`. -/
theorem Large.TL_le : (Tp h : ℝ) * Lp h ≤ 3003 * h ^ 3 := by
  have h1 := hl.T_le
  have h2 := hl.L_bounds.2
  have := hl.pos
  calc (Tp h : ℝ) * Lp h ≤ 3 * h * (1001 * h ^ 2) := by gcongr
    _ = 3003 * h ^ 3 := by ring

end Params

/-! ### Moving roots to stars -/

section Moves

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Res : Finset V} {L T t0 : ℕ}
  {β : Blocks V}

/-- A maximal collection of new stars, centred at old roots, with leaves in `unused`. -/
private theorem exists_moves (R U : Finset V) (L : ℕ) (G : SimpleGraph V) :
    ∃ (M : Finset V) (Λ : V → Finset V), M ⊆ R ∧
      (∀ u ∈ M, Λ u ⊆ U ∧ 2 * L ≤ (Λ u).card ∧ (∀ v ∈ Λ u, G.Adj u v) ∧
        (∀ v ∈ U \ M.biUnion Λ, ¬ G.Adj u v)) ∧
      (∀ u ∈ M, ∀ u' ∈ M, u ≠ u' → Disjoint (Λ u) (Λ u')) ∧
      (∀ u ∈ R, u ∉ M → ((U \ M.biUnion Λ).filter (G.Adj u)).card ≤ 2 * L) := by
  classical
  let good : Finset V → (V → Finset V) → Prop := fun M Λ =>
    (∀ u ∈ M, Λ u ⊆ U ∧ 2 * L ≤ (Λ u).card ∧ (∀ v ∈ Λ u, G.Adj u v) ∧
        (∀ v ∈ U \ M.biUnion Λ, ¬ G.Adj u v)) ∧
      (∀ u ∈ M, ∀ u' ∈ M, u ≠ u' → Disjoint (Λ u) (Λ u'))
  have hne : (R.powerset.filter fun M => ∃ Λ, good M Λ).Nonempty :=
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, fun _ => ∅, by simp [good]⟩⟩
  obtain ⟨M, hM, hmax⟩ := exists_max_image _ card hne
  rw [mem_filter, mem_powerset] at hM
  obtain ⟨hMR, Λ, h1, h2⟩ := hM
  refine ⟨M, Λ, hMR, h1, h2, fun u huR huM => ?_⟩
  by_contra hcon
  push Not at hcon
  let N := (U \ M.biUnion Λ).filter (G.Adj u)
  let Λ' := Function.update Λ u N
  have hΛ : ∀ x ∈ M, Λ' x = Λ x := fun x hx =>
    Function.update_of_ne (fun e : x = u => huM (e ▸ hx)) _ _
  have hbi : (insert u M).biUnion Λ' = N ∪ M.biUnion Λ := by
    rw [biUnion_insert]
    congr 1
    · simp [Λ']
    · exact biUnion_congr rfl hΛ
  have hpool : U \ (insert u M).biUnion Λ' ⊆ U \ M.biUnion Λ := by
    rw [hbi]; exact sdiff_subset_sdiff Subset.rfl subset_union_right
  have hNdisj : ∀ x ∈ M, Disjoint N (Λ x) := by
    intro x hx
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact (Finset.mem_sdiff.1 (mem_filter.1 hv).1).2 (mem_biUnion.2 ⟨x, hx, hv'⟩)
  have hgood : good (insert u M) Λ' := by
    constructor
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · have e : Λ' x = N := by simp [Λ']
        rw [e]
        refine ⟨(filter_subset _ _).trans sdiff_subset, hcon.le,
          fun v hv => (mem_filter.1 hv).2, fun v hv hadj => ?_⟩
        have hv' := hpool hv
        simp only [hbi, Finset.mem_sdiff, Finset.mem_union, not_or] at hv
        exact hv.2.1 (mem_filter.2 ⟨hv', hadj⟩)
      · rw [hΛ x hx]
        obtain ⟨a, b, c, d⟩ := h1 x hx
        exact ⟨a, b, c, fun v hv => d v (hpool hv)⟩
    · intro x hx y hy hxy
      rcases mem_insert.1 hx with ex | hx <;> rcases mem_insert.1 hy with ey | hy
      · exact absurd (ex.trans ey.symm) hxy
      · rw [hΛ y hy, ex]; simpa [Λ'] using hNdisj y hy
      · rw [hΛ x hx, ey]; simpa [Λ'] using (hNdisj x hx).symm
      · rw [hΛ x hx, hΛ y hy]; exact h2 x hx y hy hxy
  have := hmax (insert u M) (mem_filter.2
    ⟨mem_powerset.2 (insert_subset huR hMR), Λ', hgood⟩)
  rw [card_insert_of_notMem huM] at this
  omega

/-- Inequalities (5): after the moves every size up to `P ≥ total β` occurs, and the edges
from roots to unused vertices are controlled by `P - total β`. -/
theorem exists_after_moves (h : Valid G Res L T t0 β) {x : V} {Y : Finset V}
    (hRes : Res = insert x Y) (hY : T * L ≤ Y.card) (hxY : ∀ y ∈ Y, G.Adj x y) :
    ∃ P : ℕ, (∀ k ≤ P, HasBilevelSize G k) ∧ total β ≤ P ∧
      adjCount G (roots β) (unused Res β)
        ≤ (roots β).card * (2 * L + 2 * (P - total β)) := by
  classical
  obtain ⟨M, Λ, hMR, hM, hMd, hrest⟩ := exists_moves (roots β) (unused Res β) L G
  set U := unused Res β with hU
  set R := roots β with hR
  let A : (Finset V × Finset V) ⊕ V → Finset V := Sum.elim (fun b => b.1 \ M) (fun u => {u})
  let B : (Finset V × Finset V) ⊕ V → Finset V := Sum.elim Prod.snd Λ
  set P := ∑ i ∈ β.disjSum M, (A i).card * (B i).card with hP
  have hPsum : P = (∑ b ∈ β, (b.1 \ M).card * b.2.card) + ∑ u ∈ M, (Λ u).card := by
    rw [hP, sum_disjSum]
    simp [A, B]
  have hsub1 : ∀ b ∈ β, b.1 ⊆ R := fun b hb => subset_biUnion_of_mem Prod.fst hb
  have hUR : ∀ v ∈ U, v ∉ R ∧ v ∉ used β ∧ v ∉ Res := by
    intro v hv
    change v ∈ unused Res β at hv
    simp only [unused, Finset.mem_sdiff, Finset.mem_union, mem_univ, true_and, not_or] at hv
    exact ⟨hv.1.2, hv.2, hv.1.1⟩
  have hfill : ∀ k ≤ P, HasBilevelSize G k := by
    intro k hk
    refine hasBilevelSize_of_le_family G (β.disjSum M) A B {x} Y ?_ ?_ (by simp)
      (by simpa using hxY) ?_ (by simp) ?_ (hk.trans (Nat.le_add_right _ _))
    · rintro (b | u) hi a ha c hc
      · rw [inl_mem_disjSum] at hi
        exact h.adj b hi a (Finset.mem_sdiff.1 ha).1 c hc
      · rw [inr_mem_disjSum] at hi
        have : a = u := by simpa [A] using ha
        exact this ▸ (hM u hi).2.2.1 c hc
    · have hstar : ∀ b ∈ β, ∀ u ∈ M, Disjoint ((b.1 \ M) ∪ b.2) ({u} ∪ Λ u) := by
        intro b hb u hu
        rw [Finset.disjoint_left]
        intro v hv hv'
        rw [mem_union] at hv hv'
        rcases hv with hv | hv <;> rcases hv' with hv' | hv'
        · rw [mem_singleton] at hv'
          exact (Finset.mem_sdiff.1 hv).2 (hv' ▸ hu)
        · exact (hUR v ((hM u hu).1 hv')).1 (hsub1 b hb (Finset.mem_sdiff.1 hv).1)
        · rw [mem_singleton] at hv'
          exact Finset.disjoint_left.1 h.sep (hv' ▸ hMR hu) (mem_biUnion.2 ⟨b, hb, hv⟩)
        · exact (hUR v ((hM u hu).1 hv')).2.1 (mem_biUnion.2 ⟨b, hb, hv⟩)
      rintro (b | u) hi (c | u') hj hne
      · rw [inl_mem_disjSum] at hi hj
        have hbc : b ≠ c := fun e => hne (by rw [e])
        exact (h.pairwise_disjoint b hi c hj hbc).mono
          (union_subset_union sdiff_subset Subset.rfl)
          (union_subset_union sdiff_subset Subset.rfl)
      · rw [inl_mem_disjSum] at hi
        rw [inr_mem_disjSum] at hj
        exact hstar b hi u' hj
      · rw [inr_mem_disjSum] at hi
        rw [inl_mem_disjSum] at hj
        exact (hstar c hj u hi).symm
      · rw [inr_mem_disjSum] at hi hj
        have huu : u ≠ u' := fun e => hne (by rw [e])
        change Disjoint ({u} ∪ Λ u) ({u'} ∪ Λ u')
        rw [Finset.disjoint_left]
        intro v hv hv'
        rw [mem_union, mem_singleton] at hv hv'
        rcases hv with hv | hv <;> rcases hv' with hv' | hv'
        · exact huu (hv.symm.trans hv')
        · exact (hUR v ((hM u' hj).1 hv')).1 (hv ▸ hMR hi)
        · exact (hUR v ((hM u hi).1 hv)).1 (hv' ▸ hMR hj)
        · exact Finset.disjoint_left.1 (hMd u hi u' hj huu) hv hv'
    · rintro (b | u) hi
      · rw [inl_mem_disjSum] at hi
        rw [← insert_eq, ← hRes, disjoint_union_left]
        exact ⟨(h.res1 b hi).mono_left sdiff_subset, h.res2 b hi⟩
      · rw [inr_mem_disjSum] at hi
        rw [← insert_eq, ← hRes, Finset.disjoint_left]
        intro v hv hvr
        change v ∈ {u} ∪ Λ u at hv
        rw [mem_union, mem_singleton] at hv
        rcases hv with rfl | hv
        · obtain ⟨b, hb, hub⟩ := mem_biUnion.1 (hMR hi)
          exact Finset.disjoint_left.1 (h.res1 b hb) hub hvr
        · exact (hUR v ((hM u hi).1 hv)).2.2 hvr
    · rintro (b | u) hi
      · rw [inl_mem_disjSum] at hi
        refine Or.inl (le_trans (Nat.mul_le_mul
          ((card_le_card sdiff_subset).trans (h.high b hi)) (h.size b hi)) (by omega))
      · right
        simp [A]
  have hMsum : ∑ b ∈ β, (b.1 ∩ M).card ≤ M.card := by
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.2 fun _ _ => inter_subset_right)
    · intro b hb c hc hbc
      exact (h.disj b hb c hc hbc).1.mono inter_subset_left inter_subset_left
  have hB : total β ≤ (∑ b ∈ β, (b.1 \ M).card * b.2.card) + L * M.card := by
    calc total β ≤ ∑ b ∈ β, ((b.1 \ M).card * b.2.card + L * (b.1 ∩ M).card) := by
          refine sum_le_sum fun b hb => ?_
          rw [← card_sdiff_add_card_inter b.1 M, add_mul, mul_comm L]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (h.size b hb)) _
      _ = (∑ b ∈ β, (b.1 \ M).card * b.2.card) + L * ∑ b ∈ β, (b.1 ∩ M).card := by
          rw [sum_add_distrib, mul_sum]
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hMsum) _
  have hΛ : 2 * L * M.card ≤ ∑ u ∈ M, (Λ u).card := by
    have := card_nsmul_le_sum M (fun u => (Λ u).card) (2 * L) fun u hu => (hM u hu).2.1
    rw [smul_eq_mul, mul_comm] at this
    exact this
  have hΛ' : 2 * (L * M.card) ≤ ∑ u ∈ M, (Λ u).card := by rwa [← mul_assoc]
  have hBP : total β ≤ P := by omega
  have hsumΛ : ∑ u ∈ M, (Λ u).card ≤ 2 * (P - total β) := by omega
  refine ⟨P, hfill, hBP, ?_⟩
  have hpool : (M.biUnion Λ).card ≤ 2 * (P - total β) := card_biUnion_le.trans hsumΛ
  have hdeg : ∀ u ∈ R, (U.filter (G.Adj u)).card ≤ 2 * L + 2 * (P - total β) := by
    intro u hu
    have h1 : U.filter (G.Adj u) ⊆ (U \ M.biUnion Λ).filter (G.Adj u) ∪ M.biUnion Λ := by
      intro v hv
      rw [mem_filter] at hv
      rw [mem_union, mem_filter, Finset.mem_sdiff]
      by_cases hvm : v ∈ M.biUnion Λ
      · exact Or.inr hvm
      · exact Or.inl ⟨⟨hv.1, hvm⟩, hv.2⟩
    refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ hpool))
    by_cases huM : u ∈ M
    · have : (U \ M.biUnion Λ).filter (G.Adj u) = ∅ :=
        filter_eq_empty_iff.2 fun v hv => (hM u huM).2.2.2 v hv
      simp [this]
    · exact hrest u hu huM
  have := sum_le_card_nsmul R _ _ hdeg
  simpa [adjCount] using this

end Moves

/-! ### The density estimates -/

/-- The parenthesis in (6). -/
noncomputable def Phi (h : ℝ) (l : ℕ → ℝ) (i j : ℕ) : ℝ :=
  1 - ((j : ℝ) - i) / (6 * h) - (if (i : ℝ) ≤ h / 10 then 1 / 4 else 0)
    + (if (i : ℝ) ≤ h / 10 then 0 else 50 * (1 + l i) / h)

/-- The estimate (6) in the case `i < T`. -/
theorem exp_le_Phi {h : ℝ} (hl : Large h) {l : ℕ → ℝ} {i j : ℕ} (hri : rp h ≤ i)
    (hij : i ≤ j) (hjT : j ≤ Tp h) (hl0 : 0 ≤ l i) (hl5 : l i ≤ 5 * log h) :
    exp (-(Dp h - l i) / ((i : ℝ) + 1)) ≤ alpha * i * j / Dp h ^ 2 * Phi h l i j := by
  have h0 := hl.pos
  have hbig := hl.big
  have hlog := hl.log_le
  have hD := hl.D_bounds
  have hD0 : 0 < Dp h := by nlinarith [hD.1]
  have hi100 : (100 : ℝ) ≤ i := by exact_mod_cast hl.r_bounds.1.trans hri
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hj3 : (j : ℝ) ≤ 3 * h := le_trans (by exact_mod_cast hjT) hl.T_le
  have hjT' : (j : ℝ) ≤ 2 * h + 1 := le_trans (by exact_mod_cast hjT) hl.T_bounds.2
  have hα := alpha_pos
  by_cases hc : (i : ℝ) ≤ h / 10
  · have hPhi : 1 / 4 ≤ Phi h l i j := by
      have h1 : ((j : ℝ) - i) / (6 * h) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      unfold Phi
      rw [ite_eq_left hc, ite_eq_left hc]
      linarith
    have hDl : 0.9 * h + 9 ≤ Dp h - l i := by linarith [hD.1]
    have hDl0 : 0 < Dp h - l i := by linarith
    have hDD : Dp h ≤ 11 / 10 * (Dp h - l i) := by linarith [hD.1]
    have hz : 9 ≤ (Dp h - l i) / ((i : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h1 := exp_neg_le_nine hz
    rw [← neg_div] at h1
    refine h1.trans ?_
    have h2 : alpha * i * j / Dp h ^ 2 * (1 / 4) ≤ alpha * i * j / Dp h ^ 2 * Phi h l i j :=
      mul_le_mul_of_nonneg_left hPhi (by positivity)
    refine le_trans ?_ h2
    have h3 : 196 * exp (-9) ≤ exp (-2) := by
      have h4 : (196 : ℝ) ≤ exp 7 := by
        have h5 : (2.7 : ℝ) ^ 7 ≤ exp 1 ^ 7 := by
          gcongr; have := exp_one_gt_d9; linarith
        rw [← exp_nat_mul] at h5
        norm_num at h5 ⊢
        linarith
      have h6 : exp 7 * exp (-9) = exp (-2) := by rw [← exp_add]; norm_num
      rw [← h6]
      exact mul_le_mul_of_nonneg_right h4 (exp_pos _).le
    have h4 : ((i : ℝ) + 1) ^ 2 ≤ 2 * i * j := by
      have : ((i : ℝ) + 1) ^ 2 ≤ 2 * i * i := by nlinarith
      exact this.trans (mul_le_mul_of_nonneg_left hij' (by positivity))
    have h5 : Dp h ^ 2 ≤ 121 / 100 * (Dp h - l i) ^ 2 := by
      have := pow_le_pow_left₀ hD0.le hDD 2
      nlinarith
    have h6 : 81 * exp (-9) / ((Dp h - l i) / ((i : ℝ) + 1)) ^ 2
        = 81 * exp (-9) * ((i : ℝ) + 1) ^ 2 / (Dp h - l i) ^ 2 := by
      rw [div_pow, div_div_eq_mul_div]
    have h7 : alpha * i * j / Dp h ^ 2 * (1 / 4) = exp (-2) * (i * j) / Dp h ^ 2 := by
      unfold alpha; ring
    rw [h6, h7, div_le_div_iff₀ (by positivity) (by positivity)]
    have h8 : 81 * exp (-9) * ((i : ℝ) + 1) ^ 2 * Dp h ^ 2
        ≤ 81 * exp (-9) * (2 * i * j) * (121 / 100 * (Dp h - l i) ^ 2) := by gcongr
    refine h8.trans ?_
    have h9 : 196.02 * exp (-9) ≤ exp (-2) := by
      refine le_trans ?_ (le_of_eq rfl |>.trans (?_ : (197 : ℝ) * exp (-9) ≤ exp (-2)))
      · exact mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le
      · have h4 : (197 : ℝ) ≤ exp 7 := by
          have h5 : (2.7 : ℝ) ^ 7 ≤ exp 1 ^ 7 := by
            gcongr; have := exp_one_gt_d9; linarith
          rw [← exp_nat_mul] at h5
          norm_num at h5 ⊢
          linarith
        have h6 : exp 7 * exp (-9) = exp (-2) := by rw [← exp_add]; norm_num
        rw [← h6]
        exact mul_le_mul_of_nonneg_right h4 (exp_pos _).le
    have := mul_le_mul_of_nonneg_right h9
      (by positivity : (0 : ℝ) ≤ i * j * (Dp h - l i) ^ 2)
    nlinarith
  · push Not at hc
    have hPhi : Phi h l i j = 1 - ((j : ℝ) - i) / (6 * h) + 50 * (1 + l i) / h := by
      unfold Phi
      rw [ite_eq_right (not_le.2 hc), ite_eq_right (not_le.2 hc), sub_zero]
    set δ := ((j : ℝ) - i) / (3 * h) with hδ
    have hδ0 : 0 ≤ δ := div_nonneg (by linarith) (by positivity)
    have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
    have hx : l i / ((i : ℝ) + 1) ≤ 10 * l i / h := by
      rw [div_le_div_iff₀ (by positivity) h0]
      have := mul_le_mul_of_nonneg_left (by linarith : h ≤ 10 * ((i : ℝ) + 1)) hl0
      linarith
    have hx1 : 10 * l i / h ≤ 1 := by rw [div_le_one h0]; linarith
    have hexp : exp (l i / ((i : ℝ) + 1)) ≤ 1 + 20 * l i / h := by
      refine (exp_le_exp.2 hx).trans ?_
      have h1 := abs_exp_sub_one_le (x := 10 * l i / h)
        (by rw [abs_of_nonneg (by positivity)]; exact hx1)
      rw [abs_of_nonneg (by positivity : 0 ≤ 10 * l i / h)] at h1
      have h2 := (le_abs_self _).trans h1
      have h3 : 20 * l i / h = 2 * (10 * l i / h) := by ring
      linarith
    have hsq : (1 + 1 / (i : ℝ)) ^ 2 ≤ 1 + 30 / h := by
      have hi0 : (0 : ℝ) < i := by linarith
      have h1 : (1 + 1 / (i : ℝ)) ^ 2 ≤ 1 + 3 / i := by
        have h2 : 1 / (i : ℝ) ≤ 1 := by rw [div_le_one hi0]; linarith
        have h3 : 0 ≤ 1 / (i : ℝ) := by positivity
        have h4 : 3 / (i : ℝ) = 3 * (1 / i) := by ring
        nlinarith
      have h2 : 3 / (i : ℝ) ≤ 30 / h := by
        rw [div_le_div_iff₀ hi0 h0]; linarith
      linarith
    have hij3 : (i : ℝ) / j ≤ 1 - δ := by
      have hj0 : (0 : ℝ) < j := by linarith
      have h1 : δ ≤ ((j : ℝ) - i) / j := by
        rw [hδ]; exact div_le_div_of_nonneg_left (by linarith) hj0 hj3
      rw [sub_div, div_self hj0.ne'] at h1
      linarith
    have hprod : (i : ℝ) / j * (1 + 1 / (i : ℝ)) ^ 2 * exp (l i / ((i : ℝ) + 1))
        ≤ Phi h l i j := by
      have h1 : (i : ℝ) / j * (1 + 1 / (i : ℝ)) ^ 2 * exp (l i / ((i : ℝ) + 1))
          ≤ (1 - δ) * (1 + 30 / h) * (1 + 20 * l i / h) := by
        have h2 : 0 ≤ 1 - δ := by linarith
        refine mul_le_mul (mul_le_mul hij3 hsq (by positivity) h2) hexp (exp_pos _).le ?_
        positivity
      have h2 : 30 / h + 20 * l i / h + 30 / h * (20 * l i / h) ≤ 50 * (1 + l i) / h := by
        have h3 : 30 / h * (20 * l i / h) ≤ 20 * (1 + l i) / h := by
          have h4 : 30 / h ≤ 1 := by rw [div_le_one h0]; linarith
          have h5 : 20 * l i / h ≤ 20 * (1 + l i) / h :=
            div_le_div_of_nonneg_right (by linarith) h0.le
          exact (mul_le_of_le_one_left (by positivity) h4).trans h5
        have h6 : 30 / h + 20 * l i / h + 20 * (1 + l i) / h = (50 + 40 * l i) / h := by ring
        have h7 : (50 + 40 * l i) / h ≤ 50 * (1 + l i) / h :=
          div_le_div_of_nonneg_right (by linarith) h0.le
        linarith
      have h3 : ((j : ℝ) - i) / (6 * h) = δ / 2 := by rw [hδ]; ring
      rw [hPhi, h3]
      have h4 : (1 - δ) * (1 + 30 / h) * (1 + 20 * l i / h)
          = (1 - δ) * (1 + (30 / h + 20 * l i / h + 30 / h * (20 * l i / h))) := by ring
      have h5 : 0 ≤ 30 / h + 20 * l i / h + 30 / h * (20 * l i / h) := by positivity
      have h6 := mul_le_of_le_one_left h5 (by linarith : 1 - δ ≤ 1)
      nlinarith
    have hz : 0 < Dp h / ((i : ℝ) + 1) := by positivity
    have h1 := exp_neg_le_alpha_div hz
    have h2 : exp (-(Dp h - l i) / ((i : ℝ) + 1))
        = exp (-(Dp h / ((i : ℝ) + 1))) * exp (l i / ((i : ℝ) + 1)) := by
      rw [← exp_add]; congr 1; ring
    rw [h2]
    refine (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans ?_
    have h3 : alpha / (Dp h / ((i : ℝ) + 1)) ^ 2 * exp (l i / ((i : ℝ) + 1))
        = alpha * i * j / Dp h ^ 2 *
          ((i : ℝ) / j * (1 + 1 / (i : ℝ)) ^ 2 * exp (l i / ((i : ℝ) + 1))) := by
      have hi0 : (i : ℝ) ≠ 0 := by positivity
      have hj0 : (j : ℝ) ≠ 0 := by
        have : (0 : ℝ) < j := by linarith
        exact this.ne'
      field_simp
    rw [h3]
    exact mul_le_mul_of_nonneg_left hprod (by positivity)

end ErdosMoserBilevelSubgraphs
