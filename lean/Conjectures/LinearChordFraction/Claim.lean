import Conjectures.LinearChordFraction.Cut
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The deterministic estimate (the Claim of Section 2 of PROOF.md)

A graph is assembled from an independent set `Z` by attaching pieces `pc 0, pc 1, …`; piece `i`
is a bipartite graph `(pc i).G` on `(pc i).A ∪ (pc i).B` whose right side is matched into `Z` by
`(pc i).f`.  `Hg pc k` is the graph after the first `k` attachments.
-/

namespace LinearChordFraction

open Finset
open scoped Classical

noncomputable section

/-- One attached piece: left side `A`, right side `B`, internal graph `G`, matching `f : B → Z`. -/
structure Att where
  A : Finset ℕ
  B : Finset ℕ
  G : SimpleGraph ℕ
  f : ℕ → ℕ

/-- The defining relation of the graph after `k` attachments. -/
def Hrel (pc : ℕ → Att) (k : ℕ) (x y : ℕ) : Prop :=
  ∃ i < k, (pc i).G.Adj x y ∨ (x ∈ (pc i).B ∧ y = (pc i).f x)

/-- The graph after the first `k` attachments (the base set `Z` is independent). -/
def Hg (pc : ℕ → Att) (k : ℕ) : SimpleGraph ℕ := SimpleGraph.fromRel (Hrel pc k)

/-- Vertex set after `k` attachments. -/
def Vs (Z : Finset ℕ) (pc : ℕ → Att) (k : ℕ) : Finset ℕ :=
  Z ∪ (Finset.range k).biUnion (fun i => (pc i).A ∪ (pc i).B)

/-- The hypotheses 1–4 of the deterministic estimate, plus the structural facts of the
construction. -/
structure Struct (Z : Finset ℕ) (pc : ℕ → Att) (q r : ℕ) (τ C : ℝ) (K : ℕ) : Prop where
  fresh : ∀ i < q, Disjoint ((pc i).A ∪ (pc i).B) (Vs Z pc i)
  dAB : ∀ i < q, Disjoint (pc i).A (pc i).B
  Gedge : ∀ i < q, ∀ x y, (pc i).G.Adj x y →
    (x ∈ (pc i).A ∧ y ∈ (pc i).B) ∨ (x ∈ (pc i).B ∧ y ∈ (pc i).A)
  finj : ∀ i < q, Set.InjOn (pc i).f (pc i).B
  fZ : ∀ i < q, ∀ b ∈ (pc i).B, (pc i).f b ∈ Z
  degB : ∀ i < q, ∀ b ∈ (pc i).B, ((pc i).A.filter ((pc i).G.Adj b)).card ≤ r
  PPi : ∀ i < q, PP (pc i).G (τ / 2) C
  Apos : ∀ i < q, 1 ≤ (pc i).A.card
  Ahalf : ∀ i, i + 1 < q → 2 * (pc (i + 1)).A.card ≤ (pc i).A.card
  LSi : ∀ i < q, LS (Hg pc i) (K * (pc i).A.card) (τ / 2)
  Sepi : ∀ i < q, Sep (Hg pc i) ((pc i).B.image (pc i).f) K

lemma Hg_adj {pc : ℕ → Att} {k x y : ℕ} :
    (Hg pc k).Adj x y ↔ x ≠ y ∧ (Hrel pc k x y ∨ Hrel pc k y x) := by
  simp [Hg, SimpleGraph.fromRel_adj]

lemma Hg_mono (pc : ℕ → Att) {k k' : ℕ} (h : k ≤ k') : Hg pc k ≤ Hg pc k' := by
  intro x y hxy
  rw [Hg_adj] at hxy ⊢
  refine ⟨hxy.1, ?_⟩
  rcases hxy.2 with ⟨i, hi, hh⟩ | ⟨i, hi, hh⟩
  · exact Or.inl ⟨i, by omega, hh⟩
  · exact Or.inr ⟨i, by omega, hh⟩

lemma edge_src {pc : ℕ → Att} {k x y : ℕ} (h : (Hg pc k).Adj x y) :
    ∃ i < k, (pc i).G.Adj x y ∨ (x ∈ (pc i).B ∧ y = (pc i).f x) ∨
      (y ∈ (pc i).B ∧ x = (pc i).f y) := by
  rw [Hg_adj] at h
  rcases h.2 with ⟨i, hi, hh | hh⟩ | ⟨i, hi, hh | hh⟩
  · exact ⟨i, hi, Or.inl hh⟩
  · exact ⟨i, hi, Or.inr (Or.inl hh)⟩
  · exact ⟨i, hi, Or.inl hh.symm⟩
  · exact ⟨i, hi, Or.inr (Or.inr hh)⟩

lemma adj_of_src {pc : ℕ → Att} {k i x y : ℕ} (hi : i < k) (hxy : x ≠ y)
    (h : (pc i).G.Adj x y ∨ (x ∈ (pc i).B ∧ y = (pc i).f x)) : (Hg pc k).Adj x y := by
  rw [Hg_adj]
  exact ⟨hxy, Or.inl ⟨i, hi, h⟩⟩

lemma Hg_zero (pc : ℕ → Att) (x y : ℕ) : ¬ (Hg pc 0).Adj x y := by
  intro h
  obtain ⟨i, hi, _⟩ := edge_src h
  omega

lemma piece_sub_Vs (Z : Finset ℕ) (pc : ℕ → Att) {i k : ℕ} (h : i < k) :
    (pc i).A ∪ (pc i).B ⊆ Vs Z pc k := by
  intro v hv
  unfold Vs
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr h, hv⟩)

lemma Z_sub_Vs (Z : Finset ℕ) (pc : ℕ → Att) (k : ℕ) : Z ⊆ Vs Z pc k :=
  Finset.subset_union_left

namespace Struct

variable {Z : Finset ℕ} {pc : ℕ → Att} {q r : ℕ} {τ C : ℝ} {K : ℕ}

lemma disj_pieces (hS : Struct Z pc q r τ C K) {i j : ℕ} (hi : i < q) (hj : j < q) (hij : i ≠ j) :
    Disjoint ((pc i).A ∪ (pc i).B) ((pc j).A ∪ (pc j).B) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact (Finset.disjoint_of_subset_right (piece_sub_Vs Z pc h) (hS.fresh j hj)).symm
  · exact Finset.disjoint_of_subset_right (piece_sub_Vs Z pc h) (hS.fresh i hi)

lemma disj_Z (hS : Struct Z pc q r τ C K) {i : ℕ} (hi : i < q) :
    Disjoint ((pc i).A ∪ (pc i).B) Z :=
  Finset.disjoint_of_subset_right (Z_sub_Vs Z pc i) (hS.fresh i hi)

lemma G_mem (hS : Struct Z pc q r τ C K) {i x y : ℕ} (hi : i < q) (h : (pc i).G.Adj x y) :
    x ∈ (pc i).A ∪ (pc i).B ∧ y ∈ (pc i).A ∪ (pc i).B := by
  rcases hS.Gedge i hi x y h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_right _ h2⟩
  · exact ⟨Finset.mem_union_right _ h1, Finset.mem_union_left _ h2⟩

lemma same_piece (hS : Struct Z pc q r τ C K) {i j x : ℕ} (hi : i < q) (hj : j < q)
    (hx : x ∈ (pc i).A ∪ (pc i).B) (hx' : x ∈ (pc j).A ∪ (pc j).B) : i = j := by
  by_contra hne
  exact Finset.disjoint_left.mp (hS.disj_pieces hi hj hne) hx hx'

/-- Edges at a vertex of piece `i` come from piece `i`. -/
lemma adj_piece (hS : Struct Z pc q r τ C K) {k i x y : ℕ} (hk : k ≤ q) (hi : i < q)
    (hx : x ∈ (pc i).A ∪ (pc i).B) (h : (Hg pc k).Adj x y) :
    i < k ∧ ((pc i).G.Adj x y ∨ (x ∈ (pc i).B ∧ y = (pc i).f x)) := by
  obtain ⟨i', hi', hh⟩ := edge_src h
  have hi'q : i' < q := by omega
  rcases hh with hh | ⟨hb, hf⟩ | ⟨hb, hf⟩
  · have := hS.same_piece hi hi'q hx (hS.G_mem hi'q hh).1
    subst this; exact ⟨hi', Or.inl hh⟩
  · have := hS.same_piece hi hi'q hx (Finset.mem_union_right _ hb)
    subst this; exact ⟨hi', Or.inr ⟨hb, hf⟩⟩
  · have hxZ : x ∈ Z := hf ▸ hS.fZ i' hi'q y hb
    exact absurd hxZ (Finset.disjoint_left.mp (hS.disj_Z hi) hx)

lemma f_ne (hS : Struct Z pc q r τ C K) {i b : ℕ} (hi : i < q) (hb : b ∈ (pc i).B) :
    b ≠ (pc i).f b := by
  intro h
  have : b ∈ Z := h ▸ hS.fZ i hi b hb
  exact Finset.disjoint_left.mp (hS.disj_Z hi) (Finset.mem_union_right _ hb) this

/-- Geometric decay of the left sizes. -/
lemma sum_A_le (hS : Struct Z pc q r τ C K) :
    ∀ d s, s + d + 1 = q → ∑ i ∈ Finset.Ico s q, (pc i).A.card ≤ 2 * (pc s).A.card := by
  intro d
  induction d with
  | zero =>
    intro s hs
    have : Finset.Ico s q = {s} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [this, Finset.sum_singleton]; omega
  | succ d ih =>
    intro s hs
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have h1 := ih (s + 1) (by omega)
    have h2 := hS.Ahalf s (by omega)
    omega

lemma A_anti (hS : Struct Z pc q r τ C K) : ∀ d s, s + d < q → (pc (s + d)).A.card ≤ (pc s).A.card := by
  intro d
  induction d with
  | zero => intro s _; simp
  | succ d ih =>
    intro s hs
    have h1 := ih s (by omega)
    have h2 := hS.Ahalf (s + d) (by omega)
    rw [show s + (d + 1) = s + d + 1 by omega]
    omega

end Struct

/-- **The deterministic estimate.** -/
theorem claim {Z : Finset ℕ} {pc : ℕ → Att} {q r : ℕ} {τ C : ℝ} {K : ℕ}
    (hS : Struct Z pc q r τ C K) (hτ : 0 < τ) (hC : 0 ≤ C) (hr : 1 ≤ r)
    (hK : 100 * (C + r + 1) ≤ K * τ) : PP (Hg pc q) τ (10 * (C + r + 1)) := by
  intro W F hF
  set n := W.card with hn
  -- the critical index
  have hex : ∃ s, s = q ∨ K * (pc s).A.card < n := ⟨q, Or.inl rfl⟩
  set s := Nat.find hex with hsdef
  have hs_spec : s = q ∨ K * (pc s).A.card < n := Nat.find_spec hex
  have hs_min : ∀ i < s, i ≠ q ∧ n ≤ K * (pc i).A.card := by
    intro i hi
    have := Nat.find_min hex hi
    push Not at this
    exact ⟨this.1, this.2⟩
  have hsq : s ≤ q := Nat.find_min' hex (Or.inl rfl)
  set TA := (Finset.Ico s q).biUnion (fun i => (pc i).A) with hTA
  set TB := (Finset.Ico s q).biUnion (fun i => (pc i).B) with hTB
  have memTA : ∀ a ∈ TA, ∃ i, s ≤ i ∧ i < q ∧ a ∈ (pc i).A := by
    intro a ha
    obtain ⟨i, hi, ha⟩ := Finset.mem_biUnion.mp ha
    exact ⟨i, (Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2, ha⟩
  have memTB : ∀ b ∈ TB, ∃ i, s ≤ i ∧ i < q ∧ b ∈ (pc i).B := by
    intro b hb
    obtain ⟨i, hi, hb⟩ := Finset.mem_biUnion.mp hb
    exact ⟨i, (Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2, hb⟩
  have subTA : ∀ i, s ≤ i → i < q → (pc i).A ⊆ TA := fun i h1 h2 a ha =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_Ico.mpr ⟨h1, h2⟩, ha⟩
  have subTB : ∀ i, s ≤ i → i < q → (pc i).B ⊆ TB := fun i h1 h2 b hb =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_Ico.mpr ⟨h1, h2⟩, hb⟩
  have hTAB : Disjoint TA TB := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨i, _, hi, hai⟩ := memTA a ha
    obtain ⟨j, _, hj, hbj⟩ := memTB a hb
    have := hS.same_piece hi hj (Finset.mem_union_left _ hai) (Finset.mem_union_right _ hbj)
    subst this
    exact Finset.disjoint_left.mp (hS.dAB i hi) hai hbj
  -- the four tail conditions
  have t1 : ∀ x y, (Hg pc q).Adj x y → x ∉ TA ∪ TB → y ∉ TA ∪ TB → (Hg pc s).Adj x y := by
    intro x y hxy hx hy
    obtain ⟨i, hi, hh⟩ := edge_src hxy
    by_cases his : i < s
    · rw [Hg_adj] at hxy ⊢
      refine ⟨hxy.1, ?_⟩
      rcases hh with hh | hh | hh
      · exact Or.inl ⟨i, his, Or.inl hh⟩
      · exact Or.inl ⟨i, his, Or.inr hh⟩
      · exact Or.inr ⟨i, his, Or.inr hh⟩
    · exfalso
      have hsi : s ≤ i := by omega
      rcases hh with hh | ⟨hb, _⟩ | ⟨hb, _⟩
      · rcases hS.Gedge i hi x y hh with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hx (Finset.mem_union_left _ (subTA i hsi hi h1))
        · exact hx (Finset.mem_union_right _ (subTB i hsi hi h1))
      · exact hx (Finset.mem_union_right _ (subTB i hsi hi hb))
      · exact hy (Finset.mem_union_right _ (subTB i hsi hi hb))
  have t2 : ∀ b ∈ TB, ∃ z, ∀ y, (Hg pc q).Adj b y → y ∈ TA ∨ y = z := by
    intro b hb
    obtain ⟨i, hsi, hi, hbi⟩ := memTB b hb
    refine ⟨(pc i).f b, fun y hy => ?_⟩
    obtain ⟨_, hh⟩ := hS.adj_piece le_rfl hi (Finset.mem_union_right _ hbi) hy
    rcases hh with hh | ⟨_, hh⟩
    · rcases hS.Gedge i hi b y hh with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd hbi (Finset.disjoint_left.mp (hS.dAB i hi) h1)
      · exact Or.inl (subTA i hsi hi h2)
    · exact Or.inr hh
  have t3 : ∀ b ∈ TB, ∀ S, dg (Hg pc q) S b ≤ r + 1 := by
    intro b hb S
    obtain ⟨i, _, hi, hbi⟩ := memTB b hb
    unfold dg
    have hsub : S.filter ((Hg pc q).Adj b) ⊆
        ((pc i).A.filter ((pc i).G.Adj b)) ∪ {(pc i).f b} := by
      intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      obtain ⟨_, hh⟩ := hS.adj_piece le_rfl hi (Finset.mem_union_right _ hbi) hy'
      rcases hh with hh | ⟨_, hh⟩
      · rcases hS.Gedge i hi b y hh with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd hbi (Finset.disjoint_left.mp (hS.dAB i hi) h1)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h2, hh⟩)
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hh)
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ r + 1 := by rw [Finset.card_singleton]; have := hS.degB i hi b hbi; omega
  have t4 : ∀ a ∈ TA, ∀ y, (Hg pc q).Adj a y → y ∈ TB := by
    intro a ha y hy
    obtain ⟨i, hsi, hi, hai⟩ := memTA a ha
    obtain ⟨_, hh⟩ := hS.adj_piece le_rfl hi (Finset.mem_union_left _ hai) hy
    rcases hh with hh | ⟨hb, _⟩
    · rcases hS.Gedge i hi a y hh with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact subTB i hsi hi h2
      · exact absurd h1 (Finset.disjoint_left.mp (hS.dAB i hi) hai)
    · exact absurd hb (Finset.disjoint_left.mp (hS.dAB i hi) hai)
  -- constants
  set ρ := K / 2 with hρ
  set c1 : ℝ := 3 * (C + 1) with hc1
  set c2 : ℝ := (4 * C + 6) / ((ρ : ℝ) + 1) with hc2
  have hρpos : (0 : ℝ) < (ρ : ℝ) + 1 := by positivity
  have hc1n : 0 ≤ c1 := by rw [hc1]; linarith
  have hc2n : 0 ≤ c2 := by rw [hc2]; apply div_nonneg <;> linarith
  -- the bound for the graph up to the critical piece
  have hX : ∀ W' F', LinForest (Hg pc s) W' F' → W' ⊆ W →
      (ep (Hg pc s) W' : ℝ) ≤ 2 * (1 + τ / 2) * W'.card + c1 * (2 * W'.card - ep F' W') +
        c2 * W'.card := by
    intro W' F' hF' hW'
    have hP0 : (0 : ℝ) ≤ 2 * W'.card - ep F' W' := by
      have : (ep F' W' : ℝ) ≤ 2 * W'.card := by exact_mod_cast hF'.ep_le
      linarith
    have hn0 : (0 : ℝ) ≤ W'.card := Nat.cast_nonneg _
    rcases Nat.eq_zero_or_pos s with hs0 | hs0
    · have : ep (Hg pc s) W' = 0 := by
        rw [hs0]; unfold ep
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _; exact Hg_zero pc _ _
      rw [this, Nat.cast_zero]
      have : 0 ≤ c1 * (2 * W'.card - ep F' W') := mul_nonneg hc1n hP0
      have : 0 ≤ c2 * W'.card := mul_nonneg hc2n hn0
      nlinarith
    · set j := s - 1 with hj
      have hjs : j < s := by omega
      have hjq : j < q := by omega
      have hsj : s = j + 1 := by omega
      have hVG := hS.disj_Z hjq
      have key := cut_bound (X := Hg pc s) (Hp := Hg pc j) (G := (pc j).G)
        (VG := (pc j).A ∪ (pc j).B) (Bj := (pc j).B) (f := (pc j).f) (τ' := τ / 2) (C := C)
        (N0 := (K * (pc j).A.card : ℕ)) (K := K) (ρ := ρ)
        (by -- c1
          intro x y hxy hx hy
          obtain ⟨i, hi, hh⟩ := edge_src hxy
          have hij : i ≠ j := by
            rintro rfl
            rcases hh with hh | ⟨hb, _⟩ | ⟨hb, _⟩
            · exact hx (hS.G_mem hjq hh).1
            · exact hx (Finset.mem_union_right _ hb)
            · exact hy (Finset.mem_union_right _ hb)
          have hij' : i < j := by omega
          rw [Hg_adj] at hxy ⊢
          refine ⟨hxy.1, ?_⟩
          rcases hh with hh | hh | hh
          · exact Or.inl ⟨i, hij', Or.inl hh⟩
          · exact Or.inl ⟨i, hij', Or.inr hh⟩
          · exact Or.inr ⟨i, hij', Or.inr hh⟩)
        (by -- c2
          intro x y hxy hx hy
          obtain ⟨_, hh⟩ := hS.adj_piece hsq hjq hx hxy
          rcases hh with hh | ⟨hb, hh⟩
          · exact hh
          · exfalso
            have : y ∈ Z := by rw [hh]; exact hS.fZ j hjq x hb
            exact Finset.disjoint_left.mp hVG hy this)
        (by -- c3
          intro x y hxy hx hy
          obtain ⟨_, hh⟩ := hS.adj_piece hsq hjq hy hxy.symm
          rcases hh with hh | hh
          · exact absurd (hS.G_mem hjq hh).2 hx
          · exact hh)
        (hS.finj j hjq)
        (by -- local sparsity of the prefix
          intro U hU
          exact (hS.LSi j hjq).le U (by push_cast at hU ⊢; exact hU))
        (hS.PPi j hjq) hC (hS.Sepi j hjq) (by omega) hF'
        (by
          have h1 : W'.card ≤ n := Finset.card_le_card hW'
          have h2 := (hs_min j hjs).2
          push_cast
          exact_mod_cast le_trans h1 h2)
      have hfin : ((ρ : ℝ) + 1) * ep (Hg pc s) W' ≤ ((ρ : ℝ) + 1) *
          (2 * (1 + τ / 2) * W'.card + c1 * (2 * W'.card - ep F' W') + c2 * W'.card) := by
        have e1 : ((ρ : ℝ) + 1) * c2 = 4 * C + 6 := by
          rw [hc2]; exact mul_div_cancel₀ _ hρpos.ne'
        have : ((ρ : ℝ) + 1) * (c2 * W'.card) = (4 * C + 6) * W'.card := by
          rw [← mul_assoc, e1]
        nlinarith
      exact le_of_mul_le_mul_left hfin hρpos
  -- apply the tail step
  obtain ⟨hmain, hTB⟩ := tail_bound (r := r) hTAB t1 t2 t3 t4 hX hc1n hc2n (by linarith) hF
  -- size of the tail
  have hKa : K * (W ∩ TA).card ≤ 2 * n := by
    rcases hs_spec with hsq' | hsn
    · have : TA = ∅ := by
        rw [hTA, hsq', Finset.Ico_self, Finset.biUnion_empty]
      rw [this, Finset.inter_empty, Finset.card_empty]; omega
    · rcases Nat.lt_or_ge s q with hlt | hge
      · have h1 : (W ∩ TA).card ≤ TA.card := Finset.card_le_card Finset.inter_subset_right
        have h2 : TA.card ≤ ∑ i ∈ Finset.Ico s q, (pc i).A.card := Finset.card_biUnion_le
        have h3 := hS.sum_A_le (q - s - 1) s (by omega)
        calc K * (W ∩ TA).card ≤ K * (2 * (pc s).A.card) := by
              apply Nat.mul_le_mul_left; omega
          _ = 2 * (K * (pc s).A.card) := by ring
          _ ≤ 2 * n := by omega
      · have : TA = ∅ := by
          rw [hTA, Finset.Ico_eq_empty_of_le hge, Finset.biUnion_empty]
        rw [this, Finset.inter_empty, Finset.card_empty]; omega
  -- final arithmetic
  set a : ℝ := ((W ∩ TA).card : ℝ) with ha
  set b : ℝ := ((W ∩ TB).card : ℝ) with hb
  set P : ℝ := 2 * (W.card : ℝ) - ep F W with hP
  have hKa' : (K : ℝ) * a ≤ 2 * n := by rw [ha]; exact_mod_cast hKa
  have hTB' : b ≤ 2 * a + P := by
    have : ((W ∩ TB).card : ℝ) + ep F W ≤ 2 * (W ∩ TA).card + 2 * W.card := by
      exact_mod_cast hTB
    rw [hb, ha, hP]; linarith
  have hP0 : 0 ≤ P := by
    have : (ep F W : ℝ) ≤ 2 * W.card := by exact_mod_cast hF.ep_le
    rw [hP]; linarith
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) < K := by
    have : (0 : ℝ) < 100 * (C + r + 1) := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    by_contra h
    push Not at h
    have : (K : ℝ) * τ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hτ.le
    linarith
  have hKc2 : (K : ℝ) * c2 ≤ 2 * (4 * C + 6) := by
    rw [hc2, mul_div_assoc']
    rw [div_le_iff₀ hρpos]
    have : (K : ℝ) ≤ 2 * ((ρ : ℝ) + 1) := by
      have : K ≤ 2 * (ρ + 1) := by omega
      exact_mod_cast this
    nlinarith
  have hbound : (ep (Hg pc q) W : ℝ) ≤ 2 * (1 + τ / 2) * n + c1 * (P + 2 * (a + b)) +
      c2 * n + 2 * (r + 1) * b := by
    rw [hP, ha, hb]; exact hmain
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  -- multiply by K
  have step1 : c1 * (P + 2 * (a + b)) + 2 * (r + 1) * b ≤
      (9 * (C + 1) + 2 * (r + 1)) * P + (18 * (C + 1) + 4 * (r + 1)) * a := by
    have e1 : c1 * b ≤ c1 * (2 * a + P) := mul_le_mul_of_nonneg_left hTB' hc1n
    have e2 : (r + 1) * b ≤ (r + 1) * (2 * a + P) := mul_le_mul_of_nonneg_left hTB' (by linarith)
    rw [hc1] at e1 ⊢
    nlinarith
  have step2 : (K : ℝ) * ((18 * (C + 1) + 4 * (r + 1)) * a) ≤ (18 * (C + 1) + 4 * (r + 1)) * (2 * n) := by
    have := mul_le_mul_of_nonneg_left hKa' (by linarith : (0 : ℝ) ≤ 18 * (C + 1) + 4 * (r + 1))
    nlinarith
  have step3 : (K : ℝ) * (c2 * n) ≤ 2 * (4 * C + 6) * n := by
    have := mul_le_mul_of_nonneg_right hKc2 hn0
    nlinarith
  have step4 : (9 * (C + 1) + 2 * (r + 1)) * P ≤ 10 * (C + r + 1) * P := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    apply mul_le_mul_of_nonneg_right _ hP0; linarith
  have step5 : (K : ℝ) * (ep (Hg pc q) W) ≤ K * (2 * (1 + τ) * n + 10 * (C + r + 1) * P) := by
    have h1 := mul_le_mul_of_nonneg_left hbound hK0.le
    have h2 := mul_le_mul_of_nonneg_left step1 hK0.le
    have h3 := mul_le_mul_of_nonneg_left step4 hK0.le
    have h4 : (K : ℝ) * τ * n ≥ 100 * (C + r + 1) * n := mul_le_mul_of_nonneg_right hK hn0
    have h5 : (44 * C + 8 * r + 56) * (n : ℝ) ≤ 100 * (C + r + 1) * n := by
      apply mul_le_mul_of_nonneg_right _ hn0; linarith
    linarith
  rw [hP] at step5
  exact le_of_mul_le_mul_left step5 hK0

end

end LinearChordFraction
