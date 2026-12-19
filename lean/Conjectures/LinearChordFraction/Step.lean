import Conjectures.LinearChordFraction.Node

/-!
# The induction on `r` (Section 3 of PROOF.md, "Completion of the induction")
-/

namespace LinearChordFraction

open Finset
open scoped Classical

noncomputable section

section assemble

variable {r : ℕ} {τ C : ℝ} {K : ℕ} {c : Cst} {Z : Finset ℕ} {m : ℕ} {pc : ℕ → Att} {q : ℕ}

/-- Left side of the assembled graph. -/
def Aall (Z : Finset ℕ) (pc : ℕ → Att) (q : ℕ) : Finset ℕ :=
  Z ∪ (Finset.range q).biUnion (fun i => (pc i).A)

/-- Right sides of all pieces. -/
def Ball (pc : ℕ → Att) (q : ℕ) : Finset ℕ := (Finset.range q).biUnion (fun i => (pc i).B)

lemma B_not_Aall (hI : Inv r τ C K c Z m pc q) {i b : ℕ} (hi : i < q) (hb : b ∈ (pc i).B) :
    b ∉ Aall Z pc q := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact Finset.disjoint_left.mp (hI.st.disj_Z hi) (Finset.mem_union_right _ hb) h
  · obtain ⟨j, hj, hbj⟩ := Finset.mem_biUnion.mp h
    rw [Finset.mem_range] at hj
    by_cases hij : i = j
    · subst hij
      exact Finset.disjoint_left.mp (hI.st.dAB i hi) hbj hb
    · exact Finset.disjoint_left.mp (hI.st.disj_pieces hi hj hij) (Finset.mem_union_right _ hb)
        (Finset.mem_union_left _ hbj)

lemma card_Ball (hI : Inv r τ C K c Z m pc q) :
    (Ball pc q).card = ∑ i ∈ Finset.range q, (pc i).B.card := by
  unfold Ball
  rw [Finset.card_biUnion]
  intro i hi j hj hij
  exact Finset.disjoint_of_subset_left Finset.subset_union_right
    (Finset.disjoint_of_subset_right Finset.subset_union_right
      (hI.st.disj_pieces (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij))

lemma card_Aall_le (hI : Inv r τ C K c Z m pc q) (hZ : Z.card = m) :
    2 * (Aall Z pc q).card ≤ 3 * m := by
  have h1 : (Aall Z pc q).card ≤ m + ∑ i ∈ Finset.range q, (pc i).A.card := by
    unfold Aall
    rw [← hZ]
    exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _)
  rcases Nat.eq_zero_or_pos q with h0 | hq
  · subst h0; simp at h1; omega
  · have h2 := hI.st.sum_A_le (q - 1) 0 (by omega)
    have h3 := hI.Asmall 0 hq
    rw [Finset.range_eq_Ico] at h1
    omega

/-- Right vertices have degree `r + 1` into the left side. -/
lemma deg_assembled (hI : Inv r τ C K c Z m pc q) (V : Finset ℕ) (hV : Aall Z pc q ⊆ V)
    {i b : ℕ} (hi : i < q) (hb : b ∈ (pc i).B) (hbV : b ∈ V) :
    ((Aall Z pc q).filter ((ind (Hg pc q) V).Adj b)).card = r + 1 := by
  have hS := hI.st
  have hbAB : b ∈ (pc i).A ∪ (pc i).B := Finset.mem_union_right _ hb
  have hfZ : (pc i).f b ∈ Z := hS.fZ i hi b hb
  have e : (Aall Z pc q).filter ((ind (Hg pc q) V).Adj b) =
      insert ((pc i).f b) ((pc i).A.filter ((pc i).G.Adj b)) := by
    ext a
    simp only [Finset.mem_filter, ind_adj, Finset.mem_insert]
    constructor
    · rintro ⟨ha, hadj, _, _⟩
      obtain ⟨_, hh⟩ := hS.adj_piece le_rfl hi hbAB hadj
      rcases hh with hh | ⟨_, rfl⟩
      · right
        refine ⟨?_, hh⟩
        rcases hS.Gedge i hi b a hh with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd hb (Finset.disjoint_left.mp (hS.dAB i hi) h1)
        · exact h2
      · left; rfl
    · rintro (rfl | ⟨ha, hh⟩)
      · refine ⟨Finset.mem_union_left _ hfZ, adj_of_src hi (hS.f_ne hi hb) (Or.inr ⟨hb, rfl⟩), hbV,
          hV (Finset.mem_union_left _ hfZ)⟩
      · have haA : a ∈ Aall Z pc q :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, ha⟩)
        exact ⟨haA, adj_of_src hi hh.ne (Or.inl hh), hbV, hV haA⟩
  rw [e, Finset.card_insert_of_notMem, hI.degEq i hi b hb]
  intro h
  have := (Finset.mem_filter.mp h).1
  exact Finset.disjoint_left.mp (hS.disj_Z hi) (Finset.mem_union_left _ this) hfZ

end assemble

/-- The constants `C_r` (`Cc n` is the constant for `r = n + 1`). -/
def Cc : ℕ → ℝ
  | 0 => 1
  | n + 1 => 10 * (Cc n + (n + 1 : ℕ) + 1)

lemma Cc_nonneg : ∀ n, 0 ≤ Cc n
  | 0 => by simp [Cc]
  | n + 1 => by simp only [Cc]; have := Cc_nonneg n; positivity

/-- The empty attachment sequence. -/
def pc0 : ℕ → Att := fun _ => ⟨∅, ∅, ⊥, id⟩

lemma inv_start (r : ℕ) (τ C : ℝ) (K : ℕ) (Z : Finset ℕ) (m : ℕ) (hZ : Z.card = m) :
    Inv r τ C K ⟨0, 1, 1 / 2, 0, 1⟩ Z m pc0 0 := by
  have hno : ∀ x y, ¬ (Hg pc0 0).Adj x y := Hg_zero pc0
  refine ⟨⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _),
    fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _),
    fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _),
    fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _),
    fun i hi => absurd hi (by omega), fun i hi => absurd hi (Nat.not_lt_zero _),
    fun i hi => absurd hi (Nat.not_lt_zero _)⟩,
    fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _),
    fun i hi => absurd hi (Nat.not_lt_zero _), ?_, ?_, fun i hi => absurd hi (by omega), ?_⟩
  · intro v
    have : nb (Hg pc0 0) (Vs Z pc0 0) v = ∅ := by
      ext u; simp [nb, hno v u]
    rw [this]; simp
  · intro W hW _
    have : ep (Hg pc0 0) W = 0 := by
      unfold ep
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _; exact hno _ _
    rw [this]
    have : (1 : ℝ) ≤ W.card := by exact_mod_cast Finset.card_pos.mpr hW
    simp only [Nat.cast_zero]
    linarith
  · show (Vs Z pc0 0).card ≤ 1 * m
    simp [Vs, hZ]

/-- **The inductive step** `r → r + 1`. -/
theorem ind_step {r : ℕ} {C : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C) (IH : IndStmt r C) :
    IndStmt (r + 1) (10 * (C + r + 1)) := by
  intro R τ η hR hτ hη
  set K : ℕ := ⌈100 * (C + r + 1) / τ⌉₊ with hKdef
  have hK : 100 * (C + r + 1) ≤ K * τ := by
    have := Nat.le_ceil (100 * (C + r + 1) / τ)
    rw [div_le_iff₀ hτ] at this
    exact this
  set σm := min η (τ / 2) with hσm
  have hσmpos : 0 < σm := lt_min hη (by linarith)
  have hc0 : Valid σm ⟨0, 1, 1 / 2, 0, 1⟩ :=
    ⟨by norm_num, by norm_num, le_rfl, le_rfl, hσmpos⟩
  obtain ⟨cF, hcF, M0r, hMr⟩ := rounds (K := K) IH hτ hη ⟨0, 1, 1 / 2, 0, 1⟩ hc0 (1 / 2)
    (by norm_num) (4 * R + 2)
  obtain ⟨hγF, -, -, hσF0, hσF⟩ := hcF
  refine ⟨max cF.D (4 * R), cF.γ / (4 * R), by positivity, 2 * R * (M0r + 2 * R + 1), ?_⟩
  intro M hM o
  set m := M / (2 * R) with hm
  have hR2 : 0 < 2 * R := by omega
  have hmM : 2 * R * m ≤ M := Nat.mul_div_le M (2 * R)
  have hMm : M < 2 * R * (m + 1) := Nat.lt_mul_div_succ M hR2
  have hmbig : M0r + 2 * R + 1 ≤ m := by
    rw [hm]
    exact (Nat.le_div_iff_mul_le hR2).mpr (by linarith)
  set Z := Finset.Ico o (o + m) with hZdef
  have hZ : Z.card = m := by simp [hZdef]
  obtain ⟨pc, q, -, -, hI, hcov⟩ :=
    hMr m (by omega) Z pc0 0 hZ (inv_start r τ C K Z m hZ)
  -- enough right vertices
  have hBall : M ≤ (Ball pc q).card := by
    rw [card_Ball hI]
    have h1 : ((4 * R + 2 : ℕ) : ℝ) * m ≤ ∑ i ∈ Finset.Ico 0 q, ((pc i).B.card : ℝ) +
        ((4 * R + 2 : ℕ) : ℝ) * (1 / 2) * m := hcov
    have h2 : ((2 * R + 1 : ℕ) : ℝ) * m ≤ ∑ i ∈ Finset.range q, ((pc i).B.card : ℝ) := by
      rw [Finset.range_eq_Ico]; push_cast at h1 ⊢; linarith
    have h3 : (2 * R + 1) * m ≤ ∑ i ∈ Finset.range q, (pc i).B.card := by exact_mod_cast h2
    nlinarith
  obtain ⟨B2, hB2sub, hB2c⟩ := Finset.exists_subset_card_eq hBall
  set A := Aall Z pc q with hA
  set G := ind (Hg pc q) (A ∪ B2) with hG
  have hZA : Z ⊆ A := Finset.subset_union_left
  have hm1 : 1 ≤ m := by omega
  have hAm : m ≤ A.card := hZ ▸ Finset.card_le_card hZA
  have hB2piece : ∀ b ∈ B2, ∃ i < q, b ∈ (pc i).B := by
    intro b hb
    obtain ⟨i, hi, hbi⟩ := Finset.mem_biUnion.mp (hB2sub hb)
    exact ⟨i, Finset.mem_range.mp hi, hbi⟩
  have hdisj : Disjoint A B2 := by
    rw [Finset.disjoint_right]
    intro b hb
    obtain ⟨i, hi, hbi⟩ := hB2piece b hb
    exact B_not_Aall hI hi hbi
  refine ⟨A, B2, G, ?_, hdisj, hB2c, ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- offsets
    intro x hx
    have hoZ : o ∈ Z := by simp [hZdef]; omega
    have hpiece : ∀ i < q, x ∈ (pc i).A ∪ (pc i).B → o ≤ x := fun i hi hx' =>
      (hI.lower i hi x hx' o hoZ).le
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · simp only [hZdef, Finset.mem_Ico] at hx; omega
      · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
        exact hpiece i (Finset.mem_range.mp hi) (Finset.mem_union_left _ hxi)
    · obtain ⟨i, hi, hxi⟩ := hB2piece x hx
      exact hpiece i hi (Finset.mem_union_right _ hxi)
  · -- ratio
    have := card_Aall_le hI hZ
    nlinarith
  · -- `M ≤ Δ |A|`
    calc M ≤ 2 * R * (m + 1) := hMm.le
      _ ≤ 4 * R * m := by nlinarith
      _ ≤ max cF.D (4 * R) * A.card := Nat.mul_le_mul (le_max_right _ _) hAm
  · -- bipartite
    intro x y hxy
    obtain ⟨hadj, hx, hy⟩ := hxy
    have hS := hI.st
    obtain ⟨i, hi, hh⟩ := edge_src hadj
    have hAi : ∀ a ∈ (pc i).A, a ∈ A := fun a ha =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, ha⟩)
    have hBi : ∀ b ∈ (pc i).B, b ∈ A ∪ B2 → b ∈ B2 := fun b hb hb' =>
      (Finset.mem_union.mp hb').resolve_left (B_not_Aall hI hi hb)
    rcases hh with hh | ⟨hb, rfl⟩ | ⟨hb, rfl⟩
    · rcases hS.Gedge i hi x y hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hAi x h1, hBi y h2 hy⟩
      · exact Or.inr ⟨hBi x h1 hx, hAi y h2⟩
    · exact Or.inr ⟨hBi x hb hx, hZA (hS.fZ i hi x hb)⟩
    · exact Or.inl ⟨hZA (hS.fZ i hi y hb), hBi y hb hy⟩
  · -- degrees
    intro b hb
    obtain ⟨i, hi, hbi⟩ := hB2piece b hb
    exact deg_assembled hI (A ∪ B2) Finset.subset_union_left hi hbi (Finset.mem_union_right _ hb)
  · -- maximum degree
    intro v
    refine le_trans (Finset.card_le_card ?_) (le_trans (hI.maxdeg v) (le_max_left _ _))
    intro u hu
    simp only [nb, Finset.mem_filter, hG, ind_adj] at hu ⊢
    exact ⟨(hI.hg_in hu.2.1).2, hu.2.1⟩
  · -- local sparsity
    apply (hI.ls.subgraph (ind_le _ _)).mono _ (le_trans hσF.le (min_le_left _ _))
    have hM4 : (M : ℝ) ≤ 4 * R * m := by
      have : M ≤ 4 * R * m := by nlinarith
      exact_mod_cast this
    have hRpos : (0 : ℝ) < 4 * R := by positivity
    calc cF.γ / (4 * R) * M ≤ cF.γ / (4 * R) * (4 * R * m) :=
          mul_le_mul_of_nonneg_left hM4 (by positivity)
      _ = cF.γ * m := by field_simp
  · -- path covers
    exact (claim hI.st hτ hC hr hK).subgraph (ind_le _ _)

end

end LinearChordFraction
