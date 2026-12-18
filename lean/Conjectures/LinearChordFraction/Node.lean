import Conjectures.LinearChordFraction.Attach

/-!
# One round of attachments (Section 3 of PROOF.md, "One round")

A recursive partition of depth `K`: at every inner node the current set is coloured so that each
colour class is `K`-separated in the current graph; the children are processed in order and a leaf
performs one attachment.  Separation at depth `j` is maintained by `sep_extend`.
-/

namespace LinearChordFraction

open Finset
open scoped Classical

noncomputable section

/-- The output of processing a node with set `S`: an extension of the attachment sequence whose
new pieces are attached inside `S` and whose new right sides cover `S` up to `ε m`. -/
def Out (r : ℕ) (τ C : ℝ) (K : ℕ) (c' : Cst) (Z : Finset ℕ) (m : ℕ) (pc : ℕ → Att) (q : ℕ)
    (S : Finset ℕ) (ε : ℝ) : Prop :=
  ∃ (pc' : ℕ → Att) (q' : ℕ), q ≤ q' ∧ (∀ i < q, pc' i = pc i) ∧ Inv r τ C K c' Z m pc' q' ∧
    (∀ i, q ≤ i → i < q' → (pc' i).B.image (pc' i).f ⊆ S) ∧
    (S.card : ℝ) ≤ ∑ i ∈ Finset.Ico q q', ((pc' i).B.card : ℝ) + ε * m

lemma sep_zero (H : SimpleGraph ℕ) (S : Finset ℕ) : Sep H S 0 := by
  intro x _ y _ hxy hw
  obtain ⟨w, k, _, hk, h0, hk'⟩ := hw
  have : k = 0 := by omega
  subst this
  exact hxy (h0.symm.trans hk')

section

variable {r : ℕ} {C τ η : ℝ} {K : ℕ}

/-- A leaf: attach one piece if `S` is not too small. -/
theorem leaf (IH : IndStmt r C) (hτ : 0 < τ) (hη : 0 < η) (c : Cst)
    (hc : Valid (min η (τ / 2)) c) (ε : ℝ) (hε : 0 < ε) :
    ∃ c', Valid (min η (τ / 2)) c' ∧ ∃ M0 : ℕ, ∀ m ≥ M0,
      ∀ (Z : Finset ℕ) (pc : ℕ → Att) (q : ℕ), Z.card = m → Inv r τ C K c Z m pc q →
      ∀ S ⊆ Z, Sep (Hg pc q) S K → Out r τ C K c' Z m pc q S ε := by
  obtain ⟨c', hc', hw, M0, hM⟩ := attach (K := K) IH hτ hη c hc ε hε
  refine ⟨c', hc', M0, ?_⟩
  intro m hm Z pc q hZ hI S hSZ hsep
  by_cases hS : ε * m ≤ S.card
  · obtain ⟨P, hI', himg, hcov⟩ := hM m hm Z pc q hZ hI S hSZ hsep hS
    refine ⟨Function.update pc q P, q + 1, by omega,
      fun i hi => Function.update_of_ne (by omega) _ _, hI', ?_, ?_⟩
    · intro i hi hi'
      have : i = q := by omega
      subst this
      rw [Function.update_self]
      exact himg
    · rw [Nat.Ico_succ_singleton, Finset.sum_singleton, Function.update_self]
      exact hcov
  · push Not at hS
    refine ⟨pc, q, le_rfl, fun _ _ => rfl, hI.mono hw, fun i hi hi' => absurd hi' (by omega), ?_⟩
    simp only [Finset.Ico_self, Finset.sum_empty, zero_add]
    exact hS.le

/-- Processing the children of a node in order. -/
theorem children (h : ℕ)
    (node : ∀ c : Cst, Valid (min η (τ / 2)) c → ∀ ε : ℝ, 0 < ε →
      ∃ c', Valid (min η (τ / 2)) c' ∧ ∃ M0 : ℕ, ∀ m ≥ M0,
      ∀ (Z : Finset ℕ) (pc : ℕ → Att) (q : ℕ), Z.card = m → Inv r τ C K c Z m pc q →
      ∀ S ⊆ Z, Sep (Hg pc q) S (K - h) → Out r τ C K c' Z m pc q S ε)
    (c : Cst) (hc : Valid (min η (τ / 2)) c) (ε : ℝ) (hε : 0 < ε) :
    ∀ n : ℕ, ∃ cn, Valid (min η (τ / 2)) cn ∧ ∃ M0 : ℕ, ∀ m ≥ M0,
      ∀ (Z : Finset ℕ) (pc : ℕ → Att) (q : ℕ), Z.card = m → Inv r τ C K c Z m pc q →
      ∀ S ⊆ Z, Sep (Hg pc q) S (K - (h + 1)) → ∀ cls : ℕ → Finset ℕ, (∀ k, cls k ⊆ S) →
      (∀ k k', k ≠ k' → Disjoint (cls k) (cls k')) → (∀ k, Sep (Hg pc q) (cls k) K) →
      ∃ (pc' : ℕ → Att) (q' : ℕ), q ≤ q' ∧ (∀ i < q, pc' i = pc i) ∧
        Inv r τ C K cn Z m pc' q' ∧
        (∀ i, q ≤ i → i < q' → (pc' i).B.image (pc' i).f ⊆ (Finset.range n).biUnion cls) ∧
        ∑ k ∈ Finset.range n, ((cls k).card : ℝ) ≤
          ∑ i ∈ Finset.Ico q q', ((pc' i).B.card : ℝ) + n * ε * m := by
  intro n
  induction n with
  | zero =>
    refine ⟨c, hc, 0, ?_⟩
    intro m _ Z pc q _ hI S _ _ cls _ _ _
    refine ⟨pc, q, le_rfl, fun _ _ => rfl, hI, fun i hi hi' => absurd hi' (by omega), ?_⟩
    simp
  | succ n ih =>
    obtain ⟨cn, hcn, M0n, hMn⟩ := ih
    obtain ⟨c', hc', M0', hM'⟩ := node cn hcn ε hε
    refine ⟨c', hc', max M0n M0', ?_⟩
    intro m hm Z pc q hZ hI S hSZ hsepS cls hcls hdisj hsepc
    obtain ⟨pcn, qn, hqn, hpcn, hIn, himgn, hcovn⟩ :=
      hMn m (le_trans (le_max_left _ _) hm) Z pc q hZ hI S hSZ hsepS cls hcls hdisj hsepc
    -- separation of the next class in the current graph
    have hsepn : Sep (Hg pcn qn) (cls n) (K - h) := by
      by_cases hhK : h < K
      · have e : K - (h + 1) + 1 = K - h := by omega
        rw [← e]
        have hVsq : Vs Z pcn q = Vs Z pc q := Vs_congr hpcn
        have hHgq : Hg pcn q = Hg pc q := Hg_congr hpcn
        apply sep_extend (Vo := Vs Z pc q) (T := (Finset.range n).biUnion cls) (S := S)
          (fun u v huv hu => (hI.hg_in huv).2)
        · intro u v huv hnot hu
          obtain ⟨i, hi, hh⟩ := edge_src huv
          by_cases hiq : i < q
          · exfalso
            apply hnot
            rw [← hHgq]
            rcases hh with hh | hh | hh
            · exact adj_of_src hiq huv.ne (Or.inl hh)
            · exact adj_of_src hiq huv.ne (Or.inr hh)
            · exact (adj_of_src hiq huv.ne.symm (Or.inr hh)).symm
          · push Not at hiq
            have hfr := hIn.st.fresh i hi
            have hsubVs : Vs Z pc q ⊆ Vs Z pcn i := by
              rw [← hVsq]; exact Vs_mono Z pcn hiq
            have hnotin : ∀ x ∈ (pcn i).A ∪ (pcn i).B, x ∉ Vs Z pc q := fun x hx hx' =>
              Finset.disjoint_left.mp hfr hx (hsubVs hx')
            rcases hh with hh | ⟨hb, _⟩ | ⟨hb, rfl⟩
            · exact absurd hu (hnotin u (hIn.st.G_mem hi hh).1)
            · exact absurd hu (hnotin u (Finset.mem_union_right _ hb))
            · exact himgn i hiq hi (Finset.mem_image_of_mem _ hb)
        · intro x hx
          obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx
          exact hcls k hk
        · exact hcls n
        · rw [Finset.disjoint_biUnion_right]
          intro k hk
          exact hdisj n k (by rw [Finset.mem_range] at hk; omega)
        · exact hSZ.trans (Z_sub_Vs Z pc q)
        · exact hsepS
        · exact hsepc n
        · omega
      · have : K - h = 0 := by omega
        rw [this]; exact sep_zero _ _
    obtain ⟨pc', q', hq', hpc', hI', himg', hcov'⟩ :=
      hM' m (le_trans (le_max_right _ _) hm) Z pcn qn hZ hIn (cls n) ((hcls n).trans hSZ) hsepn
    refine ⟨pc', q', le_trans hqn hq', fun i hi => (hpc' i (by omega)).trans (hpcn i hi), hI', ?_, ?_⟩
    · intro i hi hi'
      rw [Finset.range_add_one, Finset.biUnion_insert]
      by_cases hin : i < qn
      · rw [hpc' i hin]
        exact (himgn i hi hin).trans Finset.subset_union_right
      · push Not at hin
        exact (himg' i hin hi').trans Finset.subset_union_left
    · rw [Finset.sum_range_succ, ← Finset.sum_Ico_consecutive _ hqn hq']
      have e : ∑ i ∈ Finset.Ico q qn, ((pc' i).B.card : ℝ) =
          ∑ i ∈ Finset.Ico q qn, ((pcn i).B.card : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hpc' i (Finset.mem_Ico.mp hi).2]
      rw [e]
      push_cast
      linarith

/-- **Processing a node of remaining depth `h`.** -/
theorem node (IH : IndStmt r C) (hτ : 0 < τ) (hη : 0 < η) :
    ∀ h : ℕ, ∀ c : Cst, Valid (min η (τ / 2)) c → ∀ ε : ℝ, 0 < ε →
      ∃ c', Valid (min η (τ / 2)) c' ∧ ∃ M0 : ℕ, ∀ m ≥ M0,
      ∀ (Z : Finset ℕ) (pc : ℕ → Att) (q : ℕ), Z.card = m → Inv r τ C K c Z m pc q →
      ∀ S ⊆ Z, Sep (Hg pc q) S (K - h) → Out r τ C K c' Z m pc q S ε := by
  intro h
  induction h with
  | zero =>
    intro c hc ε hε
    simpa using leaf (K := K) IH hτ hη c hc ε hε
  | succ h ih =>
    intro c hc ε hε
    set N := (c.D + 1) ^ K with hN
    have hNpos : 0 < N := by positivity
    have hε' : 0 < ε / N := by positivity
    obtain ⟨c', hc', M0, hM⟩ := children h ih c hc (ε / N) hε' N
    refine ⟨c', hc', M0, ?_⟩
    intro m hm Z pc q hZ hI S hSZ hsep
    obtain ⟨cls, hclsS, hbig, hdisj, hcov, hsepc⟩ :=
      color_exists (Hg pc q) (Vs Z pc q) c.D hI.maxdeg (fun u v huv _ => (hI.hg_in huv).2) K S
        (hSZ.trans (Z_sub_Vs Z pc q))
    obtain ⟨pc', q', hq', hpc', hI', himg, hcovS⟩ :=
      hM m hm Z pc q hZ hI S hSZ hsep cls hclsS hdisj hsepc
    have hU : (Finset.range N).biUnion cls = S := by
      apply Finset.Subset.antisymm
      · intro x hx
        obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx
        exact hclsS k hk
      · intro x hx
        obtain ⟨k, hk⟩ := hcov x hx
        refine Finset.mem_biUnion.mpr ⟨k, ?_, hk⟩
        rw [Finset.mem_range]
        by_contra hcon
        push Not at hcon
        rw [hbig k hcon] at hk
        exact Finset.notMem_empty x hk
    have hcard : (S.card : ℝ) = ∑ k ∈ Finset.range N, ((cls k).card : ℝ) := by
      rw [← hU, Finset.card_biUnion (fun k _ k' _ hkk' => hdisj k k' hkk')]
      push_cast; rfl
    refine ⟨pc', q', hq', hpc', hI', fun i hi hi' => hU ▸ himg i hi hi', ?_⟩
    rw [hcard]
    have : (N : ℝ) * (ε / N) * m = ε * m := by field_simp
    linarith

/-- Iterating rounds: each round processes the root `Z` (separation at depth `0` is vacuous). -/
theorem rounds (IH : IndStmt r C) (hτ : 0 < τ) (hη : 0 < η) (c : Cst)
    (hc : Valid (min η (τ / 2)) c) (ε : ℝ) (hε : 0 < ε) :
    ∀ n : ℕ, ∃ cn, Valid (min η (τ / 2)) cn ∧ ∃ M0 : ℕ, ∀ m ≥ M0,
      ∀ (Z : Finset ℕ) (pc : ℕ → Att) (q : ℕ), Z.card = m → Inv r τ C K c Z m pc q →
      ∃ (pc' : ℕ → Att) (q' : ℕ), q ≤ q' ∧ (∀ i < q, pc' i = pc i) ∧
        Inv r τ C K cn Z m pc' q' ∧
        (n : ℝ) * m ≤ ∑ i ∈ Finset.Ico q q', ((pc' i).B.card : ℝ) + n * ε * m := by
  intro n
  induction n with
  | zero =>
    refine ⟨c, hc, 0, ?_⟩
    intro m _ Z pc q _ hI
    exact ⟨pc, q, le_rfl, fun _ _ => rfl, hI, by simp⟩
  | succ n ih =>
    obtain ⟨cn, hcn, M0n, hMn⟩ := ih
    obtain ⟨c', hc', M0', hM'⟩ := node (K := K) IH hτ hη K cn hcn ε hε
    refine ⟨c', hc', max M0n M0', ?_⟩
    intro m hm Z pc q hZ hI
    obtain ⟨pcn, qn, hqn, hpcn, hIn, hcovn⟩ := hMn m (le_trans (le_max_left _ _) hm) Z pc q hZ hI
    obtain ⟨pc', q', hq', hpc', hI', _, hcov'⟩ :=
      hM' m (le_trans (le_max_right _ _) hm) Z pcn qn hZ hIn Z le_rfl (by simpa using sep_zero _ _)
    refine ⟨pc', q', le_trans hqn hq', fun i hi => (hpc' i (by omega)).trans (hpcn i hi), hI', ?_⟩
    rw [← Finset.sum_Ico_consecutive _ hqn hq']
    have e : ∑ i ∈ Finset.Ico q qn, ((pc' i).B.card : ℝ) =
        ∑ i ∈ Finset.Ico q qn, ((pcn i).B.card : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hpc' i (Finset.mem_Ico.mp hi).2]
    rw [e, hZ] at *
    push_cast
    linarith

end

end

end LinearChordFraction
