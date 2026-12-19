import Conjectures.LinearChordFraction.Step

/-!
# The base case `r = 1` (disjoint stars) and the full induction of Section 3 of PROOF.md
-/

namespace LinearChordFraction

open Finset
open scoped Classical

noncomputable section

lemma ep_Mt_le (SG : Finset ℕ) (f : ℕ → ℕ) (W : Finset ℕ) : ep (Mt SG f) W ≤ 2 * tc SG f W := by
  have := ep_sup_Mt_le ⊥ SG f W
  rw [bot_sup_eq] at this
  have h0 : ep (⊥ : SimpleGraph ℕ) W = 0 := by simp [ep]
  omega

/-- A star forest has at most `|W| - 1` edges in every nonempty `W`. -/
lemma tc_star_le (SG T : Finset ℕ) (f : ℕ → ℕ) (hd : Disjoint SG T) (hf : ∀ x ∈ SG, f x ∈ T)
    (W : Finset ℕ) (hW : W.Nonempty) : tc SG f W + 1 ≤ W.card := by
  unfold tc
  set X := (SG ∩ W).filter (fun x => f x ∈ W) with hX
  rcases X.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · rw [h0, Finset.card_empty]; exact Finset.card_pos.mpr hW
  · simp only [hX, Finset.mem_filter, Finset.mem_inter] at hx
    have hsub : X ⊆ W.erase (f x) := by
      intro y hy
      simp only [hX, Finset.mem_filter, Finset.mem_inter] at hy
      refine Finset.mem_erase.mpr ⟨?_, hy.1.2⟩
      intro h
      exact Finset.disjoint_left.mp hd hy.1.1 (h ▸ hf x hx.1.1)
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx.2] at this
    have : 1 ≤ W.card := Finset.card_pos.mpr hW
    omega

/-- **Base case**: disjoint stars. -/
theorem ind_base : IndStmt 1 1 := by
  intro R τ η hR hτ hη
  refine ⟨2 * R + 1, 1, one_pos, 2 * R, ?_⟩
  intro M hM o
  set k := 2 * R with hk
  have hk0 : 0 < k := by omega
  set a := (M - 1) / k + 1 with ha
  have hM1 : 1 ≤ M := by omega
  have haM : a ≤ M := by
    have : (M - 1) / k ≤ M - 1 := Nat.div_le_self _ _
    omega
  set A := Finset.Ico o (o + a) with hA
  set B := Finset.Ico (o + M) (o + M + M) with hB
  obtain ⟨cen, hcen⟩ : ∃ cen : ℕ → ℕ, ∀ x, cen x = o + (x - o - M) / k := ⟨_, fun _ => rfl⟩
  have hcenA : ∀ x ∈ B, cen x ∈ A := by
    intro x hx
    simp only [hB, Finset.mem_Ico] at hx
    simp only [hA, hcen, Finset.mem_Ico]
    have : (x - o - M) / k ≤ (M - 1) / k := Nat.div_le_div_right (by omega)
    rw [ha]
    generalize (x - o - M) / k = t at *
    generalize (M - 1) / k = t' at *
    omega
  have hdAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [hA, hB, Finset.mem_Ico] at hx hx'
    omega
  refine ⟨A, B, Mt B cen, ?_, hdAB, by simp [hB], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · simp only [hA, Finset.mem_Ico] at hx; omega
    · simp only [hB, Finset.mem_Ico] at hx; omega
  · -- `R a ≤ M`
    simp only [hA, Nat.card_Ico, Nat.add_sub_cancel_left]
    have h1 : (M - 1) / k * k ≤ M - 1 := Nat.div_mul_le_self _ _
    have h2 : R * a * 2 = (M - 1) / k * k + k := by rw [ha, hk]; ring
    omega
  · simp [hA, ha]
  · -- `M ≤ Δ a`
    simp only [hA, Nat.card_Ico, Nat.add_sub_cancel_left]
    have h1 : M - 1 < k * ((M - 1) / k + 1) := Nat.lt_mul_div_succ _ hk0
    have h2 : k * a ≤ (k + 1) * a := Nat.mul_le_mul_right _ (Nat.le_succ k)
    rw [← ha] at h1
    omega
  · intro x y hxy
    rcases Mt_adj.mp hxy with ⟨_, ⟨hx, rfl⟩ | ⟨hy, rfl⟩⟩
    · exact Or.inr ⟨hx, hcenA x hx⟩
    · exact Or.inl ⟨hcenA y hy, hy⟩
  · intro b hb
    rw [Finset.card_eq_one]
    refine ⟨cen b, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, Mt_adj]
    constructor
    · rintro ⟨hx, _, ⟨_, rfl⟩ | ⟨hxB, _⟩⟩
      · rfl
      · exact absurd hxB (Finset.disjoint_left.mp hdAB hx)
    · rintro rfl
      refine ⟨hcenA b hb, ?_, Or.inl ⟨hb, rfl⟩⟩
      intro h
      exact Finset.disjoint_left.mp hdAB (h ▸ hcenA b hb) hb
  · -- maximum degree
    intro v
    have hsub : nb (Mt B cen) (A ∪ B) v ⊆ {cen v} ∪
        Finset.Ico (o + M + (v - o) * k) (o + M + (v - o) * k + k) := by
      intro u hu
      simp only [nb, Finset.mem_filter, Mt_adj] at hu
      rcases hu.2.2 with ⟨_, rfl⟩ | ⟨huB, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      · apply Finset.mem_union_right
        simp only [hB, Finset.mem_Ico] at huB
        simp only [Finset.mem_Ico, hcen]
        have e1 : (u - o - M) / k * k ≤ u - o - M := Nat.div_mul_le_self _ _
        have e2 := Nat.lt_mul_div_succ (u - o - M) hk0
        rw [mul_add, mul_one, mul_comm] at e2
        rw [Nat.add_sub_cancel_left]
        generalize (u - o - M) / k = t at *
        omega
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ = 1 + k := by simp
      _ = 2 * R + 1 := by omega
  · -- local sparsity
    intro W hW _
    have h1 := ep_Mt_le B cen W
    have h2 := tc_star_le B A cen hdAB.symm hcenA W hW
    have h3 : (ep (Mt B cen) W : ℝ) + 2 ≤ 2 * W.card := by
      have : ep (Mt B cen) W + 2 ≤ 2 * W.card := by omega
      exact_mod_cast this
    have : (0 : ℝ) ≤ η * W.card := by positivity
    linarith
  · -- path covers (a forest satisfies `P(τ, C)` for every `C ≥ 0`)
    intro W F hF
    have h1 := ep_Mt_le B cen W
    have h2 : tc B cen W ≤ W.card := by
      rcases W.eq_empty_or_nonempty with h0 | hW
      · subst h0; simp [tc]
      · have := tc_star_le B A cen hdAB.symm hcenA W hW; omega
    have h3 : (ep (Mt B cen) W : ℝ) ≤ 2 * W.card := by
      have : ep (Mt B cen) W ≤ 2 * W.card := by omega
      exact_mod_cast this
    have h4 : (ep F W : ℝ) ≤ 2 * W.card := by exact_mod_cast hF.ep_le
    have : (0 : ℝ) ≤ τ * W.card := by positivity
    linarith

/-- **Section 3 of PROOF.md**: the induction statement holds for every `r ≥ 1`, with the constant
`C_r = Cc (r - 1)`. -/
theorem ind_all : ∀ n : ℕ, IndStmt (n + 1) (Cc n)
  | 0 => by simpa [Cc] using ind_base
  | n + 1 => by
    have := ind_step (r := n + 1) (C := Cc n) (by omega) (Cc_nonneg n) (ind_all n)
    simpa [Cc] using this

end

end LinearChordFraction
