import Conjectures.HilbertRenormingPackingConstant.Step
import Conjectures.HilbertRenormingPackingConstant.Lemma3

/-!
# Theorem 1

Let `Y` be a finite-dimensional normed space and `H` an infinite-dimensional real inner product
space. If `γ(Y) > √2`, then `γ(Y ⊕∞ H) > √2`, where `Y ⊕∞ H` is `Y × H` with the maximum norm.

The written proof argues by contradiction with a sequence of packings `D_k` and radii
`R_k → √2`. Here the error terms are explicit: there is one `ε* > 0`, depending only on `Y`,
such that no 2-separated set is `r`-dense with `r < min(R₀, √(2 + ε*))`. The statements
`(S_0), …, (S_{M+1})` are derived for one such packing, and `(S_{M+1})` contradicts (5).
-/

namespace HilbertRenormingPackingConstant

open Metric Set Finset
open scoped RealInnerProductSpace

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The sequence `λ_k = g^k(1)` of constants in `(S_k)`. -/
noncomputable def lamSeq (M : ℕ) (k : ℕ) : ℝ := (gfun M)^[k] 1

theorem lamSeq_pos_le (M k : ℕ) : 0 < lamSeq M k ∧ lamSeq M k ≤ 1 := by
  induction k with
  | zero => simp [lamSeq]
  | succ k ih =>
    rw [lamSeq, Function.iterate_succ_apply']
    exact gfun_pos_le ih.1 ih.2

theorem lamSeq_succ (M k : ℕ) : lamSeq M (k + 1) = gfun M (lamSeq M k) := by
  rw [lamSeq, lamSeq, Function.iterate_succ_apply']

universe u in
/-- The uniform form of Theorem 1 (compare Remark 3): there is a constant `c > √2`, depending
only on `Y`, such that for every infinite-dimensional real inner product space `H` every
2-separated `r`-dense subset of `Y ⊕∞ H` has `r ≥ c`. -/
theorem theorem1_uniform (hY : Real.sqrt 2 < gamma Y) :
    ∃ c : ℝ, Real.sqrt 2 < c ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H], ¬ FiniteDimensional ℝ H →
        ∀ r : ℝ, ∀ D : Set (Y × H), IsSep D → IsDenseBy r D → c ≤ r := by
  classical
  have hs0 : 0 < Real.sqrt 2 := by positivity
  set R₀ := (Real.sqrt 2 + gamma Y) / 2 with hR₀
  have hR₀1 : Real.sqrt 2 < R₀ := by rw [hR₀]; linarith
  have hR₀2 : R₀ < gamma Y := by rw [hR₀]; linarith
  have hγ2 : gamma Y ≤ 2 := gamma_le_two
  obtain ⟨ρ, -, hρ⟩ := lemma3 (by linarith) hR₀2
  obtain ⟨M, hM⟩ := exists_card_bound (isCompact_closedBall (0 : Y) (ρ + R₀))
  -- the error size
  have hne : (Finset.range (M + 1)).Nonempty := ⟨0, by simp⟩
  set βs := (Finset.range (M + 1)).inf' hne (fun k => betaF M (lamSeq M k)) with hβs
  have hβs0 : 0 < βs := by
    rw [hβs, Finset.lt_inf'_iff]
    intro k _
    exact (betaF_pos_le (lamSeq_pos_le M k).1 (lamSeq_pos_le M k).2).1
  have hβsle : ∀ k ≤ M, βs ≤ betaF M (lamSeq M k) := fun k hk =>
    Finset.inf'_le _ (Finset.mem_range.2 (by omega))
  have hβs1 : βs ≤ 1 :=
    (hβsle 0 (Nat.zero_le _)).trans (betaF_pos_le (lamSeq_pos_le M 0).1 (lamSeq_pos_le M 0).2).2
  set u : ℝ := βs ^ 2 / 16 with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 16 := by rw [hu]; nlinarith
  have huk : ∀ k ≤ M, u ≤ betaF M (lamSeq M k) ^ 2 / 16 := fun k hk => by
    have := pow_le_pow_left₀ hβs0.le (hβsle k hk) 2
    rw [hu]; linarith
  set εs : ℝ := (u / 10) ^ 2 with hεs
  have hεs0 : 0 < εs := by positivity
  have hεs1 : εs < 1 := by rw [hεs]; nlinarith
  have hεsu : εs ≤ u := by rw [hεs]; nlinarith
  refine ⟨min R₀ (Real.sqrt (2 + εs)), lt_min hR₀1 (Real.sqrt_lt_sqrt (by norm_num)
    (by linarith)), fun H _ _ hH r D hD hDr => ?_⟩
  by_contra hlt
  push Not at hlt
  have hr0 : 0 ≤ r := by
    obtain ⟨d, -, hd⟩ := hDr 0
    exact (norm_nonneg _).trans hd
  have hrR₀ : r ≤ R₀ := (lt_of_lt_of_le hlt (min_le_left _ _)).le
  have hr2 : r ^ 2 ≤ 2 + εs := by
    have := lt_of_lt_of_le hlt (min_le_right _ _)
    have h' := pow_le_pow_left₀ hr0 this.le 2
    rwa [Real.sq_sqrt (by linarith)] at h'
  have hsq : Real.sqrt (2 * (εs + εs)) = u / 5 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), hεs]; ring
  have hRδ : ∀ k ≤ M, (r + Real.sqrt (2 * (εs + εs))) ^ 2 ≤
      2 + betaF M (lamSeq M k) ^ 2 / 16 := by
    intro k hk
    rw [hsq]
    have : r ≤ 2 := by linarith
    have : (r + u / 5) ^ 2 ≤ 2 + u := by
      rw [hεs] at hr2
      nlinarith
    linarith [huk k hk]
  set E := Ebox D ρ R₀ with hE
  have hED : E ⊆ D := fun p hp => hp.1
  have hEr : ∀ p ∈ E, ‖p.1‖ ≤ ρ + R₀ := fun p hp => hp.2
  have hchain : ∀ k ≤ M + 1, SProp E k (lamSeq M k) εs := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨z, -, hz, -⟩ := lemma5 hH hD hED hEr 0 ⊥ hεs0 hεs1 0 (fun p _ => by positivity)
      exact ⟨z, ∅, by simp, le_rfl, by simp, by simp, fun p hp _ => hz p hp⟩
    | succ k ih =>
      intro hk
      have hS := ih (by omega)
      have hl := lamSeq_pos_le M k
      rw [lamSeq_succ]
      exact step hH hD hDr hrR₀ hρ hM hl.1 hl.2 hεs0 (hεsu.trans (huk k (by omega)))
        hεs0.le hr2 (hRδ k (by omega)) hS hεs0 hεs1
  have := le_M_of_SProp hD hM (hchain (M + 1) le_rfl)
  omega

/-- The quantitative form of Theorem 1 for one space `H`. -/
theorem theorem1_quantitative (hH : ¬ FiniteDimensional ℝ H) (hY : Real.sqrt 2 < gamma Y) :
    ∃ c : ℝ, Real.sqrt 2 < c ∧
      ∀ r : ℝ, ∀ D : Set (Y × H), IsSep D → IsDenseBy r D → c ≤ r := by
  obtain ⟨c, hc, h⟩ := theorem1_uniform.{_, _} (Y := Y) hY
  exact ⟨c, hc, h H hH⟩

/-- **Theorem 1.** Let `Y` be a finite-dimensional real normed space and `H` an
infinite-dimensional real inner product space. If `γ(Y) > √2`, then `γ(Y ⊕∞ H) > √2`. -/
theorem theorem1 (hH : ¬ FiniteDimensional ℝ H) (hY : Real.sqrt 2 < gamma Y) :
    Real.sqrt 2 < gamma (Y × H) := by
  obtain ⟨c, hc, hcr⟩ := theorem1_quantitative hH hY
  exact lt_of_lt_of_le hc (le_gamma fun r _ D hD hDr => hcr r D hD hDr)

end HilbertRenormingPackingConstant
