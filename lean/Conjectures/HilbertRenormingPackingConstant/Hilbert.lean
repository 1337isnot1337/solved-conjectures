import Conjectures.HilbertRenormingPackingConstant.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Hilbert-space lemmas: Lemmas 4 and 5, and `γ(Y ⊕∞ H) ≥ √2`
-/

namespace HilbertRenormingPackingConstant

open Metric Set Finset
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The identity `∑ᵢ∑ₗ |vᵢ - vₗ|² = 2m ∑ᵢ |vᵢ|² - 2|∑ᵢ vᵢ|²` and the resulting bound for
families at mutual distance at least `2`. -/
theorem gram_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → H) (S : ℝ)
    (h1 : ∀ i ∈ s, ‖v i‖ ^ 2 ≤ S) (h2 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 4 ≤ ‖v i - v j‖ ^ 2) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) ^ 2 * S - 2 * s.card * (s.card - 1) := by
  have hid : ∑ i ∈ s, ∑ j ∈ s, ‖v i - v j‖ ^ 2 =
      2 * s.card * ∑ i ∈ s, ‖v i‖ ^ 2 - 2 * ‖∑ i ∈ s, v i‖ ^ 2 := by
    simp_rw [norm_sub_sq_real]
    rw [← real_inner_self_eq_norm_sq (∑ i ∈ s, v i), sum_inner]
    simp_rw [inner_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hlow : (4 : ℝ) * s.card * (s.card - 1) ≤ ∑ i ∈ s, ∑ j ∈ s, ‖v i - v j‖ ^ 2 := by
    have : ∀ i ∈ s, (4 : ℝ) * (s.card - 1) ≤ ∑ j ∈ s, ‖v i - v j‖ ^ 2 := by
      intro i hi
      have hle : ∑ j ∈ s, (if i = j then (0 : ℝ) else 4) ≤ ∑ j ∈ s, ‖v i - v j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        split_ifs with hij
        · positivity
        · exact h2 i hi j hj hij
      have hsum : ∑ j ∈ s, (if i = j then (0 : ℝ) else 4) = 4 * (s.card - 1) := by
        have : ∑ j ∈ s, (if i = j then (0 : ℝ) else 4) =
            ∑ j ∈ s, (4 : ℝ) - ∑ j ∈ s, (if i = j then (4 : ℝ) else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
        rw [this, Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul]
        simp only [hi, ↓reduceIte]
        ring
      linarith
    calc (4 : ℝ) * s.card * (s.card - 1) = ∑ i ∈ s, (4 : ℝ) * (s.card - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum this
  have hS : ∑ i ∈ s, ‖v i‖ ^ 2 ≤ s.card * S := by
    calc ∑ i ∈ s, ‖v i‖ ^ 2 ≤ ∑ i ∈ s, S := Finset.sum_le_sum h1
      _ = s.card * S := by rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  nlinarith

/-- In an infinite-dimensional inner product space, every finite-dimensional subspace has a unit
vector orthogonal to it. -/
theorem exists_unit_orthogonal (hH : ¬ FiniteDimensional ℝ H) (W : Submodule ℝ H)
    [FiniteDimensional ℝ W] : ∃ u : H, ‖u‖ = 1 ∧ ∀ w ∈ W, ⟪w, u⟫ = 0 := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hW : W ≠ ⊤ := by
    rintro rfl
    exact hH (Submodule.topEquiv.finiteDimensional)
  have : Wᗮ ≠ ⊥ := by
    rw [Ne, Submodule.orthogonal_eq_bot_iff]; exact hW
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  refine ⟨‖v‖⁻¹ • v, ?_, fun w hw => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
  · rw [inner_smul_right, (Submodule.mem_orthogonal W v).1 hv w hw, mul_zero]

/-- A unit vector orthogonal to a finite-dimensional subspace and to finitely many vectors. -/
theorem exists_unit_orthogonal' (hH : ¬ FiniteDimensional ℝ H) (V : Submodule ℝ H)
    [FiniteDimensional ℝ V] (T : Set H) (hT : T.Finite) :
    ∃ u : H, ‖u‖ = 1 ∧ (∀ w ∈ V, ⟪w, u⟫ = 0) ∧ ∀ w ∈ T, ⟪w, u⟫ = 0 := by
  have : FiniteDimensional ℝ (Submodule.span ℝ T) := FiniteDimensional.span_of_finite ℝ hT
  obtain ⟨u, hu, hu'⟩ := exists_unit_orthogonal hH (V ⊔ Submodule.span ℝ T)
  exact ⟨u, hu, fun w hw => hu' w (Submodule.mem_sup_left hw),
    fun w hw => hu' w (Submodule.mem_sup_right (Submodule.subset_span hw))⟩

/-- An infinite-dimensional inner product space contains an orthonormal sequence. -/
theorem exists_orthonormal_seq (hH : ¬ FiniteDimensional ℝ H) :
    ∃ e : ℕ → H, Orthonormal ℝ e := by
  classical
  obtain ⟨w, -, hw, hmax⟩ := exists_maximal_orthonormal (𝕜 := ℝ) (E := H) (s := (∅ : Set H))
    (by simp)
  have hinf : w.Infinite := by
    intro hfin
    obtain ⟨u, hu, -, hu'⟩ := exists_unit_orthogonal' hH ⊥ w hfin
    have huw : u ∉ w := by
      intro h
      have := hu' u h
      rw [real_inner_self_eq_norm_sq, hu] at this
      norm_num at this
    have hins : Orthonormal ℝ (Subtype.val : ↥(insert u w : Set H) → H) := by
      rw [orthonormal_subtype_iff_ite] at hw ⊢
      intro a ha b hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · simp only [↓reduceIte]; rw [real_inner_self_eq_norm_sq, hu]; norm_num
      · have hne : ¬ (a = b) := fun h => huw (h ▸ hb)
        simp only [hne, ↓reduceIte]; rw [real_inner_comm]; exact hu' b hb
      · have hne : ¬ (a = b) := fun h => huw (h ▸ ha)
        simp only [hne, ↓reduceIte]; exact hu' a ha
      · exact hw a ha b hb
    exact huw (hmax _ (subset_insert u w) hins ▸ mem_insert u w)
  exact ⟨fun n => (hinf.natEmbedding w n : H),
    hw.comp _ (fun a b h => (hinf.natEmbedding w).injective h)⟩

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- **Lemma 4.** Let `D ⊆ Y ⊕∞ H` be 2-separated, `E ⊆ D` with bounded first components,
`z ∈ H` and `0 < s < √2`. Only finitely many `(a, b) ∈ E` satisfy `|b - z| ≤ s`. -/
theorem lemma4 {D : Set (Y × H)} (hD : IsSep D) {E : Set (Y × H)} (hED : E ⊆ D) {r : ℝ}
    (hEr : ∀ p ∈ E, ‖p.1‖ ≤ r) (z : H) {s : ℝ} (hs0 : 0 < s) (hs : s < Real.sqrt 2) :
    {p ∈ E | ‖p.2 - z‖ ≤ s}.Finite := by
  classical
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : Y) r) one_pos
  have hs2 : s ^ 2 < 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  -- the number `n` exceeds the bound for one cell
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 < n * (2 - s ^ 2) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / (2 - s ^ 2))
    exact ⟨n, by rwa [div_lt_iff₀ (by linarith)] at hn⟩
  have hcell : ∀ c ∈ t, {p ∈ E | p.1 ∈ ball c 1 ∧ ‖p.2 - z‖ ≤ s}.Finite := by
    intro c _
    refine finite_of_card_le n fun P hP => ?_
    by_contra hlt
    push Not at hlt
    have hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 4 ≤ ‖(p.2 - z) - (q.2 - z)‖ ^ 2 := by
      intro p hp q hq hpq
      have hp' := hP hp
      have hq' := hP hq
      have h1 : ‖p.1 - q.1‖ < 2 := by
        have a1 := hp'.2.1; have a2 := hq'.2.1
        rw [mem_ball, dist_eq_norm] at a1 a2
        calc ‖p.1 - q.1‖ = ‖(p.1 - c) - (q.1 - c)‖ := by congr 1; abel
          _ ≤ ‖p.1 - c‖ + ‖q.1 - c‖ := norm_sub_le _ _
          _ < 2 := by linarith
      have := sep_snd hD (hED hp'.1) (hED hq'.1) hpq h1
      rw [sub_sub_sub_cancel_right]
      nlinarith
    have hb := gram_bound P (fun p => p.2 - z) (s ^ 2) (fun p hp => by
      have := (hP hp).2.2
      exact pow_le_pow_left₀ (norm_nonneg _) this 2) hsep
    have hm : (n : ℝ) < P.card := by exact_mod_cast hlt
    have hpos : (0 : ℝ) < P.card := lt_of_le_of_lt (Nat.cast_nonneg n) hm
    have h0 : (0 : ℝ) ≤ (P.card : ℝ) ^ 2 * s ^ 2 - 2 * P.card * (P.card - 1) :=
      le_trans (by positivity) hb
    have : 2 * ((P.card : ℝ) - 1) ≤ P.card * s ^ 2 := by nlinarith
    nlinarith
  refine ((ht.biUnion hcell).subset) ?_
  rintro p ⟨hpE, hpz⟩
  have : p.1 ∈ closedBall (0 : Y) r := by rw [mem_closedBall, dist_zero_right]; exact hEr p hpE
  obtain ⟨c, hc⟩ := mem_iUnion.1 (hcov this)
  obtain ⟨hct, hpc⟩ := mem_iUnion.1 hc
  exact mem_biUnion hct ⟨hpE, hpc, hpz⟩

/-- `(a - δ)² ≥ 2 - ε` for `a = √(2 - ε/2)` and `δ = ε/8`. -/
private theorem sqrt_sub_sq_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    2 - ε ≤ (Real.sqrt (2 - ε / 2) - ε / 8) ^ 2 ∧ 0 ≤ Real.sqrt (2 - ε / 2) - ε / 8 := by
  set a := Real.sqrt (2 - ε / 2) with ha
  have ha2 : a ^ 2 = 2 - ε / 2 := Real.sq_sqrt (by linarith)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : 1 ≤ a := by nlinarith
  have ha3 : a ≤ 2 := by nlinarith
  constructor
  · nlinarith
  · linarith

/-- **Lemma 5 (climbing).** Let `D ⊆ Y ⊕∞ H` be 2-separated and `E ⊆ D` with bounded first
components. Let `y ∈ H`, `V` a finite-dimensional subspace and `0 < ε < 1`. If `d₀` is a lower
bound for `|b - y|²` over `(a, b) ∈ E` (for instance `d₀ = dist(y, E)²`), there is `z` with
`z - y ⊥ V`, `|b - z|² ≥ 2 - ε` for all `(a, b) ∈ E`, and `|z - y|² ≤ max(0, 2 - d₀)`. -/
theorem lemma5 (hH : ¬ FiniteDimensional ℝ H) {D : Set (Y × H)} (hD : IsSep D)
    {E : Set (Y × H)} (hED : E ⊆ D) {r : ℝ} (hEr : ∀ p ∈ E, ‖p.1‖ ≤ r) (y : H)
    (V : Submodule ℝ H) [FiniteDimensional ℝ V] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (d₀ : ℝ)
    (hd₀ : ∀ p ∈ E, d₀ ≤ ‖p.2 - y‖ ^ 2) :
    ∃ z : H, (∀ v ∈ V, ⟪z - y, v⟫ = 0) ∧ (∀ p ∈ E, 2 - ε ≤ ‖p.2 - z‖ ^ 2) ∧
      ‖z - y‖ ^ 2 ≤ max 0 (2 - d₀) := by
  set δ : ℝ := ε / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : δ ^ 2 ≤ ε := by rw [hδ]; nlinarith
  obtain ⟨hsq, hsq0⟩ := sqrt_sub_sq_ge hε0 hε1
  set a := Real.sqrt (2 - ε / 2) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by linarith)
  have ha2 : a < Real.sqrt 2 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  let Good : H → Prop := fun z => (∀ v ∈ V, ⟪z - y, v⟫ = 0) ∧
    (∀ p ∈ E, 2 - ε ≤ ‖p.2 - z‖ ^ 2) ∧ ‖z - y‖ ^ 2 ≤ max 0 (2 - d₀)
  let Q : ℕ → H → Prop := fun n w => (∀ v ∈ V, ⟪w - y, v⟫ = 0) ∧ ‖w - y‖ ^ 2 = n * δ ^ 2 ∧
    (∀ p ∈ E, min (d₀ + n * δ ^ 2) (2 - ε) ≤ ‖p.2 - w‖ ^ 2) ∧
    (n = 0 ∨ d₀ + ((n : ℝ) - 1) * δ ^ 2 < 2 - ε)
  have key : ∀ n : ℕ, (∃ z, Good z) ∨ ∃ w, Q n w := by
    intro n
    induction n with
    | zero =>
      right
      refine ⟨y, fun v _ => by simp, by simp, fun p hp => ?_, Or.inl rfl⟩
      exact (min_le_left _ _).trans (by simpa using hd₀ p hp)
    | succ n ih =>
      rcases ih with h | ⟨w, hQ1, hQ2, hQ3, hQ4⟩
      · exact Or.inl h
      by_cases hgood : ∀ p ∈ E, 2 - ε ≤ ‖p.2 - w‖ ^ 2
      · left
        refine ⟨w, hQ1, hgood, ?_⟩
        rw [hQ2]
        rcases hQ4 with h0 | hlt
        · rw [h0]; simp
        · refine le_trans ?_ (le_max_right _ _)
          nlinarith
      right
      push Not at hgood
      obtain ⟨p₀, hp₀, hp₀lt⟩ := hgood
      set F : Set (Y × H) := {p ∈ E | ‖p.2 - w‖ ≤ a} with hF
      have hFfin : F.Finite := lemma4 hD hED hEr w ha0 ha2
      set T : Set H := insert (w - y) ((fun p => p.2 - w) '' F) with hT
      have hTfin : T.Finite := (hFfin.image _).insert _
      obtain ⟨u, hu1, huV, huT⟩ := exists_unit_orthogonal' hH V T hTfin
      have hwu : ⟪w - y, u⟫ = 0 := huT _ (mem_insert _ _)
      have hδu : ‖δ • u‖ = δ := by rw [norm_smul, hu1, Real.norm_of_nonneg hδ0.le, mul_one]
      refine ⟨w + δ • u, fun v hv => ?_, ?_, fun p hp => ?_, Or.inr ?_⟩
      · rw [show w + δ • u - y = (w - y) + δ • u by abel, inner_add_left, real_inner_smul_left,
          real_inner_comm v u, huV v hv, hQ1 v hv]
        ring
      · rw [show w + δ • u - y = (w - y) + δ • u by abel, norm_add_sq_real, real_inner_smul_right,
          hwu, hQ2, hδu]
        push_cast; ring
      · by_cases hpF : ‖p.2 - w‖ ≤ a
        · have hin : ⟪p.2 - w, u⟫ = 0 := huT _ (mem_insert_of_mem _ ⟨p, ⟨hp, hpF⟩, rfl⟩)
          rw [show p.2 - (w + δ • u) = (p.2 - w) - δ • u by abel, norm_sub_sq_real,
            real_inner_smul_right, hin, hδu]
          have := hQ3 p hp
          push_cast
          rcases min_choice (d₀ + n * δ ^ 2) (2 - ε) with hm | hm <;>
            rcases min_choice (d₀ + (n + 1) * δ ^ 2) (2 - ε) with hm' | hm' <;>
            rw [hm] at this <;> rw [hm'] <;>
            nlinarith [min_le_left (d₀ + (n + 1) * δ ^ 2) (2 - ε),
              min_le_right (d₀ + (n + 1) * δ ^ 2) (2 - ε),
              min_le_left (d₀ + n * δ ^ 2) (2 - ε), min_le_right (d₀ + n * δ ^ 2) (2 - ε)]
        · push Not at hpF
          have h1 : ‖p.2 - w‖ - ‖δ • u‖ ≤ ‖p.2 - (w + δ • u)‖ := by
            have := norm_sub_norm_le (p.2 - w) (δ • u)
            rwa [show p.2 - w - δ • u = p.2 - (w + δ • u) by abel] at this
          rw [hδu] at h1
          have h2 : a - δ ≤ ‖p.2 - (w + δ • u)‖ := by linarith
          have h3 : (a - δ) ^ 2 ≤ ‖p.2 - (w + δ • u)‖ ^ 2 :=
            pow_le_pow_left₀ hsq0 h2 2
          exact (min_le_right _ _).trans (hsq.trans h3)
      · have := hQ3 p₀ hp₀
        have hlt : min (d₀ + n * δ ^ 2) (2 - ε) < 2 - ε := lt_of_le_of_lt this hp₀lt
        rcases min_lt_iff.1 hlt with h | h
        · push_cast; linarith
        · exact absurd h (lt_irrefl _)
  obtain ⟨n, hn⟩ := exists_nat_gt (max ((2 - ε - d₀) / δ ^ 2 + 1) 1)
  rcases key n with h | ⟨w, -, -, -, h4⟩
  · exact h
  · exfalso
    have hδ2 : 0 < δ ^ 2 := by positivity
    have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
    have hn' : 2 - ε - d₀ < ((n : ℝ) - 1) * δ ^ 2 := by
      have : (2 - ε - d₀) / δ ^ 2 < (n : ℝ) - 1 := by
        have := lt_of_le_of_lt (le_max_left _ _) hn; linarith
      rwa [div_lt_iff₀ hδ2] at this
    rcases h4 with h0 | h4
    · rw [h0] at hn1; norm_num at hn1
    · linarith

/-- The bound `γ(Y ⊕∞ H) ≥ √2` for every finite-dimensional `Y` and infinite-dimensional `H`
(end of Section 3). -/
theorem sqrt_two_le_gamma_prod (hH : ¬ FiniteDimensional ℝ H) : Real.sqrt 2 ≤ gamma (Y × H) := by
  refine le_gamma fun r hr D hD hDr => ?_
  by_contra hlt
  push Not at hlt
  have hr2 : r ^ 2 < 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hsq2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' two_pos]; norm_num
  set E : Set (Y × H) := {p ∈ D | ‖p.1‖ ≤ 2}
  set ε : ℝ := (2 - r ^ 2) / 4 with hε
  obtain ⟨z, -, hz, -⟩ := lemma5 (E := E) (r := 2) hH hD (fun p (hp : p ∈ E) => hp.1) (fun p (hp : p ∈ E) => hp.2) 0 ⊥
    (ε := ε) (by rw [hε]; linarith) (by rw [hε]; nlinarith) 0 (fun p _ => by positivity)
  obtain ⟨d, hd, hdr⟩ := hDr ((0 : Y), z)
  have h1 : ‖d.1‖ ≤ r := by
    have := (norm_fst_le (((0 : Y), z) - d)).trans hdr
    simpa using this
  have h2 : ‖d.2 - z‖ ≤ r := by
    have := (norm_snd_le (((0 : Y), z) - d)).trans hdr
    rw [norm_sub_rev]; simpa using this
  have := hz d (show d ∈ E from ⟨hd, by linarith⟩)
  have h3 : ‖d.2 - z‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [hε] at this
  nlinarith

end HilbertRenormingPackingConstant
