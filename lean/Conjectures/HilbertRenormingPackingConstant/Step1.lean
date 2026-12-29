import Conjectures.HilbertRenormingPackingConstant.Hilbert
import Mathlib.Combinatorics.Pigeonhole

/-!
# Theorem 1, Step 1: a new element

This file contains the setting of Section 4 and Step 1 (statement (6)). The written proof
passes to subsequences and uses weak limits. Here one fixed packing `D` is treated, with explicit
error terms: finitely many orthonormal directions are used, a pigeonhole argument replaces the
weak limit, and the identity of Lemma 4 shows that the average of the chosen directions is
short.
-/

namespace HilbertRenormingPackingConstant

open Metric Set Finset
open scoped RealInnerProductSpace

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The set `E = {(a, b) ∈ D : |a| ≤ ρ + R₀}` of Section 4. -/
def Ebox (D : Set (Y × H)) (ρ R₀ : ℝ) : Set (Y × H) := {p ∈ D | ‖p.1‖ ≤ ρ + R₀}

/-- The statement (S_m) of Section 4 for one packing, with the error in (4) made explicit:
there are `z` and a finite `L ⊆ E` with at least `m` elements such that (2) `|b - z|² ≤ 2 - λ`
on `L`, (3) the second components of `L` are at mutual distance less than `2`, and
(4) `|b - z|² ≥ 2 - θ` for `(a, b) ∈ E \ L`. -/
def SProp (E : Set (Y × H)) (m : ℕ) (lam θ : ℝ) : Prop :=
  ∃ z : H, ∃ L : Finset (Y × H), (L : Set (Y × H)) ⊆ E ∧ m ≤ L.card ∧
    (∀ p ∈ L, ‖p.2 - z‖ ^ 2 ≤ 2 - lam) ∧ (∀ p ∈ L, ∀ q ∈ L, ‖p.2 - q.2‖ < 2) ∧
    (∀ p ∈ E, p ∉ L → 2 - θ ≤ ‖p.2 - z‖ ^ 2)

omit [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [InnerProductSpace ℝ H] in
/-- (5): a finite subset of `E` whose second components are at mutual distance less than `2`
has at most `M` elements. -/
theorem card_le_M {D : Set (Y × H)} (hD : IsSep D) {ρ R₀ : ℝ} {M : ℕ}
    (hM : ∀ P : Finset Y, IsSep (P : Set Y) → (P : Set Y) ⊆ closedBall 0 (ρ + R₀) → P.card ≤ M)
    {T : Finset (Y × H)} (hTE : (T : Set (Y × H)) ⊆ Ebox D ρ R₀)
    (hT : ∀ p ∈ T, ∀ q ∈ T, ‖p.2 - q.2‖ < 2) : T.card ≤ M := by
  classical
  have hinj : Set.InjOn Prod.fst (T : Set (Y × H)) := by
    intro p hp q hq hpq
    by_contra hne
    have := sep_fst hD (hTE hp).1 (hTE hq).1 hne (hT p hp q hq)
    rw [hpq, sub_self, norm_zero] at this
    norm_num at this
  rw [← Finset.card_image_of_injOn hinj]
  refine hM _ ?_ ?_
  · intro a ha a' ha' hne
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha ha'
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨q, hq, rfl⟩ := ha'
    exact sep_fst hD (hTE hp).1 (hTE hq).1 (fun h => hne (by rw [h])) (hT p hp q hq)
  · intro a ha
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    rw [mem_closedBall, dist_zero_right]
    exact (hTE hp).2

omit [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [InnerProductSpace ℝ H] in
/-- (5): `(S_m)` forces `m ≤ M`, where `M` bounds the size of 2-separated sets in a ball. -/
theorem le_M_of_SProp {D : Set (Y × H)} (hD : IsSep D) {ρ R₀ : ℝ} {M : ℕ}
    (hM : ∀ P : Finset Y, IsSep (P : Set Y) → (P : Set Y) ⊆ closedBall 0 (ρ + R₀) → P.card ≤ M)
    {m : ℕ} {lam θ : ℝ} (h : SProp (Ebox D ρ R₀) m lam θ) : m ≤ M := by
  obtain ⟨z, L, hLE, hm, -, hL3, -⟩ := h
  exact hm.trans (card_le_M hD hM hLE hL3)

/-- **Step 1.** Given the data of `(S_m)`, there is a new element `(a*, b*) ∈ E \ L` with
`h = b* - z` satisfying `2 - θ ≤ |h|² ≤ 2 + β²/16` and `|⟨h, b - z⟩| ≤ β` on `L`. -/
theorem step1 (hH : ¬ FiniteDimensional ℝ H) {D : Set (Y × H)} (hD : IsSep D) {R ρ R₀ : ℝ}
    (hDR : IsDenseBy R D) (hRR₀ : R ≤ R₀)
    (hρ : ∀ P : Set Y, IsSep P → ∃ x ∈ closedBall (0 : Y) ρ, ∀ p ∈ P, R₀ < ‖x - p‖)
    {z : H} {L : Finset (Y × H)} (hLE : (L : Set (Y × H)) ⊆ Ebox D ρ R₀)
    (hL2 : ∀ p ∈ L, ‖p.2 - z‖ ^ 2 ≤ 2) (hL3 : ∀ p ∈ L, ∀ q ∈ L, ‖p.2 - q.2‖ < 2)
    {θ ε β : ℝ} (hθ : 0 < θ) (hε : 0 ≤ ε) (hR2 : R ^ 2 ≤ 2 + ε) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hRδ : (R + Real.sqrt (2 * (ε + θ))) ^ 2 ≤ 2 + β ^ 2 / 16)
    (hL4 : ∀ p ∈ Ebox D ρ R₀, p ∉ L → 2 - θ ≤ ‖p.2 - z‖ ^ 2) :
    ∃ q ∈ Ebox D ρ R₀, q ∉ L ∧ 2 - θ ≤ ‖q.2 - z‖ ^ 2 ∧ ‖q.2 - z‖ ^ 2 ≤ 2 + β ^ 2 / 16 ∧
      ∀ p ∈ L, |⟪q.2 - z, p.2 - z⟫| ≤ β := by
  classical
  set E := Ebox D ρ R₀ with hE
  set σ : ℝ := β ^ 2 / 16 with hσ
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ ≤ 1 := by rw [hσ]; nlinarith
  set δ := Real.sqrt (2 * (ε + θ)) with hδ
  have hδ0 : 0 < δ := Real.sqrt_pos.2 (by linarith)
  have hδ2 : δ ^ 2 = 2 * (ε + θ) := Real.sq_sqrt (by linarith)
  -- the uncovered point `x` (7)
  obtain ⟨x, hx, hxL⟩ := hρ (Prod.fst '' (L : Set (Y × H))) (by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    exact sep_fst hD (hLE hp).1 (hLE hq).1 (fun h => hne (by rw [h])) (hL3 p hp q hq))
  rw [mem_closedBall, dist_zero_right] at hx
  obtain ⟨e, he⟩ := exists_orthonormal_seq hH
  have he1 : ∀ i, ‖e i‖ = 1 := fun i => he.1 i
  -- covering elements for the points `(x, z + δ e_i)`
  choose cov hcovD hcov using fun i : ℕ => hDR (x, z + δ • e i)
  have hcov1 : ∀ i, ‖x - (cov i).1‖ ≤ R := fun i => by
    have := (norm_fst_le ((x, z + δ • e i) - cov i)).trans (hcov i); simpa using this
  have hcov2 : ∀ i, ‖((cov i).2 - z) - δ • e i‖ ≤ R := fun i => by
    have := (norm_snd_le ((x, z + δ • e i) - cov i)).trans (hcov i)
    rw [← norm_neg]; convert this using 2; simp; abel
  have hcovE : ∀ i, cov i ∈ E := fun i => by
    refine ⟨hcovD i, ?_⟩
    have : ‖(cov i).1‖ ≤ ‖x‖ + ‖x - (cov i).1‖ := by
      calc ‖(cov i).1‖ = ‖x - (x - (cov i).1)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    linarith [hcov1 i]
  have hcovL : ∀ i, cov i ∉ L := fun i hi => by
    have := hxL _ ⟨cov i, hi, rfl⟩
    linarith [hcov1 i]
  have hcov4 : ∀ i, 2 - θ ≤ ‖(cov i).2 - z‖ ^ 2 := fun i => hL4 _ (hcovE i) (hcovL i)
  have hcovn : ∀ i, ‖(cov i).2 - z‖ ≤ R + δ := fun i => by
    have := norm_le_insert' ((cov i).2 - z) (δ • e i)
    rw [norm_smul, he1, Real.norm_of_nonneg hδ0.le, mul_one] at this
    linarith [hcov2 i]
  have hcovn2 : ∀ i, ‖(cov i).2 - z‖ ^ 2 ≤ 2 + σ := fun i =>
    (pow_le_pow_left₀ (norm_nonneg _) (hcovn i) 2).trans hRδ
  have hcovinner : ∀ i, δ / 4 ≤ ⟪e i, (cov i).2 - z⟫ := fun i => by
    have h1 := hcov2 i
    have h2 : ‖((cov i).2 - z) - δ • e i‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, he1,
      Real.norm_of_nonneg hδ0.le, real_inner_comm] at h2
    have h4 := hcov4 i
    nlinarith
  -- fibre bound: one element covers at most `N₀` of the points
  set N₀ : ℕ := ⌈48 / δ ^ 2⌉₊ with hN₀
  have hfib : ∀ (q : Y × H) (s : Finset ℕ), (∀ i ∈ s, cov i = q) → s.card ≤ N₀ := by
    intro q s hs
    rcases s.eq_empty_or_nonempty with h | ⟨i₁, hi₁⟩
    · rw [h]; simp
    have hb := he.sum_inner_products_le (x := q.2 - z) (s := s)
    have hq3 : ‖q.2 - z‖ ^ 2 ≤ 3 := by
      rw [← hs i₁ hi₁]; linarith [hcovn2 i₁]
    have hterm : ∀ i ∈ s, δ ^ 2 / 16 ≤ ‖⟪e i, q.2 - z⟫‖ ^ 2 := by
      intro i hi
      have := hcovinner i
      rw [hs i hi] at this
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith
    have : (s.card : ℝ) * (δ ^ 2 / 16) ≤ 3 := by
      calc (s.card : ℝ) * (δ ^ 2 / 16) = ∑ i ∈ s, δ ^ 2 / 16 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ s, ‖⟪e i, q.2 - z⟫‖ ^ 2 := Finset.sum_le_sum hterm
        _ ≤ _ := hb.trans hq3
    have : (s.card : ℝ) ≤ 48 / δ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    exact_mod_cast this.trans (Nat.le_ceil _)
  -- features and cells
  let Φ : Y × H → Y × (L → ℝ) := fun q => (q.1, fun p => ⟪q.2 - z, (p : Y × H).2 - z⟫)
  have hΦ : ∀ i, Φ (cov i) ∈ closedBall ((x, 0) : Y × (L → ℝ)) (R₀ + 4) := by
    intro i
    rw [mem_closedBall, Prod.dist_eq]
    refine max_le ?_ ?_
    · rw [dist_comm, dist_eq_norm]; linarith [hcov1 i]
    · rw [dist_eq_norm, sub_zero]
      have hR₀ : 0 ≤ R₀ := le_trans ((norm_nonneg _).trans (hcov1 i)) hRR₀
      refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun p => ?_
      have hn1 : ‖(cov i).2 - z‖ ≤ 2 := by nlinarith [hcovn2 i, norm_nonneg ((cov i).2 - z)]
      have hn2 : ‖(p : Y × H).2 - z‖ ≤ 2 := by
        nlinarith [hL2 p p.2, norm_nonneg ((p : Y × H).2 - z)]
      rw [Real.norm_eq_abs]
      calc |⟪(cov i).2 - z, (p : Y × H).2 - z⟫| ≤ ‖(cov i).2 - z‖ * ‖(p : Y × H).2 - z‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ 2 * 2 := mul_le_mul hn1 hn2 (norm_nonneg _) (by norm_num)
        _ ≤ R₀ + 4 := by linarith
  set r₀ : ℝ := min 1 (β / 4) with hr₀
  have hr₀0 : 0 < r₀ := lt_min one_pos (by positivity)
  obtain ⟨t, -, ht, htcov⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall ((x, 0) : Y × (L → ℝ)) (R₀ + 4)) hr₀0
  have hcen : ∀ i, ∃ c ∈ ht.toFinset, Φ (cov i) ∈ ball c r₀ := fun i => by
    obtain ⟨c, hc⟩ := mem_iUnion.1 (htcov (hΦ i))
    obtain ⟨hct, hic⟩ := mem_iUnion.1 hc
    exact ⟨c, ht.mem_toFinset.2 hct, hic⟩
  choose cen hcent hcenb using hcen
  -- the pigeonhole step
  set N : ℕ := ⌈2 / σ⌉₊ + 1 with hN
  have hNσ : 2 ≤ (N : ℝ) * σ := by
    have : 2 / σ ≤ (N : ℝ) := by
      rw [hN]; push_cast; linarith [Nat.le_ceil (2 / σ)]
    rwa [div_le_iff₀ hσ0] at this
  obtain ⟨c₀, -, hc₀⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Finset.range (ht.toFinset.card * (N * N₀) + 1)) (t := ht.toFinset) (f := cen)
    (n := N * N₀) (fun i _ => hcent i) (by simp)
  set fib := (Finset.range (ht.toFinset.card * (N * N₀) + 1)).filter (fun i => cen i = c₀)
  set Qs := fib.image cov with hQs
  have hQcard : N < Qs.card := by
    have h1 := Finset.card_le_mul_card_image fib N₀ (f := cov) (fun q _ => hfib q _
      (fun i hi => (Finset.mem_filter.1 hi).2))
    have h2 : N * N₀ < N₀ * Qs.card := lt_of_lt_of_le hc₀ h1
    rw [mul_comm] at h2
    exact Nat.lt_of_mul_lt_mul_left h2
  have hQprop : ∀ q ∈ Qs, ∃ i, cov i = q ∧ cen i = c₀ := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨i, rfl, (Finset.mem_filter.1 hi).2⟩
  have hQball : ∀ q ∈ Qs, Φ q ∈ ball c₀ r₀ := fun q hq => by
    obtain ⟨i, rfl, hi⟩ := hQprop q hq; rw [← hi]; exact hcenb i
  have hclose : ∀ q ∈ Qs, ∀ q' ∈ Qs, dist (Φ q) (Φ q') < 2 * r₀ := fun q hq q' hq' => by
    have h1 := hQball q hq; have h2 := hQball q' hq'
    rw [mem_ball] at h1 h2
    linarith [dist_triangle_right (Φ q) (Φ q') c₀]
  have hQsep : ∀ q ∈ Qs, ∀ q' ∈ Qs, q ≠ q' → 4 ≤ ‖(q.2 - z) - (q'.2 - z)‖ ^ 2 := by
    intro q hq q' hq' hne
    obtain ⟨i, rfl, -⟩ := hQprop q hq
    obtain ⟨i', rfl, -⟩ := hQprop q' hq'
    have h1 : ‖(cov i).1 - (cov i').1‖ < 2 := by
      have := hclose _ hq _ hq'
      rw [Prod.dist_eq] at this
      have h' := (le_max_left _ _).trans_lt this
      rw [dist_eq_norm] at h'
      have : r₀ ≤ 1 := min_le_left _ _
      exact lt_of_lt_of_le h' (by linarith)
    have := sep_snd hD (hcovD i) (hcovD i') hne h1
    rw [sub_sub_sub_cancel_right]
    nlinarith
  have hQn : ∀ q ∈ Qs, ‖q.2 - z‖ ^ 2 ≤ 2 + σ := fun q hq => by
    obtain ⟨i, rfl, -⟩ := hQprop q hq; exact hcovn2 i
  have hgram := gram_bound Qs (fun q => q.2 - z) (2 + σ) hQn hQsep
  set n : ℝ := (Qs.card : ℝ) with hn
  have hnN : (N : ℝ) < n := by rw [hn]; exact_mod_cast hQcard
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.cast_nonneg _) hnN
  have hsum : ‖∑ q ∈ Qs, (q.2 - z)‖ ^ 2 ≤ 2 * n ^ 2 * σ := by
    have : 2 ≤ n * σ := le_trans hNσ (by nlinarith)
    nlinarith
  -- the chosen element
  obtain ⟨q₀, hq₀⟩ : Qs.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨i₀, hi₀, -⟩ := hQprop q₀ hq₀
  refine ⟨q₀, hi₀ ▸ hcovE i₀, hi₀ ▸ hcovL i₀, hi₀ ▸ hcov4 i₀, hQn q₀ hq₀, fun p hp => ?_⟩
  set v := p.2 - z with hv
  have hv2 : ‖v‖ ^ 2 ≤ 2 := hL2 p hp
  -- `n ⟨h₀, v⟩ - ⟨∑ h, v⟩ = ∑ (⟨h₀, v⟩ - ⟨h, v⟩)`, each term at most `β/2`
  have hdiff : ∀ q ∈ Qs, |⟪q₀.2 - z, v⟫ - ⟪q.2 - z, v⟫| ≤ β / 2 := by
    intro q hq
    have := hclose q₀ hq₀ q hq
    rw [Prod.dist_eq] at this
    have h' := (le_max_right _ _).trans_lt this
    have h'' := (dist_le_pi_dist (Φ q₀).2 (Φ q).2 ⟨p, hp⟩).trans_lt h'
    rw [Real.dist_eq] at h''
    have : r₀ ≤ β / 4 := min_le_right _ _
    exact le_trans h''.le (by linarith)
  have hsplit : n * ⟪q₀.2 - z, v⟫ - ⟪∑ q ∈ Qs, (q.2 - z), v⟫ =
      ∑ q ∈ Qs, (⟪q₀.2 - z, v⟫ - ⟪q.2 - z, v⟫) := by
    rw [sum_inner, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hA : |n * ⟪q₀.2 - z, v⟫ - ⟪∑ q ∈ Qs, (q.2 - z), v⟫| ≤ n * (β / 2) := by
    rw [hsplit]
    calc |∑ q ∈ Qs, (⟪q₀.2 - z, v⟫ - ⟪q.2 - z, v⟫)|
        ≤ ∑ q ∈ Qs, |⟪q₀.2 - z, v⟫ - ⟪q.2 - z, v⟫| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ Qs, β / 2 := Finset.sum_le_sum hdiff
      _ = n * (β / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hB : |⟪∑ q ∈ Qs, (q.2 - z), v⟫| ≤ n * (β / 2) := by
    have h1 := abs_real_inner_le_norm (∑ q ∈ Qs, (q.2 - z)) v
    have h2 : (‖∑ q ∈ Qs, (q.2 - z)‖ * ‖v‖) ^ 2 ≤ (n * (β / 2)) ^ 2 := by
      rw [mul_pow]
      calc ‖∑ q ∈ Qs, (q.2 - z)‖ ^ 2 * ‖v‖ ^ 2 ≤ (2 * n ^ 2 * σ) * 2 :=
            mul_le_mul hsum hv2 (by positivity) (by positivity)
        _ = (n * (β / 2)) ^ 2 := by rw [hσ]; ring
    have h3 : ‖∑ q ∈ Qs, (q.2 - z)‖ * ‖v‖ ≤ n * (β / 2) :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h2
    exact h1.trans h3
  have : n * |⟪q₀.2 - z, v⟫| ≤ n * β := by
    rw [← abs_of_pos hn0, ← abs_mul, abs_of_pos hn0]
    calc |n * ⟪q₀.2 - z, v⟫| = |(n * ⟪q₀.2 - z, v⟫ - ⟪∑ q ∈ Qs, (q.2 - z), v⟫) +
          ⟪∑ q ∈ Qs, (q.2 - z), v⟫| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ n * (β / 2) + n * (β / 2) := add_le_add hA hB
      _ = n * β := by ring
  exact le_of_mul_le_mul_left this hn0

end HilbertRenormingPackingConstant
