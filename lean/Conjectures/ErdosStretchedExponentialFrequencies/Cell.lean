import Conjectures.ErdosStretchedExponentialFrequencies.Determinant
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Lattice points close to a transcendental arc

A family of finite sets of lattice points, each lying within a negligible distance of a graph over
a short interval in rescaled coordinates, has bounded cardinality if the limiting graph satisfies
no polynomial relation to infinite order at the origin.
-/

open Finset Filter Topology
open scoped ContDiff

namespace ErdosStretchedExponentialFrequencies

/-- The index set of the monomials `X ^ i * Y ^ k` with `i, k ≤ H`. -/
abbrev Mon (H : ℕ) := Fin (H + 1) × Fin (H + 1)

/-- Monomials in affinely related coordinates span the same functions, so one family is dependent
when the other is. -/
lemma dependent_affine {Z : Type*} [Finite Z] (H : ℕ) (X Y t y : Z → ℝ) (a b c d : ℝ)
    (ht : ∀ z, t z = a * X z + b) (hy : ∀ z, y z = c * Y z + d)
    (hdep : ¬ LinearIndependent ℝ fun (m : Mon H) (z : Z) => X z ^ (m.1 : ℕ) * Y z ^ (m.2 : ℕ)) :
    ¬ LinearIndependent ℝ fun (m : Mon H) (z : Z) => t z ^ (m.1 : ℕ) * y z ^ (m.2 : ℕ) := by
  intro hind
  set v : Mon H → Z → ℝ := fun m z => X z ^ (m.1 : ℕ) * Y z ^ (m.2 : ℕ)
  have hmem : ∀ m : Mon H, (fun z => t z ^ (m.1 : ℕ) * y z ^ (m.2 : ℕ)) ∈
      Submodule.span ℝ (Set.range v) := by
    intro m
    have : (fun z => t z ^ (m.1 : ℕ) * y z ^ (m.2 : ℕ)) =
        ∑ i ∈ range ((m.1 : ℕ) + 1), ∑ k ∈ range ((m.2 : ℕ) + 1),
          (a ^ i * b ^ ((m.1 : ℕ) - i) * (m.1 : ℕ).choose i *
            (c ^ k * d ^ ((m.2 : ℕ) - k) * (m.2 : ℕ).choose k)) •
            fun z => X z ^ i * Y z ^ k := by
      funext z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [ht, hy, add_pow, add_pow, sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
      rw [mul_pow, mul_pow]
      ring
    rw [this]
    refine Submodule.sum_mem _ fun i hi => Submodule.sum_mem _ fun k hk =>
      Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [mem_range] at hi hk
    exact ⟨(⟨i, by omega⟩, ⟨k, by omega⟩), rfl⟩
  have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range fun (m : Mon H) (z : Z) =>
      t z ^ (m.1 : ℕ) * y z ^ (m.2 : ℕ))) = Fintype.card (Mon H) :=
    (linearIndependent_iff_card_eq_finrank_span.1 hind).symm
  have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ Fintype.card (Mon H) :=
    finrank_range_le_card v
  have h3 := Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 hmem))
  exact hdep (linearIndependent_iff_card_eq_finrank_span.2 (le_antisymm (h1 ▸ h3) h2))

/-- If all maximal minors of a matrix vanish then its columns are dependent. -/
lemma dependent_of_minors {Z ι : Type*} [Finite Z] [Fintype ι] [DecidableEq ι] (v : ι → Z → ℝ)
    (h : ∀ w : ι → Z, Matrix.det (fun a i => v i (w a)) = 0) : ¬ LinearIndependent ℝ v := by
  classical
  have := Fintype.ofFinite Z
  intro hind
  let A : Matrix Z ι ℝ := fun z i => v i z
  have hrank : A.rank = Fintype.card ι := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (linearIndependent_iff_card_eq_finrank_span.1 hind).symm
  rw [Matrix.rank_eq_finrank_span_row] at hrank
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ A.row
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = Fintype.card ι := by
    rw [linearIndependent_iff_card_eq_finrank_span.1 hli, Set.finrank, hspan, hrank]
  let e : ι ≃ κ := (Fintype.equivOfCardEq hcard).symm
  let D : Matrix ι ι ℝ := fun i => A (a (e i))
  have hli2 : LinearIndependent ℝ D.row := hli.comp e e.injective
  have hu : IsUnit D := Matrix.linearIndependent_row_iff_isUnit.1 hli2
  have := (Matrix.isUnit_iff_isUnit_det _).1 hu
  exact this.ne_zero (h fun i => a (e i))

lemma sum_mon_degree (H : ℕ) :
    ∑ m : Mon H, ((m.1 : ℕ) + (m.2 : ℕ)) = Fintype.card (Mon H) * H := by
  have h : (∑ i : Fin (H + 1), (i : ℕ)) * 2 = (H + 1) * H := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) (H + 1), sum_range_id_mul_two, Nat.add_sub_cancel]
  rw [Fintype.sum_prod_type]
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, Fintype.card_prod,
    smul_eq_mul, ← mul_sum]
  nlinarith

/-- Clearing the denominators in a determinant of monomials at points of `(1 / N) ℤ²`. -/
lemma det_monomials_integral (H : ℕ) (N : ℝ) (hN : N ≠ 0) (w : Mon H → ℤ × ℤ) :
    ∃ z : ℤ, N ^ (Fintype.card (Mon H) * H) * Matrix.det (fun a m : Mon H =>
      (((w a).1 : ℝ) / N) ^ (m.1 : ℕ) * (((w a).2 : ℝ) / N) ^ (m.2 : ℕ)) = z := by
  let A : Matrix (Mon H) (Mon H) ℤ := fun a m => (w a).1 ^ (m.1 : ℕ) * (w a).2 ^ (m.2 : ℕ)
  refine ⟨A.det, ?_⟩
  rw [← sum_mon_degree, ← prod_pow_eq_pow_sum]
  have h := Matrix.det_mul_row (fun m : Mon H => N ^ ((m.1 : ℕ) + (m.2 : ℕ)))
    (fun a m : Mon H => (((w a).1 : ℝ) / N) ^ (m.1 : ℕ) * (((w a).2 : ℝ) / N) ^ (m.2 : ℕ))
  rw [← h, Int.cast_det]
  congr 1
  ext a m
  change _ = (((w a).1 ^ (m.1 : ℕ) * (w a).2 ^ (m.2 : ℕ) : ℤ) : ℝ)
  simp only [Matrix.of_apply, Int.cast_mul, Int.cast_pow]
  rw [div_pow, div_pow, pow_add]
  field_simp

section cells

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- Properties near the limiting point hold at all nodes of a shrinking interval. -/
lemma eventually_nodes {U : Filter ι} {p : ι → E} {p₀ : E} (hp : Tendsto p U (𝓝 p₀))
    {δ : ι → ℝ} (hδ : Tendsto δ U (𝓝 0)) {P : ℝ × E → Prop} (hP : ∀ᶠ x in 𝓝 (0, p₀), P x) :
    ∀ᶠ j in U, ∀ t, 0 ≤ t → t ≤ δ j → P (t, p j) := by
  rw [nhds_prod_eq, eventually_prod_iff] at hP
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := hP
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hpa
  filter_upwards [hp.eventually hpb, hδ.eventually_lt_const hρ] with j h2 h3 t h0 ht
  refine hab (hball ?_) h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  exact ht.trans_lt h3

/-- Replacing the ordinate by a nearby one changes a monomial by a proportional amount. -/
lemma monomial_perturb (H : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y g : ℝ, |x| ≤ B → |y| ≤ B → |g| ≤ B → ∀ i ≤ H, ∀ k ≤ H,
      |x ^ i * y ^ k - x ^ i * g ^ k| ≤ C * |y - g| := by
  refine ⟨B ^ H * (H * B ^ H), by positivity, ?_⟩
  intro x y g hx hy hg i hi k hk
  rw [← mul_sub, abs_mul, abs_pow]
  have h1 : |x| ^ i ≤ B ^ H :=
    (pow_le_pow_left₀ (abs_nonneg _) hx i).trans (pow_le_pow_right₀ hB hi)
  have h2 : |y ^ k - g ^ k| ≤ |y - g| * k * max |y| |g| ^ (k - 1) := abs_pow_sub_pow_le y g k
  have h3 : max |y| |g| ^ (k - 1) ≤ B ^ H :=
    (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le hy hg) _).trans
      (pow_le_pow_right₀ hB (by omega))
  have hk' : (k : ℝ) ≤ H := by exact_mod_cast hk
  calc |x| ^ i * |y ^ k - g ^ k| ≤ B ^ H * (|y - g| * H * B ^ H) := by
        gcongr
        exact h2.trans (by gcongr)
    _ = _ := by ring

/-- The setting of the cell theorem: finite sets `S j` of lattice points with rescaled coordinates
`t` and `y`, all close to the graph of `G (·, p j)` over an interval of length `O(N ^ (-η))`. -/
structure CellData (U : Filter ι) (N : ι → ℝ) (G : ℝ × E → ℝ) (p : ι → E) (p₀ : E)
    (η K c B : ℝ) (x0 x1 y0 y1 : ι → ℝ) (S : ι → Finset (ℤ × ℤ)) (t y : ι → ℤ × ℤ → ℝ) :
    Prop where
  tendsto_N : Tendsto N U atTop
  tendsto_p : Tendsto p U (𝓝 p₀)
  smooth : ContDiffAt ℝ ∞ G (0, p₀)
  eta_pos : 0 < η
  sep_pos : 0 < c
  bound : ∀ᶠ j in U, |x0 j| ≤ B ∧ |x1 j| ≤ B ∧ |y0 j| ≤ B ∧ |y1 j| ≤ B
  ne_zero : ∀ᶠ j in U, x1 j ≠ 0 ∧ y1 j ≠ 0
  coord : ∀ᶠ j in U, ∀ s ∈ S j, (s.1 : ℝ) / N j = x0 j + x1 j * t j s ∧
    (s.2 : ℝ) / N j = y0 j + y1 j * y j s
  short : ∀ᶠ j in U, ∀ s ∈ S j, 0 ≤ t j s ∧ t j s ≤ K * (N j) ^ (-η)
  near : ∀ L : ℕ, ∀ᶠ j in U, ∀ s ∈ S j, |y j s - G (t j s, p j)| ≤ ((N j) ^ L)⁻¹
  sep : ∀ᶠ j in U, ∀ s ∈ S j, ∀ s' ∈ S j, s ≠ s' → c / N j ≤ |t j s - t j s'|

variable {N : ι → ℝ} {G : ℝ × E → ℝ} {p : ι → E} {p₀ : E} {η K c B : ℝ}
  {x0 x1 y0 y1 : ι → ℝ} {S : ι → Finset (ℤ × ℤ)} {t y : ι → ℤ × ℤ → ℝ}

lemma CellData.tendsto_short {U : Filter ι}
    (h : CellData U N G p p₀ η K c B x0 x1 y0 y1 S t y) :
    Tendsto (fun j => K * (N j) ^ (-η)) U (𝓝 0) := by
  simpa using ((tendsto_rpow_neg_atTop h.eta_pos).comp h.tendsto_N).const_mul K

/-- Every maximal minor of the monomial matrix vanishes eventually. -/
lemma CellData.minors {U : Ultrafilter ι}
    (h : CellData (U : Filter ι) N G p p₀ η K c B x0 x1 y0 y1 S t y) (H : ℕ) (hH1 : 1 ≤ H)
    (hH : 2 < η * (H + 2)) :
    ∀ᶠ j in (U : Filter ι), ∀ w : Mon H → ℤ × ℤ, (∀ a, w a ∈ S j) →
      Matrix.det (fun a m : Mon H => (((w a).1 : ℝ) / N j) ^ (m.1 : ℕ) *
        (((w a).2 : ℝ) / N j) ^ (m.2 : ℕ)) = 0 := by
  -- limits of the affine parameters
  have hlim : ∀ x : ι → ℝ, (∀ᶠ j in (U : Filter ι), |x j| ≤ B) →
      ∃ x' : ℝ, Tendsto x U (𝓝 x') := by
    intro x hx
    obtain ⟨x', -, h'⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds' (U.map x)
      (hx.mono fun j hj => abs_le.1 hj)
    exact ⟨x', h'⟩
  obtain ⟨x0', hx0⟩ := hlim x0 (h.bound.mono fun _ h => h.1)
  obtain ⟨x1', hx1⟩ := hlim x1 (h.bound.mono fun _ h => h.2.1)
  obtain ⟨y0', hy0⟩ := hlim y0 (h.bound.mono fun _ h => h.2.2.1)
  obtain ⟨y1', hy1⟩ := hlim y1 (h.bound.mono fun _ h => h.2.2.2)
  set M := Fintype.card (Mon H) with hM
  set T := ∑ i ∈ range M, i with hT
  let q : ι → E × ℝ × ℝ × ℝ × ℝ := fun j => (p j, x0 j, x1 j, y0 j, y1 j)
  let q₀ : E × ℝ × ℝ × ℝ × ℝ := (p₀, x0', x1', y0', y1')
  have hq : Tendsto q U (𝓝 q₀) :=
    h.tendsto_p.prodMk_nhds (hx0.prodMk_nhds (hx1.prodMk_nhds (hy0.prodMk_nhds hy1)))
  let Ψ : Mon H → ℝ × (E × ℝ × ℝ × ℝ × ℝ) → ℝ := fun m z =>
    (z.2.2.1 + z.2.2.2.1 * z.1) ^ (m.1 : ℕ) *
      (z.2.2.2.2.1 + z.2.2.2.2.2 * G (z.1, z.2.1)) ^ (m.2 : ℕ)
  have hΨ : ∀ m, ContDiffAt ℝ ∞ (Ψ m) (0, q₀) := by
    intro m
    have hG : ContDiffAt ℝ ∞ (fun z : ℝ × (E × ℝ × ℝ × ℝ × ℝ) => G (z.1, z.2.1)) (0, q₀) :=
      ContDiffAt.comp (0, q₀) (f := fun z : ℝ × (E × ℝ × ℝ × ℝ × ℝ) => (z.1, z.2.1))
        h.smooth (by fun_prop)
    have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × (E × ℝ × ℝ × ℝ × ℝ) =>
      z.2.2.1 + z.2.2.2.1 * z.1) (0, q₀) := by fun_prop
    have h2 : ContDiffAt ℝ ∞ (fun z : ℝ × (E × ℝ × ℝ × ℝ × ℝ) => z.2.2.2.2.1) (0, q₀) := by
      fun_prop
    have h3 : ContDiffAt ℝ ∞ (fun z : ℝ × (E × ℝ × ℝ × ℝ × ℝ) => z.2.2.2.2.2) (0, q₀) := by
      fun_prop
    exact (h1.pow _).mul ((h2.add (h3.mul hG)).pow _)
  choose C hC1 ρ hρ hC using fun m => uniform_taylor (hΨ m) T
  -- a common bound for the coordinates
  obtain ⟨B', hB'1, hB'⟩ : ∃ B' : ℝ, 1 ≤ B' ∧ ∀ᶠ j in (U : Filter ι), ∀ s ∈ S j,
      |(s.1 : ℝ) / N j| ≤ B' ∧ |(s.2 : ℝ) / N j| ≤ B' ∧
        |y0 j + y1 j * G (t j s, p j)| ≤ B' := by
    have hGb := eventually_nodes h.tendsto_p h.tendsto_short
      ((h.smooth.continuousAt.abs.eventually_lt continuousAt_const
        (show |G (0, p₀)| < |G (0, p₀)| + 1 by simp)))
    set g := |G (0, p₀)| + 1
    have hg : 0 < g := by positivity
    refine ⟨1 + |B| + |B| * (g + 1), by nlinarith [abs_nonneg B], ?_⟩
    filter_upwards [hGb, h.bound, h.short, h.near 0, h.coord,
      h.tendsto_short.eventually_lt_const one_pos] with j h1 h2 h3 h4 h5 h6 s hs
    have hB : ∀ x, |x| ≤ B → |x| ≤ |B| := fun x hx => hx.trans (le_abs_self B)
    have g1 := h1 _ (h3 s hs).1 (h3 s hs).2
    have g4 : |y j s| ≤ g + 1 := by
      have := h4 s hs
      rw [pow_zero, inv_one] at this
      have h7 := abs_add_le (y j s - G (t j s, p j)) (G (t j s, p j))
      rw [sub_add_cancel] at h7
      linarith
    have ht1 : |t j s| ≤ 1 := by
      rw [abs_of_nonneg (h3 s hs).1]; linarith [(h3 s hs).2]
    have key : ∀ a b z r : ℝ, |a| ≤ B → |b| ≤ B → |z| ≤ r → r ≤ g + 1 →
        |a + b * z| ≤ 1 + |B| + |B| * (g + 1) := by
      intro a b z r ha hb hz hr
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have : |b| * |z| ≤ |B| * (g + 1) :=
        mul_le_mul (hB b hb) (hz.trans hr) (abs_nonneg _) (abs_nonneg _)
      linarith [hB a ha]
    rw [(h5 s hs).1, (h5 s hs).2]
    exact ⟨key _ _ _ 1 h2.1 h2.2.1 ht1 (by linarith), key _ _ _ _ h2.2.2.1 h2.2.2.2 g4 le_rfl,
      key _ _ _ _ h2.2.2.1 h2.2.2.2 g1.le (by linarith)⟩
  obtain ⟨C₂, hC₂0, hC₂⟩ := monomial_perturb H B' hB'1
  set C₁ := 1 + ∑ m, C m
  have hC₁ : ∀ m, C m ≤ C₁ := fun m => by
    have := single_le_sum (f := C) (fun m _ => by linarith [hC1 m]) (mem_univ m)
    linarith
  have hC₁1 : 1 ≤ C₁ := by
    have : 0 ≤ ∑ m, C m := sum_nonneg fun m _ => by linarith [hC1 m]
    linarith
  have hMpos : 0 < M := Fintype.card_pos
  obtain ⟨K₁, hK₁0, hK₁⟩ := abs_det_le_taylor (ι := Mon H) T C₁ hC₁1
  set L := M * H + 1 with hL
  let δ : ι → ℝ := fun j => K * (N j) ^ (-η)
  let ε : ι → ℝ := fun j => C₁ * δ j ^ T + C₂ * (|B| * ((N j) ^ L)⁻¹)
  have hδ0 : Tendsto δ U (𝓝 0) := h.tendsto_short
  have hTpos : 0 < T := by
    have : 1 < M := by simp [hM]; nlinarith
    have h1 : 1 ∈ range M := mem_range.2 this
    exact lt_of_lt_of_le one_pos (single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) h1)
  have hgrow : Tendsto (fun j => (N j) ^ (M * H) * (K₁ * (δ j ^ T + ε j))) U (𝓝 0) := by
    have a1 : Tendsto (fun j => (N j) ^ (M * H) * δ j ^ T) U (𝓝 0) := by
      have hexp : (0 : ℝ) < η * T - M * H := by
        have h2T : (T : ℝ) * 2 = M * (H * (H + 2)) := by
          have h1 := sum_range_id_mul_two M
          have h2 : M = (H + 1) * (H + 1) := by simp [hM]
          have h3 : M - 1 = H * (H + 2) := by
            rw [h2]; apply Nat.sub_eq_of_eq_add; ring
          rw [h3] at h1
          exact_mod_cast h1
        have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
        have hHr : (0 : ℝ) < H := by exact_mod_cast hH1
        have h4 : (T : ℝ) = M * H * (H + 2) / 2 := by linarith
        rw [h4]
        nlinarith [mul_pos (mul_pos hMr hHr) (sub_pos.2 hH)]
      have hz := ((tendsto_rpow_neg_atTop hexp).comp h.tendsto_N).const_mul (K ^ T)
      rw [mul_zero] at hz
      refine hz.congr' ?_
      filter_upwards [h.tendsto_N.eventually_gt_atTop 0] with j hj
      simp only [Function.comp, δ]
      rw [mul_pow, ← Real.rpow_natCast (N j ^ (-η)), ← Real.rpow_mul hj.le,
        ← Real.rpow_natCast (N j), mul_left_comm, ← Real.rpow_add hj]
      congr 2
      push_cast
      ring
    have a2 : Tendsto (fun j => (N j) ^ (M * H) * ((N j) ^ L)⁻¹) U (𝓝 0) := by
      refine (tendsto_inv_atTop_zero.comp h.tendsto_N).congr' ?_
      filter_upwards [h.tendsto_N.eventually_gt_atTop 0] with j hj
      simp only [Function.comp, hL, pow_succ]
      field_simp
    have := (a1.const_mul (K₁ * (1 + C₁))).add (a2.const_mul (K₁ * C₂ * |B|))
    simp only [mul_zero, add_zero] at this
    refine this.congr fun j => ?_
    simp only [ε]
    ring
  have hε0 : Tendsto ε U (𝓝 0) := by
    have a1 := (hδ0.pow T).const_mul C₁
    have a2 : Tendsto (fun j => ((N j) ^ L)⁻¹) U (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega)).comp h.tendsto_N)
    have := a1.add ((a2.const_mul |B|).const_mul C₂)
    simpa [zero_pow hTpos.ne'] using this
  have hTay : ∀ᶠ j in (U : Filter ι), ∀ m, ∃ c : ℕ → ℝ, (∀ q < T, |c q| ≤ C m) ∧
      ∀ t ∈ Set.Icc 0 (ρ m), |Ψ m (t, q j) - ∑ q ∈ range T, t ^ q * c q| ≤ C m * t ^ T := by
    rw [eventually_all]
    exact fun m => hq.eventually (hC m)
  have hδρ : ∀ᶠ j in (U : Filter ι), ∀ m, δ j ≤ ρ m := by
    rw [eventually_all]
    exact fun m => (hδ0.eventually_lt_const (hρ m)).mono fun _ h => h.le
  filter_upwards [hTay, hδρ, hB', h.short, h.near L, h.coord, h.bound,
    hδ0.eventually_lt_const one_pos, hε0.eventually_lt_const one_pos,
    hgrow.eventually_lt_const one_pos, h.tendsto_N.eventually_gt_atTop 0]
    with j f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 w hw
  choose c hcb hcT using f1
  have hδj : 0 ≤ δ j := (f4 _ (hw (0, 0))).1.trans (f4 _ (hw (0, 0))).2
  have hεj : 0 ≤ ε j := by
    simp only [ε]
    positivity
  have hdet := hK₁ (fun a m : Mon H => (((w a).1 : ℝ) / N j) ^ (m.1 : ℕ) *
        (((w a).2 : ℝ) / N j) ^ (m.2 : ℕ)) (fun q m => c m q) (fun a => t j (w a)) (δ j) (ε j)
      hδj f8.le hεj f9.le (fun q m => (hcb m q q.2).trans (hC₁ m))
      (fun a => by rw [abs_of_nonneg (f4 _ (hw a)).1]; exact (f4 _ (hw a)).2) (by
        intro a m
        have g1 := hcT m (t j (w a)) ⟨(f4 _ (hw a)).1, (f4 _ (hw a)).2.trans (f2 m)⟩
        obtain ⟨g2, g3, g4⟩ := f3 _ (hw a)
        have g5 := hC₂ _ _ _ g2 g3 g4 m.1 (by omega) m.2 (by omega)
        have g6 : Ψ m (t j (w a), q j) = (((w a).1 : ℝ) / N j) ^ (m.1 : ℕ) *
            (y0 j + y1 j * G (t j (w a), p j)) ^ (m.2 : ℕ) := by
          rw [(f6 _ (hw a)).1]
        have g7 : |((w a).2 : ℝ) / N j - (y0 j + y1 j * G (t j (w a), p j))| ≤
            |B| * ((N j) ^ L)⁻¹ := by
          rw [(f6 _ (hw a)).2, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
          exact mul_le_mul (f7.2.2.2.trans (le_abs_self B)) (f5 _ (hw a)) (abs_nonneg _)
            (abs_nonneg _)
        rw [g6] at g1
        rw [Fin.sum_univ_eq_sum_range (fun i => t j (w a) ^ i * c m i) T]
        refine (abs_sub_le _ _ _).trans (add_le_add (g5.trans ?_) (g1.trans ?_) |>.trans
          (add_comm _ _).le)
        · gcongr
        · exact mul_le_mul (hC₁ m) (pow_le_pow_left₀ (f4 _ (hw a)).1 (f4 _ (hw a)).2 _)
            (pow_nonneg (f4 _ (hw a)).1 _) (by linarith))
  obtain ⟨z, hz⟩ := det_monomials_integral H (N j) f11.ne' w
  have hz1 : |(z : ℝ)| < 1 := by
    rw [← hz, abs_mul, abs_of_pos (pow_pos f11 _)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdet (by positivity)) f10
  have hz0 : z = 0 := by
    have : |z| < 1 := by exact_mod_cast hz1
    exact Int.abs_lt_one_iff.1 this
  rw [hz0, Int.cast_zero] at hz
  exact (mul_eq_zero.1 hz).resolve_left (pow_pos f11 _).ne'

/-- Cells cannot contain unboundedly many points if the limiting graph satisfies no polynomial
relation to infinite order at the origin. -/
theorem CellData.not_unbounded {U : Ultrafilter ι}
    (h : CellData (U : Filter ι) N G p p₀ η K c B x0 x1 y0 y1 S t y)
    (hlim : ∀ (H : ℕ) (a : Mon H → ℝ), (∀ q : ℕ, iteratedDeriv q
      (fun s => ∑ m, a m * (s ^ (m.1 : ℕ) * G (s, p₀) ^ (m.2 : ℕ))) 0 = 0) → a = 0)
    (hcard : ∀ n : ℕ, ∀ᶠ j in (U : Filter ι), n ≤ (S j).card) : False := by
  classical
  obtain ⟨H, hH1, hH⟩ : ∃ H : ℕ, 1 ≤ H ∧ 2 < η * (H + 2) := by
    obtain ⟨H, hH⟩ := exists_nat_gt (2 / η)
    refine ⟨H + 1, by omega, ?_⟩
    rw [div_lt_iff₀ h.eta_pos] at hH
    push_cast
    nlinarith [h.eta_pos]
  -- a normalized relation in every cell
  have hrel : ∀ᶠ j in (U : Filter ι), ∃ a : Mon H → ℝ, ‖a‖ = 1 ∧
      ∀ s ∈ S j, ∑ m, a m * (t j s ^ (m.1 : ℕ) * y j s ^ (m.2 : ℕ)) = 0 := by
    filter_upwards [h.minors H hH1 hH, h.coord, h.ne_zero] with j f1 f2 f3
    have hd := dependent_of_minors (Z := S j) (fun (m : Mon H) z =>
      ((z.1.1 : ℝ) / N j) ^ (m.1 : ℕ) * ((z.1.2 : ℝ) / N j) ^ (m.2 : ℕ))
      (fun w => f1 (fun a => (w a).1) fun a => (w a).2)
    have hd2 := dependent_affine H _ _ (fun z : S j => t j z.1) (fun z => y j z.1)
      ((x1 j)⁻¹) (-(x0 j) / x1 j) ((y1 j)⁻¹) (-(y0 j) / y1 j)
      (fun z => by rw [(f2 z.1 z.2).1]; field_simp [f3.1]; ring)
      (fun z => by rw [(f2 z.1 z.2).2]; field_simp [f3.2]; ring) hd
    rw [Fintype.linearIndependent_iff] at hd2
    push Not at hd2
    obtain ⟨a, ha, m, hm⟩ := hd2
    have hane : a ≠ 0 := fun h => hm (by rw [h]; rfl)
    refine ⟨‖a‖⁻¹ • a, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hane)], ?_⟩
    intro s hs
    have := congrFun ha ⟨s, hs⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
    rw [this, mul_zero]
  choose! a ha using hrel.exists_mem.choose_spec.2
  have hmem := hrel.exists_mem.choose_spec.1
  have hrel' : ∀ᶠ j in (U : Filter ι), ‖a j‖ = 1 ∧
      ∀ s ∈ S j, ∑ m, a j m * (t j s ^ (m.1 : ℕ) * y j s ^ (m.2 : ℕ)) = 0 := by
    filter_upwards [hmem] with j hj using ha j hj
  obtain ⟨a₀, ha₀, ha₀'⟩ := (isCompact_sphere (0 : Mon H → ℝ) 1).ultrafilter_le_nhds' (U.map a)
    (hrel'.mono fun j hj => by simpa using hj.1)
  have hatend : Tendsto a U (𝓝 a₀) := ha₀'
  have ha₀0 : a₀ ≠ 0 := by
    rintro rfl
    simp at ha₀
  refine ha₀0 (hlim H a₀ fun q => ?_)
  let Φ : ℝ × (E × (Mon H → ℝ)) → ℝ := fun z =>
    ∑ m, z.2.2 m * (z.1 ^ (m.1 : ℕ) * G (z.1, z.2.1) ^ (m.2 : ℕ))
  have hΦ : ContDiffAt ℝ ∞ Φ (0, (p₀, a₀)) := by
    have hG : ContDiffAt ℝ ∞ (fun z : ℝ × (E × (Mon H → ℝ)) => G (z.1, z.2.1))
        (0, (p₀, a₀)) :=
      ContDiffAt.comp (0, (p₀, a₀)) (f := fun z : ℝ × (E × (Mon H → ℝ)) => (z.1, z.2.1))
        h.smooth (by fun_prop)
    refine ContDiffAt.sum fun m _ => ?_
    have : ContDiffAt ℝ ∞ (fun z : ℝ × (E × (Mon H → ℝ)) => z.2.2 m) (0, (p₀, a₀)) := by
      have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × (E × (Mon H → ℝ)) => z.2.2) (0, (p₀, a₀)) := by
        fun_prop
      exact contDiffAt_pi.1 h1 m
    exact this.mul ((contDiffAt_fst.pow _).mul (hG.pow _))
  refine SmallNodes.iteratedDeriv_eq_zero (Φ := Φ) h.sep_pos h.tendsto_N h.tendsto_short
    (h.tendsto_p.prodMk_nhds hatend) hΦ ?_ q
  -- the relation is tiny along the graph
  set g := |G (0, p₀)| + 1 with hg
  obtain ⟨C, hC0, hC⟩ := monomial_perturb H (g + 1) (by simp [hg]; positivity)
  have hGb := eventually_nodes h.tendsto_p h.tendsto_short
    ((h.smooth.continuousAt.abs.eventually_lt continuousAt_const
      (show |G (0, p₀)| < |G (0, p₀)| + 1 by simp)))
  intro n L
  filter_upwards [hrel', h.sep, h.short, h.near (L + 1), h.near 0, hGb, hcard n,
    h.tendsto_short.eventually_lt_const one_pos,
    h.tendsto_N.eventually_ge_atTop (Fintype.card (Mon H) * C),
    h.tendsto_N.eventually_gt_atTop 0] with j f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  have hinj : Set.InjOn (t j) (S j) := by
    intro s hs s' hs' he
    by_contra hne
    have := f2 s hs s' hs' hne
    rw [he, sub_self, abs_zero] at this
    exact absurd (div_pos h.sep_pos f10) (not_lt.2 this)
  set F := (S j).image (t j)
  have hF : F.card = (S j).card := card_image_of_injOn hinj
  let e := F.orderEmbOfFin hF
  refine ⟨fun i => if hi : i < (S j).card then e ⟨i, hi⟩ else 0, fun i hi => ?_, fun i hi => ?_⟩
  · have hi' : i < (S j).card := by omega
    simp only [hi', dite_true]
    obtain ⟨s, hs, hse⟩ := mem_image.1 (F.orderEmbOfFin_mem hF ⟨i, hi'⟩)
    have hse' : e ⟨i, hi'⟩ = t j s := hse.symm
    rw [hse']
    refine ⟨(f3 s hs).1, (f3 s hs).2, ?_⟩
    have g0 := f6 _ (f3 s hs).1 (f3 s hs).2
    have g1 : Φ (t j s, p j, a j) = ∑ m, a j m * (t j s ^ (m.1 : ℕ) *
        G (t j s, p j) ^ (m.2 : ℕ) - t j s ^ (m.1 : ℕ) * y j s ^ (m.2 : ℕ)) := by
      simp only [mul_sub, sum_sub_distrib, f1.2 s hs, sub_zero, Φ]
    rw [g1]
    have g2 : ∀ m ∈ (univ : Finset (Mon H)), |a j m * (t j s ^ (m.1 : ℕ) *
        G (t j s, p j) ^ (m.2 : ℕ) - t j s ^ (m.1 : ℕ) * y j s ^ (m.2 : ℕ))| ≤
        C * ((N j) ^ (L + 1))⁻¹ := by
      intro m _
      rw [abs_mul]
      have h1 : |a j m| ≤ 1 := by
        rw [← f1.1]; exact norm_le_pi_norm (a j) m
      have h5 := f5 s hs
      rw [pow_zero, inv_one] at h5
      have h2 := hC (t j s) (G (t j s, p j)) (y j s)
        (by rw [abs_of_nonneg (f3 s hs).1]; have := abs_nonneg (G (0, p₀)); linarith [(f3 s hs).2])
        (by linarith)
        (by
          have h7 := abs_add_le (y j s - G (t j s, p j)) (G (t j s, p j))
          rw [sub_add_cancel] at h7
          linarith) m.1 (by omega) m.2 (by omega)
      rw [abs_sub_comm (G (t j s, p j))] at h2
      have h3 := h2.trans (mul_le_mul_of_nonneg_left (f4 s hs) hC0)
      calc _ ≤ 1 * (C * ((N j) ^ (L + 1))⁻¹) :=
            mul_le_mul h1 h3 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum g2).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, pow_succ, mul_inv, ← mul_assoc]
    calc (Fintype.card (Mon H) : ℝ) * C * ((N j ^ L)⁻¹ * (N j)⁻¹)
        ≤ N j * ((N j ^ L)⁻¹ * (N j)⁻¹) := by gcongr
      _ = (N j ^ L)⁻¹ := by field_simp
  · have hi1 : i < (S j).card := by omega
    have hi2 : i + 1 < (S j).card := by omega
    simp only [hi1, hi2, dite_true]
    obtain ⟨s, hs, hse⟩ := mem_image.1 (F.orderEmbOfFin_mem hF ⟨i, hi1⟩)
    obtain ⟨s', hs', hse'⟩ := mem_image.1 (F.orderEmbOfFin_mem hF ⟨i + 1, hi2⟩)
    have hlt : e ⟨i, hi1⟩ < e ⟨i + 1, hi2⟩ := e.strictMono (by simp)
    have e1 : e ⟨i, hi1⟩ = t j s := hse.symm
    have e2 : e ⟨i + 1, hi2⟩ = t j s' := hse'.symm
    rw [e1, e2] at hlt ⊢
    have := f2 s' hs' s hs (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt)
    rw [abs_of_pos (by linarith)] at this
    linarith

end cells

end ErdosStretchedExponentialFrequencies
