import Conjectures.ErdosStretchedExponentialFrequencies.Curves
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Bounded occupancy of short cells

For `0 < α < 1`, the pairs of indices representing a prescribed sum or difference whose smaller
index lies in one short cell are bounded in number, uniformly in the target.
-/

open Finset Filter Topology
open scoped ContDiff

namespace ErdosStretchedExponentialFrequencies

/-- The integers `m k` approximate `exp (a * k ^ α)` with error at most `C * k ^ A`. -/
def Approx (a α A C : ℝ) (m : ℕ → ℤ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → |(m k : ℝ) - Real.exp (a * (k : ℝ) ^ α)| ≤ C * (k : ℝ) ^ A

/-- Stretched exponentials beat every power. -/
lemma eventually_superpoly {a α δ : ℝ} (ha : 0 < a) (hα : 0 < α) (hδ : 0 < δ) (K p : ℝ) :
    ∀ᶠ N : ℝ in atTop, K * N ^ p ≤ Real.exp (a * (N ^ δ) ^ α) := by
  have hδα : 0 < δ * α := mul_pos hδ hα
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / (δ * α)) a ha).comp
    (tendsto_rpow_atTop hδα)
  have h2 := h1.const_mul K
  rw [mul_zero] at h2
  filter_upwards [h2.eventually_lt_const one_pos, eventually_gt_atTop 0] with N hN hN0
  simp only [Function.comp] at hN
  rw [← Real.rpow_mul hN0.le, mul_div_cancel₀ _ hδα.ne'] at hN
  rw [← Real.rpow_mul hN0.le]
  have h3 : Real.exp (-a * N ^ (δ * α)) = (Real.exp (a * N ^ (δ * α)))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [h3, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at hN
  exact hN.le

lemma abs_log_one_add_le {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.log (1 + x)| ≤ 2 * |x| := by
  have h0 := abs_le.1 hx
  have hpos : 0 < 1 + x := by linarith
  have h1 := Real.log_le_sub_one_of_pos hpos
  have h2 := Real.one_sub_inv_le_log_of_pos hpos
  have h3 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
  rw [h3] at h2
  have h4 : -(2 * |x|) ≤ x / (1 + x) := by
    rw [le_div_iff₀ hpos]
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
  exact abs_le.2 ⟨h4.trans h2, by linarith [le_abs_self x, abs_nonneg x]⟩

lemma abs_rpow_sub_le {β R x y : ℝ} (hβ : 1 ≤ β) (hx : x ∈ Set.Icc 0 R) (hy : y ∈ Set.Icc 0 R) :
    |x ^ β - y ^ β| ≤ β * R ^ (β - 1) * |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x : ℝ => x ^ β)
    (f' := fun x => β * x ^ (β - 1)) (C := β * R ^ (β - 1)) (s := Set.Icc 0 R)
    (fun z _ => (Real.hasDerivAt_rpow_const (Or.inr hβ)).hasDerivWithinAt) (fun z hz => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (by linarith) (Real.rpow_nonneg hz.1 _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.1 hz.2 (by linarith)) (by linarith))
    (convex_Icc 0 R) hy hx
  simpa [Real.norm_eq_abs] using h

/-- A value close to `exp (a * k ^ α)` determines the index `k` up to a negligible error. -/
lemma index_close {a α δ : ℝ} (A C : ℝ) (ha : 0 < a) (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hC : 0 ≤ C) (L : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ k Y : ℝ, N ^ δ ≤ k → k ≤ N →
      |Real.exp (a * k ^ α) - Y| ≤ 2 * C * N ^ A →
      Real.exp (a * k ^ α) / 2 ≤ Y ∧ Y ≤ 2 * Real.exp (a * k ^ α) ∧ 0 ≤ Real.log Y ∧
        |(Real.log Y / a) ^ (1 / α) - k| ≤ (N ^ L)⁻¹ := by
  have hβ : 1 ≤ 1 / α := by rw [le_div_iff₀ hα]; linarith
  set K := 1 / α * (4 * C / a)
  have hlarge : ∀ᶠ N : ℝ in atTop, 1 / a ≤ (N ^ δ) ^ α :=
    ((tendsto_rpow_atTop hα).comp (tendsto_rpow_atTop hδ)).eventually_ge_atTop _
  filter_upwards [eventually_superpoly ha hα hδ (4 * C) A,
    eventually_superpoly ha hα hδ K (2 * (1 / α - 1) + A + L), hlarge, eventually_ge_atTop 2,
    eventually_ge_atTop (2 / a)] with N h1 h2 h3 h4 h4' k Y hk hkN hY
  have hN0 : 0 < N := by linarith
  have hNδ : 0 < N ^ δ := Real.rpow_pos_of_pos hN0 _
  have hk0 : 0 < k := hNδ.trans_le hk
  set F := Real.exp (a * k ^ α) with hF
  set X := Real.exp (a * (N ^ δ) ^ α) with hX
  have hXF : X ≤ F := Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hNδ.le hk hα.le) ha.le)
  have hF0 : 0 < F := Real.exp_pos _
  have hX0 : 0 < X := Real.exp_pos _
  have hNA : 0 < N ^ A := Real.rpow_pos_of_pos hN0 _
  set x := (Y - F) / F with hx
  have hxabs : |x| ≤ 2 * C * N ^ A / X := by
    rw [hx, abs_div, abs_of_pos hF0, abs_sub_comm]
    exact div_le_div₀ (by positivity) hY hX0 hXF
  have hxhalf : |x| ≤ 1 / 2 := hxabs.trans (by rw [div_le_iff₀ hX0]; linarith)
  have hYx : Y = F * (1 + x) := by rw [hx]; field_simp; ring
  have hx2 := abs_le.1 hxhalf
  have hlogY : Real.log Y = a * k ^ α + Real.log (1 + x) := by
    rw [hYx, Real.log_mul hF0.ne' (by linarith), hF, Real.log_exp]
  have hl := abs_log_one_add_le hxhalf
  have hl1 := abs_le.1 (hl.trans (by linarith : 2 * |x| ≤ 1))
  have hkα : 1 / a ≤ k ^ α := h3.trans (Real.rpow_le_rpow hNδ.le hk hα.le)
  have hkα' : 1 ≤ a * k ^ α := by rw [div_le_iff₀ ha] at hkα; linarith
  have hlog0 : 0 ≤ Real.log Y := by rw [hlogY]; linarith
  refine ⟨by rw [hYx]; nlinarith, by rw [hYx]; nlinarith, hlog0, ?_⟩
  have hkN2 : k ^ α ≤ N := by
    calc k ^ α ≤ N ^ α := Real.rpow_le_rpow hk0.le hkN hα.le
      _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hα1.le
      _ = N := Real.rpow_one N
  have hR : N + 1 / a ≤ N ^ (2 : ℝ) := by
    have : 1 / a ≤ N := by
      have : 1 / a ≤ 2 / a := by gcongr; norm_num
      linarith
    rw [Real.rpow_two]; nlinarith
  have hkeq : k = (k ^ α) ^ (1 / α) := by
    rw [← Real.rpow_mul hk0.le, mul_one_div_cancel hα.ne', Real.rpow_one]
  have hdiff : Real.log Y / a - k ^ α = Real.log (1 + x) / a := by rw [hlogY]; field_simp; ring
  have hmem1 : Real.log Y / a ∈ Set.Icc 0 (N ^ (2 : ℝ)) := by
    refine ⟨by positivity, ?_⟩
    have : Real.log (1 + x) / a ≤ 1 / a := by gcongr; exact hl1.2
    linarith
  have hmem2 : k ^ α ∈ Set.Icc 0 (N ^ (2 : ℝ)) :=
    ⟨by positivity, by have : 0 < 1 / a := by positivity
                       linarith⟩
  have hmain := abs_rpow_sub_le hβ hmem1 hmem2
  rw [← hkeq, hdiff, abs_div, abs_of_pos ha, ← Real.rpow_mul hN0.le] at hmain
  refine hmain.trans ?_
  have hbound : |Real.log (1 + x)| / a ≤ 4 * C / a * N ^ A / X := by
    calc |Real.log (1 + x)| / a ≤ 2 * (2 * C * N ^ A / X) / a := by gcongr; linarith
      _ = _ := by field_simp; ring
  have hNe : N ^ (2 * (1 / α - 1) + A + L) = N ^ (2 * (1 / α - 1)) * N ^ A * N ^ L := by
    rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_natCast]
  rw [hNe] at h2
  have hNL : 0 < N ^ L := pow_pos hN0 L
  calc 1 / α * N ^ (2 * (1 / α - 1)) * (|Real.log (1 + x)| / a)
      ≤ 1 / α * N ^ (2 * (1 / α - 1)) * (4 * C / a * N ^ A / X) := by gcongr
    _ = K * (N ^ (2 * (1 / α - 1)) * N ^ A * N ^ L) / X * (N ^ L)⁻¹ := by
        simp only [K]; field_simp
    _ ≤ 1 * (N ^ L)⁻¹ := by gcongr; rw [div_le_one hX0]; exact h2
    _ = _ := one_mul _

/-- Pairs of indices in one cell which represent the target `D` as a difference (`σ = 1`) or a
sum (`σ = -1`). -/
structure CellPairs (a α δ η : ℝ) (k₀ N : ℕ) (m : ℕ → ℤ) (D σ s : ℝ) (S : Finset (ℕ × ℕ)) :
    Prop where
  tail : ∀ q ∈ S, k₀ ≤ q.1
  lt : ∀ q ∈ S, q.1 < q.2
  le : ∀ q ∈ S, q.2 ≤ N
  eq : ∀ q ∈ S, (m q.2 : ℝ) = D + σ * m q.1
  large : ∀ q ∈ S, (N : ℝ) ^ δ ≤ q.1
  lower : ∀ q ∈ S, D ≤ Real.exp (a * (q.1 : ℝ) ^ α) * (N : ℝ) ^ 2
  upper : ∀ q ∈ S, Real.exp (a * (q.1 : ℝ) ^ α) ≤ D * (N : ℝ) ^ 2
  cell_left : ∀ q ∈ S, s ≤ a * (q.1 : ℝ) ^ α
  cell_right : ∀ q ∈ S, a * (q.1 : ℝ) ^ α ≤ s + (N : ℝ) ^ (-η)

/-- What the pairs in a cell satisfy once `N` is large. -/
structure PairFacts (a α D σ N : ℝ) (L : ℕ) (l k : ℝ) : Prop where
  pos : 0 < D + σ * Real.exp (a * l ^ α)
  target_le : D ≤ 4 * Real.exp (a * N ^ α)
  sum_ratio : σ = -1 → Real.exp (a * l ^ α) ≤ 2 / 3 * D
  log_nonneg : 0 ≤ Real.log (D + σ * Real.exp (a * l ^ α))
  close : |(Real.log (D + σ * Real.exp (a * l ^ α)) / a) ^ (1 / α) - k| ≤ (N ^ L)⁻¹

lemma pair_facts {a α A C δ : ℝ} (ha : 0 < a) (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (L : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (m : ℕ → ℤ), Approx a α A C m → ∀ (D σ : ℝ), 0 < D → σ = 1 ∨ σ = -1 →
      ∀ l k : ℕ, N ^ δ ≤ l → l < k → (k : ℝ) ≤ N → (m k : ℝ) = D + σ * m l →
        PairFacts a α D σ N L l k := by
  filter_upwards [index_close A C ha hα hα1 hδ hC L, eventually_superpoly ha hα hδ (8 * C) A,
    eventually_ge_atTop 1] with N h1 h2 h3 m hm D σ hD hσ l k hl hlk hkN he
  have hN0 : 0 < N := by linarith
  have hl0 : (0 : ℝ) < l := (Real.rpow_pos_of_pos hN0 _).trans_le hl
  have hl1 : 1 ≤ l := by exact_mod_cast hl0
  have hlk' : (l : ℝ) < k := by exact_mod_cast hlk
  have herr : ∀ i : ℕ, 1 ≤ i → (i : ℝ) ≤ N →
      |(m i : ℝ) - Real.exp (a * (i : ℝ) ^ α)| ≤ C * N ^ A := fun i hi hiN =>
    (hm i hi).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg i) hiN hA) hC)
  have el := abs_le.1 (herr l hl1 (hlk'.le.trans hkN))
  have ek := abs_le.1 (herr k (by omega) hkN)
  set Fl := Real.exp (a * (l : ℝ) ^ α) with hFl
  set Fk := Real.exp (a * (k : ℝ) ^ α) with hFk
  have hFlk : Fl ≤ Fk := Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl0.le hlk'.le hα.le) ha.le)
  have hXl : Real.exp (a * (N ^ δ) ^ α) ≤ Fl := Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.rpow_nonneg hN0.le _) hl hα.le) ha.le)
  have hFkN : Fk ≤ Real.exp (a * N ^ α) := Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg k) hkN hα.le) ha.le)
  have hFl0 : 0 < Fl := Real.exp_pos _
  have hclose : |Fk - (D + σ * Fl)| ≤ 2 * C * N ^ A := by
    rcases hσ with rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨g1, g2, g3, g4⟩ := h1 k (D + σ * Fl) (hl.trans hlk'.le) hkN hclose
  have hcl := abs_le.1 hclose
  refine ⟨by linarith, ?_, ?_, g3, g4⟩
  · rcases hσ with rfl | rfl <;> linarith
  · rintro rfl
    linarith

/-- For large `N` the number of pairs in a cell is bounded uniformly in the target. -/
theorem cell_count {a α A C δ η : ℝ} (ha : 0 < a) (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hη : 0 < η) (hA : 0 ≤ A) (hC : 0 ≤ C) (k₀ : ℕ) :
    ∃ B : ℕ, ∀ N : ℕ, B ≤ N → ∀ m : ℕ → ℤ, Approx a α A C m → StrictMonoOn m (Set.Ici k₀) →
      ∀ D σ s : ℝ, 0 < D → σ = 1 ∨ σ = -1 → ∀ S : Finset (ℕ × ℕ),
        CellPairs a α δ η k₀ N m D σ s S → S.card ≤ B := by
  classical
  by_contra hcon
  push Not at hcon
  choose N' hN' m hm hmono D σ' s hD hσ' S hS hcard using hcon
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  let N : ℕ → ℝ := fun j => N' j
  have hN : Tendsto N (U : Filter ℕ) atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono hN' tendsto_id)).mono_left hU
  have hne : ∀ j, (S j).Nonempty := fun j => card_pos.1 (by have := hcard j; omega)
  choose u₀ hu₀ humin using fun j => exists_min_image (S j) Prod.fst (hne j)
  let u : ℕ → ℝ := fun j => (u₀ j).1
  -- a constant sign along the ultrafilter
  obtain ⟨σ, hσ, hσev⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ j in (U : Filter ℕ), σ' j = σ := by
    rcases Ultrafilter.eventually_or.1 (Eventually.of_forall hσ' : ∀ᶠ j in (U : Filter ℕ), _)
      with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, h⟩
  let Λ : ℝ → ℝ := fun x => a * x ^ α
  let F : ℝ → ℝ := fun x => Real.exp (Λ x)
  let lam : ℝ → ℝ := fun x => a * α * x ^ (α - 1)
  have hN1 : ∀ᶠ j in (U : Filter ℕ), 1 ≤ N j := hN.eventually_ge_atTop 1
  have haα : 0 < a * α := mul_pos ha hα
  -- basic facts about the reference index
  have hu : ∀ᶠ j in (U : Filter ℕ), 1 ≤ u j ∧ u j ≤ N j ∧ N j ^ δ ≤ u j := by
    filter_upwards [hN1] with j hj
    have h1 : N j ^ δ ≤ u j := (hS j).large _ (hu₀ j)
    refine ⟨(Real.one_le_rpow hj hδ.le).trans h1, ?_, h1⟩
    have h2 := (hS j).lt _ (hu₀ j)
    have h3 := (hS j).le _ (hu₀ j)
    simp only [u, N]
    exact_mod_cast h2.le.trans h3
  have hlam : ∀ x : ℝ, 1 ≤ x → 0 < lam x ∧ lam x ≤ a * α ∧ a * α / x ≤ lam x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    refine ⟨mul_pos haα (Real.rpow_pos_of_pos hx0 _), ?_, ?_⟩
    · have := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith : α - 1 ≤ 0)
      calc lam x ≤ a * α * 1 := mul_le_mul_of_nonneg_left this haα.le
        _ = _ := mul_one _
    · have h1 : x⁻¹ ≤ x ^ (α - 1) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left h1 haα.le
  let z : ℕ → ℝ := fun j => 1 / (a * u j ^ α)
  have hbig : Tendsto (fun j => a * (N j ^ δ) ^ α) (U : Filter ℕ) atTop :=
    (((tendsto_rpow_atTop hα).comp (tendsto_rpow_atTop hδ)).const_mul_atTop ha).comp hN
  have hz0 : Tendsto z (U : Filter ℕ) (𝓝 0) := by
    have hub : Tendsto (fun j => a * u j ^ α) (U : Filter ℕ) atTop := by
      refine tendsto_atTop_mono' _ ?_ hbig
      filter_upwards [hu, hN1] with j h1 h2
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1.2.2 hα.le) ha.le
    simpa [z, one_div, Pi.inv_def] using hub.inv_tendsto_atTop
  have hfacts : ∀ L : ℕ, ∀ᶠ j in (U : Filter ℕ), ∀ q ∈ S j,
      PairFacts a α (D j) σ (N j) L q.1 q.2 := by
    intro L
    filter_upwards [hN.eventually (pair_facts ha hα hα1 hδ hA hC L), hσev] with j h1 h2 q hq
    exact h1 (m j) (hm j) (D j) σ (hD j) hσ q.1 q.2 ((hS j).large q hq) ((hS j).lt q hq)
      (Nat.cast_le.2 ((hS j).le q hq)) (h2 ▸ (hS j).eq q hq)
  have hinj : ∀ j, ∀ q ∈ S j, ∀ q' ∈ S j, q.1 = q'.1 → q = q' := by
    intro j q hq q' hq' he
    have h1 := (hS j).eq q hq
    have h2 := (hS j).eq q' hq'
    rw [← he] at h2
    have h3 : m j q.2 = m j q'.2 := by exact_mod_cast h1.trans h2.symm
    have h4 := (hmono j).injOn (x₁ := q.2) (x₂ := q'.2)
      (show k₀ ≤ q.2 from ((hS j).tail q hq).trans ((hS j).lt q hq).le)
      (show k₀ ≤ q'.2 from ((hS j).tail q' hq').trans ((hS j).lt q' hq').le) h3
    exact Prod.ext he h4
  -- the abscissa
  let tt : ℕ → ℝ → ℝ := fun j x => lam (u j) * (x - u j)
  have hincr : ∀ᶠ j in (U : Filter ℕ), ∀ q ∈ S j, u j ≤ q.1 ∧
      incr α (tt j q.1) (z j) = Λ q.1 - Λ (u j) := by
    filter_upwards [hu] with j h1 q hq
    have h2 : u j ≤ q.1 := Nat.cast_le.2 (humin j q hq)
    exact ⟨h2, incr_eq ha hα (by linarith) (by linarith)⟩
  have hshort : ∀ᶠ j in (U : Filter ℕ), ∀ q ∈ S j,
      0 ≤ tt j q.1 ∧ tt j q.1 ≤ 2 * N j ^ (-η) := by
    have hpow : ∀ᶠ x in 𝓝 (0 : ℝ), powq (1 / α) x < 2 / α := by
      have := (powq_analyticAt (1 / α) (x := 0) (by norm_num)).continuousAt
      refine this.eventually_lt continuousAt_const ?_
      rw [powq_zero]
      exact div_lt_div_of_pos_right (by norm_num) hα
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hpow
    filter_upwards [hu, hincr, hz0.eventually_lt_const hρ, hN1] with j h1 h2 h3 h4 q hq
    have hu0 : 0 < u j := by linarith [h1.1]
    have hq0 : 0 < (q.1 : ℝ) := by linarith [(h2 q hq).1]
    refine ⟨mul_nonneg (hlam _ h1.1).1.le (by linarith [(h2 q hq).1]), ?_⟩
    set e := Λ q.1 - Λ (u j) with he
    have he0 : 0 ≤ e := sub_nonneg.2 (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hu0.le (h2 q hq).1 hα.le) ha.le)
    have heη : e ≤ N j ^ (-η) := by
      have g1 := (hS j).cell_right q hq
      have g2 := (hS j).cell_left _ (hu₀ j)
      simp only [he, Λ, u, N]
      linarith
    have he1 : e ≤ 1 := heη.trans (Real.rpow_le_one_of_one_le_of_nonpos h4 (by linarith))
    have hinv := incrInv_eq (h := e) ha hα hu0 (by simp only [he, Λ]; ring_nf; positivity)
    have hback : ((a * u j ^ α + e) / a) ^ (1 / α) = (q.1 : ℝ) := by
      have : (a * u j ^ α + e) / a = (q.1 : ℝ) ^ α := by simp only [he, Λ]; field_simp; ring
      rw [this, ← Real.rpow_mul hq0.le, mul_one_div_cancel hα.ne', Real.rpow_one]
    rw [hback] at hinv
    have ht : tt j q.1 = incrInv α (z j) e := hinv.symm
    have hz1 : 0 < z j := by positivity
    have hzs : powq (1 / α) (z j * e) ≤ 2 / α := by
      refine (hball ?_).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      nlinarith
    rw [ht, incrInv]
    calc α * e * powq (1 / α) (z j * e) ≤ α * e * (2 / α) := by gcongr
      _ = 2 * e := by field_simp
      _ ≤ _ := by gcongr
  have hsep : ∀ᶠ j in (U : Filter ℕ), ∀ q ∈ S j, ∀ q' ∈ S j, q ≠ q' →
      a * α / N j ≤ |tt j q.1 - tt j q'.1| := by
    filter_upwards [hu, hN1] with j h1 h2 q hq q' hq' hqq
    have hne' : q.1 ≠ q'.1 := fun h => hqq (hinj j q hq q' hq' h)
    have h3 : (1 : ℝ) ≤ |(q.1 : ℝ) - q'.1| := by
      have : (1 : ℤ) ≤ |(q.1 : ℤ) - q'.1| := Int.one_le_abs (by omega)
      exact_mod_cast this
    have h4 : tt j q.1 - tt j q'.1 = lam (u j) * ((q.1 : ℝ) - q'.1) := by simp only [tt]; ring
    rw [h4, abs_mul, abs_of_pos (hlam _ h1.1).1]
    have h5 : a * α / N j ≤ a * α / u j :=
      div_le_div_of_nonneg_left haα.le (by linarith [h1.1]) h1.2.1
    calc a * α / N j ≤ lam (u j) * 1 := by linarith [(hlam _ h1.1).2.2]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (hlam _ h1.1).1.le
  have hx1 : ∀ᶠ j in (U : Filter ℕ), |u j / N j| ≤ 1 ∧ |1 / (lam (u j) * N j)| ≤ 1 / (a * α) := by
    filter_upwards [hu, hN1] with j h1 h2
    have hu0 : 0 < u j := by linarith [h1.1]
    have hl := hlam _ h1.1
    refine ⟨by rw [abs_of_nonneg (by positivity), div_le_one (by linarith)]; exact h1.2.1, ?_⟩
    have hlN : a * α ≤ lam (u j) * N j := by
      have := hl.2.2
      rw [div_le_iff₀ hu0] at this
      exact this.trans (mul_le_mul_of_nonneg_left h1.2.1 hl.1.le)
    rw [abs_of_nonneg (one_div_nonneg.2 (haα.le.trans hlN))]
    exact one_div_le_one_div_of_le haα hlN
  have hFpos : ∀ x, 0 < F x := fun x => Real.exp_pos _
  -- split according to which term sets the scale
  rcases Ultrafilter.eventually_or.1 (Eventually.of_forall (fun j => le_total (F (u j)) (D j)) :
    ∀ᶠ j in (U : Filter ℕ), F (u j) ≤ D j ∨ D j ≤ F (u j)) with hcase | hcase
  · -- the target sets the scale
    let w : ℕ → ℝ := fun j => F (u j) / D j
    let v : ℕ → ℝ := fun j => (Real.log (D j) / a) ^ (1 / α)
    let ζ : ℕ → ℝ := fun j => 1 / (a * v j ^ α)
    have hlogD : Tendsto (fun j => Real.log (D j)) (U : Filter ℕ) atTop := by
      refine tendsto_atTop_mono' _ ?_ hbig
      filter_upwards [hu, hN1, hcase] with j h1 h2 h3
      rw [Real.le_log_iff_exp_le (hD j)]
      refine le_trans (Real.exp_le_exp.2 ?_) h3
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1.2.2 hα.le) ha.le
    set c : ℝ := (1 + 2 / a) ^ (1 / α)
    have hc0 : 0 ≤ c := by positivity
    have hv : ∀ᶠ j in (U : Filter ℕ), 1 ≤ v j ∧ a * v j ^ α = Real.log (D j) ∧ v j ≤ c * N j := by
      filter_upwards [hlogD.eventually_ge_atTop a, hfacts 0, hN1] with j h1 h2 h3
      have h4 : 1 ≤ Real.log (D j) / a := by rw [le_div_iff₀ ha]; linarith
      refine ⟨Real.one_le_rpow h4 (by positivity), ?_, ?_⟩
      · simp only [v]
        rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hα.ne', Real.rpow_one]
        field_simp
      · have hNα : 1 ≤ N j ^ α := Real.one_le_rpow h3 hα.le
        have h5 : Real.log (D j) ≤ 2 + a * N j ^ α := by
          have := Real.log_le_log (hD j) (h2 _ (hu₀ j)).target_le
          rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at this
          have h6 : Real.log 4 ≤ 2 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            have := Real.add_one_le_exp (1 : ℝ)
            have h7 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            rw [h7]; nlinarith
          linarith
        have h6 : Real.log (D j) / a ≤ (1 + 2 / a) * N j ^ α := by
          rw [div_le_iff₀ ha]
          have : (1 + 2 / a) * N j ^ α * a = a * N j ^ α + 2 * N j ^ α := by field_simp
          rw [this]; linarith
        calc v j ≤ ((1 + 2 / a) * N j ^ α) ^ (1 / α) :=
              Real.rpow_le_rpow (by linarith) h6 (by positivity)
          _ = c * N j := by
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by linarith),
                mul_one_div_cancel hα.ne', Real.rpow_one]
    have hζ0 : Tendsto ζ (U : Filter ℕ) (𝓝 0) := by
      refine (tendsto_inv_atTop_zero.comp hlogD).congr' ?_
      filter_upwards [hv] with j hj
      simp only [Function.comp, ζ, hj.2.1, one_div]
    have hw : ∀ᶠ j in (U : Filter ℕ), w j ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [hcase] with j hj
      exact ⟨(div_pos (hFpos _) (hD j)).le, (div_le_one (hD j)).2 hj⟩
    obtain ⟨r, hr, hr'⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map w) hw
    have hwr : Tendsto w (U : Filter ℕ) (𝓝 r) := hr'
    have hσr : -1 < σ * r := by
      rcases hσ with h | h
      · rw [h]; linarith [hr.1]
      · have : r ≤ 2 / 3 := by
          refine le_of_tendsto hwr ?_
          filter_upwards [hfacts 0] with j hj
          rw [div_le_iff₀ (hD j)]
          exact (hj _ (hu₀ j)).sum_ratio h
        rw [h]; linarith
    let φ : ℕ × ℕ → ℤ × ℤ := fun q => (q.1, q.2)
    have hφ : Function.Injective φ := by
      rintro ⟨q1, q2⟩ ⟨r1, r2⟩ h
      simp only [φ, Prod.mk.injEq, Nat.cast_inj] at h
      exact Prod.ext h.1 h.2
    refine CellData.not_unbounded (U := U) (N := N) (G := graphA α σ)
      (p := fun j => (w j, z j, ζ j)) (p₀ := (r, 0, 0)) (η := η) (K := 2) (c := a * α)
      (B := 1 + 1 / (a * α) + c + c / (a * α))
      (x0 := fun j => u j / N j) (x1 := fun j => 1 / (lam (u j) * N j))
      (y0 := fun j => v j / N j) (y1 := fun j => w j / (lam (v j) * N j))
      (S := fun j => (S j).image φ) (t := fun j s => tt j s.1)
      (y := fun j s => lam (v j) * (s.2 - v j) / w j)
      { tendsto_N := hN
        tendsto_p := hwr.prodMk_nhds (hz0.prodMk_nhds hζ0)
        smooth := graphA_contDiffAt hα.ne' hσr
        eta_pos := hη
        sep_pos := haα
        bound := ?_
        ne_zero := ?_
        coord := ?_
        short := ?_
        near := ?_
        sep := ?_ } ?_ ?_
    · have h0 : 0 ≤ 1 / (a * α) := by positivity
      have h0' : 0 ≤ c / (a * α) := by positivity
      filter_upwards [hx1, hv, hN1, hw] with j h1 h2 h3 h4
      have hN0 : 0 < N j := by linarith
      have hv0 : 0 < v j := by linarith [h2.1]
      have hl := hlam _ h2.1
      refine ⟨by linarith [h1.1], by linarith [h1.2], ?_, ?_⟩
      · rw [abs_of_nonneg (by positivity)]
        have : v j / N j ≤ c := by rw [div_le_iff₀ hN0]; exact h2.2.2
        linarith
      · rw [abs_of_nonneg (div_nonneg h4.1 (mul_nonneg hl.1.le hN0.le))]
        have h5 : a * α ≤ lam (v j) * v j := by
          have := hl.2.2; rwa [div_le_iff₀ hv0] at this
        have : w j / (lam (v j) * N j) ≤ c / (a * α) := by
          rw [div_le_div_iff₀ (mul_pos hl.1 hN0) haα]
          calc w j * (a * α) ≤ 1 * (lam (v j) * v j) :=
                mul_le_mul h4.2 h5 haα.le zero_le_one
            _ ≤ 1 * (lam (v j) * (c * N j)) := by
                have := mul_le_mul_of_nonneg_left h2.2.2 hl.1.le
                linarith
            _ = _ := by ring
        linarith
    · filter_upwards [hu, hv, hN1] with j h1 h2 h3
      have hN0 : 0 < N j := by linarith
      exact ⟨(one_div_pos.2 (mul_pos (hlam _ h1.1).1 hN0)).ne',
        (div_pos (div_pos (hFpos _) (hD j)) (mul_pos (hlam _ h2.1).1 hN0)).ne'⟩
    · filter_upwards [hu, hv, hN1] with j h1 h2 h3 s hs
      have hN0 : 0 < N j := by linarith
      have hl1 := (hlam _ h1.1).1
      have hl2 := (hlam _ h2.1).1
      have hw0 : 0 < w j := div_pos (hFpos _) (hD j)
      constructor
      · simp only [tt]; field_simp; ring
      · field_simp; ring
    · filter_upwards [hshort] with j h1 s hs
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hs
      simpa [φ] using h1 q hq
    · intro L
      filter_upwards [hfacts (L + 3), hv, hN1, hN.eventually_ge_atTop (a * α), hincr, hu]
        with j h1 h2 h3 h4 h5 h6 s hs
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hs
      have hN0 : 0 < N j := by linarith
      have hl := hlam _ h2.1
      have hw0 : 0 < w j := div_pos (hFpos _) (hD j)
      obtain ⟨f1, -, -, f4, f5⟩ := h1 q hq
      set Y := D j + σ * Real.exp (a * (q.1 : ℝ) ^ α)
      set κ := (Real.log Y / a) ^ (1 / α)
      have hYD : 1 + σ * w j * Real.exp (incr α (tt j q.1) (z j)) = Y / D j := by
        rw [(h5 q hq).2, Real.exp_sub]
        simp only [w, F, Y, Λ]
        have := (hD j).ne'
        have := (Real.exp_pos (a * u j ^ α)).ne'
        field_simp
      have hG : w j * graphA α σ (tt j q.1, (w j, z j, ζ j)) = lam (v j) * (κ - v j) := by
        have g1 := incrInv_eq (a := a) (α := α) (u := v j) (h := Real.log (Y / D j)) ha hα
          (by linarith [h2.1]) (by rw [h2.2.1, Real.log_div f1.ne' (hD j).ne']; linarith)
        rw [h2.2.1, Real.log_div f1.ne' (hD j).ne', add_sub_cancel, ← h2.2.1] at g1
        change _ = a * α * v j ^ (α - 1) * (κ - v j)
        have g2 : Real.log Y - a * v j ^ α = σ * w j * Real.exp (incr α (tt j q.1) (z j)) *
            logq (σ * w j * Real.exp (incr α (tt j q.1) (z j))) := by
          rw [mul_logq, hYD, Real.log_div f1.ne' (hD j).ne', h2.2.1]
        rw [← g1, incrInv, g2]
        simp only [graphA]
        rw [← mul_logq]
        ring
      have hG' : graphA α σ (tt j q.1, (w j, z j, ζ j)) = lam (v j) * (κ - v j) / w j := by
        rw [← hG]; field_simp
      have hwinv : 1 / w j ≤ N j ^ 2 := by
        have := (hS j).lower _ (hu₀ j)
        simp only [w, one_div_div]
        rw [div_le_iff₀ (hFpos _), mul_comm]
        exact this
      change |lam (v j) * (((q.2 : ℕ) : ℤ) - v j) / w j - _| ≤ _
      change |_ - graphA α σ (tt j (((q.1 : ℕ) : ℤ) : ℝ), (w j, z j, ζ j))| ≤ _
      rw [Int.cast_natCast, Int.cast_natCast, hG']
      have e1 : lam (v j) * ((q.2 : ℝ) - v j) / w j - lam (v j) * (κ - v j) / w j =
          -(lam (v j) * (1 / w j) * (κ - q.2)) := by ring
      rw [e1, abs_neg, abs_mul, abs_of_pos (mul_pos hl.1 (one_div_pos.2 hw0))]
      calc lam (v j) * (1 / w j) * |κ - q.2|
          ≤ N j * N j ^ 2 * ((N j) ^ (L + 3))⁻¹ := by
            have := hl.2.1.trans h4
            gcongr
        _ = ((N j) ^ L)⁻¹ := by field_simp; ring
    · filter_upwards [hsep] with j h1 s hs s' hs' hne'
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hs
      obtain ⟨q', hq', rfl⟩ := mem_image.1 hs'
      simpa [φ] using h1 q hq q' hq' (fun h => hne' (by rw [h]))
    · intro H b hb
      simp only [graphA_limit hα.ne'] at hb
      exact limitGraph_transcendental hσ (Or.inl rfl) hr.1 hσr H b hb
    · intro n
      filter_upwards [hU (eventually_ge_atTop n)] with j hj
      rw [card_image_of_injective _ hφ]
      exact hj.trans (hcard j).le
  · -- the reference frequency sets the scale, so the target is a difference
    have hσ1 : σ = 1 := by
      rcases hσ with h | h
      · exact h
      · obtain ⟨j, h1, h2⟩ := ((hfacts 0).and hcase).exists
        have h3 := (h1 _ (hu₀ j)).sum_ratio h
        have h4 := hD j
        have h5 : D j ≤ Real.exp (a * ((u₀ j).1 : ℝ) ^ α) := h2
        linarith
    let w : ℕ → ℝ := fun j => D j / F (u j)
    have hw : ∀ᶠ j in (U : Filter ℕ), w j ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [hcase] with j hj
      exact ⟨(div_pos (hD j) (hFpos _)).le, (div_le_one (hFpos _)).2 hj⟩
    obtain ⟨r, hr, hr'⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map w) hw
    have hwr : Tendsto w (U : Filter ℕ) (𝓝 r) := hr'
    let φ : ℕ × ℕ → ℤ × ℤ := fun q => (q.1, q.2 - q.1)
    have hφ : Function.Injective φ := by
      rintro ⟨q1, q2⟩ ⟨r1, r2⟩ h
      simp only [φ, Prod.mk.injEq] at h
      exact Prod.ext (by simp only; omega) (by simp only; omega)
    refine CellData.not_unbounded (U := U) (N := N) (G := graphB α)
      (p := fun j => (w j, z j, 0)) (p₀ := (r, 0, 0)) (η := η) (K := 2) (c := a * α)
      (B := 1 + 1 / (a * α))
      (x0 := fun j => u j / N j) (x1 := fun j => 1 / (lam (u j) * N j))
      (y0 := fun _ => 0) (y1 := fun j => w j / (lam (u j) * N j))
      (S := fun j => (S j).image φ) (t := fun j s => tt j s.1)
      (y := fun j s => lam (u j) * s.2 / w j)
      { tendsto_N := hN
        tendsto_p := hwr.prodMk_nhds (hz0.prodMk_nhds tendsto_const_nhds)
        smooth := graphB_contDiffAt hα.ne' hr.1
        eta_pos := hη
        sep_pos := haα
        bound := ?_
        ne_zero := ?_
        coord := ?_
        short := ?_
        near := ?_
        sep := ?_ } ?_ ?_
    · have h0 : 0 ≤ 1 / (a * α) := by positivity
      filter_upwards [hx1, hu, hN1, hw] with j h1 h2 h3 h4
      have hN0 : 0 < N j := by linarith
      have hl := (hlam _ h2.1).1
      refine ⟨by linarith [h1.1], by linarith [h1.2], by rw [abs_zero]; linarith, ?_⟩
      have h5 : w j / (lam (u j) * N j) = w j * (1 / (lam (u j) * N j)) := by ring
      rw [h5, abs_mul, abs_of_nonneg h4.1]
      nlinarith [h1.2, abs_nonneg (1 / (lam (u j) * N j)), h4.1, h4.2]
    · filter_upwards [hu, hN1] with j h1 h3
      have hN0 : 0 < N j := by linarith
      exact ⟨(one_div_pos.2 (mul_pos (hlam _ h1.1).1 hN0)).ne',
        (div_pos (div_pos (hD j) (hFpos _)) (mul_pos (hlam _ h1.1).1 hN0)).ne'⟩
    · filter_upwards [hu, hN1] with j h1 h3 s hs
      have hN0 : 0 < N j := by linarith
      have hl1 := (hlam _ h1.1).1
      have hw0 : 0 < w j := div_pos (hD j) (hFpos _)
      constructor
      · simp only [tt]; field_simp; ring
      · field_simp; ring
    · filter_upwards [hshort] with j h1 s hs
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hs
      simpa [φ] using h1 q hq
    · intro L
      filter_upwards [hfacts (L + 3), hN1, hN.eventually_ge_atTop (a * α), hincr, hu]
        with j h1 h3 h4 h5 h6 s hs
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hs
      have hN0 : 0 < N j := by linarith
      have hl := hlam _ h6.1
      have hu0 : 0 < u j := by linarith [h6.1]
      have hq0 : 0 < (q.1 : ℝ) := by linarith [(h5 q hq).1]
      have hw0 : 0 < w j := div_pos (hD j) (hFpos _)
      obtain ⟨f1, -, -, f4, f5⟩ := h1 q hq
      rw [hσ1, one_mul] at f1 f4 f5
      have hFq := Real.exp_pos (a * (q.1 : ℝ) ^ α)
      set Y := D j + Real.exp (a * (q.1 : ℝ) ^ α)
      set κ := (Real.log Y / a) ^ (1 / α)
      have hi := (h5 q hq).2
      have hYF : 1 + w j * Real.exp (-incr α (tt j q.1) (z j)) =
          Y / Real.exp (a * (q.1 : ℝ) ^ α) := by
        rw [hi, neg_sub, Real.exp_sub]
        simp only [w, F, Y, Λ]
        have := (Real.exp_pos (a * u j ^ α)).ne'
        field_simp
        ring
      have huα : 0 < u j ^ α := Real.rpow_pos_of_pos hu0 _
      have hqα : 0 < (q.1 : ℝ) ^ α := Real.rpow_pos_of_pos hq0 _
      have hzi : z j / (1 + z j * incr α (tt j q.1) (z j)) = 1 / (a * (q.1 : ℝ) ^ α) := by
        rw [hi]
        have e : 1 + z j * (Λ q.1 - Λ (u j)) = (a * (q.1 : ℝ) ^ α) / (a * u j ^ α) := by
          simp only [z, Λ]; field_simp; ring
        rw [e]
        simp only [z]
        field_simp
      have hbase : 1 + z j * tt j q.1 / α = q.1 / u j := by
        simp only [z, tt, lam]
        rw [Real.rpow_sub_one hu0.ne']
        field_simp
        ring
      have hratio : ((q.1 : ℝ) / u j) ^ (1 - α) * lam q.1 = lam (u j) := by
        have e1 : (1 - α) = -(α - 1) := by ring
        rw [e1, Real.rpow_neg (by positivity), Real.div_rpow hq0.le hu0.le]
        have := Real.rpow_pos_of_pos hq0 (α - 1)
        have := Real.rpow_pos_of_pos hu0 (α - 1)
        simp only [lam]
        field_simp
      have hG : w j * graphB α (tt j q.1, (w j, z j, 0)) = lam (u j) * (κ - q.1) := by
        have g0 : Real.log (Y / Real.exp (a * (q.1 : ℝ) ^ α)) =
            Real.log Y - a * (q.1 : ℝ) ^ α := by
          rw [Real.log_div f1.ne' hFq.ne', Real.log_exp]
        have g1 := incrInv_eq (a := a) (α := α) (u := q.1)
          (h := Real.log (Y / Real.exp (a * (q.1 : ℝ) ^ α))) ha hα hq0 (by rw [g0]; linarith)
        have g2 : a * (q.1 : ℝ) ^ α + Real.log (Y / Real.exp (a * (q.1 : ℝ) ^ α)) =
            Real.log Y := by rw [g0]; ring
        rw [g2] at g1
        have g3 : lam (u j) * (κ - q.1) =
            ((q.1 : ℝ) / u j) ^ (1 - α) * (a * α * (q.1 : ℝ) ^ (α - 1) * (κ - q.1)) := by
          rw [← hratio]; ring
        rw [g3, ← g1, incrInv, ← hYF]
        simp only [graphB]
        rw [hzi, hbase, ← mul_logq]
        ring
      have hG' : graphB α (tt j q.1, (w j, z j, 0)) = lam (u j) * (κ - q.1) / w j := by
        rw [← hG]; field_simp
      have hwinv : 1 / w j ≤ N j ^ 2 := by
        have := (hS j).upper _ (hu₀ j)
        simp only [w, one_div_div]
        rw [div_le_iff₀ (hD j), mul_comm]
        exact this
      change |lam (u j) * (((((q.2 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ) : ℤ)) : ℝ) / w j - _| ≤ _
      change |_ - graphB α (tt j (((q.1 : ℕ) : ℤ) : ℝ), (w j, z j, 0))| ≤ _
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hG']
      have e1 : lam (u j) * ((q.2 : ℝ) - q.1) / w j - lam (u j) * (κ - q.1) / w j =
          -(lam (u j) * (1 / w j) * (κ - q.2)) := by ring
      rw [e1, abs_neg, abs_mul, abs_of_pos (mul_pos hl.1 (one_div_pos.2 hw0))]
      calc lam (u j) * (1 / w j) * |κ - q.2|
          ≤ N j * N j ^ 2 * ((N j) ^ (L + 3))⁻¹ := by
            have := hl.2.1.trans h4
            gcongr
        _ = ((N j) ^ L)⁻¹ := by field_simp; ring
    · filter_upwards [hsep] with j h1 s hs s' hs' hne'
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hs
      obtain ⟨q', hq', rfl⟩ := mem_image.1 hs'
      simpa [φ] using h1 q hq q' hq' (fun h => hne' (by rw [h]))
    · intro H b hb
      simp only [graphB_limit hα.ne'] at hb
      exact limitGraph_transcendental (Or.inl rfl) (Or.inr rfl) hr.1 (by linarith [hr.1]) H b hb
    · intro n
      filter_upwards [hU (eventually_ge_atTop n)] with j hj
      rw [card_image_of_injective _ hφ]
      exact hj.trans (hcard j).le

end ErdosStretchedExponentialFrequencies
