import Conjectures.AugmentedChowSimplexMinimum.Chow
import Conjectures.AugmentedChowSimplexMinimum.Compare

/-!
# The γ-polynomial of the augmented Chow polynomial

The γ-coefficients of the left augmented Chow polynomial are linear functionals of the `cd`-index. They are
combinations with nonnegative coefficients of the numbers `⟨g_m^k w, Φ⟩`, which are the coefficients of the
polynomials `N_w(Φ)`.
-/

namespace AugmentedChowSimplexMinimum

open Polynomial Finset W

set_option linter.unusedSectionVars false

/-- The sequence `γ` is the sequence of γ-coefficients of `p`, a polynomial that is symmetric of degree `d`:
`p = ∑ γ_q t ^ q (1 + t) ^ (d - 2 q)` over `0 ≤ q ≤ d / 2`, and `γ_q = 0` for `q > d / 2`. -/
def IsGamma (d : ℕ) (p : ℝ[X]) (γ : ℕ → ℝ) : Prop :=
  (∀ q, d < 2 * q → γ q = 0) ∧ p = ∑ q ∈ range (d / 2 + 1), C (γ q) * (X ^ q * (1 + X) ^ (d - 2 * q))

/-- The γ-coefficients are determined by the polynomial. -/
theorem IsGamma.unique {d : ℕ} {p : ℝ[X]} {γ δ : ℕ → ℝ} (h : IsGamma d p γ) (h' : IsGamma d p δ) : γ = δ := by
  funext q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  by_cases hq : d < 2 * q
  · rw [h.1 q hq, h'.1 q hq]
  have h1 : ∑ i ∈ range (d / 2 + 1), C (γ i - δ i) * (X ^ i * (1 + X : ℝ[X]) ^ (d - 2 * i)) = 0 := by
    simp only [C_sub, sub_mul, sum_sub_distrib]
    rw [← h.2, ← h'.2, sub_self]
  have h2 := congrArg (fun f => f.coeff q) h1
  simp only [finsetSum_coeff, coeff_C_mul, coeff_zero] at h2
  rw [sum_eq_single q] at h2
  · have h3 : (X ^ q * (1 + X : ℝ[X]) ^ (d - 2 * q)).coeff q = 1 := by
      have := coeff_X_pow_mul ((1 + X : ℝ[X]) ^ (d - 2 * q)) q 0
      rw [zero_add] at this
      rw [this, coeff_zero_eq_eval_zero]; simp
    rw [h3, mul_one] at h2
    exact sub_eq_zero.1 h2
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with h3 | h3
    · rw [ih i h3, sub_self, zero_mul]
    · rw [coeff_X_pow_mul', ite_eq_right (by omega), mul_zero]
  · intro h3; exact absurd (mem_range.2 (by omega)) h3

/-- `∑ p_q t ^ q (1 + t) ^ (d - 2 q)`. -/
noncomputable def gexp (d : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := ∑ q ∈ range (d / 2 + 1), C (p.coeff q) * (X ^ q * (1 + X) ^ (d - 2 * q))
  map_add' p p' := by simp only [coeff_add, C_add, add_mul, sum_add_distrib]
  map_smul' a p := by
    rw [RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun q _ => by rw [coeff_smul, smul_eq_mul, C_mul, smul_eq_C_mul, mul_assoc]

lemma gexp_apply (d : ℕ) (p : ℝ[X]) :
    gexp d p = ∑ q ∈ range (d / 2 + 1), C (p.coeff q) * (X ^ q * (1 + X) ^ (d - 2 * q)) := rfl

lemma isGamma_gexp {d : ℕ} {p : ℝ[X]} (h : Lo d p) : IsGamma d (gexp d p) fun q => p.coeff q := ⟨h, rfl⟩

lemma gexp_succ {d : ℕ} {p : ℝ[X]} (h : Lo d p) : gexp (d + 1) p = (1 + X) * gexp d p := by
  have h1 : ∀ m, d / 2 + 1 ≤ m → m ≤ (d + 1) / 2 + 1 →
      ∑ q ∈ range m, C (p.coeff q) * (X ^ q * (1 + X : ℝ[X]) ^ (d + 1 - 2 * q)) =
        ∑ q ∈ range (d / 2 + 1), C (p.coeff q) * (X ^ q * (1 + X) ^ (d + 1 - 2 * q)) := fun m hm _ =>
    (sum_subset (range_mono hm) fun q _ hq => by
      rw [mem_range] at hq
      rw [h q (by omega), C_0, zero_mul]).symm
  rw [gexp_apply, h1 _ (by omega) le_rfl, gexp_apply, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [mem_range] at hq
  rw [show d + 1 - 2 * q = d - 2 * q + 1 by omega, pow_succ]; ring

lemma gexp_mul_X (d : ℕ) (p : ℝ[X]) : gexp (d + 2) (X * p) = X * gexp d p := by
  rw [gexp_apply, gexp_apply, show (d + 2) / 2 + 1 = d / 2 + 1 + 1 by omega, sum_range_succ', mul_sum]
  simp only [coeff_X_mul, mul_coeff_zero, coeff_X_zero, zero_mul, C_0, add_zero]
  refine sum_congr rfl fun q _ => ?_
  rw [show d + 2 - 2 * (q + 1) = d - 2 * q by omega, pow_succ]; ring

lemma gexp_gam_d (w : W) : gexp (w.deg + 2) (gam (d w)) = gam (d w) := by
  rw [gam_d, actD_apply]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    rw [gexp_apply, sum_eq_single (w.deg / 2 + 1)]
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl, show w.deg + 2 - 2 * (w.deg / 2 + 1) = 0 by omega, pow_zero, mul_one]
    · intro q _ hq
      rw [coeff_C_mul_X_pow, ite_eq_right hq, C_0, zero_mul]
    · intro h1; exact absurd (mem_range.2 (by omega)) h1
  · rw [map_zero]

/-- The γ-polynomial of the left augmented Chow polynomial, on words. -/
noncomputable def gaug : W → ℝ[X]
  | W.one => 1
  | W.c w => gaug w + gam (d w)
  | W.d w => 2 * (X * gaug w) + gam (d w)

lemma Lo_gaug (w : W) : Lo (w.deg + 1) (gaug w) := by
  induction w with
  | one => exact Lo_one.mono (by simp)
  | c w ih => exact (ih.mono (by simp)).add ((Lo_gam (d w)).mono (by simp))
  | d w ih =>
    refine Lo.add (fun i hi => ?_) ((Lo_gam (d w)).mono (by simp))
    rw [deg_d] at hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [← map_ofNat C 2, coeff_C_mul, coeff_X_mul, ih j (by omega), mul_zero]

theorem augW_eq_gexp (w : W) : augW w = gexp (w.deg + 1) (gaug w) := by
  induction w with
  | one =>
    have h := gexp_succ Lo_one
    rw [augW_one, gaug, deg_one, h, gexp_apply]; simp
  | c w ih =>
    rw [augW_c, gaug, map_add, deg_c, gexp_gam_d, gexp_succ (Lo_gaug w), ih]
  | d w ih =>
    have h1 : (2 : ℝ[X]) * (X * gaug w) = (2 : ℝ) • (X * gaug w) := by rw [smul_eq_C_mul, map_ofNat]
    rw [augW_d, gaug, map_add, h1, map_smul, deg_d, show w.deg + 2 + 1 = w.deg + 1 + 2 by ring, gexp_mul_X,
      show w.deg + 1 + 2 = w.deg + 2 + 1 by ring, gexp_succ ((Lo_gam (d w)).mono (by simp)), gexp_gam_d, ih,
      smul_eq_C_mul, map_ofNat]
    ring

lemma ev_augW {n : ℕ} {φ : CD} (h : Hom n φ) : ev augW φ = gexp (n + 1) (ev gaug φ) := by
  rw [ev_map]
  exact h.congr fun w hw => by rw [augW_eq_gexp, hw]

lemma Lo_ev_gaug {n : ℕ} {φ : CD} (h : Hom n φ) : Lo (n + 1) (ev gaug φ) := by
  rw [h.ev_eq]
  refine Lo_ev _ _ fun w => ?_
  split_ifs with h1
  · rw [← h1]; exact Lo_gaug w
  · exact fun i _ => coeff_zero i

/-- The γ-coefficients of the left augmented Chow polynomial, from the `cd`-index. -/
theorem isGamma_ev_augW {n : ℕ} {φ : CD} (h : Hom n φ) :
    IsGamma (n + 1) (ev augW φ) fun q => (ev gaug φ).coeff q := by
  rw [ev_augW h]; exact isGamma_gexp (Lo_ev_gaug h)

/-! ### Positivity -/

/-- The sum of the terms of a `cd`-polynomial that end in `v`, with `v` removed. -/
noncomputable def quoR (v : W) (φ : CD) : CD := ev (sfx mon v) φ

lemma ev_quoR {N : Type*} [AddCommGroup N] [Module ℝ N] (B : W → N) (v : W) (φ : CD) :
    ev B (quoR v φ) = ev (sfx B v) φ := by
  rw [quoR, ev_map]
  congr 1; congr 1; funext w
  rw [← sfx_map]; simp only [ev_mon]

lemma NN_quoR (v w : W) (φ : CD) : NN w (quoR v φ) = NN (w * v) φ := by
  rw [NN, NN, ev_quoR]
  congr 1; congr 1; funext u
  exact (sfx_mul gam w v u).symm

lemma Hom_quoR {n : ℕ} {φ : CD} (v : W) (h : Hom (n + v.deg) φ) : Hom n (quoR v φ) := by
  rw [Hom, ev_quoR, quoR]
  refine h.congr fun w hw => sfx_congr v w fun u hu => ?_
  rw [ite_eq_left (by omega)]

lemma quoR_zero {n : ℕ} {φ : CD} (v : W) (h : Hom n φ) (hv : n < v.deg) : quoR v φ = 0 := by
  rw [quoR, h.congr (B' := fun _ => (0 : CD)) fun w hw => sfx_deg _ (by omega), ev_zero_fun]

lemma ev_split {N : Type*} [AddCommGroup N] [Module ℝ N] (B : W → N) {n : ℕ} {φ : CD} (h : Hom (n + 1) φ) :
    ev B φ = ev (fun u => B (c u)) (quoR (c W.one) φ) + ev (fun u => B (d u)) (quoR (d W.one) φ) := by
  rw [ev_quoR, ev_quoR, ← ev_add_fun]
  refine h.congr fun w hw => ?_
  cases w with
  | one => simp at hw
  | c u => simp [sfx]
  | d u => simp [sfx]

lemma PNN_gam_d {n : ℕ} {φ : CD} (h : Hom n φ) (h1 : PNN (ev gam φ)) : PNN (ev (fun u => gam (d u)) φ) := by
  have h2 : ev (fun u => gam (d u)) φ = actD n (ev gam φ) := by
    rw [ev_map]; exact h.congr fun w hw => by rw [gam_d, hw]
  rw [h2]
  intro i
  rw [coeff_actD]
  split_ifs
  · exact h1 _
  · exact le_rfl

/-- The γ-coefficients are nonnegative if all numbers `⟨g_m^k w, φ⟩` are nonnegative. -/
theorem PNN_gaug {n : ℕ} : ∀ {φ : CD}, Hom n φ → (∀ w, PNN (NN w φ)) → PNN (ev gaug φ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro φ h h1
  cases n with
  | zero =>
    rw [h.congr (B' := gam) fun w hw => ?_, ← NN_one]
    · exact h1 _
    · cases w with
      | one => rfl
      | c w => simp at hw
      | d w => simp at hw
  | succ n =>
    have hc : Hom n (quoR (c W.one) φ) := Hom_quoR _ h
    have h2 : ∀ v w, PNN (NN w (quoR v φ)) := fun v w => by rw [NN_quoR]; exact h1 _
    have h3 : ∀ v, PNN (ev gam (quoR v φ)) := fun v => by rw [← NN_one]; exact h2 v _
    rw [ev_split gaug h]
    refine PNN.add ?_ ?_
    · have h4 : (fun u => gaug (c u)) = fun u => gaug u + gam (d u) := rfl
      rw [h4, ev_add_fun]
      exact (ih n (by omega) hc (h2 _)).add (PNN_gam_d hc (h3 _))
    · cases n with
      | zero => rw [quoR_zero (d W.one) h (by simp), map_zero]; exact PNN.zero
      | succ n =>
        have hd : Hom n (quoR (d W.one) φ) := Hom_quoR _ h
        have h4 : (fun u => gaug (d u)) = fun u => (2 : ℝ) • (X * gaug u) + gam (d u) := by
          funext u; rw [gaug, smul_eq_C_mul, map_ofNat]
        have h5 := ev_map (LinearMap.mulLeft ℝ (X : ℝ[X])) gaug (quoR (d W.one) φ)
        simp only [LinearMap.mulLeft_apply] at h5
        rw [h4, ev_add_fun, ev_smul_fun, ← h5]
        refine PNN.add (fun i => ?_) (PNN_gam_d hd (h3 _))
        rw [coeff_smul]
        refine mul_nonneg two_pos.le ?_
        cases i with
        | zero => simp
        | succ i => rw [coeff_X_mul]; exact ih n (by omega) hd (h2 _) i

lemma gaug_le {n : ℕ} {φ ψ : CD} (hφ : Hom n φ) (hψ : Hom n ψ) (h : ∀ w, PNN (NN w (φ - ψ))) (q : ℕ) :
    (ev gaug ψ).coeff q ≤ (ev gaug φ).coeff q := by
  have := PNN_gaug (hφ.sub hψ) h q
  rwa [map_sub, coeff_sub, sub_nonneg] at this

/-! ### Reversal and the pyramid operation -/

lemma cop_rev {N : Type*} [AddCommGroup N] [Module ℝ N] (B : W → W → N) (w : W) :
    cop B (rev w) = cop (fun u v => B (rev v) (rev u)) w := by
  induction w generalizing B with
  | one => rfl
  | c w ih =>
    rw [rev, cop_mul, ih, cop_c, cop_c, cop_one, add_zero]
    simp [rev]
  | d w ih =>
    rw [rev, cop_mul, ih, cop_d, cop_d, cop_one, add_zero]
    simp [rev, add_comm]

/-- The pyramid operation commutes with the reversal of words. -/
theorem revCD_pyrCD (φ : CD) : revCD (pyrCD φ) = pyrCD (revCD φ) := by
  have : revCD.comp pyrCD = pyrCD.comp revCD := ev_ext fun w => by
    have h1 : revCD lc = lc := revCD_mon _
    have h2 : revCD ld = ld := revCD_mon _
    have h3 : revCD (cop (fun u v => mon u * ld * mon v) w) = cop (fun u v => mon u * ld * mon v) (rev w) := by
      rw [← cop_map, cop_rev]
      refine cop_congr _ fun x y _ => ?_
      rw [revCD_mul, revCD_mul, h2, revCD_mon, revCD_mon, mul_assoc]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, revCD_mon, pyrCD, ev_mon, ev_mon, pyr_mon, pyr_mon, map_smul,
      map_add, map_add, revCD_mul, revCD_mul, h1, h3, revCD_mon]
    congr 2; exact add_comm _ _
  exact congrArg (fun L => L φ) this

lemma revCD_simplex (n : ℕ) : revCD (pyrCD^[n] 1) = pyrCD^[n] 1 := by
  induction n with
  | zero => exact revCD_one
  | succ n ih => rw [Function.iterate_succ_apply', revCD_pyrCD, ih]

lemma Hom.revCD {n : ℕ} {φ : CD} (h : Hom n φ) : Hom n (revCD φ) := by
  rw [Hom, ev_revCD, AugmentedChowSimplexMinimum.revCD]
  refine h.congr fun w hw => ?_
  rw [deg_rev, ite_eq_left hw]

lemma revCD_revCD (φ : CD) : revCD (revCD φ) = φ := by
  have : revCD.comp revCD = LinearMap.id := ev_ext fun w => by simp
  exact congrArg (fun L => L φ) this

lemma coeff_revCD (φ : CD) (w : W) : (revCD φ).coeff w = φ.coeff (rev w) := by
  refine CD.induction (P := fun φ => (revCD φ).coeff w = φ.coeff (rev w)) φ (fun u => ?_) ?_ ?_
  · rw [revCD_mon, coeff_mon, coeff_mon]
    congr 1
    exact propext ⟨fun h => by rw [← h, rev_rev], fun h => by rw [h, rev_rev]⟩
  · intro a b h1 h2
    rw [map_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, h1, h2]
  · intro a b h1
    rw [map_smul, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, Finsupp.smul_apply, h1]

end AugmentedChowSimplexMinimum
