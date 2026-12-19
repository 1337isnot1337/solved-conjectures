import Conjectures.DaviesKangOccupancy.Scalar
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Davies–Kang occupancy: the estimate at a vertex of the second part (`SQUARES.md`, §3)

An abstract finite-sum statement about the law `pr` of `W = I ∩ N(j)`.
-/

open Finset Real
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace DaviesKangOccupancy

/-- minimum of `b` over a finite set, `0` on the empty set. -/
def mn {ι : Type*} (b : ι → ℝ) (W : Finset ι) : ℝ := if h : W.Nonempty then W.inf' h b else 0

theorem mn_empty {ι : Type*} (b : ι → ℝ) : mn b ∅ = 0 := by simp [mn]

theorem mn_singleton {ι : Type*} (b : ι → ℝ) (i : ι) : mn b {i} = b i := by
  simp [mn]

theorem mn_nonneg {ι : Type*} {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (W : Finset ι) : 0 ≤ mn b W := by
  unfold mn; split_ifs with h
  · exact le_inf' h b fun i _ => hb i
  · exact le_rfl

theorem tangent_inv_sq {t m : ℝ} (ht : 0 < t) (hm : 0 < m) :
    1 / m ^ 2 - 2 * (t - m) / m ^ 3 ≤ 1 / t ^ 2 := by
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  have : 0 ≤ (m - t) ^ 2 * (m + 2 * t) * m ^ 2 := by positivity
  nlinarith [this]

theorem mobius_mono {a k s s' : ℝ} (hka : 0 < 1 - k * a) (hk : 0 ≤ k) (hs : 0 ≤ s) (hss : s ≤ s') :
    (a + s) / (1 + k * s) ≤ (a + s') / (1 + k * s') := by
  rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hss) hka.le]

theorem key_alg {B Zp a y : ℝ} (hc : 0 < 1 - (1 + y) * a)
    (hD : 0 < (1 + y) * B + (1 - (1 + y) * a) * Zp) :
    B / (1 - (1 + y) * a) * (y * ((B / ((1 + y) * B + (1 - (1 + y) * a) * Zp)) ^ 2 - a ^ 2)) =
      y * (B - a * Zp) * (B / ((1 + y) * B + (1 - (1 + y) * a) * Zp)) *
        (B / ((1 + y) * B + (1 - (1 + y) * a) * Zp) + a) := by
  generalize hDd : (1 + y) * B + (1 - (1 + y) * a) * Zp = D at hD ⊢
  generalize hcd : 1 - (1 + y) * a = c at hc hDd ⊢
  have e1 : (B / D) ^ 2 - a ^ 2 = (B - a * D) * (B + a * D) / D ^ 2 := by
    field_simp; ring
  have e2 : B - a * D = c * (B - a * Zp) := by rw [← hDd, ← hcd]; ring
  rw [e1, e2]
  have := hc.ne'; have := hD.ne'
  field_simp

theorem Q_alg {B Zp a y : ℝ} (hZ : 0 < Zp) (_hD : 0 < (1 + y) * B + (1 - (1 + y) * a) * Zp) :
    B / ((1 + y) * B + (1 - (1 + y) * a) * Zp) =
      (a + (B - a * Zp) / Zp) / (1 + (1 + y) * ((B - a * Zp) / Zp)) := by
  have h2 : 1 + (1 + y) * ((B - a * Zp) / Zp) = ((1 + y) * B + (1 - (1 + y) * a) * Zp) / Zp := by
    field_simp; ring
  have h1 : a + (B - a * Zp) / Zp = B / Zp := by field_simp; ring
  rw [h1, h2, div_div_div_cancel_right₀ hZ.ne']

variable {ι : Type*}

/-- splitting a sum over subsets into sets of size `≥ 2`, the empty set and singletons. -/
theorem sum_powerset_split (N : Finset ι) (g : Finset ι → ℝ) :
    ∑ T ∈ N.powerset, g T = ∑ T ∈ N.powerset.filter (fun T => 2 ≤ T.card), g T + g ∅ +
      ∑ i ∈ N, g {i} := by
  rw [← sum_filter_add_sum_filter_not N.powerset (fun T => 2 ≤ T.card), add_assoc]
  congr 1
  have h : ∀ T ∈ N.powerset.filter (fun T => ¬ 2 ≤ T.card),
      g T = (if T = ∅ then g T else 0) + ∑ i ∈ N, if T = {i} then g T else 0 := by
    intro T hT
    rw [mem_filter, mem_powerset, not_le] at hT
    by_cases h0 : T = ∅
    · subst h0; simp
    · obtain ⟨i, hi⟩ : ∃ i, T = {i} := by
        have : T.card = 1 := by
          have := card_pos.2 (nonempty_iff_ne_empty.2 h0); omega
        exact card_eq_one.1 this
      subst hi
      have hiN : i ∈ N := hT.1 (mem_singleton_self i)
      rw [if_neg h0, sum_eq_single i]
      · simp
      · intro k _ hk; rw [if_neg]; intro h; exact hk (singleton_injective h).symm
      · intro h; exact (h hiN).elim
  rw [sum_congr rfl h, sum_add_distrib, sum_comm, sum_ite_eq']
  have h1 : (∅ : Finset ι) ∈ N.powerset.filter (fun T => ¬ 2 ≤ T.card) := by simp
  rw [if_pos h1]
  congr 1
  apply sum_congr rfl; intro i hi
  rw [sum_ite_eq']
  rw [if_pos]; simp [hi]

theorem sum_T_sum_i (N : Finset ι) (𝒯 : Finset (Finset ι)) (h𝒯 : 𝒯 ⊆ N.powerset)
    (pr : Finset ι → ℝ) (g : ι → ℝ) :
    ∑ T ∈ 𝒯, pr T * ∑ i ∈ T, g i = ∑ i ∈ N, g i * ∑ T ∈ 𝒯, if i ∈ T then pr T else 0 := by
  have : ∀ T ∈ 𝒯, pr T * ∑ i ∈ T, g i = ∑ i ∈ N, if i ∈ T then g i * pr T else 0 := by
    intro T hT
    have hTN : T ⊆ N := mem_powerset.1 (h𝒯 hT)
    rw [mul_sum, ← sum_filter]
    have : N.filter (fun i => i ∈ T) = T := by
      ext i; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hTN h, h⟩⟩
    rw [this]; exact sum_congr rfl fun i _ => mul_comm _ _
  rw [sum_congr rfl this, sum_comm]
  apply sum_congr rfl; intro i _
  rw [mul_sum]; apply sum_congr rfl; intro T _
  split_ifs <;> simp

/-- **The pointwise bound (4)** on one set `T` with at least two elements. -/
theorem local_pointwise (T : Finset ι) (hTne : T.Nonempty) (ω u a' f b : ι → ℝ) (y a ℓ : ℝ)
    (hy : 0 < y) (ha : 0 < a) (hc : 0 < 1 - (1 + y) * a) (hℓ : 0 ≤ ℓ)
    (hω : ∀ i ∈ T, ω i * (1 - u i) = 1) (hu0 : ∀ i ∈ T, 0 ≤ u i)
    (hu1 : ∀ i ∈ T, u i ≤ a / a' i) (haa : ∀ i ∈ T, a < a' i)
    (hf : ∀ i ∈ T, 0 ≤ f i) (hb : ∀ i ∈ T, 0 ≤ b i)
    (hpt : ∀ i ∈ T, a' i * (y * (a' i - a) * (1 / (1 + (1 + y) * (a' i - a)) ^ 2 +
        a / a' i / (1 + (1 + y) * (a' i - a)))) ≤ f i + b i * ℓ) :
    (1 + ∑ i ∈ T, (ω i - 1)) / (1 - (1 + y) * a) *
        (y * (((1 + ∑ i ∈ T, (ω i - 1)) / ((1 + y) * (1 + ∑ i ∈ T, (ω i - 1)) +
          (1 - (1 + y) * a) * ∑ i ∈ T, ω i / a' i)) ^ 2 - a ^ 2)) ≤
      ∑ i ∈ T, ω i * f i + ℓ * ∑ i ∈ T, (ω i - 1) * b i + ℓ * mn b T := by
  set c := 1 - (1 + y) * a with hc_def
  set B := 1 + ∑ i ∈ T, (ω i - 1) with hB_def
  set Zp := ∑ i ∈ T, ω i / a' i with hZp_def
  have ha' : ∀ i ∈ T, 0 < a' i := fun i hi => lt_trans ha (haa i hi)
  have hd1 : ∀ i ∈ T, a / a' i < 1 := fun i hi => (div_lt_one (ha' i hi)).2 (haa i hi)
  have hu1' : ∀ i ∈ T, 0 < 1 - u i := fun i hi => by linarith [hu1 i hi, hd1 i hi]
  have hω1 : ∀ i ∈ T, 1 ≤ ω i := fun i hi => by
    have h1 := hω i hi
    have h2 := hu1' i hi
    have h3 := hu0 i hi
    have hpos : 0 < ω i := by
      by_contra h'; push Not at h'; nlinarith
    by_contra h; push Not at h
    nlinarith
  have hB1 : 1 ≤ B := by
    have : 0 ≤ ∑ i ∈ T, (ω i - 1) := sum_nonneg fun i hi => by linarith [hω1 i hi]
    linarith
  have hZp : 0 < Zp := sum_pos (fun i hi => div_pos (by linarith [hω1 i hi]) (ha' i hi)) hTne
  have hDn0 : 0 < (1 + y) * B + c * Zp := by positivity
  rw [key_alg hc hDn0, Q_alg hZp hDn0]
  set Q := (a + (B - a * Zp) / Zp) / (1 + (1 + y) * ((B - a * Zp) / Zp)) with hQ
  have hQ0 : 0 < Q := by
    have := div_pos (by linarith : (0 : ℝ) < B) hDn0
    rwa [Q_alg hZp hDn0] at this
  set E := B - a * Zp with hE
  obtain ⟨i, hi, hmin⟩ := exists_min_image T b hTne
  have hmn : mn b T = b i := by
    unfold mn; rw [dif_pos hTne]
    exact le_antisymm (inf'_le _ hi) (le_inf' _ _ hmin)
  -- the bound at the minimizing vertex
  have hstep : y * E * Q * (Q + a) ≤ ω i * (f i + b i * ℓ) := by
    have hrhs : 0 ≤ ω i * (f i + b i * ℓ) := by
      have := hω1 i hi; have := hf i hi; have := hb i hi; positivity
    have hEsum : E = 1 - ∑ k ∈ T, ω k * (a / a' k - u k) := by
      rw [hE, hB_def, hZp_def, mul_sum]
      have : ∀ k ∈ T, ω k - 1 = ω k * u k := fun k hk => by linarith [hω k hk]
      rw [sum_congr rfl this]
      have : ∀ k ∈ T, a * (ω k / a' k) = ω k * (a / a' k) := fun k hk => by ring
      rw [sum_congr rfl this]
      rw [show ∑ k ∈ T, ω k * (a / a' k - u k) = ∑ k ∈ T, ω k * (a / a' k) -
        ∑ k ∈ T, ω k * u k by rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring]
      ring
    have hg : ∀ k ∈ T, 0 ≤ ω k * (a / a' k - u k) := fun k hk =>
      mul_nonneg (by linarith [hω1 k hk]) (by linarith [hu1 k hk])
    have hEle : E ≤ ω i * (1 - a / a' i) := by
      have := single_le_sum hg hi
      have h1 := hω i hi
      rw [hEsum]; nlinarith
    have hZge : ω i / a' i ≤ Zp := single_le_sum (fun k hk =>
      div_nonneg (by linarith [hω1 k hk]) (ha' k hk).le) hi
    by_cases hE0 : E ≤ 0
    · have : y * E * Q * (Q + a) ≤ 0 := by
        have : 0 ≤ y * (-E) * Q * (Q + a) := by
          have : 0 ≤ -E := by linarith
          positivity
        nlinarith
      linarith
    push Not at hE0
    set s := E / Zp with hs
    have hs0 : 0 ≤ s := div_nonneg hE0.le hZp.le
    have hsle : s ≤ a' i - a := by
      have hwa : 0 < ω i / a' i := div_pos (by linarith [hω1 i hi]) (ha' i hi)
      calc s ≤ E / (ω i / a' i) := div_le_div_of_nonneg_left hE0.le hwa hZge
        _ ≤ ω i * (1 - a / a' i) / (ω i / a' i) := div_le_div_of_nonneg_right hEle hwa.le
        _ = a' i - a := by
          have := (ha' i hi).ne'; have : ω i ≠ 0 := by linarith [hω1 i hi]
          field_simp
    have hQs : Q = (a + s) / (1 + (1 + y) * s) := rfl
    have hQle : Q ≤ a' i / (1 + (1 + y) * (a' i - a)) := by
      rw [hQs]
      have := mobius_mono (a := a) (k := 1 + y) hc (by linarith) hs0 hsle
      rwa [show a + (a' i - a) = a' i by ring] at this
    set t := 1 + (1 + y) * (a' i - a) with ht
    have ht0 : 0 < t := by
      have h := sub_pos.2 (haa i hi)
      have : 0 < (1 + y) * (a' i - a) := by positivity
      linarith
    have hE' : 0 ≤ ω i * (1 - a / a' i) := by linarith
    have h1 : E * Q * (Q + a) ≤ ω i * (1 - a / a' i) * (a' i / t) * (a' i / t + a) := by
      apply mul_le_mul (mul_le_mul hEle hQle hQ0.le hE') (by linarith) (by linarith)
      exact mul_nonneg hE' (div_nonneg (ha' i hi).le ht0.le)
    have h2 : y * (ω i * (1 - a / a' i) * (a' i / t) * (a' i / t + a)) =
        ω i * (a' i * (y * (a' i - a) * (1 / t ^ 2 + a / a' i / t))) := by
      have := (ha' i hi).ne'; have := ht0.ne'
      field_simp
    have h3 := mul_le_mul_of_nonneg_left (hpt i hi) (by linarith [hω1 i hi] : 0 ≤ ω i)
    calc y * E * Q * (Q + a) = y * (E * Q * (Q + a)) := by ring
      _ ≤ y * (ω i * (1 - a / a' i) * (a' i / t) * (a' i / t + a)) :=
          mul_le_mul_of_nonneg_left h1 hy.le
      _ ≤ ω i * (f i + b i * ℓ) := by rw [h2]; exact h3
  have hs1 : ω i * f i ≤ ∑ k ∈ T, ω k * f k :=
    single_le_sum (f := fun k => ω k * f k) (fun k hk => mul_nonneg (by linarith [hω1 k hk]) (hf k hk)) hi
  have hs2 : (ω i - 1) * b i ≤ ∑ k ∈ T, (ω k - 1) * b k :=
    single_le_sum (f := fun k => (ω k - 1) * b k) (fun k hk => mul_nonneg (by linarith [hω1 k hk]) (hb k hk)) hi
  rw [hmn]
  have : ω i * (f i + b i * ℓ) = ω i * f i + ℓ * ((ω i - 1) * b i) + ℓ * b i := by ring
  nlinarith [mul_le_mul_of_nonneg_left hs2 hℓ]

/-- **The local estimate (section 3).** -/
theorem local_bound (N : Finset ι) (pr : Finset ι → ℝ) (x a' u C D F : ι → ℝ) (y a : ℝ)
    (hpr0 : ∀ T, 0 ≤ pr T) (hpr1 : ∑ T ∈ N.powerset, pr T = 1) (hpre : pr ∅ = (1 + y) * a)
    (hprs : ∀ i ∈ N, pr {i} = x i * a' i * u i)
    (hprm : ∀ i ∈ N, ∑ T ∈ N.powerset, (if i ∈ T then pr T else 0) = x i * a' i)
    (hy : 0 < y) (ha : 0 < a) (hx : ∀ i ∈ N, 0 < x i) (haa : ∀ i ∈ N, a < a' i)
    (ha'0 : ∀ i, 0 < a' i)
    (hu0 : ∀ i ∈ N, 0 ≤ u i) (hu1 : ∀ i ∈ N, u i ≤ a / a' i)
    (hC : ∀ i ∈ N, 0 ≤ C i) (hD : ∀ i, 0 ≤ D i) (hF : ∀ i ∈ N, 0 ≤ F i)
    (hscal : ∀ i ∈ N, y * (a' i - a) * (1 / (1 + (1 + y) * (a' i - a)) ^ 2 +
        a / a' i / (1 + (1 + y) * (a' i - a))) ≤
      C i * (y * (a' i - a)) + D i * log (1 + y) +
        F i * (y * a) * max 0 (1 - (1 + y) * a' i - x i * a' i))
    (hN : N.Nonempty) :
    y * ((1 / (1 + y + ∑ i ∈ N, x i)) ^ 2 - a ^ 2) ≤
      ∑ i ∈ N, x i * a' i * (a' i * (C i * (y * (a' i - a)) +
        F i * (y * a) * max 0 (1 - (1 + y) * a' i - x i * a' i))) +
      log (1 + y) * ∑ T ∈ N.powerset, pr T * mn (fun i => a' i * D i) T := by
  set 𝒯 := N.powerset.filter (fun T => 2 ≤ T.card) with h𝒯
  have h𝒯N : 𝒯 ⊆ N.powerset := filter_subset _ _
  set ℓ := log (1 + y)
  have hℓ : 0 ≤ ℓ := log_nonneg (by linarith)
  set c := 1 - (1 + y) * a with hc_def
  set X := ∑ i ∈ N, x i
  set b : ι → ℝ := fun i => a' i * D i
  set f : ι → ℝ := fun i => a' i * (C i * (y * (a' i - a)) +
    F i * (y * a) * max 0 (1 - (1 + y) * a' i - x i * a' i))
  have ha' : ∀ i ∈ N, 0 < a' i := fun i hi => lt_trans ha (haa i hi)
  have hd1 : ∀ i ∈ N, a / a' i < 1 := fun i hi => (div_lt_one (ha' i hi)).2 (haa i hi)
  have hu1' : ∀ i ∈ N, 0 < 1 - u i := fun i hi => by linarith [hu1 i hi, hd1 i hi]
  set ω : ι → ℝ := fun i => 1 / (1 - u i)
  have hω : ∀ i ∈ N, ω i * (1 - u i) = 1 := fun i hi => by
    simp only [ω]; field_simp [(hu1' i hi).ne']
  have hω1 : ∀ i ∈ N, 1 ≤ ω i := fun i hi => by
    simp only [ω]; rw [le_div_iff₀ (hu1' i hi)]; linarith [hu0 i hi]
  have hb0 : ∀ i, 0 ≤ b i := fun i => mul_nonneg (ha'0 i).le (hD i)
  have hf0 : ∀ i ∈ N, 0 ≤ f i := fun i hi => by
    have := hC i hi; have := hF i hi; have := sub_pos.2 (haa i hi); have := ha'0 i
    have : 0 ≤ max 0 (1 - (1 + y) * a' i - x i * a' i) := le_max_left _ _
    simp only [f]; positivity
  -- marginals on sets of size at least two
  have hmarg : ∀ i ∈ N, ∑ T ∈ 𝒯, (if i ∈ T then pr T else 0) = x i * a' i * (1 - u i) := by
    intro i hi
    have h := sum_powerset_split N (fun T => if i ∈ T then pr T else 0)
    simp only [notMem_empty, if_false, mem_singleton] at h
    rw [sum_ite_eq, if_pos hi, hprm i hi, hprs i hi] at h
    linarith
  have htot : ∑ T ∈ 𝒯, pr T + ∑ i ∈ N, x i * a' i * u i = c := by
    have h := sum_powerset_split N pr
    rw [hpr1, hpre, sum_congr rfl hprs] at h
    rw [hc_def]; linarith
  obtain ⟨i0, hi0⟩ := hN
  have hc0 : 0 < c := by
    have h1 : ∑ T ∈ 𝒯, (if i0 ∈ T then pr T else 0) ≤ ∑ T ∈ 𝒯, pr T :=
      sum_le_sum fun T _ => by split_ifs <;> simp [hpr0 T]
    have h2 : x i0 * a' i0 * u i0 ≤ ∑ i ∈ N, x i * a' i * u i :=
      single_le_sum (f := fun i => x i * a' i * u i) (fun i hi => by
        have := hx i hi; have := ha'0 i; have := hu0 i hi; positivity) hi0
    rw [hmarg i0 hi0] at h1
    have := hx i0 hi0; have := ha'0 i0
    have : 0 < x i0 * a' i0 := by positivity
    nlinarith
  set Bt : Finset ι → ℝ := fun T => 1 + ∑ i ∈ T, (ω i - 1)
  set Zt : Finset ι → ℝ := fun T => ∑ i ∈ T, ω i / a' i
  have hTsub : ∀ T ∈ 𝒯, T ⊆ N := fun T hT => mem_powerset.1 (h𝒯N hT)
  have hBt1 : ∀ T ∈ 𝒯, 1 ≤ Bt T := fun T hT => by
    have : 0 ≤ ∑ i ∈ T, (ω i - 1) := sum_nonneg fun i hi => by linarith [hω1 i (hTsub T hT hi)]
    simp only [Bt]; linarith
  have hZt0 : ∀ T ∈ 𝒯, 0 ≤ Zt T := fun T hT => sum_nonneg fun i hi => by
    have := hω1 i (hTsub T hT hi); have := ha'0 i; positivity
  -- the two restricted moments
  have hBsum : ∑ T ∈ 𝒯, pr T * Bt T = c := by
    have : ∀ T ∈ 𝒯, pr T * Bt T = pr T + pr T * ∑ i ∈ T, (ω i - 1) := fun T _ => by
      simp only [Bt]; ring
    rw [sum_congr rfl this, sum_add_distrib, sum_T_sum_i N 𝒯 h𝒯N pr, ← htot]
    congr 1
    apply sum_congr rfl; intro i hi
    rw [hmarg i hi]
    have := hω i hi
    linear_combination (x i * a' i) * this
  have hZsum : ∑ T ∈ 𝒯, pr T * Zt T = X := by
    simp only [Zt]
    rw [sum_T_sum_i N 𝒯 h𝒯N pr]
    apply sum_congr rfl; intro i hi
    rw [hmarg i hi, show ω i / a' i * (x i * a' i * (1 - u i)) =
      x i * (ω i * (1 - u i)) * (a' i / a' i) by ring, hω i hi, div_self (ha'0 i).ne']
    ring
  -- Jensen through the tangent line
  set m := 1 + y + X with hm
  have hX0 : 0 ≤ X := sum_nonneg fun i hi => (hx i hi).le
  have hm0 : 0 < m := by linarith
  set Dn : Finset ι → ℝ := fun T => (1 + y) * Bt T + c * Zt T
  have hDn0 : ∀ T ∈ 𝒯, 0 < Dn T := fun T hT => by
    have := hBt1 T hT; have := hZt0 T hT; simp only [Dn]; positivity
  have hjensen : (1 / m) ^ 2 ≤ ∑ T ∈ 𝒯, pr T * (Bt T / c) * (Bt T / Dn T) ^ 2 := by
    have hpt : ∀ T ∈ 𝒯, pr T * (Bt T / c) * (1 / m ^ 2 - 2 * ((1 + y + c * Zt T / Bt T) - m) / m ^ 3)
        ≤ pr T * (Bt T / c) * (Bt T / Dn T) ^ 2 := by
      intro T hT
      have hB := hBt1 T hT
      have ht : 0 < 1 + y + c * Zt T / Bt T := by
        have : 0 ≤ c * Zt T / Bt T := div_nonneg (mul_nonneg hc0.le (hZt0 T hT)) (by linarith)
        linarith
      have e : Bt T / Dn T = 1 / (1 + y + c * Zt T / Bt T) := by
        simp only [Dn]; field_simp
      rw [e, one_div_pow]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hpr0 T) (div_nonneg (by linarith) hc0.le))
      exact tangent_inv_sq ht hm0
    refine le_trans ?_ (sum_le_sum hpt)
    have e : ∀ T ∈ 𝒯, pr T * (Bt T / c) * (1 / m ^ 2 - 2 * ((1 + y + c * Zt T / Bt T) - m) / m ^ 3) =
        (1 / m ^ 2 + 2 * X / m ^ 3) / c * (pr T * Bt T) - (2 / m ^ 3) * (pr T * Zt T) := by
      intro T hT
      have := hBt1 T hT
      have : Bt T ≠ 0 := by linarith
      rw [hm]; field_simp; ring
    rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, ← mul_sum, hBsum, hZsum]
    field_simp
    ring_nf
    exact le_refl _
  -- the pointwise bound on each set
  have hpw : ∀ T ∈ 𝒯, pr T * (Bt T / c) * (y * ((Bt T / Dn T) ^ 2 - a ^ 2)) ≤
      pr T * (∑ i ∈ T, ω i * f i + ℓ * ∑ i ∈ T, (ω i - 1) * b i + ℓ * mn b T) := by
    intro T hT
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hpr0 T)
    have hTN := hTsub T hT
    have hTne : T.Nonempty := by
      have := (mem_filter.1 hT).2
      exact card_pos.1 (by omega)
    exact local_pointwise T hTne ω u a' f b y a ℓ hy ha (by rw [← hc_def]; exact hc0) hℓ
      (fun i hi => hω i (hTN hi)) (fun i hi => hu0 i (hTN hi)) (fun i hi => hu1 i (hTN hi))
      (fun i hi => haa i (hTN hi)) (fun i hi => hf0 i (hTN hi)) (fun i _ => hb0 i)
      (fun i hi => by
        have h := mul_le_mul_of_nonneg_left (hscal i (hTN hi)) (ha'0 i).le
        simp only [f, b]; linarith)
  -- assemble
  have hsumpw := sum_le_sum hpw
  have hL : ∑ T ∈ 𝒯, pr T * (Bt T / c) * (y * ((Bt T / Dn T) ^ 2 - a ^ 2)) =
      y * ∑ T ∈ 𝒯, pr T * (Bt T / c) * (Bt T / Dn T) ^ 2 - y * a ^ 2 := by
    have : ∀ T ∈ 𝒯, pr T * (Bt T / c) * (y * ((Bt T / Dn T) ^ 2 - a ^ 2)) =
        y * (pr T * (Bt T / c) * (Bt T / Dn T) ^ 2) - y * a ^ 2 / c * (pr T * Bt T) := by
      intro T _; ring
    rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, ← mul_sum, hBsum]
    field_simp
  have hR : ∑ T ∈ 𝒯, pr T * (∑ i ∈ T, ω i * f i + ℓ * ∑ i ∈ T, (ω i - 1) * b i + ℓ * mn b T) =
      ∑ i ∈ N, x i * a' i * f i + ℓ * ∑ T ∈ N.powerset, pr T * mn b T := by
    have : ∀ T ∈ 𝒯, pr T * (∑ i ∈ T, ω i * f i + ℓ * ∑ i ∈ T, (ω i - 1) * b i + ℓ * mn b T) =
        pr T * ∑ i ∈ T, ω i * f i + ℓ * (pr T * ∑ i ∈ T, (ω i - 1) * b i) +
          ℓ * (pr T * mn b T) := fun T _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_T_sum_i N 𝒯 h𝒯N pr, sum_T_sum_i N 𝒯 h𝒯N pr]
    rw [sum_powerset_split N (fun T => pr T * mn b T), mn_empty, mul_zero, add_zero]
    have e1 : ∀ i ∈ N, ω i * f i * ∑ T ∈ 𝒯, (if i ∈ T then pr T else 0) = x i * a' i * f i := by
      intro i hi; rw [hmarg i hi]; have := hω i hi; linear_combination (x i * a' i * f i) * this
    have e2 : ∀ i ∈ N, (ω i - 1) * b i * ∑ T ∈ 𝒯, (if i ∈ T then pr T else 0) =
        pr {i} * mn b {i} := by
      intro i hi; rw [hmarg i hi, mn_singleton, hprs i hi]; have := hω i hi
      linear_combination (x i * a' i * b i) * this
    rw [sum_congr rfl e1, sum_congr rfl e2, ← h𝒯]
    ring
  have hq : (1 / (1 + y + X)) ^ 2 = (1 / m) ^ 2 := rfl
  rw [hq]
  have := mul_le_mul_of_nonneg_left hjensen hy.le
  rw [hL, hR] at hsumpw
  simp only [f, b] at hsumpw ⊢
  linarith

end DaviesKangOccupancy
