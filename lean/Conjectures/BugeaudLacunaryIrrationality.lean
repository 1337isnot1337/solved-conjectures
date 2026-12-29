import Conjectures.BugeaudLacunaryIrrationality.Basic
import Conjectures.BugeaudLacunaryIrrationality.Groups
import Conjectures.BugeaudLacunaryIrrationality.Score
import Conjectures.BugeaudLacunaryIrrationality.Approx
import Conjectures.BugeaudLacunaryIrrationality.Gap
import Conjectures.BugeaudLacunaryIrrationality.Formula
import Conjectures.BugeaudLacunaryIrrationality.VaryingH
import Conjectures.BugeaudLacunaryIrrationality.Shift
import Conjectures.BugeaudLacunaryIrrationality.Lemmas
import Conjectures.BugeaudLacunaryIrrationality.Hankel
import Conjectures.BugeaudLacunaryIrrationality.Reflection
import Conjectures.BugeaudLacunaryIrrationality.TheoremDIrrational

/-!
# Bugeaud's Problem 10.40: the elementary direction of the window formula

Results folder: `results/bugeaud-lacunary-irrationality`.

For strictly increasing positive integers `n_j` with `liminf n_{j+1}/n_j > 1` and
`ξ = ∑ 2^(-n_j)`, `PROOF.md` proves

`μ(ξ) = max{2, sup_{H ≥ 8} limsup_m T_H(m)/m} = max{2, limsup_m T_{H(m)}(m)/m}`.

This module proves, without any hypothesis beyond lacunarity:

* `binarySum_irrational`: `ξ` is irrational;
* `two_le_irrationalityExponent`: `2 ≤ μ(ξ)` (Dirichlet);
* `max_two_limsup_le_irrationalityExponent`: `max(2, limsup n_{j+1}/n_j) ≤ μ(ξ)`
  (the lower bound in Theorem A of `EXAMPLES.md`);
* `main_lower_bound`: `max{2, sup_{H ≥ 8} limsup_m T_H(m)/m} ≤ μ(ξ)` and, for every
  `H(m) ≥ 8` with `H(m)^3/m → 0`, `max{2, limsup_m T_{H(m)}(m)/m} ≤ μ(ξ)`
  (`PROOF.md`, Section 2, the inequality `≤` in formula (1)).

Here `normalizedScore n H m = sup {y : T_H(m) > y m}`, which equals `T_H(m)/m` for `m ≥ 1`.
The reverse inequality of formula (1) (`PROOF.md`, Sections 3–5, which use the
Schmidt–Schlickewei Subspace Theorem) is not formalized.
-/

namespace BugeaudLacunaryIrrationality

open Filter Topology

/-- `T_H(m)/m`, expressed as `sup {y : T_H(m) > y m}` (`⊥` if `m = 0`). -/
noncomputable def normalizedScore (n : ℕ → ℕ) (H m : ℕ) : EReal :=
  ⨆ (y : ℝ) (_ : Beats n m H y), (y : EReal)

theorem Beats.mono {n : ℕ → ℕ} {m H : ℕ} {y r : ℝ} (h : Beats n m H y) (hry : r ≤ y) :
    Beats n m H r := by
  obtain ⟨hcap, S, c, hch, hsurv⟩ := h
  have hm : (0 : ℝ) ≤ m := by positivity
  have hrm : r * m ≤ y * m := mul_le_mul_of_nonneg_right hry hm
  exact ⟨lt_of_le_of_lt hrm hcap, S, c, hch, fun l r' hC hl hne =>
    lt_of_le_of_lt hrm (hsurv l r' hC hl hne)⟩

/-- From `limsup` of a score sequence to infinitely many beaten thresholds. -/
theorem limsup_le_of_frequently {f : ℕ → ℕ} {n : ℕ → ℕ} {μ : EReal}
    (h : ∀ y : ℝ, (∃ᶠ m in atTop, Beats n m (f m) y) → (y : EReal) ≤ μ) :
    Filter.limsup (fun m => normalizedScore n (f m) m) atTop ≤ μ := by
  by_contra hc
  replace hc := not_le.1 hc
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  have hfr := Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hr2
  have hfr' : ∃ᶠ m in atTop, Beats n m (f m) r := by
    refine hfr.mono fun m hm => ?_
    obtain ⟨y, hy⟩ := lt_iSup_iff.1 hm
    obtain ⟨hb, hy'⟩ := lt_iSup_iff.1 hy
    exact hb.mono (by exact_mod_cast hy'.le)
  exact absurd hr1 (not_lt.2 (h r hfr'))

/-- **Formula (1) of `PROOF.md`, inequality `≤`.** For every lacunary sequence:
`max{2, sup_{H ≥ 8} limsup_m T_H(m)/m} ≤ μ(ξ)`, and for every `H(m) ≥ 8` with
`H(m)^3/m → 0`, `max{2, limsup_m T_{H(m)}(m)/m} ≤ μ(ξ)`. -/
theorem main_lower_bound {n : ℕ → ℕ} (hn : IsLacunary n) :
    max 2 (⨆ (H : ℕ) (_ : 8 ≤ H), Filter.limsup (fun m => normalizedScore n H m) atTop)
        ≤ irrationalityExponent (binarySum n) ∧
      ∀ Hf : ℕ → ℕ, (∀ m, 8 ≤ Hf m) →
        Tendsto (fun m : ℕ => (Hf m : ℝ) ^ 3 / m) atTop (𝓝 0) →
        max 2 (Filter.limsup (fun m => normalizedScore n (Hf m) m) atTop)
          ≤ irrationalityExponent (binarySum n) := by
  have h2 := two_le_irrationalityExponent (binarySum_irrational hn)
  refine ⟨max_le h2 (iSup₂_le fun H hH => ?_), fun Hf hH8 ho => max_le h2 ?_⟩
  · exact limsup_le_of_frequently (f := fun _ => H)
      (fun y hy => le_irrationalityExponent_of_frequently_beats hn hH hy)
  · exact limsup_le_of_frequently (f := Hf)
      (fun y hy => le_irrationalityExponent_of_frequently_beats_varying hn Hf hH8 ho hy)

open Filter Finset Topology
open scoped Classical

/-- `max{2, limsup T_H(m)/m} ≤ μ(ξ)` for scales `m = σ k` running along any strictly
increasing sequence, for fixed `H ≥ 8`. -/
theorem main_lower_bound_scales {n : ℕ → ℕ} (hn : IsLacunary n) {H : ℕ} (hH : 8 ≤ H)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    max 2 (Filter.limsup (fun k => normalizedScore n H (σ k)) atTop)
      ≤ irrationalityExponent (binarySum n) := by
  have h := (main_lower_bound hn).1
  have h1 : Filter.limsup (fun m => normalizedScore n H m) atTop
      ≤ irrationalityExponent (binarySum n) :=
    limsup_le_of_frequently (f := fun _ => H)
      (fun y hy => le_irrationalityExponent_of_frequently_beats hn hH hy)
  have h2 : Filter.limsup (normalizedScore n H ∘ σ) atTop
      ≤ Filter.limsup (normalizedScore n H) atTop := by
    rw [Filter.limsup_comp]
    exact Filter.limsup_le_limsup_of_le hσ.tendsto_atTop
  exact max_le ((le_max_left _ _).trans h) (h2.trans h1)

/-- The lower inequality in (1) of Theorem C (`BOUND.md`), for every `H ≥ 8` and every cap. -/
theorem theoremC_lower {n : ℕ → ℕ} (hn : IsLacunary n) {H : ℕ} (hH : 8 ≤ H) (R : EReal) :
    min (max 2 (Filter.limsup (fun m => normalizedScore n H m) atTop)) R
      ≤ min (irrationalityExponent (binarySum n)) R :=
  min_le_min_right R (main_lower_bound_scales (σ := fun m => m) hn hH strictMono_id)

/-- Joint bound for the surviving window products and the tail past `H m`. -/
theorem choice_error_le {n : ℕ → ℕ} (hn : StrictMono n) {m H T K : ℕ}
    (hT : T ≤ H * m + 1) (hK : H * m < n K) {S : Finset ℕ} {c : ℕ → ℤ}
    (hcard : S.card ≤ H) (hc : ∀ s ∈ S, (c s).natAbs ≤ H) :
    ∑ p ∈ (S ×ˢ window n m H).filter (fun p => T ≤ p.1 + p.2),
        |(c p.1 : ℝ)| * (2⁻¹) ^ (p.1 + p.2)
      + (∑ s ∈ S, |(c s : ℝ)| * (2⁻¹) ^ s) * ∑' j, (2 : ℝ)⁻¹ ^ n (j + K)
      ≤ 2 * (H : ℝ) ^ 2 * (2⁻¹) ^ T := by
  have htail := (summable_nat_add_iff K).2 (summable_binary hn)
  have key : ∀ s ∈ S, ∑ x ∈ (window n m H).filter (fun x => T ≤ s + x), (2 : ℝ)⁻¹ ^ (s + x)
      + (2⁻¹) ^ s * ∑' j, (2 : ℝ)⁻¹ ^ n (j + K) ≤ 2 * (2⁻¹) ^ T := by
    intro s _
    rw [← tsum_mul_left]
    have hle : ∀ N, ∑ x ∈ (window n m H).filter (fun x => T ≤ s + x), (2 : ℝ)⁻¹ ^ (s + x)
        + ∑ j ∈ range N, (2 : ℝ)⁻¹ ^ s * (2⁻¹) ^ n (j + K) ≤ 2 * (2⁻¹) ^ T := by
      intro N
      set A := (window n m H).filter (fun x => T ≤ s + x)
      set B := (range N).image fun j => n (j + K)
      have hB : ∑ j ∈ range N, (2 : ℝ)⁻¹ ^ s * (2⁻¹) ^ n (j + K)
          = ∑ x ∈ B, (2 : ℝ)⁻¹ ^ (s + x) := by
        rw [Finset.sum_image (fun a _ b _ h => by have := hn.injective h; omega)]
        exact Finset.sum_congr rfl fun j _ => by rw [pow_add]
      have hBK : ∀ x ∈ B, H * m < x := by
        intro x hx
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
        exact hK.trans_le (hn.monotone (Nat.le_add_left _ _))
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hx hxB
        have h1 := (Finset.mem_filter.1 hx).1
        simp only [window, Finset.mem_filter, Finset.mem_range] at h1
        have := hBK x hxB
        omega
      rw [hB, ← Finset.sum_union hdisj]
      refine sum_half_pow_le _ (fun x => s + x) (fun a _ b _ h => by simpa using h) T ?_
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_filter.1 h).2
      · have := hBK x h; omega
    have hlim := ((htail.mul_left ((2 : ℝ)⁻¹ ^ s)).hasSum.tendsto_sum_nat).const_add
      (∑ x ∈ (window n m H).filter (fun x => T ≤ s + x), (2 : ℝ)⁻¹ ^ (s + x))
    exact le_of_tendsto' hlim hle
  rw [Finset.sum_filter, Finset.sum_product, Finset.sum_mul, ← Finset.sum_add_distrib]
  calc _ = ∑ s ∈ S, |(c s : ℝ)| *
        (∑ x ∈ (window n m H).filter (fun x => T ≤ s + x), (2 : ℝ)⁻¹ ^ (s + x)
          + (2⁻¹) ^ s * ∑' j, (2 : ℝ)⁻¹ ^ n (j + K)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_add, Finset.mul_sum, Finset.sum_filter, mul_assoc]
    _ ≤ ∑ s ∈ S, |(c s : ℝ)| * (2 * (2⁻¹) ^ T) :=
        Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (key s hs) (abs_nonneg _)
    _ = (∑ s ∈ S, |(c s : ℝ)|) * (2 * (2⁻¹) ^ T) := by rw [Finset.sum_mul]
    _ ≤ (H : ℝ) ^ 2 * (2 * (2⁻¹) ^ T) :=
        mul_le_mul_of_nonneg_right (sum_abs_c_le hcard hc) (by positivity)
    _ = _ := by ring

/-- Estimate (3) of `PROOF.md` with its stated constant `8 H²`. -/
theorem approx_of_choice_eight {n : ℕ → ℕ} (hn : StrictMono n) {m H T : ℕ} (hH : 8 ≤ H)
    (hT : T ≤ H * m + 1) {S : Finset ℕ} {c : ℕ → ℤ} (hch : Choices (window n m H) S c m H)
    (hsurv : ∀ l r, Component ((S ×ˢ window n m H).image fun p => p.1 + p.2) H l r → m < l →
      (∑ p ∈ (S ×ˢ window n m H).filter (fun p => l ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ r),
        c p.1 * 2 ^ (r - (p.1 + p.2))) ≠ 0 → T ≤ l) :
    ∃ (p : ℤ) (q : ℕ), 0 < q ∧
      (q : ℝ) ≤ (H : ℝ) ^ 2 * 2 ^ (m + H * (H * (window n m H).card)) ∧
      |binarySum n - p / q| ≤ 8 * (H : ℝ) ^ 2 * (2⁻¹) ^ T := by
  obtain ⟨-, hcard, hS, hlead⟩ := hch
  set W := window n m H
  have hc : ∀ s ∈ S, (c s).natAbs ≤ H := fun s hs => (hS s hs).2.2.1
  have hsm : ∀ s ∈ S, H * s + m ≤ H * m := fun s hs => (hS s hs).1
  have hsm' : ∀ s ∈ S, s ≤ m := fun s hs => by
    have := hsm s hs
    by_contra h; push Not at h
    have : H * m < H * s := Nat.mul_lt_mul_of_pos_left h (by omega)
    omega
  obtain ⟨K, hK, hsplit⟩ := split_window hn m H
  set F := (range K).filter (fun j => ¬ m < H * n j)
  set E := ∑ j ∈ F, (2 : ℝ)⁻¹ ^ n j
  set Tl := ∑' j, (2 : ℝ)⁻¹ ^ n (j + K)
  set P := S ×ˢ W
  set U := P.image fun p => p.1 + p.2
  set G := P.filter fun p => (grp U H (p.1 + p.2)).1 ≤ m
  set Z := P.filter fun p => ¬ (grp U H (p.1 + p.2)).1 ≤ m
  set Q0 := ∑ s ∈ S, (c s : ℝ) * (2⁻¹) ^ s
  set P0 := Q0 * E + ∑ p ∈ G, (c p.1 : ℝ) * (2⁻¹) ^ (p.1 + p.2)
  have hQW : Q0 * ∑ x ∈ W, (2 : ℝ)⁻¹ ^ x = ∑ p ∈ P, (c p.1 : ℝ) * (2⁻¹) ^ (p.1 + p.2) := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => ?_
    rw [pow_add]; ring
  have hdiff : Q0 * binarySum n - P0
      = ∑ p ∈ Z, (c p.1 : ℝ) * (2⁻¹) ^ (p.1 + p.2) + Q0 * Tl := by
    rw [hsplit, mul_add, mul_add, hQW,
      ← Finset.sum_filter_add_sum_filter_not P (fun p => (grp U H (p.1 + p.2)).1 ≤ m)]
    ring
  have hQ : 1 / 4 ≤ |Q0| := quarter_le_abs_Q hH hcard hc hlead
  have hQup : |Q0| ≤ (H : ℝ) ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ => ?_).trans
      (sum_abs_c_le hcard hc))
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2⁻¹) ^ s)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  have herr : |Q0 * binarySum n - P0| ≤ 2 * (H : ℝ) ^ 2 * (2⁻¹) ^ T := by
    rw [hdiff]
    have h1 := late_bound W S c H m T hsurv
    have h2 : |Q0 * Tl| ≤ (∑ s ∈ S, |(c s : ℝ)| * (2⁻¹) ^ s) * Tl := by
      rw [abs_mul, abs_of_pos (tail_pos hn K)]
      refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
        (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))) (tail_pos hn K).le
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2⁻¹) ^ s)]
    have h3 := choice_error_le hn hT hK hcard hc
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans h3)
  -- integrality
  set D := m + H * (H * W.card)
  have hUcard : U.card ≤ H * W.card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]; exact Nat.mul_le_mul_right _ hcard
  obtain ⟨zQ, hzQ⟩ := dyadic_sum_int S c (fun s => s) D
    (fun s hs => (hsm' s hs).trans (Nat.le_add_right _ _))
  replace hzQ : (2 : ℝ) ^ D * Q0 = zQ := hzQ
  have hE : Q0 * E = ∑ q ∈ S ×ˢ F, (c q.1 : ℝ) * (2⁻¹) ^ (q.1 + n q.2) := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => ?_
    rw [pow_add]; ring
  obtain ⟨z1, hz1⟩ := dyadic_sum_int (S ×ˢ F) (fun q => c q.1) (fun q => q.1 + n q.2) D
    (by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
      have h3 := (Finset.mem_filter.1 hq2).2
      have h4 := hsm q.1 hq1
      have : H * (q.1 + n q.2) ≤ H * m := by rw [mul_add]; omega
      have : q.1 + n q.2 ≤ m := Nat.le_of_mul_le_mul_left this (by omega)
      omega)
  obtain ⟨z2, hz2⟩ := dyadic_sum_int G (fun p => c p.1) (fun p => p.1 + p.2) D
    (by
      intro p hp
      obtain ⟨hpP, hpm⟩ := Finset.mem_filter.1 hp
      have hu : p.1 + p.2 ∈ U := Finset.mem_image_of_mem (fun p => p.1 + p.2) hpP
      obtain ⟨hC, -, h3⟩ := grp_spec (H := H) hu
      have := hC.diam_le
      have : H * U.card ≤ H * (H * W.card) := Nat.mul_le_mul_left _ hUcard
      show p.1 + p.2 ≤ m + H * (H * W.card)
      omega)
  have hP0 : (2 : ℝ) ^ D * P0 = ((z1 + z2 : ℤ) : ℝ) := by
    simp only [P0]; rw [mul_add, hE, hz1, hz2]; push_cast; ring
  have hQne : Q0 ≠ 0 := by intro h; rw [h, abs_zero] at hQ; norm_num at hQ
  have hzQ0 : zQ ≠ 0 := by
    intro h; rw [h, Int.cast_zero] at hzQ
    rcases mul_eq_zero.1 hzQ with h' | h'
    · exact absurd h' (by positivity)
    · exact hQne h'
  have hD : (0 : ℝ) < 2 ^ D := by positivity
  have hfrac : ∀ p q : ℤ, (q : ℝ) = 2 ^ D * Q0 → (p : ℝ) = 2 ^ D * P0 →
      (p : ℝ) / q = P0 / Q0 := by
    intro p q hq hp; rw [hq, hp, mul_div_mul_left _ _ hD.ne']
  refine ⟨if 0 < zQ then z1 + z2 else -(z1 + z2), zQ.natAbs, Int.natAbs_pos.2 hzQ0, ?_, ?_⟩
  · have : ((zQ.natAbs : ℕ) : ℝ) = 2 ^ D * |Q0| := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← hzQ, abs_mul, abs_of_pos hD]
    rw [this, mul_comm]
    exact mul_le_mul_of_nonneg_right hQup hD.le
  · have hpq : (((if 0 < zQ then z1 + z2 else -(z1 + z2) : ℤ) : ℝ) / ((zQ.natAbs : ℕ) : ℝ))
        = P0 / Q0 := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      split_ifs with hpos
      · rw [abs_of_pos (by exact_mod_cast hpos)]
        exact hfrac _ _ hzQ.symm hP0.symm
      · rw [abs_of_neg (by exact_mod_cast (lt_of_le_of_ne (not_lt.1 hpos) hzQ0)), Int.cast_neg,
          neg_div_neg_eq]
        exact hfrac _ _ hzQ.symm hP0.symm
    rw [hpq]
    have : binarySum n - P0 / Q0 = (Q0 * binarySum n - P0) / Q0 := by field_simp
    rw [this, abs_div, div_le_iff₀ (abs_pos.2 hQne)]
    have h0 : (0 : ℝ) ≤ (H : ℝ) ^ 2 * (2⁻¹) ^ T := by positivity
    nlinarith [abs_nonneg Q0]

/-- The single shift zero with coefficient one always qualifies, so every score exceeds `m`
(the test is never vacuous). -/
theorem beats_one (n : ℕ → ℕ) {m H : ℕ} (hm : 0 < m) (hH : 8 ≤ H) : Beats n m H 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hH' : (8 : ℝ) ≤ H := by exact_mod_cast hH
  refine ⟨by nlinarith, {0}, fun _ => 1, ⟨by simp, by simp; omega, ?_, ?_⟩, ?_⟩
  · intro s hs
    obtain rfl := Finset.mem_singleton.1 hs
    exact ⟨by simpa using Nat.le_mul_of_pos_left m (by omega), one_ne_zero, by simp; omega,
      0, Fin.elim0, Nat.zero_le _, fun i => i.elim0, by simp⟩
  · have : ({0} : Finset ℕ).filter (· ≤ H) = {0} := by ext x; simp; omega
    rw [this]
    simp only [Finset.sum_singleton, one_mul, Nat.sub_zero]
    rw [abs_of_pos (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  · intro l r _ hl _
    rw [one_mul]; exact_mod_cast hl

/-- For `m ≥ 1` and `H ≥ 8` the normalized score lies between `1` and the cap `H`. -/
theorem normalizedScore_mem (n : ℕ → ℕ) {m H : ℕ} (hm : 0 < m) (hH : 8 ≤ H) :
    ((1 : ℝ) : EReal) ≤ normalizedScore n H m ∧ normalizedScore n H m ≤ ((H : ℝ) : EReal) := by
  refine ⟨le_iSup₂ (f := fun (y : ℝ) (_ : Beats n m H y) => (y : EReal)) 1 (beats_one n hm hH),
    iSup₂_le fun y hy => EReal.coe_le_coe_iff.2 ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  exact (lt_of_mul_lt_mul_right hy.1 hm'.le).le

end BugeaudLacunaryIrrationality
