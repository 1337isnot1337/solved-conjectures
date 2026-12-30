import Conjectures.LatinSquareSymbolCoverage.Process
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Chebyshev

/-!
# One random matching

Exponential moment estimates for a single uniform perfect matching of a dense regular bipartite
graph: the cut count through blocks of rows, the second moment of the number of pairs in a small
rectangle, and the probability of missing that rectangle.
-/

namespace LatinSquareSymbolCoverage

open Finset

variable {n : ℕ}

/-- The largest cut discrepancy `η` of `H`, at density `d/n`. -/
noncomputable def disc (H : Finset (Fin n × Fin n)) (d : ℕ) : ℝ :=
  (univ : Finset (Finset (Fin n) × Finset (Fin n))).sup' univ_nonempty fun P =>
    |(edges H P.1 P.2 : ℝ) - (d : ℝ) / n * P.1.card * P.2.card| / (n : ℝ) ^ 2

/-- The number of rows of `U` matched into `V`. -/
def hits (U V : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : ℕ := (U.filter fun x => σ x ∈ V).card

lemma disc_nonneg (H : Finset (Fin n × Fin n)) (d : ℕ) : 0 ≤ disc H d :=
  le_trans (by positivity : (0 : ℝ) ≤ |(edges H ∅ ∅ : ℝ) - (d : ℝ) / n * (∅ : Finset (Fin n)).card
    * (∅ : Finset (Fin n)).card| / (n : ℝ) ^ 2)
    (le_sup' (fun P : Finset (Fin n) × Finset (Fin n) =>
      |(edges H P.1 P.2 : ℝ) - (d : ℝ) / n * P.1.card * P.2.card| / (n : ℝ) ^ 2)
      (mem_univ (∅, ∅)))

lemma disc_spec (H : Finset (Fin n × Fin n)) (d : ℕ) (hn : 0 < n) :
    Disc H ((d : ℝ) / n) (disc H d) := by
  intro U V
  have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [← div_le_iff₀ hn']
  exact le_sup' (fun P : Finset (Fin n) × Finset (Fin n) =>
    |(edges H P.1 P.2 : ℝ) - (d : ℝ) / n * P.1.card * P.2.card| / (n : ℝ) ^ 2) (mem_univ (U, V))

lemma disc_le {H : Finset (Fin n × Fin n)} {d : ℕ} {r : ℝ} (hn : 0 < n)
    (h : ∀ U V : Finset (Fin n),
      |(edges H U V : ℝ) - (d : ℝ) / n * U.card * V.card| ≤ r * (n : ℝ) ^ 2) : disc H d ≤ r := by
  refine sup'_le _ _ fun P _ => ?_
  rw [div_le_iff₀ (by positivity)]
  exact h P.1 P.2

lemma card_filter_apply_mem (s : Finset (Equiv.Perm (Fin n))) (x : Fin n) (V : Finset (Fin n)) :
    (s.filter fun σ => σ x ∈ V).card = ∑ y ∈ V, (s.filter fun σ => σ x = y).card := by
  rw [card_eq_sum_card_fiberwise (s := s.filter fun σ => σ x ∈ V)
    (f := fun σ : Equiv.Perm (Fin n) => σ x) (t := V) fun σ hσ => (mem_filter.1 hσ).2]
  refine sum_congr rfl fun y hy => ?_
  rw [filter_filter]
  congr 1
  exact filter_congr fun σ _ => ⟨fun h => h.2, fun h => ⟨h ▸ hy, h⟩⟩

/-- The number of neighbours of `x` in `V`. -/
def deg (H : Finset (Fin n × Fin n)) (x : Fin n) (V : Finset (Fin n)) : ℕ :=
  (V.filter fun y => (x, y) ∈ H).card

lemma deg_le {H : Finset (Fin n × Fin n)} {d : ℕ} (hH : Regular H d) (x : Fin n)
    (V : Finset (Fin n)) : deg H x V ≤ d :=
  le_of_le_of_eq (card_le_card (filter_subset_filter _ (subset_univ _))) (hH.row x)

/-- Partner probabilities for one further row, summed over a set of columns. -/
lemma card_PMQ_row {H Q : Finset (Fin n × Fin n)} {d s : ℕ} (hH : Regular H d) {δ θ : ℝ}
    (hn : 0 < n) (hδ : 0 < δ) (hd : δ * n ≤ d) (hQ : Q.card ≤ s)
    (hθ : disc H d + ((s : ℝ) + 1) / n ≤ θ) (hθ0 : θ ≤ δ ^ 4 / 14) {x : Fin n}
    (hx : x ∈ freeRows Q) (V : Finset (Fin n)) :
    ((((PMQ H Q).filter fun σ => σ x ∈ V).card : ℝ) * d
        ≤ (1 + 28 / δ ^ 4 * θ) * deg H x V * (PMQ H Q).card) ∧
      ((∀ y ∈ Q.image Prod.snd, y ∉ V) →
        (1 - 28 / δ ^ 4 * θ) * deg H x V * (PMQ H Q).card
          ≤ (((PMQ H Q).filter fun σ => σ x ∈ V).card : ℝ) * d) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hdn : d ≤ n := by
    rw [← hH.row x]
    exact (card_le_univ _).trans (by simp)
  have hp1 : (d : ℝ) / n ≤ 1 := by
    rw [div_le_one hn']; exact_mod_cast hdn
  have hδp : δ ≤ (d : ℝ) / n := by rwa [le_div_iff₀ hn']
  have hθq : disc H d + ((Q.card : ℝ) + 1) / n ≤ θ := by
    refine le_trans ?_ hθ
    gcongr
  have hθ00 : 0 ≤ θ := le_trans (add_nonneg (disc_nonneg _ _) (by positivity)) hθq
  set c := 28 * θ / δ ^ 4 with hc
  have hc' : 28 / δ ^ 4 * θ = c := by rw [hc]; ring
  rw [hc']
  have key : ∀ y, y ∉ Q.image Prod.snd → (x, y) ∈ H →
      (((PMQ H Q).filter fun σ => σ x = y).card : ℝ) * d ≤ (1 + c) * (PMQ H Q).card ∧
      (1 - c) * (PMQ H Q).card ≤ (((PMQ H Q).filter fun σ => σ x = y).card : ℝ) * d :=
    fun y hy hxy => card_filter_edge hH (disc_spec H d hn) (by field_simp) hδ hδp hp1 hn hθq hθ0
      (disc_nonneg _ _) hx hy hxy
  have zero : ∀ y, (y ∈ Q.image Prod.snd ∨ (x, y) ∉ H) →
      ((PMQ H Q).filter fun σ => σ x = y).card = 0 := by
    intro y hy
    rw [card_eq_zero, filter_eq_empty_iff]
    intro σ hσ e
    rw [mem_PMQ] at hσ
    rcases hy with hy | hy
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
      exact (mem_freeRows Q).1 hx q hq (σ.injective ((hσ.2 q hq).trans e.symm))
    · exact hy (e ▸ hσ.1 x)
  have hsum : (((PMQ H Q).filter fun σ => σ x ∈ V).card : ℝ) * d
      = ∑ y ∈ V, (((PMQ H Q).filter fun σ => σ x = y).card : ℝ) * d := by
    rw [card_filter_apply_mem, Nat.cast_sum, sum_mul]
  have hrhs : ∀ a : ℝ, a * deg H x V * (PMQ H Q).card
      = ∑ y ∈ V, if (x, y) ∈ H then a * (PMQ H Q).card else 0 := by
    intro a
    rw [← sum_filter, sum_const, nsmul_eq_mul, deg]
    ring
  have hc0 : 0 ≤ c := by positivity
  rw [hsum, hrhs, hrhs]
  refine ⟨sum_le_sum fun y _ => ?_, fun hV => sum_le_sum fun y hy => ?_⟩
  · by_cases hxy : (x, y) ∈ H
    · rw [ite_eq_left hxy]
      by_cases hyQ : y ∈ Q.image Prod.snd
      · rw [zero y (.inl hyQ), Nat.cast_zero, zero_mul]
        exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
      · exact (key y hyQ hxy).1
    · rw [ite_eq_right hxy, zero y (.inr hxy), Nat.cast_zero, zero_mul]
  · by_cases hxy : (x, y) ∈ H
    · rw [ite_eq_left hxy]
      exact (key y (fun h => hV y h hy) hxy).2
    · rw [ite_eq_right hxy]
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The same bound in additive form, valid for every value of the discrepancy. -/
lemma card_PMQ_row_add {H Q : Finset (Fin n × Fin n)} {d s : ℕ} (hH : Regular H d) {δ : ℝ}
    (hn : 0 < n) (hδ : 0 < δ) (hd : δ * n ≤ d) (hQ : Q.card ≤ s) {x : Fin n}
    (hx : x ∈ freeRows Q) (V : Finset (Fin n)) :
    (((PMQ H Q).filter fun σ => σ x ∈ V).card : ℝ)
      ≤ ((deg H x V : ℝ) / d + 28 / δ ^ 4 * (disc H d + ((s : ℝ) + 1) / n))
          * (PMQ H Q).card := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le (mul_pos hδ hn') hd
  set θ := disc H d + ((s : ℝ) + 1) / n with hθ
  have hθ0 : 0 ≤ θ := add_nonneg (disc_nonneg _ _) (by positivity)
  have hC : (0 : ℝ) ≤ 28 / δ ^ 4 := by positivity
  have hP : (0 : ℝ) ≤ (PMQ H Q).card := Nat.cast_nonneg _
  have hdeg : (0 : ℝ) ≤ (deg H x V : ℝ) / d := by positivity
  clear_value θ
  rcases le_or_gt θ (δ ^ 4 / 14) with h | h
  · have h1 := (card_PMQ_row hH hn hδ hd hQ hθ.ge h hx V).1
    have h2 : (deg H x V : ℝ) / d ≤ 1 := by
      rw [div_le_one hd0]; exact_mod_cast deg_le hH x V
    have h3 : (((PMQ H Q).filter fun σ => σ x ∈ V).card : ℝ)
        ≤ (1 + 28 / δ ^ 4 * θ) * ((deg H x V : ℝ) / d) * (PMQ H Q).card := by
      refine le_of_mul_le_mul_right (h1.trans (le_of_eq ?_)) hd0
      field_simp
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ hP)
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC hθ0)
    linarith
  · have h1 : (((PMQ H Q).filter fun σ => σ x ∈ V).card : ℝ) ≤ (PMQ H Q).card := by
      exact_mod_cast card_filter_le _ _
    refine h1.trans (le_mul_of_one_le_left hP ?_)
    have h2 : 1 ≤ 28 / δ ^ 4 * θ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    linarith

/-! ## All cuts, through blocks of rows -/

/-- One block of rows: the exponential moment of the number of them matched into `V`. -/
lemma sum_exp_hits_block {H : Finset (Fin n × Fin n)} (B V : Finset (Fin n)) {s : ℕ}
    (hB : B.card ≤ s) (r : Fin n → ℝ) (hr0 : ∀ x, 0 ≤ r x)
    (hr : ∀ x ∈ B, ∀ Q : Finset (Fin n × Fin n), Q.card ≤ s → x ∈ freeRows Q →
      (((PMQ H Q).filter fun σ => σ x ∈ V).card : ℝ) ≤ r x * (PMQ H Q).card)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∑ σ ∈ PM H, Real.exp (u * hits B V σ)
      ≤ Real.exp ((u + u ^ 2) * ∑ x ∈ B, r x) * (PM H).card := by
  have he : 0 ≤ Real.exp u - 1 := sub_nonneg.2 (Real.one_le_exp hu0)
  have hu : Real.exp u - 1 ≤ u + u ^ 2 := by
    have := abs_exp_sub_one_sub_id_le' u hu0 hu1
    linarith
  have hprod : ∀ σ : Equiv.Perm (Fin n), Real.exp (u * hits B V σ)
      = ∏ x ∈ B, if σ x ∈ V then Real.exp u else 1 := by
    intro σ
    rw [prod_ite, prod_const_one, mul_one, prod_const, ← Real.exp_nat_mul, hits, mul_comm]
  have h := sum_prod_le H (fun _ y => if y ∈ V then Real.exp u else 1)
    (fun _ _ => by positivity) (fun x => 1 + (Real.exp u - 1) * r x)
    (fun x => add_nonneg zero_le_one (mul_nonneg he (hr0 x))) s B
    (fun x hx Q hQ hfree => by
      have e : ∑ σ ∈ PMQ H Q, (if σ x ∈ V then Real.exp u else 1)
          = (PMQ H Q).card
            + (Real.exp u - 1) * ((PMQ H Q).filter fun σ => σ x ∈ V).card := by
        have : ∀ σ : Equiv.Perm (Fin n), (if σ x ∈ V then Real.exp u else 1)
            = 1 + (if σ x ∈ V then Real.exp u - 1 else 0) := by
          intro σ; split <;> ring
        simp_rw [this]
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
        ring
      rw [e]
      have := mul_le_mul_of_nonneg_left (hr x hx Q hQ.le hfree) he
      linarith)
    ∅ (by simpa using hB) (fun x _ => by simp [mem_freeRows])
  rw [PMQ_empty] at h
  simp_rw [hprod]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun x _ => add_nonneg zero_le_one (mul_nonneg he (hr0 x))) fun x _ => ?_
  have h1 := Real.add_one_le_exp ((u + u ^ 2) * r x)
  have h2 := mul_le_mul_of_nonneg_right hu (hr0 x)
  linarith
where
  abs_exp_sub_one_sub_id_le' (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
      Real.exp u - 1 - u ≤ u ^ 2 :=
    (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (by rwa [abs_of_nonneg h0]))

/-- **The cut count of one matching.**  `K` blocks of rows and Jensen's inequality give a
sub-Gaussian bound with variance proxy `K n`, centred at `e(U,V)/d`. -/
lemma sum_exp_hits {H : Finset (Fin n × Fin n)} {d K : ℕ} (hH : Regular H d) {δ : ℝ}
    (hn : 0 < n) (hδ : 0 < δ) (hd : δ * n ≤ d) (hK : 0 < K) (hKn : K ≤ n)
    (U V : Finset (Fin n)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t * K ≤ 1) :
    ∑ σ ∈ PM H, Real.exp (t * hits U V σ)
      ≤ Real.exp (t * ((edges H U V : ℝ) / d + 28 / δ ^ 4 * n * (disc H d + 3 / K))
          + t ^ 2 * K * n) * (PM H).card := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le (mul_pos hδ hn') hd
  set s := n / K + 1 with hs
  set C := 28 / δ ^ 4 with hC
  have hC0 : 0 ≤ C := by positivity
  set θ := disc H d + ((s : ℝ) + 1) / n with hθ
  have hθ0 : 0 ≤ θ := add_nonneg (disc_nonneg _ _) (by positivity)
  have hθ3 : θ ≤ disc H d + 3 / K := by
    have h1 : (s : ℝ) ≤ n / K + 1 := by
      rw [hs]; push_cast
      have : ((n / K : ℕ) : ℝ) ≤ n / K := Nat.cast_div_le
      linarith
    have h2 : ((s : ℝ) + 1) / n ≤ 3 / K := by
      rw [div_le_div_iff₀ hn' hK']
      have h3 : (s : ℝ) * K ≤ n + K := by
        have := mul_le_mul_of_nonneg_right h1 hK'.le
        rwa [add_mul, div_mul_cancel₀ _ hK'.ne', one_mul] at this
      have h4 : (K : ℝ) ≤ n := by exact_mod_cast hKn
      linarith
    rw [hθ]; linarith
  set r : Fin n → ℝ := fun x => min 1 ((deg H x V : ℝ) / d + C * θ) with hr
  have hr0 : ∀ x, 0 ≤ r x := fun x =>
    le_min zero_le_one (add_nonneg (by positivity) (mul_nonneg hC0 hθ0))
  set B : Fin K → Finset (Fin n) := fun k => U.filter fun x => x.val % K = k.val with hB
  have hBs : ∀ k, (B k).card ≤ s := by
    intro k
    have h1 : (B k).card ≤ (range (n / K + 1)).card := by
      refine card_le_card_of_injOn (fun x => x.val / K) (fun x _ => ?_) fun x hx y hy e => ?_
      · simp only [coe_range, Set.mem_Iio]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right x.isLt.le)
      · rw [hB, mem_coe, mem_filter] at hx hy
        apply Fin.ext
        rw [← Nat.div_add_mod x.val K, ← Nat.div_add_mod y.val K, hx.2, hy.2]
        exact congrArg (fun q => K * q + k.val) e
    simpa [hs] using h1
  have hsplit : ∀ f : Fin n → ℝ, ∑ k, ∑ x ∈ B k, f x = ∑ x ∈ U, f x := by
    intro f
    rw [← sum_fiberwise U (fun x => (⟨x.val % K, Nat.mod_lt _ hK⟩ : Fin K)) f]
    refine sum_congr rfl fun k _ => sum_congr ?_ fun _ _ => rfl
    exact filter_congr fun x _ => by rw [Fin.ext_iff]
  have hhits : ∀ σ : Equiv.Perm (Fin n), (hits U V σ : ℝ) = ∑ k, (hits (B k) V σ : ℝ) := by
    intro σ
    have h1 : ∀ S : Finset (Fin n), (hits S V σ : ℝ) = ∑ x ∈ S, if σ x ∈ V then 1 else 0 := by
      intro S; rw [sum_boole]; rfl
    simp only [h1]
    exact (hsplit _).symm
  set u := t * K with hu
  have hu0 : 0 ≤ u := mul_nonneg ht0 hK'.le
  set b : Fin K → ℝ := fun k => (u + u ^ 2) * ∑ x ∈ B k, r x with hb
  have hblock : ∀ k, ∑ σ ∈ PM H, Real.exp (u * hits (B k) V σ - b k) ≤ (PM H).card := by
    intro k
    have h := sum_exp_hits_block (H := H) (B k) V (hBs k) r hr0 (fun x _ Q hQ hx => by
      have h1 := card_PMQ_row_add hH hn hδ hd hQ hx V
      have h2 : (((PMQ H Q).filter fun σ => σ x ∈ V).card : ℝ) ≤ (PMQ H Q).card := by
        exact_mod_cast card_filter_le _ _
      rw [hr]
      dsimp only
      rcases min_cases (1 : ℝ) ((deg H x V : ℝ) / d + C * θ) with ⟨e, -⟩ | ⟨e, -⟩
      · rw [e, one_mul]; exact h2
      · rw [e]; exact h1) hu0 ht1
    simp_rw [Real.exp_sub]
    rw [← sum_div, div_le_iff₀ (Real.exp_pos _)]
    rw [mul_comm]
    exact h
  -- Jensen
  have hjensen : ∀ σ : Equiv.Perm (Fin n),
      Real.exp (t * hits U V σ - (∑ k, b k) / K)
        ≤ ∑ k, (K : ℝ)⁻¹ * Real.exp (u * hits (B k) V σ - b k) := by
    intro σ
    have h := convexOn_exp.map_sum_le (t := univ) (w := fun _ : Fin K => (K : ℝ)⁻¹)
      (p := fun k => u * hits (B k) V σ - b k) (fun _ _ => by positivity)
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hK'.ne'])
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h
    refine le_trans (le_of_eq (congrArg Real.exp ?_)) h
    have e : ∑ k, (K : ℝ)⁻¹ * (u * hits (B k) V σ - b k)
        = (K : ℝ)⁻¹ * (u * ∑ k, (hits (B k) V σ : ℝ) - ∑ k, b k) := by
      rw [← mul_sum, sum_sub_distrib, ← mul_sum]
    rw [e, ← hhits, hu]
    field_simp
  have hmain : ∑ σ ∈ PM H, Real.exp (t * hits U V σ - (∑ k, b k) / K) ≤ (PM H).card := by
    refine (sum_le_sum fun σ _ => hjensen σ).trans ?_
    rw [sum_comm]
    simp_rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => hblock k)
      (by positivity)).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hK'.ne']
  have hbsum : (∑ k, b k) / K
      ≤ t * ((edges H U V : ℝ) / d + C * n * (disc H d + 3 / K)) + t ^ 2 * K * n := by
    have e : (∑ k, b k) / K = (t + t ^ 2 * K) * ∑ x ∈ U, r x := by
      rw [hb]
      dsimp only
      rw [← mul_sum, hsplit, hu]
      field_simp
    have h1 : ∑ x ∈ U, r x ≤ (edges H U V : ℝ) / d + C * n * (disc H d + 3 / K) := by
      have h2 : ∑ x ∈ U, r x ≤ ∑ x ∈ U, ((deg H x V : ℝ) / d + C * θ) :=
        sum_le_sum fun x _ => min_le_right _ _
      have h3 : ∑ x ∈ U, ((deg H x V : ℝ) / d + C * θ)
          = (edges H U V : ℝ) / d + U.card * (C * θ) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div, ← Nat.cast_sum,
          edges_eq_sum]
        rfl
      have h4 : (U.card : ℝ) * (C * θ) ≤ n * (C * (disc H d + 3 / K)) := by
        refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hθ3 hC0) (mul_nonneg hC0 hθ0) hn'.le
        exact_mod_cast (card_le_univ U).trans (by simp)
      linarith
    have h5 : ∑ x ∈ U, r x ≤ n := by
      refine (sum_le_sum fun x _ => min_le_left _ _).trans ?_
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (card_le_univ U).trans (by simp)
    rw [e, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ht0)
      (mul_le_mul_of_nonneg_left h5 (by positivity))
  set R := t * ((edges H U V : ℝ) / d + C * n * (disc H d + 3 / K)) + t ^ 2 * K * n with hR
  calc ∑ σ ∈ PM H, Real.exp (t * hits U V σ)
      ≤ ∑ σ ∈ PM H, Real.exp R * Real.exp (t * hits U V σ - (∑ k, b k) / K) := by
        refine sum_le_sum fun σ _ => ?_
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
    _ = Real.exp R * ∑ σ ∈ PM H, Real.exp (t * hits U V σ - (∑ k, b k) / K) :=
        (mul_sum _ _ _).symm
    _ ≤ Real.exp R * (PM H).card := mul_le_mul_of_nonneg_left hmain (Real.exp_nonneg _)

/-! ## The number of pairs in a small rectangle -/

lemma exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  have h3 : 1 ≤ (1 - x + x ^ 2 / 2) * Real.exp x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 h2)
    have : (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) = 1 + x ^ 4 / 4 := by ring
    rw [this]
    have : 0 ≤ x ^ 4 := by positivity
    linarith
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos x)]
  exact h3

/-- A nonnegative variable has a sub-Gaussian lower tail governed by its second moment. -/
lemma sum_exp_lower_le {α : Type*} (S : Finset α) (W : α → ℝ) (hW : ∀ a ∈ S, 0 ≤ W a)
    {s m v : ℝ} (hs : 0 ≤ s) (hS : (0 : ℝ) < S.card) (hm : ∑ a ∈ S, W a = m * S.card)
    (hv : ∑ a ∈ S, W a ^ 2 ≤ v * S.card) :
    ∑ a ∈ S, Real.exp (s * (m - W a)) ≤ Real.exp (s ^ 2 * v / 2) * S.card := by
  have h1 : ∑ a ∈ S, Real.exp (-(s * W a)) ≤ (1 - s * m + s ^ 2 * v / 2) * S.card := by
    refine (sum_le_sum fun a ha => exp_neg_le_quadratic (mul_nonneg hs (hW a ha))).trans ?_
    have e : ∑ a ∈ S, (1 - s * W a + (s * W a) ^ 2 / 2)
        = S.card - s * (∑ a ∈ S, W a) + s ^ 2 / 2 * ∑ a ∈ S, W a ^ 2 := by
      rw [sum_add_distrib, sum_sub_distrib, mul_sum, mul_sum, sum_const, nsmul_eq_mul, mul_one]
      congr 1
      exact sum_congr rfl fun a _ => by ring
    rw [e, hm]
    have := mul_le_mul_of_nonneg_left hv (by positivity : (0 : ℝ) ≤ s ^ 2 / 2)
    linarith
  have h2 : (1 - s * m + s ^ 2 * v / 2) ≤ Real.exp (-(s * m) + s ^ 2 * v / 2) := by
    have := Real.add_one_le_exp (-(s * m) + s ^ 2 * v / 2)
    linarith
  calc ∑ a ∈ S, Real.exp (s * (m - W a))
      = Real.exp (s * m) * ∑ a ∈ S, Real.exp (-(s * W a)) := by
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (s * m) * (Real.exp (-(s * m) + s ^ 2 * v / 2) * S.card) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 hS.le))
          (Real.exp_nonneg _)
    _ = _ := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **Estimate (4).**  First and second moments of the number of pairs of a matching in `X × Y`. -/
lemma moments_hits {H : Finset (Fin n × Fin n)} {d : ℕ} (hH : Regular H d) {δ θ : ℝ}
    (hn : 0 < n) (hδ : 0 < δ) (hd : δ * n ≤ d) (hθ : disc H d + 2 / n ≤ θ)
    (hθ0 : θ ≤ δ ^ 4 / 14) (X Y : Finset (Fin n)) :
    let c := 28 / δ ^ 4 * θ
    let m := (edges H X Y : ℝ) / d
    (1 - c) * m * (PM H).card ≤ ∑ σ ∈ PM H, (hits X Y σ : ℝ) ∧
      ∑ σ ∈ PM H, (hits X Y σ : ℝ) ≤ (1 + c) * m * (PM H).card ∧
      ∑ σ ∈ PM H, (hits X Y σ : ℝ) ^ 2 ≤ ((1 + c) * m + ((1 + c) * m) ^ 2) * (PM H).card := by
  intro c m
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le (mul_pos hδ hn') hd
  have hθ1 : disc H d + (((1 : ℕ) : ℝ) + 1) / n ≤ θ := by
    norm_num; exact hθ
  have hθ00 : 0 ≤ θ := le_trans (add_nonneg (disc_nonneg _ _) (by positivity)) hθ
  have hc0 : 0 ≤ c := mul_nonneg (by positivity) hθ00
  have free0 : ∀ x : Fin n, x ∈ freeRows (∅ : Finset (Fin n × Fin n)) := by
    intro x; simp [mem_freeRows]
  have hm : m = ∑ x ∈ X, (deg H x Y : ℝ) / d := by
    rw [← sum_div, ← Nat.cast_sum]
    simp only [m, edges_eq_sum]
    rfl
  set P : ℝ := ((PM H).card : ℝ) with hP
  set N : Fin n → ℝ := fun x => (((PM H).filter fun σ => σ x ∈ Y).card : ℝ) with hN
  have row : ∀ x, (1 - c) * ((deg H x Y : ℝ) / d) * P ≤ N x ∧
      N x ≤ (1 + c) * ((deg H x Y : ℝ) / d) * P := by
    intro x
    have h := card_PMQ_row (Q := ∅) (s := 1) hH hn hδ hd (by simp) hθ1 hθ0 (free0 x) Y
    rw [PMQ_empty] at h
    have h2 := h.2 (by simp)
    constructor
    · refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) h2) hd0
      simp only [c, ← hP]; field_simp
    · refine le_of_mul_le_mul_right (h.1.trans (le_of_eq ?_)) hd0
      simp only [c, ← hP]; field_simp
  have h1 : ∑ σ ∈ PM H, (hits X Y σ : ℝ) = ∑ x ∈ X, N x := by
    have e : ∀ σ : Equiv.Perm (Fin n), (hits X Y σ : ℝ) = ∑ x ∈ X, if σ x ∈ Y then 1 else 0 := by
      intro σ; rw [sum_boole]; rfl
    simp_rw [e]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by rw [sum_boole]
  have hsumrow : ∀ a : ℝ, ∑ x ∈ X, a * ((deg H x Y : ℝ) / d) * P = a * m * P := by
    intro a
    rw [hm, mul_sum, sum_mul]
  have up : ∑ x ∈ X, N x ≤ (1 + c) * m * P :=
    (sum_le_sum fun x _ => (row x).2).trans_eq (hsumrow _)
  refine ⟨(hsumrow _).symm.trans_le ((sum_le_sum fun x _ => (row x).1).trans_eq h1.symm),
    h1.trans_le up, ?_⟩
  -- second moment
  have hsq : ∑ σ ∈ PM H, (hits X Y σ : ℝ) ^ 2
      = ∑ x ∈ X, ∑ x' ∈ X, (((PM H).filter fun σ => σ x ∈ Y ∧ σ x' ∈ Y).card : ℝ) := by
    have e : ∀ σ : Equiv.Perm (Fin n), (hits X Y σ : ℝ) ^ 2
        = ∑ x ∈ X, ∑ x' ∈ X, if σ x ∈ Y ∧ σ x' ∈ Y then 1 else 0 := by
      intro σ
      have e1 : (hits X Y σ : ℝ) = ∑ x ∈ X, if σ x ∈ Y then 1 else 0 := by
        rw [sum_boole]; rfl
      rw [sq, e1, sum_mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
      rw [ite_and]
      split <;> simp
    simp_rw [e]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun x' _ => by rw [sum_boole]
  have pair : ∀ x ∈ X, ∀ x' ∈ X,
      (((PM H).filter fun σ => σ x ∈ Y ∧ σ x' ∈ Y).card : ℝ)
        ≤ (if x = x' then N x else 0)
          + (1 + c) * ((deg H x' Y : ℝ) / d) * ((1 + c) * ((deg H x Y : ℝ) / d) * P) := by
    intro x _ x' _
    have hnn : 0 ≤ (1 + c) * ((deg H x' Y : ℝ) / d) * ((1 + c) * ((deg H x Y : ℝ) / d) * P) := by
      have : 0 ≤ P := Nat.cast_nonneg _
      positivity
    by_cases hxx : x = x'
    · subst hxx
      rw [ite_eq_left rfl]
      simp only [and_self]
      exact le_add_of_nonneg_right hnn
    rw [ite_eq_right hxx, zero_add]
    have e : ((PM H).filter fun σ => σ x ∈ Y ∧ σ x' ∈ Y).card
        = ∑ y ∈ Y, ((PMQ H (insert (x, y) ∅)).filter fun σ => σ x' ∈ Y).card := by
      rw [← filter_filter, card_eq_sum_card_fiberwise
        (s := ((PM H).filter fun σ => σ x ∈ Y).filter fun σ => σ x' ∈ Y)
        (f := fun σ : Equiv.Perm (Fin n) => σ x) (t := Y)
        fun σ hσ => (mem_filter.1 (mem_filter.1 hσ).1).2]
      refine sum_congr rfl fun y hy => ?_
      rw [PMQ_insert, PMQ_empty]
      congr 1
      ext σ
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨⟨h1, -⟩, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨⟨h1, h3 ▸ hy⟩, h2⟩, h3⟩
    have each : ∀ y ∈ Y, (((PMQ H (insert (x, y) ∅)).filter fun σ => σ x' ∈ Y).card : ℝ)
        ≤ (1 + c) * ((deg H x' Y : ℝ) / d) * (PMQ H (insert (x, y) ∅)).card := by
      intro y _
      have hfree : x' ∈ freeRows (insert (x, y) (∅ : Finset (Fin n × Fin n))) := by
        rw [mem_freeRows]
        intro q hq
        rw [mem_insert] at hq
        rcases hq with rfl | hq
        · exact hxx
        · exact absurd hq (notMem_empty _)
      have h := (card_PMQ_row (s := 1) hH hn hδ hd (by simp) hθ1 hθ0 hfree Y).1
      refine le_of_mul_le_mul_right (h.trans (le_of_eq ?_)) hd0
      simp only [c]; field_simp
    have hsum : (∑ y ∈ Y, ((PMQ H (insert (x, y) ∅)).card : ℝ)) = N x := by
      simp only [hN, card_filter_apply_mem (PM H) x Y, Nat.cast_sum, PMQ_insert, PMQ_empty]
    rw [e, Nat.cast_sum]
    refine (sum_le_sum each).trans ?_
    rw [← mul_sum, hsum]
    refine mul_le_mul_of_nonneg_left (row x).2 ?_
    positivity
  rw [hsq]
  refine (sum_le_sum fun x hx => sum_le_sum fun x' hx' => pair x hx x' hx').trans ?_
  have e : ∑ x ∈ X, ∑ x' ∈ X, ((if x = x' then N x else 0)
        + (1 + c) * ((deg H x' Y : ℝ) / d) * ((1 + c) * ((deg H x Y : ℝ) / d) * P))
      = ∑ x ∈ X, N x + ((1 + c) * m) ^ 2 * P := by
    simp_rw [sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun x hx => by rw [sum_ite_eq, ite_eq_left hx]
    · rw [sq, hm, mul_sum, sum_mul_sum, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun x' _ => by ring
  rw [e, add_mul ((1 + c) * m)]
  exact add_le_add up le_rfl

/-! ## Missing a rectangle -/

/-- A matching misses `X × Y` with probability at least `∏ (1 - u_x)`. -/
lemma le_card_miss {H : Finset (Fin n × Fin n)} {d : ℕ} (hH : Regular H d) {δ θ : ℝ}
    (hn : 0 < n) (hδ : 0 < δ) (hd : δ * n ≤ d) (X Y : Finset (Fin n))
    (hθ : disc H d + ((X.card : ℝ) + 1) / n ≤ θ) (hθ0 : θ ≤ δ ^ 4 / 14)
    (hu : ∀ x ∈ X, (1 + 28 / δ ^ 4 * θ) * ((deg H x Y : ℝ) / d) ≤ 1) :
    (∏ x ∈ X, (1 - (1 + 28 / δ ^ 4 * θ) * ((deg H x Y : ℝ) / d))) * (PM H).card
      ≤ (((PM H).filter fun σ => ∀ x ∈ X, σ x ∉ Y).card : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le (mul_pos hδ hn') hd
  set u : Fin n → ℝ := fun x => (1 + 28 / δ ^ 4 * θ) * ((deg H x Y : ℝ) / d) with hu'
  have hprod : ∀ σ : Equiv.Perm (Fin n), (∏ x ∈ X, if σ x ∈ Y then (0 : ℝ) else 1)
      = if ∀ x ∈ X, σ x ∉ Y then 1 else 0 := by
    intro σ
    split_ifs with h
    · exact prod_eq_one fun x hx => ite_eq_right (h x hx)
    · push Not at h
      obtain ⟨x, hx, hy⟩ := h
      exact prod_eq_zero hx (ite_eq_left hy)
  have h := le_sum_prod H (fun _ y => if y ∈ Y then (0 : ℝ) else 1)
    (fun _ _ => by positivity) (fun x => max 0 (1 - u x)) (fun x => le_max_left _ _) X.card X
    (fun x hx Q hQ hfree => by
      have h1 := (card_PMQ_row hH hn hδ hd hQ.le hθ hθ0 hfree Y).1
      have h2 : (((PMQ H Q).filter fun σ => σ x ∈ Y).card : ℝ) ≤ u x * (PMQ H Q).card := by
        refine le_of_mul_le_mul_right (h1.trans (le_of_eq ?_)) hd0
        rw [hu']; field_simp
      have e : ∑ σ ∈ PMQ H Q, (if σ x ∈ Y then (0 : ℝ) else 1)
          = (PMQ H Q).card - ((PMQ H Q).filter fun σ => σ x ∈ Y).card := by
        rw [eq_sub_iff_add_eq, card_filter, Nat.cast_sum, ← sum_add_distrib]
        rw [card_eq_sum_ones, Nat.cast_sum]
        exact sum_congr rfl fun σ _ => by split <;> simp
      rw [e, max_eq_right (sub_nonneg.2 (hu x hx))]
      linarith)
    ∅ (by simp) (fun x _ => by simp [mem_freeRows])
  rw [PMQ_empty] at h
  simp_rw [hprod] at h
  rw [sum_boole] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  exact prod_congr rfl fun x hx => (max_eq_right (sub_nonneg.2 (hu x hx))).symm

end LatinSquareSymbolCoverage
