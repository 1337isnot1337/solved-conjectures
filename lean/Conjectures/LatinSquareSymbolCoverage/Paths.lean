import Conjectures.LatinSquareSymbolCoverage.Steps
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Along a sequence of matchings

The three step estimates in exponential form, and the deterministic analysis of a sequence of
matchings for which no exceptional event occurred.
-/

namespace LatinSquareSymbolCoverage

open Finset

variable {n : ℕ}

/-- The degree of a regular graph, read off from its number of edges. -/
def degOf (H : Finset (Fin n × Fin n)) : ℕ := H.card / n

lemma degOf_eq {H : Finset (Fin n × Fin n)} {d : ℕ} (h : Regular H d) (hn : 0 < n) :
    degOf H = d := by
  have : H.card = n * d := by
    have h1 : H.card = edges H univ univ := by
      unfold edges
      congr 1
      ext p; simp
    rw [h1, edges_eq_sum, sum_const_nat (m := d) fun x _ => h.row x, card_univ,
      Fintype.card_fin]
  rw [degOf, this, Nat.mul_div_cancel_left _ hn]

/-- The excess of the cut count of one matching over its allowed value. -/
noncomputable def cutExcess (δ : ℝ) (K : ℕ) (U V : Finset (Fin n)) (H : Finset (Fin n × Fin n))
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  hits U V σ - (edges H U V : ℝ) / degOf H
    - 28 / δ ^ 4 * n * (disc H (degOf H) + 3 / K)

/-- The normalised number of pairs in `X × Y`, stopped where the cuts are not controlled. -/
noncomputable def smallW (ηs : ℝ) (X Y : Finset (Fin n)) (H : Finset (Fin n × Fin n))
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  if disc H (degOf H) ≤ ηs then (n : ℝ) * hits X Y σ / ((degOf H : ℝ) - 1) else 0

/-- The conditional mean of `smallW`. -/
noncomputable def smallEW (ηs : ℝ) (X Y : Finset (Fin n)) (H : Finset (Fin n × Fin n)) : ℝ :=
  (∑ σ ∈ PM H, smallW ηs X Y H σ) / (PM H).card

/-- The current graph satisfies the bounds used to count misses. -/
def GoodAt (ηs β : ℝ) (X Y : Finset (Fin n)) (H : Finset (Fin n × Fin n)) : Prop :=
  disc H (degOf H) ≤ ηs ∧ (edges H X Y : ℝ) / degOf H ≤ β

open Classical in
/-- A miss of `X × Y`, counted automatically when the bounds fail. -/
noncomputable def missInd (ηs β : ℝ) (X Y : Finset (Fin n)) (H : Finset (Fin n × Fin n))
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  if GoodAt ηs β X Y H → ∀ x ∈ X, σ x ∉ Y then 1 else 0

lemma step_cuts {H : Finset (Fin n × Fin n)} {d K : ℕ} (hH : Regular H d) {δ t : ℝ}
    (hn : 0 < n) (hδ : 0 < δ) (hd : δ * n ≤ d) (hK : 0 < K) (hKn : K ≤ n)
    (U V : Finset (Fin n)) (ht0 : 0 ≤ t) (ht1 : t * K ≤ 1) :
    ∑ σ ∈ PM H, Real.exp (t * cutExcess δ K U V H σ - t ^ 2 * K * n) ≤ (PM H).card := by
  have h := sum_exp_hits hH hn hδ hd hK hKn U V ht0 ht1
  have e : ∀ σ : Equiv.Perm (Fin n), Real.exp (t * cutExcess δ K U V H σ - t ^ 2 * K * n)
      = Real.exp (t * hits U V σ)
        / Real.exp (t * ((edges H U V : ℝ) / d + 28 / δ ^ 4 * n * (disc H d + 3 / K))
          + t ^ 2 * K * n) := by
    intro σ
    rw [← Real.exp_sub]
    congr 1
    rw [cutExcess, degOf_eq hH hn]
    ring
  simp_rw [e]
  rw [← sum_div, div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact h

set_option maxHeartbeats 400000 in
lemma step_small {H : Finset (Fin n × Fin n)} {d' a b : ℕ} (hH : Regular H d')
    {δ θ ηs lam s' : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hd1 : δ * n + 1 ≤ d')
    (ha : 1 ≤ a) (hlam : lam = (a : ℝ) * b / n) (hθ : θ = ηs + ((a : ℝ) + 1) / n)
    (hθ14 : θ ≤ δ ^ 4 / 14) (hθ0 : 0 ≤ θ) (hCθ1 : 28 / δ ^ 4 * θ ≤ 1) (hs'0 : 0 ≤ s')
    (X Y : Finset (Fin n)) (hX : X.card = a) (hY : Y.card = b) :
    ∑ σ ∈ PM H, Real.exp (s' * (smallEW ηs X Y H - smallW ηs X Y H σ)
      - s' ^ 2 * (4 / δ ^ 4) * (1 + lam) ^ 2) ≤ (PM H).card := by
  set C : ℝ := 28 / δ ^ 4 with hC
  set C3 : ℝ := 4 / δ ^ 4 with hC3
  have hC0 : 0 < C := by positivity
  have hC30 : 0 < C3 := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hd'' : δ * n ≤ d' := by linarith
  have hd'0 : (0 : ℝ) < d' := by
    have : 0 < δ * n := mul_pos hδ hn'
    linarith
  have hPne : (PM H).Nonempty := hH.PM_nonempty (by exact_mod_cast hd'0)
  have hP : (0 : ℝ) < (PM H).card := by exact_mod_cast card_pos.2 hPne
  have hneg : -(s' ^ 2 * C3 * (1 + lam) ^ 2) ≤ 0 := neg_nonpos.2 (by positivity)
  by_cases hg : disc H (degOf H) ≤ ηs
  swap
  · have e : ∀ σ : Equiv.Perm (Fin n), smallW ηs X Y H σ = 0 := fun σ => ite_eq_right hg
    simp only [smallEW, e, sum_const_zero, zero_div, sub_self, mul_zero, zero_sub]
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_right hP.le (Real.exp_le_one_iff.2 hneg)
  have hgd : disc H d' ≤ ηs := by
    rwa [degOf_eq hH hn] at hg
  have hθ2 : disc H d' + 2 / n ≤ θ := by
    rw [hθ]
    have : (2 : ℝ) / n ≤ ((a : ℝ) + 1) / n := by
      gcongr
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha
      linarith
    linarith
  obtain ⟨-, -, hsq⟩ := moments_hits hH hn hδ hd'' hθ2 hθ14 X Y
  set m : ℝ := (edges H X Y : ℝ) / d' with hm
  have hm0 : 0 ≤ m := by positivity
  have hmlam : m ≤ lam / δ := by
    have he : (edges H X Y : ℝ) ≤ (a : ℝ) * b := by
      have : edges H X Y ≤ a * b := by
        refine (card_filter_le _ _).trans ?_
        rw [card_product, hX, hY]
      exact_mod_cast this
    rw [hm, div_le_div_iff₀ hd'0 hδ]
    have e : lam * n = a * b := by rw [hlam, div_mul_cancel₀ _ hn'.ne']
    have h1 := mul_le_mul_of_nonneg_right he hδ.le
    have h2 := mul_le_mul_of_nonneg_left hd'' hlam0
    calc (edges H X Y : ℝ) * δ ≤ a * b * δ := h1
      _ = lam * (δ * n) := by rw [← e]; ring
      _ ≤ lam * d' := h2
  have hcm : (1 + C * θ) * m ≤ 2 * (lam / δ) :=
    mul_le_mul (by linarith) hmlam hm0 (by norm_num)
  have hcm0 : 0 ≤ (1 + C * θ) * m := mul_nonneg (by positivity) hm0
  have hdm1 : δ * n ≤ (d' : ℝ) - 1 := by linarith
  have hdm0 : (0 : ℝ) < (d' : ℝ) - 1 := lt_of_lt_of_le (mul_pos hδ hn') hdm1
  have hWe : ∀ σ : Equiv.Perm (Fin n),
      smallW ηs X Y H σ = n / ((d' : ℝ) - 1) * hits X Y σ := by
    intro σ
    rw [smallW, ite_eq_left hg, degOf_eq hH hn]
    ring
  have hρ : (n : ℝ) / ((d' : ℝ) - 1) ≤ 1 / δ := by
    rw [div_le_div_iff₀ hdm0 hδ]
    linarith
  have hρ0 : 0 ≤ (n : ℝ) / ((d' : ℝ) - 1) := div_nonneg hn'.le hdm0.le
  have hW2 : ∑ σ ∈ PM H, smallW ηs X Y H σ ^ 2
      ≤ (2 * C3 * (1 + lam) ^ 2) * (PM H).card := by
    have h1 : ∑ σ ∈ PM H, smallW ηs X Y H σ ^ 2
        ≤ (1 / δ) ^ 2 * ∑ σ ∈ PM H, (hits X Y σ : ℝ) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun σ _ => ?_
      rw [hWe, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ0 hρ 2) (sq_nonneg _)
    have h2 : (1 + C * θ) * m + ((1 + C * θ) * m) ^ 2 ≤ 4 * (1 + lam) ^ 2 / δ ^ 2 := by
      have h3 : ((1 + C * θ) * m) ^ 2 ≤ (2 * (lam / δ)) ^ 2 := pow_le_pow_left₀ hcm0 hcm 2
      have h4 : lam / δ ≤ lam / δ ^ 2 := by
        refine div_le_div_of_nonneg_left hlam0 (by positivity) ?_
        exact pow_le_of_le_one hδ.le (by linarith) two_ne_zero
      have h5 : 0 ≤ lam / δ ^ 2 := by positivity
      have h6 : 0 ≤ 1 / δ ^ 2 := by positivity
      have e : 4 * (1 + lam) ^ 2 / δ ^ 2
          = 4 * (1 / δ ^ 2) + 8 * (lam / δ ^ 2) + (2 * (lam / δ)) ^ 2 := by ring
      rw [e]
      linarith
    have h7 := mul_le_mul_of_nonneg_right h2 hP.le
    have h8 := mul_le_mul_of_nonneg_left (hsq.trans h7)
      (by positivity : (0 : ℝ) ≤ (1 / δ) ^ 2)
    refine (h1.trans h8).trans ?_
    have e : (1 / δ) ^ 2 * (4 * (1 + lam) ^ 2 / δ ^ 2 * (PM H).card)
        = C3 * (1 + lam) ^ 2 * (PM H).card := by
      rw [hC3]; ring
    rw [e]
    have : 0 ≤ C3 * (1 + lam) ^ 2 * (PM H).card := by positivity
    linarith
  have hmean : ∑ σ ∈ PM H, smallW ηs X Y H σ = smallEW ηs X Y H * (PM H).card := by
    rw [smallEW]
    rw [div_mul_cancel₀ _ hP.ne']
  have hW0 : ∀ σ ∈ PM H, 0 ≤ smallW ηs X Y H σ := by
    intro σ _
    rw [hWe]
    exact mul_nonneg hρ0 (Nat.cast_nonneg _)
  have h := sum_exp_lower_le (PM H) (smallW ηs X Y H) hW0 hs'0 hP hmean hW2
  have e : ∀ σ : Equiv.Perm (Fin n), Real.exp ((s' * (smallEW ηs X Y H - smallW ηs X Y H σ) - s' ^ 2 * C3 * (1 + lam) ^ 2))
      = Real.exp (s' * (smallEW ηs X Y H - smallW ηs X Y H σ))
        / Real.exp (s' ^ 2 * C3 * (1 + lam) ^ 2) := by
    intro σ
    rw [← Real.exp_sub]
  simp_rw [e]
  rw [← sum_div, div_le_iff₀ (Real.exp_pos _), mul_comm]
  refine h.trans (le_of_eq ?_)
  congr 2
  ring

set_option maxHeartbeats 400000 in
lemma step_miss {H : Finset (Fin n × Fin n)} {d' a b : ℕ} (hH : Regular H d')
    {δ ξ θ ηs lam q : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hξ : 0 < ξ) (hd1 : δ * n + 1 ≤ d')
    (hlam0 : 0 ≤ lam) (hθ : θ = ηs + ((a : ℝ) + 1) / n) (hθ14 : θ ≤ δ ^ 4 / 14) (hθ0 : 0 ≤ θ)
    (hCθ1 : 28 / δ ^ 4 * θ ≤ 1) (hq : q = Real.exp (-lam - 3 * ξ))
    (hb4 : 2 * ((b : ℝ) / (δ * n)) ≤ 1 / 4)
    (herr : (28 / δ ^ 4 * θ + 2 * (2 * ((b : ℝ) / (δ * n)))) * (lam + 2 * ξ) ≤ ξ)
    (X Y : Finset (Fin n)) (hX : X.card = a) (hY : Y.card = b) :
    ∑ σ ∈ PM H, Real.exp (-δ * missInd ηs (lam + 2 * ξ) X Y H σ + (1 - Real.exp (-δ)) * q)
      ≤ (PM H).card := by
  classical
  set C : ℝ := 28 / δ ^ 4 with hC
  have hC0 : 0 < C := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : 0 < q := by rw [hq]; exact Real.exp_pos _
  have hd'' : δ * n ≤ d' := by linarith
  have hd'0 : (0 : ℝ) < d' := by
    have : 0 < δ * n := mul_pos hδ hn'
    linarith
  have hP : (0 : ℝ) ≤ (PM H).card := Nat.cast_nonneg _
  have hmiss : q * (PM H).card ≤ ∑ σ ∈ PM H, missInd ηs (lam + 2 * ξ) X Y H σ := by
    by_cases hg : GoodAt ηs (lam + 2 * ξ) X Y H
    swap
    · have e : ∀ σ : Equiv.Perm (Fin n), missInd ηs (lam + 2 * ξ) X Y H σ = 1 := by
        intro σ
        exact ite_eq_left fun h => absurd h hg
      simp_rw [e]
      rw [sum_const, nsmul_eq_mul, mul_one]
      refine mul_le_of_le_one_left hP ?_
      rw [hq, Real.exp_le_one_iff]
      linarith
    obtain ⟨hgd, hE⟩ := hg
    have hgd' : disc H d' ≤ ηs := by rwa [degOf_eq hH hn] at hgd
    rw [degOf_eq hH hn] at hE
    have hθa : disc H d' + ((X.card : ℝ) + 1) / n ≤ θ := by
      rw [hX, hθ]; linarith
    set u : Fin n → ℝ := fun x => (1 + C * θ) * ((deg H x Y : ℝ) / d') with hu
    have hβ : ∀ x, (deg H x Y : ℝ) / d' ≤ (b : ℝ) / (δ * n) := by
      intro x
      have : deg H x Y ≤ b := hY ▸ card_filter_le _ _
      exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast this) (mul_pos hδ hn') hd''
    set β : ℝ := 2 * ((b : ℝ) / (δ * n)) with hβ'
    have hβ0 : 0 ≤ β := by positivity
    have huβ : ∀ x, u x ≤ β := fun x =>
      mul_le_mul (by linarith) (hβ x) (by positivity) (by norm_num)
    have hu0 : ∀ x, 0 ≤ u x := fun x => mul_nonneg (by positivity) (by positivity)
    have hβh : β ≤ 1 / 4 := hb4
    have h := le_card_miss hH hn hδ hd'' X Y hθa hθ14
      (fun x _ => (huβ x).trans (by linarith))
    -- the product is at least `q`
    have hprod : q ≤ ∏ x ∈ X, (1 - u x) := by
      have h1 : ∀ x ∈ X, Real.exp (-((1 + β) * u x)) ≤ 1 - u x := by
        intro x _
        have h2 : u x ≤ 1 / 4 := (huβ x).trans hβh
        have h3 := exp_neg_le_quadratic (mul_nonneg (by linarith : 0 ≤ 1 + β) (hu0 x))
        have h4 : ((1 + β) * u x) ^ 2 / 2 ≤ β * u x := by
          have h5 : (1 + β) ^ 2 * u x ≤ 2 * β := by
            have h6 : (1 + β) ^ 2 ≤ (5 / 4) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
            have h7 : (1 + β) ^ 2 * u x ≤ (5 / 4) ^ 2 * u x :=
              mul_le_mul_of_nonneg_right h6 (hu0 x)
            have h8 := huβ x
            have h9 : (5 / 4 : ℝ) ^ 2 * u x ≤ 2 * u x :=
              mul_le_mul_of_nonneg_right (by norm_num) (hu0 x)
            linarith
          have := mul_le_mul_of_nonneg_right h5 (hu0 x)
          nlinarith
        linarith
      refine le_trans ?_ (prod_le_prod₀ (fun x _ => Real.exp_nonneg _) h1)
      rw [← Real.exp_sum, hq]
      refine Real.exp_le_exp.2 ?_
      rw [sum_neg_distrib, ← mul_sum]
      have hsum : ∑ x ∈ X, u x = (1 + C * θ) * ((edges H X Y : ℝ) / d') := by
        rw [hu]; dsimp only
        rw [← mul_sum, ← sum_div, ← Nat.cast_sum, edges_eq_sum]
        rfl
      have hbound : (1 + β) * ∑ x ∈ X, u x ≤ lam + 3 * ξ := by
        rw [hsum]
        have h2 : (1 + C * θ) * ((edges H X Y : ℝ) / d') ≤ (1 + C * θ) * (lam + 2 * ξ) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
        refine (mul_le_mul_of_nonneg_left h2 (by linarith)).trans ?_
        have hκ' : (1 + β) * (1 + C * θ) ≤ 1 + C * θ + 2 * β := by
          have := mul_le_mul_of_nonneg_left hCθ1 hβ0
          linarith
        have h3 : (C * θ + 2 * β) * (lam + 2 * ξ) ≤ ξ := herr
        rw [← mul_assoc]
        have h10 := mul_le_mul_of_nonneg_right hκ' (by linarith : 0 ≤ lam + 2 * ξ)
        linarith
      linarith
    have h10 := (mul_le_mul_of_nonneg_right hprod hP).trans h
    have e : ∀ σ : Equiv.Perm (Fin n), missInd ηs (lam + 2 * ξ) X Y H σ = if ∀ x ∈ X, σ x ∉ Y then 1 else 0 := by
      intro σ
      have hg : GoodAt ηs (lam + 2 * ξ) X Y H := ⟨hgd, by rwa [degOf_eq hH hn]⟩
      exact if_congr (imp_iff_right hg) rfl rfl
    simp_rw [e]
    rw [sum_boole]
    exact h10
  have hexpδ : ∀ σ : Equiv.Perm (Fin n), Real.exp (-δ * missInd ηs (lam + 2 * ξ) X Y H σ)
      = 1 - (1 - Real.exp (-δ)) * missInd ηs (lam + 2 * ξ) X Y H σ := by
    intro σ
    simp only [missInd]
    split <;> simp
  have h1e : 0 ≤ 1 - Real.exp (-δ) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have hsum : ∑ σ ∈ PM H, Real.exp (-δ * missInd ηs (lam + 2 * ξ) X Y H σ)
      ≤ Real.exp (-((1 - Real.exp (-δ)) * q)) * (PM H).card := by
    simp_rw [hexpδ]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum]
    have h2 := mul_le_mul_of_nonneg_left hmiss h1e
    have h3 := Real.add_one_le_exp (-((1 - Real.exp (-δ)) * q))
    have h4 := mul_le_mul_of_nonneg_right h3 hP
    linarith
  have e : ∀ σ : Equiv.Perm (Fin n), Real.exp ((-δ * missInd ηs (lam + 2 * ξ) X Y H σ + (1 - Real.exp (-δ)) * q))
      = Real.exp (-δ * missInd ηs (lam + 2 * ξ) X Y H σ) * Real.exp ((1 - Real.exp (-δ)) * q) := by
    intro σ
    rw [← Real.exp_add]
  simp_rw [e]
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right hsum (Real.exp_nonneg _)).trans (le_of_eq ?_)
  rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

lemma regular_take {l : List (Equiv.Perm (Fin n))} (hpath : IsPath univ l) {τ : ℕ}
    (hτ : τ ≤ l.length) : Regular (after univ (l.take τ)) (n - τ) := by
  have hU : Regular (univ : Finset (Fin n × Fin n)) n := ⟨by simp, by simp⟩
  have := regular_after hU (isPath_take hpath τ)
  rwa [List.length_take, min_eq_left hτ] at this

lemma edges_after {l : List (Equiv.Perm (Fin n))} (hpath : IsPath univ l)
  (U V : Finset (Fin n)) : ∀ τ ≤ l.length,
    (edges (after univ (l.take τ)) U V : ℝ)
      = U.card * V.card - ∑ i ∈ range τ, (hits U V (l.getD i 1) : ℝ) := by
  intro τ hτ
  induction τ with
  | zero =>
    have : edges (univ : Finset (Fin n × Fin n)) U V = U.card * V.card := by
      unfold edges
      rw [filter_true_of_mem fun _ _ => mem_univ _, card_product]
    simp [after, this]
  | succ τ ih =>
    have hτ' : τ < l.length := by omega
    have h1' : edges (after univ (l.take (τ + 1))) U V + hits U V (l.getD τ 1)
        = edges (after univ (l.take τ)) U V := by
      rw [after_take_succ _ _ (by omega)]
      have hσ := mem_PM.1 (mem_PM_of_isPath hpath hτ')
      set σ := l.getD τ 1
      set H := after univ (l.take τ)
      rw [edges_eq_sum, edges_eq_sum, hits, card_filter, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      have e : (V.filter fun y => (x, y) ∈ del H σ)
          = (V.filter fun y => (x, y) ∈ H).erase (σ x) := by
        ext y
        simp only [del, mem_filter, Finset.mem_sdiff, mem_graphOf, mem_erase]
        rw [ne_comm]
        tauto
      rw [e]
      split_ifs with h
      · exact card_erase_add_one (mem_filter.2 ⟨h, hσ x⟩)
      · rw [erase_eq_of_notMem (fun h' => h (mem_filter.1 h').1), add_zero]
    have h2 : (edges (after univ (l.take (τ + 1))) U V : ℝ) + hits U V (l.getD τ 1)
        = edges (after univ (l.take τ)) U V := by exact_mod_cast h1'
    rw [sum_range_succ]
    have := ih (by omega)
    linarith

set_option maxHeartbeats 400000 in
/-- **Estimate (2).**  If every cut count stays below its allowance, every graph on the way has
small discrepancy. -/
lemma disc_after {l : List (Equiv.Perm (Fin n))} (hpath : IsPath univ l) {T K : ℕ}
    (hlen : l.length = T) (hTn : T ≤ n) {δ : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hK1 : 1 ≤ K)
    (hdeg' : ∀ i < T, δ * n ≤ ((n - i : ℕ) : ℝ))
    (good1 : ∀ τ ≤ T, ∀ U V : Finset (Fin n),
      along (cutExcess δ K U V) univ (l.take τ) ≤ (n : ℝ) ^ 2 / K) :
    ∀ τ ≤ T, disc (after univ (l.take τ)) (n - τ)
      ≤ (3 * (28 / δ ^ 4) + 1) * Real.exp (28 / δ ^ 4 + 1 / δ) / K := by
  set C : ℝ := 28 / δ ^ 4 with hC
  set C' : ℝ := C + 1 / δ with hC'
  have hC0 : 0 < C := by positivity
  have hC'0 : 0 < C' := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK1
  have hreg : ∀ τ ≤ T, Regular (after univ (l.take τ)) (n - τ) := fun τ hτ =>
    regular_take hpath (by omega)
  set D : ℕ → ℝ := fun τ => disc (after univ (l.take τ)) (n - τ) with hD
  have hD0 : ∀ τ, 0 ≤ D τ := fun τ => disc_nonneg _ _
  have hrec : ∀ τ ≤ T, D τ ≤ C' / n * ∑ i ∈ range τ, D i + (3 * C + 1) / K := by
    intro τ hτ
    refine disc_le hn fun U V => ?_
    set R : ℝ := ∑ i ∈ range τ, (n * D i / δ + C * n * D i + 3 * C * n / K) with hR
    have good' : ∀ V' : Finset (Fin n),
        ∑ i ∈ range τ, ((hits U V' (l.getD i 1) : ℝ)
          - (edges (after univ (l.take i)) U V' : ℝ) / ((n - i : ℕ) : ℝ))
          ≤ ∑ i ∈ range τ, (C * n * D i + 3 * C * n / K) + (n : ℝ) ^ 2 / K := by
      intro V'
      have h := good1 τ hτ U V'
      rw [along_take _ _ _ (by omega)] at h
      have e : ∑ i ∈ range τ, cutExcess δ K U V' (after univ (l.take i)) (l.getD i 1)
          = ∑ i ∈ range τ, ((hits U V' (l.getD i 1) : ℝ)
              - (edges (after univ (l.take i)) U V' : ℝ) / ((n - i : ℕ) : ℝ))
            - ∑ i ∈ range τ, (C * n * D i + 3 * C * n / K) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        simp only [cutExcess, hD]
        rw [degOf_eq (hreg i (by omega)) hn]
        ring
      rw [e] at h
      linarith
    have hterm : ∀ i ∈ range τ,
        |(edges (after univ (l.take i)) U V : ℝ) / ((n - i : ℕ) : ℝ)
          - (U.card : ℝ) * V.card / n| ≤ n * D i / δ := by
      intro i hi
      rw [mem_range] at hi
      have hd0 : (0 : ℝ) < ((n - i : ℕ) : ℝ) :=
        lt_of_lt_of_le (mul_pos hδ hn') (hdeg' i (by omega))
      have h := disc_spec (after univ (l.take i)) (n - i) hn U V
      have e : (edges (after univ (l.take i)) U V : ℝ) / ((n - i : ℕ) : ℝ)
            - (U.card : ℝ) * V.card / n
          = ((edges (after univ (l.take i)) U V : ℝ)
              - ((n - i : ℕ) : ℝ) / n * U.card * V.card) / ((n - i : ℕ) : ℝ) := by
        field_simp
      rw [e, abs_div, abs_of_pos hd0, div_le_div_iff₀ hd0 hδ]
      have h1 := mul_le_mul_of_nonneg_right h hδ.le
      have h2 := mul_le_mul_of_nonneg_left (hdeg' i (by omega))
        (mul_nonneg (hD0 i) hn'.le)
      calc _ ≤ D i * (n : ℝ) ^ 2 * δ := h1
        _ = D i * n * (δ * n) := by ring
        _ ≤ D i * n * ((n - i : ℕ) : ℝ) := h2
        _ = _ := by ring
    have eq : (edges (after univ (l.take τ)) U V : ℝ)
          - ((n - τ : ℕ) : ℝ) / n * U.card * V.card
        = ∑ i ∈ range τ, ((U.card : ℝ) * V.card / n - hits U V (l.getD i 1)) := by
      rw [edges_after hpath U V τ (by omega), sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
        Nat.cast_sub (by omega)]
      field_simp
      ring
    have hRsum : ∑ i ∈ range τ, n * D i / δ + ∑ i ∈ range τ, (C * n * D i + 3 * C * n / K)
        = R := by
      rw [← sum_add_distrib, hR]
      exact sum_congr rfl fun i _ => by ring
    have habs : |(edges (after univ (l.take τ)) U V : ℝ)
          - ((n - τ : ℕ) : ℝ) / n * U.card * V.card| ≤ R + (n : ℝ) ^ 2 / K := by
      rw [eq, abs_le]
      have s1 : ∑ i ∈ range τ, ((edges (after univ (l.take i)) U V : ℝ) / ((n - i : ℕ) : ℝ)
          - (U.card : ℝ) * V.card / n) ≤ ∑ i ∈ range τ, n * D i / δ :=
        sum_le_sum fun i hi => (le_abs_self _).trans (hterm i hi)
      have s2 : -(∑ i ∈ range τ, n * D i / δ)
          ≤ ∑ i ∈ range τ, ((edges (after univ (l.take i)) U V : ℝ) / ((n - i : ℕ) : ℝ)
          - (U.card : ℝ) * V.card / n) := by
        rw [← sum_neg_distrib]
        exact sum_le_sum fun i hi => (abs_le.1 (hterm i hi)).1
      constructor
      · -- use the cut `(U, V)`
        have g := good' V
        have e : ∑ i ∈ range τ, ((U.card : ℝ) * V.card / n - hits U V (l.getD i 1))
            = -(∑ i ∈ range τ, ((edges (after univ (l.take i)) U V : ℝ) / ((n - i : ℕ) : ℝ)
                  - (U.card : ℝ) * V.card / n))
              - ∑ i ∈ range τ, ((hits U V (l.getD i 1) : ℝ)
                  - (edges (after univ (l.take i)) U V : ℝ) / ((n - i : ℕ) : ℝ)) := by
          rw [← sum_neg_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun i _ => by ring
        linarith
      · -- use the complementary cut `(U, Vᶜ)`
        have g := good' Vᶜ
        have hc : ∑ i ∈ range τ, ((hits U Vᶜ (l.getD i 1) : ℝ)
              - (edges (after univ (l.take i)) U Vᶜ : ℝ) / ((n - i : ℕ) : ℝ))
            = ∑ i ∈ range τ, ((edges (after univ (l.take i)) U V : ℝ) / ((n - i : ℕ) : ℝ)
              - hits U V (l.getD i 1)) := by
          refine sum_congr rfl fun i hi => ?_
          rw [mem_range] at hi
          have hd0 : (0 : ℝ) < ((n - i : ℕ) : ℝ) :=
            lt_of_lt_of_le (mul_pos hδ hn') (hdeg' i (by omega))
          have h1' : hits U V (l.getD i 1) + hits U Vᶜ (l.getD i 1) = U.card := by
            unfold hits
            simp only [mem_compl]
            exact card_filter_add_card_filter_not _
          have h2' : edges (after univ (l.take i)) U V + edges (after univ (l.take i)) U Vᶜ
              = U.card * (n - i) := by
            rw [edges_eq_sum, edges_eq_sum, ← sum_add_distrib]
            refine sum_const_nat fun x _ => ?_
            rw [← (hreg i (by omega)).row x, ← card_union_of_disjoint
              (disjoint_filter_filter disjoint_compl_right), ← filter_union, union_compl]
          have h1r : (hits U V (l.getD i 1) : ℝ) + hits U Vᶜ (l.getD i 1) = U.card := by
            exact_mod_cast h1'
          have h2r : (edges (after univ (l.take i)) U V : ℝ)
              + edges (after univ (l.take i)) U Vᶜ = U.card * ((n - i : ℕ) : ℝ) := by
            exact_mod_cast h2'
          rw [eq_sub_of_add_eq' h1r, eq_sub_of_add_eq' h2r]
          field_simp
          ring
        have e : ∑ i ∈ range τ, ((U.card : ℝ) * V.card / n - hits U V (l.getD i 1))
            = -(∑ i ∈ range τ, ((edges (after univ (l.take i)) U V : ℝ) / ((n - i : ℕ) : ℝ)
                  - (U.card : ℝ) * V.card / n))
              + ∑ i ∈ range τ, ((edges (after univ (l.take i)) U V : ℝ) / ((n - i : ℕ) : ℝ)
                  - hits U V (l.getD i 1)) := by
          rw [← sum_neg_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun i _ => by ring
        linarith
    refine habs.trans ?_
    have hτn : (τ : ℝ) ≤ n := by exact_mod_cast (show τ ≤ n by omega)
    have hsumD : 0 ≤ ∑ i ∈ range τ, D i := sum_nonneg fun i _ => hD0 i
    have eR : R = n * C' * (∑ i ∈ range τ, D i) + τ * (3 * C * n / K) := by
      rw [hR, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, hC', mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    have h1 : (τ : ℝ) * (3 * C * n / K) ≤ n * (3 * C * n / K) :=
      mul_le_mul_of_nonneg_right hτn (by positivity)
    have e2 : (C' / n * ∑ i ∈ range τ, D i + (3 * C + 1) / K) * (n : ℝ) ^ 2
        = n * C' * (∑ i ∈ range τ, D i) + n * (3 * C * n / K) + (n : ℝ) ^ 2 / K := by
      field_simp
      ring
    rw [e2, eR]
    linarith
  have hgron : ∀ τ ≤ T, D τ ≤ (3 * C + 1) / K * (1 + C' / n) ^ τ := by
    intro τ
    induction τ using Nat.strong_induction_on with
    | _ τ ih =>
      intro hτ
      set β : ℝ := (3 * C + 1) / K with hβ
      set c : ℝ := C' / n with hc
      have hc0 : 0 ≤ c := by positivity
      have h1 : ∑ i ∈ range τ, D i ≤ ∑ i ∈ range τ, β * (1 + c) ^ i :=
        sum_le_sum fun i hi => by
          rw [mem_range] at hi
          exact ih i hi (by omega)
      have h2 : c * ∑ i ∈ range τ, β * (1 + c) ^ i = β * (1 + c) ^ τ - β := by
        have := geom_sum_mul (1 + c) τ
        rw [add_sub_cancel_left] at this
        rw [← mul_sum]
        linear_combination β * this
      have h3 := hrec τ hτ
      have h4 := mul_le_mul_of_nonneg_left h1 hc0
      linarith
  intro τ hτ
  have hsmallD : ∀ τ ≤ T, D τ ≤ (3 * C + 1) * Real.exp C' / K := by
    intro τ hτ
    refine (hgron τ hτ).trans ?_
    have h1 : (1 + C' / n) ^ τ ≤ Real.exp C' := by
      have h2 : 1 + C' / n ≤ Real.exp (C' / n) := by
        have := Real.add_one_le_exp (C' / n)
        linarith
      refine (pow_le_pow_left₀ (by positivity) h2 τ).trans ?_
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      rw [mul_div_assoc', div_le_iff₀ hn', mul_comm C']
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show τ ≤ n by omega)) hC'0.le
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    ring
  exact hsmallD τ hτ

set_option maxHeartbeats 400000 in
/-- **Estimate (3).**  The density of the small rectangle never rises much above `ab/n`. -/
lemma density_after {l : List (Equiv.Perm (Fin n))} (hpath : IsPath univ l) {T a b : ℕ}
    (hlen : l.length = T) (hTn : T ≤ n) {δ ξ θ ηs lam : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hξ : 0 < ξ) (ha : 1 ≤ a) (hlam : lam = (a : ℝ) * b / n)
    (hθ : θ = ηs + ((a : ℝ) + 1) / n) (hθ14 : θ ≤ δ ^ 4 / 14) (hθ0 : 0 ≤ θ)
    (hCθ : 28 / δ ^ 4 * θ * (1 + lam) ≤ ξ * δ ^ 2)
    (hdeg : ∀ i < T, δ * n + 1 ≤ ((n - i : ℕ) : ℝ))
    (hsmallD : ∀ τ ≤ T, disc (after univ (l.take τ)) (n - τ) ≤ ηs)
    (X Y : Finset (Fin n)) (hX : X.card = a) (hY : Y.card = b)
    (good3 : ∀ τ ≤ T, ∑ i ∈ range τ, (smallEW ηs X Y (after univ (l.take i))
        - smallW ηs X Y (after univ (l.take i)) (l.getD i 1)) ≤ ξ * n) :
    ∀ τ ≤ T, (edges (after univ (l.take τ)) X Y : ℝ) / ((n - τ : ℕ) : ℝ) ≤ lam + 2 * ξ := by
  intro τ hτ
  set C : ℝ := 28 / δ ^ 4 with hC
  have hC0 : 0 < C := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hreg : ∀ τ ≤ T, Regular (after univ (l.take τ)) (n - τ) := fun τ hτ =>
    regular_take hpath (by omega)
  set E : ℕ → ℝ := fun i => (edges (after univ (l.take i)) X Y : ℝ) / ((n - i : ℕ) : ℝ) with hE
  have hE0 : E 0 = lam := by
    simp only [hE]
    rw [edges_after hpath X Y 0 (Nat.zero_le _)]
    simp [hX, hY, hlam]
  have hstep : ∀ i ∈ range τ, E (i + 1) - E i
      ≤ (smallEW ηs X Y (after univ (l.take i))
        - smallW ηs X Y (after univ (l.take i)) (l.getD i 1)) / n
        + C * θ * lam / δ / (δ * n) := by
    intro i hi
    rw [mem_range] at hi
    have hiT : i < T := by omega
    have hH := hreg i (by omega)
    have hd1 := hdeg i hiT
    have hd'' : δ * n ≤ ((n - i : ℕ) : ℝ) := by linarith
    have hd0 : (0 : ℝ) < ((n - i : ℕ) : ℝ) := lt_of_lt_of_le (mul_pos hδ hn') hd''
    have hdm1 : δ * n ≤ ((n - i : ℕ) : ℝ) - 1 := by linarith
    have hdm0 : (0 : ℝ) < ((n - i : ℕ) : ℝ) - 1 := lt_of_lt_of_le (mul_pos hδ hn') hdm1
    have hnext : ((n - (i + 1) : ℕ) : ℝ) = ((n - i : ℕ) : ℝ) - 1 := by
      have : n - (i + 1) + 1 = n - i := by omega
      rw [← this, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    have hg : disc (after univ (l.take i)) (degOf (after univ (l.take i))) ≤ ηs := by
      rw [degOf_eq hH hn]; exact hsmallD i (by omega)
    set H := after univ (l.take i) with hHdef
    set σ := l.getD i 1 with hσ
    have hed : (edges (after univ (l.take (i + 1))) X Y : ℝ)
        = (edges H X Y : ℝ) - hits X Y σ := by
      rw [hHdef, edges_after hpath X Y (i + 1) (by omega), edges_after hpath X Y i (by omega),
        sum_range_succ,
        ← hσ]
      ring
    have hgd : disc H (n - i) ≤ ηs := hsmallD i (by omega)
    have hθ2 : disc H (n - i) + 2 / n ≤ θ := by
      rw [hθ]
      have : (2 : ℝ) / n ≤ ((a : ℝ) + 1) / n := by
        gcongr
        have : (1 : ℝ) ≤ a := by exact_mod_cast ha
        linarith
      linarith
    obtain ⟨mlo, -, -⟩ := moments_hits hH hn hδ hd'' hθ2 hθ14 X Y
    have hP : (0 : ℝ) < (PM H).card := by
      exact_mod_cast card_pos.2 (hH.PM_nonempty (by exact_mod_cast hd0))
    set μ : ℝ := (∑ σ' ∈ PM H, (hits X Y σ' : ℝ)) / (PM H).card with hμ
    have hμlo : (1 - C * θ) * E i ≤ μ := by
      rw [hμ, le_div_iff₀ hP]; exact mlo
    have hEW' : smallEW ηs X Y H = n / (((n - i : ℕ) : ℝ) - 1) * μ := by
      simp only [smallEW, smallW]
      rw [hμ, ← mul_div_assoc, mul_sum]
      congr 1
      refine sum_congr rfl fun σ' _ => ?_
      rw [ite_eq_left hg, degOf_eq hH hn]; ring
    have hW' : smallW ηs X Y H σ = n / (((n - i : ℕ) : ℝ) - 1) * hits X Y σ := by
      simp only [smallW]
      rw [ite_eq_left hg, degOf_eq hH hn]; ring
    have hEi : E i = (edges H X Y : ℝ) / ((n - i : ℕ) : ℝ) := rfl
    have hEsucc : E (i + 1) = ((edges H X Y : ℝ) - hits X Y σ) / (((n - i : ℕ) : ℝ) - 1) := by
      simp only [hE]
      rw [hed, hnext]
    have hid : E (i + 1) - E i
        = (smallEW ηs X Y H - smallW ηs X Y H σ) / n + (E i - μ) / (((n - i : ℕ) : ℝ) - 1) := by
      have hee : (edges H X Y : ℝ) = E i * ((n - i : ℕ) : ℝ) := by
        rw [hEi, div_mul_cancel₀ _ hd0.ne']
      rw [hEsucc, hEW', hW', hee]
      have := hdm0.ne'
      field_simp
      ring
    have hElam : E i ≤ lam / δ := by
      have he : (edges H X Y : ℝ) ≤ (a : ℝ) * b := by
        have : edges H X Y ≤ a * b := by
          refine (card_filter_le _ _).trans ?_
          rw [card_product, hX, hY]
        exact_mod_cast this
      rw [hEi, div_le_div_iff₀ hd0 hδ]
      have e : lam * n = a * b := by rw [hlam, div_mul_cancel₀ _ hn'.ne']
      have h1 := mul_le_mul_of_nonneg_right he hδ.le
      have h2 := mul_le_mul_of_nonneg_left hd'' hlam0
      calc (edges H X Y : ℝ) * δ ≤ a * b * δ := h1
        _ = lam * (δ * n) := by rw [← e]; ring
        _ ≤ _ := h2
    have herr : E i - μ ≤ C * θ * lam / δ := by
      have h1 := mul_le_mul_of_nonneg_left hElam (mul_nonneg hC0.le hθ0)
      rw [mul_div_assoc]
      linarith
    rw [hid]
    refine add_le_add le_rfl ?_
    refine (div_le_div_of_nonneg_right herr hdm0.le).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hδ hn') hdm1
  have h1 := sum_le_sum hstep
  rw [sum_range_sub E τ, sum_add_distrib, ← sum_div, sum_const, card_range,
    nsmul_eq_mul, hE0] at h1
  have h2 := good3 τ hτ
  have h3 : (∑ i ∈ range τ, (smallEW ηs X Y (after univ (l.take i))
      - smallW ηs X Y (after univ (l.take i)) (l.getD i 1))) / n ≤ ξ := by
    rw [div_le_iff₀ hn']; exact h2
  have h4 : (τ : ℝ) * (C * θ * lam / δ / (δ * n)) ≤ ξ := by
    have hτn : (τ : ℝ) ≤ n := by exact_mod_cast (show τ ≤ n by omega)
    have h5 := mul_le_mul_of_nonneg_right hτn
      (by positivity : (0 : ℝ) ≤ C * θ * lam / δ / (δ * n))
    have e : (n : ℝ) * (C * θ * lam / δ / (δ * n)) = C * θ * lam / δ ^ 2 := by field_simp
    refine h5.trans (e.le.trans ?_)
    rw [div_le_iff₀ (by positivity)]
    have h6 : C * θ * lam ≤ C * θ * (1 + lam) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC0.le hθ0)
    have h7 : 0 ≤ ξ * δ ^ 2 := by positivity
    linarith
  change E τ ≤ lam + 2 * ξ
  linarith

/-- Complete a sequence of disjoint matchings to a Latin square.  A matching that misses a
rectangle gives a symbol that the rectangle misses. -/
lemma exists_square_of_path {l : List (Equiv.Perm (Fin n))} (hpath : IsPath univ l) {T : ℕ}
    (hlen : l.length = T) (hTn : T ≤ n) (hn : 0 < n) :
    ∃ L : Square n, IsLatin L ∧ ∀ X Y : Finset (Fin n),
      ((range T).filter fun i => ∀ x ∈ X, (l.getD i 1) x ∉ Y).card ≤ missed L X Y := by
  have hU : Regular (univ : Finset (Fin n × Fin n)) n := ⟨by simp, by simp⟩
  obtain ⟨l', hl'len, hl'⟩ := exists_full_path (regular_after hU hpath)
  set full := l ++ l' with hfull
  have hlen' : full.length = n := by
    rw [hfull, List.length_append, hl'len, hlen]; omega
  have hfp : IsPath univ full := by
    have key : ∀ (H : Finset (Fin n × Fin n)) (l₁ l₂ : List (Equiv.Perm (Fin n))),
        IsPath H l₁ → IsPath (after H l₁) l₂ → IsPath H (l₁ ++ l₂) := by
      intro H l₁
      induction l₁ generalizing H with
      | nil => exact fun _ _ h => h
      | cons σ l₁ ih => exact fun l₂ h h' => ⟨h.1, ih _ l₂ h.2 h'⟩
    exact key _ _ _ hpath hl'
  set σ : Fin n → Equiv.Perm (Fin n) := fun k => full.getD k.val 1 with hσ
  have hmono : ∀ i j, i ≤ j → j ≤ full.length →
      after univ (full.take j) ⊆ after univ (full.take i) := by
    intro i j hij hj
    induction hij with
    | refl => exact subset_rfl
    | @step m _ ih =>
      have hm : m < full.length := Nat.lt_of_succ_le hj
      rw [after_take_succ _ _ hm]
      exact sdiff_subset.trans (ih hm.le)
  have hdis : ∀ i : Fin n, Function.Injective fun k => σ k i := by
    intro i k k' h
    by_contra hne
    wlog hlt : k.val < k'.val generalizing k k'
    · exact this h.symm (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.1 hlt) fun e => hne (Fin.ext e.symm))
    have h1 := mem_PM.1 (mem_PM_of_isPath hfp (i := k'.val) (by omega)) i
    have h2 := hmono (k.val + 1) k'.val hlt (by omega) h1
    rw [after_take_succ _ _ (by omega), del, Finset.mem_sdiff, mem_graphOf] at h2
    exact h2.2 h
  choose L hL using fun i => (Finite.injective_iff_bijective.1 (hdis i)).2
  refine ⟨L, ⟨fun i j j' h => ?_, fun j i i' h => ?_⟩, fun X Y => ?_⟩
  · have h1 := hL i j
    have h2 := hL i j'
    dsimp only at h1 h2
    rw [← h1, ← h2, h]
  · have h1 := hL i j
    have h2 := hL i' j
    dsimp only at h h1 h2
    rw [h] at h1
    exact (σ (L i' j)).injective (h1.trans h2.symm)
  · have h1 : ((range T).filter fun i => ∀ x ∈ X, (l.getD i 1) x ∉ Y).card ≤ missed L X Y := by
      refine card_le_card_of_injOn (fun i => if h : i < n then ⟨i, h⟩ else ⟨0, hn⟩) ?_ ?_
      · intro i hi
        rw [mem_coe, mem_filter, mem_range] at hi
        have hin : i < n := by omega
        rw [mem_coe, Finset.mem_sdiff, mem_symbols]
        refine ⟨mem_univ _, ?_⟩
        rintro ⟨x, hx, y, hy, e⟩
        simp only [dite_eq_left hin] at e
        have h2 := hL x y
        dsimp only at h2
        rw [e] at h2
        have h3 : σ ⟨i, hin⟩ = l.getD i 1 := by
          simp only [hσ, hfull]
          exact List.getD_append _ _ _ _ (by omega)
        rw [h3] at h2
        exact hi.2 x hx (h2 ▸ hy)
      · intro i hi i' hi' h
        rw [mem_coe, mem_filter, mem_range] at hi hi'
        have hin : i < n := by omega
        have hin' : i' < n := by omega
        dsimp only at h
        rw [dite_eq_left hin, dite_eq_left hin'] at h
        exact Fin.mk.inj_iff.1 h
    exact h1

end LatinSquareSymbolCoverage
