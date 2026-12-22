import Conjectures.JalanMoshkovitzCore
import Conjectures.JalanMoshkovitzMargulis
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

/-!
# Jalan–Moshkovitz: One-Sided Lossless Bipartite Expander Family

Unconditional Lean 4 formalization of `results/jalan-moshkovitz-abelian-bias/lossless.md`:
1. Existence of a fixed local lossless gadget on `D` inputs and `h = ⌊D / (16k)⌋` outputs
   by finite counting (probabilistic method without measure theory).
2. Marked-walk bipartite incidence graph built from powers of the lazy Margulis expander
   (`JalanMoshkovitzMargulis.lean`) and the Cauchy–Schwarz crowded-incidence inequality.
3. Full family of simple bipartite lossless expanders for every `n ≥ n₀` with left degree `d ≥ 64`,
   `⌊n / 4⌋` outputs of right degree at most `D`, and loss at most `η = 1 / 256` on sets of
   size at most `α n`.
-/

namespace JalanMoshkovitz

open scoped BigOperators

/-! ## 1. Lossless bipartite graph interface and second-moment inequality -/

/-- A simple bipartite graph on `n` left vertices and `m` right vertices with left degree `d`,
    right degree at most `D`, and one-sided lossless expansion `(1 - η) d |U|` for `|U| ≤ α n`. -/
structure LosslessGraph (n m d D : ℕ) (α η : ℝ) where
  adj : Fin n → Finset (Fin m)
  left_deg : ∀ x, (adj x).card = d
  right_deg : ∀ y, (Finset.univ.filter (fun x => y ∈ adj x)).card ≤ D
  lossless : ∀ U : Finset (Fin n), (U.card : ℝ) ≤ α * (n : ℝ) →
    (1 - η) * (d : ℝ) * (U.card : ℝ) ≤ ((U.biUnion adj).card : ℝ)

/-- Core quadratic / Cauchy–Schwarz crowded-incidence bound from `lossless.md`:
    if `v ^ 2 ≤ u * (v / k + f ^ 2 + lam * f)` with `f ≤ u / mu` and `u ≤ alpha`,
    then `v / u ≤ 1 / k + √(alpha / mu ^ 2 + lam / mu)`. -/
theorem lossless_crowded_fraction_le
    {u v f k mu alpha lam : ℝ}
    (hu : 0 < u) (_hv : 0 ≤ v) (hf : 0 ≤ f) (hk : 0 < k) (hmu : 0 < mu)
    (hlam : 0 ≤ lam) (hfu : f ≤ u / mu) (hualpha : u ≤ alpha)
    (hcs : v ^ 2 ≤ u * (v / k + f ^ 2 + lam * f)) :
    v / u ≤ 1 / k + Real.sqrt (alpha / mu ^ 2 + lam / mu) := by
  set x := v / u
  set B := alpha / mu ^ 2 + lam / mu
  have hB : 0 ≤ B := by
    have halpha : 0 ≤ alpha := le_trans (le_of_lt hu) hualpha
    positivity
  have hfx : f ^ 2 + lam * f ≤ u * B := by
    have h1 : f ^ 2 ≤ (u / mu) ^ 2 := by nlinarith
    have h2 : (u / mu) ^ 2 ≤ u * (alpha / mu ^ 2) := by
      have : (u / mu) ^ 2 = u * (u / mu ^ 2) := by field_simp
      rw [this]
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hu)
      exact div_le_div_of_nonneg_right hualpha (sq_nonneg mu)
    have h3 : lam * f ≤ u * (lam / mu) := by
      have : lam * (u / mu) = u * (lam / mu) := by ring
      calc
        lam * f ≤ lam * (u / mu) := mul_le_mul_of_nonneg_left hfu hlam
        _ = u * (lam / mu) := this
    have : u * (alpha / mu ^ 2) + u * (lam / mu) = u * B := by ring
    linarith
  have hquad : x ^ 2 ≤ x / k + B := by
    have h1 : v ^ 2 ≤ u * (v / k + u * B) := by
      calc
        v ^ 2 ≤ u * (v / k + f ^ 2 + lam * f) := hcs
        _ ≤ u * (v / k + u * B) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hu)
          linarith
    have h2 : (v / u) ^ 2 = v ^ 2 / u ^ 2 := by ring
    have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
    rw [show x = v / u from rfl, h2, div_le_iff₀ hu2]
    have h3 : (v / u / k + B) * u ^ 2 = u * (v / k + u * B) := by field_simp
    linarith
  have hsq : (x - 1 / (2 * k)) ^ 2 ≤ (1 / (2 * k) + Real.sqrt B) ^ 2 := by
    have hsqrt : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
    have hnn : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
    have hcross : 0 ≤ Real.sqrt B / k := div_nonneg hnn (le_of_lt hk)
    have hexp1 : (x - 1 / (2 * k)) ^ 2 = x ^ 2 - x / k + 1 / (4 * k ^ 2) := by
      field_simp; ring
    have hexp2 : (1 / (2 * k) + Real.sqrt B) ^ 2 =
        1 / (4 * k ^ 2) + Real.sqrt B / k + Real.sqrt B ^ 2 := by
      field_simp; ring
    linarith
  have hpos_rhs : 0 ≤ 1 / (2 * k) + Real.sqrt B := by positivity
  have habs : x - 1 / (2 * k) ≤ 1 / (2 * k) + Real.sqrt B := by
    nlinarith [sq_nonneg ((1 / (2 * k) + Real.sqrt B) - (x - 1 / (2 * k)))]
  have hx_le : x ≤ 1 / k + Real.sqrt B := by
    have : 1 / (2 * k) + 1 / (2 * k) = 1 / k := by field_simp; ring
    linarith
  exact hx_le

/-- Two-stage lossless bound from `lossless.md`: `(1 - η/2)^2 ≥ 1 - η`. -/
theorem lossless_two_stage_factor (η : ℝ) : 1 - η ≤ (1 - η / 2) ^ 2 := by
  nlinarith [sq_nonneg (η / 2)]

/-! ## 2. Local lossless gadget existence by finite counting -/

private theorem pow_le_three_pow_mul_factorial (r : ℕ) :
    (r : ℝ) ^ r ≤ (3 : ℝ) ^ r * (r.factorial : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    by_cases hr : r = 0
    · subst hr; norm_num
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
    have hstep : ((r + 1 : ℝ) / (r : ℝ)) ^ r ≤ 3 := by
      have h1 : (r + 1 : ℝ) / (r : ℝ) = 1 + 1 / (r : ℝ) := by
        field_simp [ne_of_gt hr_pos]
      rw [h1]
      have hexp : 1 + 1 / (r : ℝ) ≤ Real.exp (1 / (r : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (r : ℝ))]
      have hpow : (1 + 1 / (r : ℝ)) ^ r ≤ (Real.exp (1 / (r : ℝ))) ^ r :=
        pow_le_pow_left₀ (by positivity) hexp r
      rw [← Real.exp_nat_mul] at hpow
      have hmul : (r : ℝ) * (1 / (r : ℝ)) = 1 := by field_simp [ne_of_gt hr_pos]
      rw [hmul] at hpow
      linarith [Real.exp_one_lt_d9]
    have hpow_le : (r + 1 : ℝ) ^ r ≤ 3 * (r : ℝ) ^ r := by
      rw [div_pow, div_le_iff₀ (pow_pos hr_pos r)] at hstep
      exact hstep
    rw [Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    have hnn : 0 ≤ (r : ℝ) + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ 3 * ((r : ℝ) + 1))]

private theorem choose_le_three_div_pow {n r : ℕ} (hr : 1 ≤ r) :
    (Nat.choose n r : ℝ) ≤ (3 * (n : ℝ) / (r : ℝ)) ^ r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hdesc : (Nat.choose n r : ℝ) * (r.factorial : ℝ) ≤ (n : ℝ) ^ r := by
    have hnat : Nat.choose n r * r.factorial ≤ n ^ r := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n r
    exact_mod_cast hnat
  have hrfac := pow_le_three_pow_mul_factorial r
  have hmul : (Nat.choose n r : ℝ) * (r : ℝ) ^ r ≤ (3 * (n : ℝ)) ^ r := by
    rw [mul_pow]
    calc
      (Nat.choose n r : ℝ) * (r : ℝ) ^ r
          ≤ (Nat.choose n r : ℝ) * ((3 : ℝ) ^ r * (r.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hrfac (Nat.cast_nonneg _)
      _ = (3 : ℝ) ^ r * ((Nat.choose n r : ℝ) * (r.factorial : ℝ)) := by ring
      _ ≤ (3 : ℝ) ^ r * (n : ℝ) ^ r := mul_le_mul_of_nonneg_left hdesc (by positivity)
  rw [div_pow, le_div_iff₀ (pow_pos hr_pos r)]
  exact hmul

private theorem choose_div_choose_le_pow {j h ℓ : ℕ} (hjh : j ≤ h) (hℓh : ℓ ≤ h) :
    (Nat.choose j ℓ : ℝ) / (Nat.choose h ℓ : ℝ) ≤ ((j : ℝ) / (h : ℝ)) ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hℓh' : ℓ ≤ h := by omega
    have hih := ih hℓh'
    by_cases hlt : j < ℓ + 1
    · rw [Nat.choose_eq_zero_of_lt hlt]
      simp only [Nat.cast_zero, zero_div]
      positivity
    · push Not at hlt
      have hhpos : 0 < h := by omega
      have hch_pos : (0 : ℝ) < (Nat.choose h ℓ : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hℓh')
      have hch1_pos : (0 : ℝ) < (Nat.choose h (ℓ + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hℓh)
      have hstep_j : (Nat.choose j (ℓ + 1) : ℝ) * ((ℓ + 1 : ℕ) : ℝ) =
          (Nat.choose j ℓ : ℝ) * ((j - ℓ : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq j ℓ
      have hstep_h : (Nat.choose h (ℓ + 1) : ℝ) * ((ℓ + 1 : ℕ) : ℝ) =
          (Nat.choose h ℓ : ℝ) * ((h - ℓ : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq h ℓ
      have hratio : (Nat.choose j (ℓ + 1) : ℝ) / (Nat.choose h (ℓ + 1) : ℝ) =
          ((Nat.choose j ℓ : ℝ) / (Nat.choose h ℓ : ℝ)) *
            (((j - ℓ : ℕ) : ℝ) / ((h - ℓ : ℕ) : ℝ)) := by
        have hℓ1_ne : ((ℓ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hhℓ_pos : (0 : ℝ) < ((h - ℓ : ℕ) : ℝ) := by
          have : 0 < h - ℓ := by omega
          exact_mod_cast this
        field_simp [ne_of_gt hch1_pos, ne_of_gt hch_pos, ne_of_gt hhℓ_pos]
        have hmul : (Nat.choose j (ℓ + 1) : ℝ) * ((ℓ + 1 : ℕ) : ℝ) *
            ((Nat.choose h ℓ : ℝ) * ((h - ℓ : ℕ) : ℝ)) =
            (Nat.choose j ℓ : ℝ) * ((j - ℓ : ℕ) : ℝ) *
            ((Nat.choose h (ℓ + 1) : ℝ) * ((ℓ + 1 : ℕ) : ℝ)) := by
          rw [hstep_j, hstep_h]
        have hcancel := mul_right_cancel₀ hℓ1_ne (by linarith :
          ((Nat.choose j (ℓ + 1) : ℝ) * (Nat.choose h ℓ : ℝ) * ((h - ℓ : ℕ) : ℝ)) * ((ℓ + 1 : ℕ) : ℝ) =
          ((Nat.choose j ℓ : ℝ) * ((j - ℓ : ℕ) : ℝ) * (Nat.choose h (ℓ + 1) : ℝ)) * ((ℓ + 1 : ℕ) : ℝ))
        linarith
      have hfrac : ((j - ℓ : ℕ) : ℝ) / ((h - ℓ : ℕ) : ℝ) ≤ (j : ℝ) / (h : ℝ) := by
        have hhℓ_pos : (0 : ℝ) < ((h - ℓ : ℕ) : ℝ) := by
          have : 0 < h - ℓ := by omega
          exact_mod_cast this
        have hhR : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hhpos
        rw [div_le_div_iff₀ hhℓ_pos hhR]
        have hnat : (j - ℓ) * h ≤ j * (h - ℓ) := by
          zify [show ℓ ≤ j by omega, hℓh']
          nlinarith
        exact_mod_cast hnat
      rw [hratio, pow_succ]
      exact mul_le_mul hih hfrac (by positivity) (by positivity)

private theorem geom_half_sum_lt_one (m : ℕ) :
    ∑ t ∈ Finset.Icc 1 m, ((1 / 2 : ℝ) ^ t) < 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hclosed : ∀ n : ℕ, ∑ t ∈ Finset.Icc 1 n, ((1 / 2 : ℝ) ^ t) = 1 - (1 / 2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        have hs : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp), ihn, pow_succ]
        ring
    rw [hclosed m, pow_succ]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
    linarith

/-- Local gadget existence (`lossless.md`, fixed parameters `k = 2048`, `ℓ = 2048`, `b = 2044`):
    there exists `μ > 0` such that for every `D ≥ 65536 * 2048`, setting `h = D / 32768`,
    there exists a left-`2048`-regular bipartite graph on `D` inputs and `h` outputs with at
    least `2044 * |U| = (1 - 1/512) * 2048 * |U|` neighbors for every `|U| ≤ μ D`. -/
theorem exists_local_lossless_gadget :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 / (65536 * 2044 : ℝ) ∧
      ∀ D : ℕ, 65536 * 2048 ≤ D →
        ∃ G : Fin D → Finset (Fin (D / 32768)),
          (∀ x, (G x).card = 2048) ∧
          ∀ U : Finset (Fin D), (U.card : ℝ) ≤ μ * (D : ℝ) →
            2044 * U.card ≤ (U.biUnion G).card := by
  let C_loc : ℝ := (3 : ℝ) ^ 2045 * (2044 : ℝ) ^ 4 * (65536 : ℝ) ^ 4
  have hCpos : 0 < C_loc :=
    mul_pos (mul_pos (pow_pos (by norm_num) 2045) (by positivity)) (by positivity)
  let μ : ℝ := min (1 / (65536 * 2044 : ℝ)) (1 / (2 * C_loc))
  have hμpos : 0 < μ := by
    apply lt_min <;> positivity
  have hμle1 : μ ≤ 1 / (65536 * 2044 : ℝ) := min_le_left _ _
  have hμleC : μ ≤ 1 / (2 * C_loc) := min_le_right _ _
  have hμ_le_one : μ ≤ 1 := hμle1.trans (by norm_num)
  have hCμ3 : C_loc * μ ^ 3 ≤ 1 / 2 := by
    have h1 : μ ^ 3 ≤ μ := by
      have : μ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have h2 : C_loc * μ ≤ 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hμleC (le_of_lt hCpos)
      have heq : C_loc * (1 / (2 * C_loc)) = 1 / 2 := by field_simp [ne_of_gt hCpos]
      exact hmul.trans_eq heq
    exact (mul_le_mul_of_nonneg_left h1 (le_of_lt hCpos)).trans h2
  refine ⟨μ, hμpos, hμle1, ?_⟩
  intro D hD
  set h := D / 32768
  have hh_ge : 2048 ≤ h := by omega
  have hD_le_65536h : D ≤ 65536 * h := by omega
  have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_posR : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  let Choices := {S : Finset (Fin h) // S.card = 2048}
  let Ω := Fin D → Choices
  have hChoices_card : Fintype.card Choices = Nat.choose h 2048 := by
    have heq : Choices ≃ {S : Finset (Fin h) // S ∈ (Finset.univ : Finset (Fin h)).powersetCard 2048} :=
      { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  have hΩ_card : Fintype.card Ω = (Nat.choose h 2048) ^ D := by
    rw [Fintype.card_fun, hChoices_card, Fintype.card_fin]
  have hch_pos : 0 < Nat.choose h 2048 := Nat.choose_pos hh_ge
  have hΩ_pos : 0 < Fintype.card Ω := by rw [hΩ_card]; positivity
  -- Define bad functions
  let badPair (U : Finset (Fin D)) (V : Finset (Fin h)) : Finset Ω :=
    Finset.univ.filter (fun f : Ω => ∀ x ∈ U, (f x).1 ⊆ V)
  have hbadPair_card : ∀ (U : Finset (Fin D)) (V : Finset (Fin h)),
      (badPair U V).card = (Nat.choose V.card 2048) ^ U.card * (Nat.choose h 2048) ^ (D - U.card) := by
    intro U V
    let e : {f : Ω // f ∈ badPair U V} ≃
        ((x : U) → {S : Finset (Fin h) // S ∈ V.powersetCard 2048}) ×
        ((x : {x : Fin D // x ∉ U}) → Choices) :=
      { toFun := fun ⟨f, hf⟩ =>
          (fun x => ⟨(f x.1).1, Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hf).2 x.1 x.2, (f x.1).2⟩⟩,
           fun x => f x.1)
        invFun := fun ⟨g1, g2⟩ =>
          ⟨fun x => if hx : x ∈ U then ⟨(g1 ⟨x, hx⟩).1, (Finset.mem_powersetCard.mp (g1 ⟨x, hx⟩).2).2⟩
                    else g2 ⟨x, hx⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => by
             simp only [hx, ↓reduceDIte]
             exact (Finset.mem_powersetCard.mp (g1 ⟨x, hx⟩).2).1⟩⟩
        left_inv := by
          rintro ⟨f, hf⟩; ext x
          by_cases hx : x ∈ U <;> simp [hx]
        right_inv := by
          rintro ⟨g1, g2⟩; ext x <;> simp [x.2] }
    have hcard := Fintype.card_congr e
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard, hChoices_card] at hcard
    have hcompl : Fintype.card {x : Fin D // x ∉ U} = D - U.card := by
      have h1 : Fintype.card {x : Fin D // x ∉ U} = (Finset.univ.filter (· ∉ U)).card :=
        Fintype.card_subtype _
      rw [h1]
      have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin D))) (p := (· ∈ U))
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h2
      omega
    rw [hcompl] at hcard
    exact hcard
  -- Cover all failing f by union over t ∈ Icc 1 ⌊μ D⌋, |U| = t, |V| = 2044 * t
  set m := Nat.floor (μ * (D : ℝ))
  let badAt (t : ℕ) : Finset Ω :=
    ((Finset.univ : Finset (Fin D)).powersetCard t).biUnion fun U =>
      ((Finset.univ : Finset (Fin h)).powersetCard (2044 * t)).biUnion fun V =>
        badPair U V
  let allBad : Finset Ω := (Finset.Icc 1 m).biUnion badAt
  have hbadAt_le : ∀ t ∈ Finset.Icc 1 m,
      ((badAt t).card : ℝ) ≤ ((1 / 2 : ℝ) ^ t) * (Fintype.card Ω : ℝ) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have ht_le_μD : (t : ℝ) ≤ μ * (D : ℝ) :=
      le_trans (Nat.cast_le.mpr ht.2) (Nat.floor_le (by positivity))
    have h2044t_le_h : 2044 * t ≤ h := by
      have h1 : (2044 : ℝ) * (t : ℝ) ≤ (2044 : ℝ) * (μ * (D : ℝ)) := by nlinarith
      have h2 : (2044 : ℝ) * μ ≤ 1 / 65536 := by
        have := mul_le_mul_of_nonneg_left hμle1 (by norm_num : (0 : ℝ) ≤ 2044)
        linarith
      have h3 : (2044 : ℝ) * (t : ℝ) ≤ (D : ℝ) / 65536 := by nlinarith
      have h4 : (D : ℝ) ≤ 65536 * (h : ℝ) := by exact_mod_cast hD_le_65536h
      have h5 : (2044 : ℝ) * (t : ℝ) ≤ (h : ℝ) := by linarith
      exact_mod_cast h5
    have hU_le : t ≤ D := by
      have : (t : ℝ) ≤ (D : ℝ) := by nlinarith
      exact_mod_cast this
    have hcard_union : (badAt t).card ≤
        Nat.choose D t * (Nat.choose h (2044 * t) *
          ((Nat.choose (2044 * t) 2048) ^ t * (Nat.choose h 2048) ^ (D - t))) := by
      calc
        (badAt t).card ≤ ∑ U ∈ (Finset.univ : Finset (Fin D)).powersetCard t,
            (((Finset.univ : Finset (Fin h)).powersetCard (2044 * t)).biUnion (badPair U)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _U ∈ (Finset.univ : Finset (Fin D)).powersetCard t,
            (Nat.choose h (2044 * t) *
              ((Nat.choose (2044 * t) 2048) ^ t * (Nat.choose h 2048) ^ (D - t))) := by
          apply Finset.sum_le_sum; intro U hU
          have hUc : U.card = t := (Finset.mem_powersetCard.mp hU).2
          calc
            (((Finset.univ : Finset (Fin h)).powersetCard (2044 * t)).biUnion (badPair U)).card
                ≤ ∑ V ∈ (Finset.univ : Finset (Fin h)).powersetCard (2044 * t), (badPair U V).card :=
              Finset.card_biUnion_le
            _ = ∑ _V ∈ (Finset.univ : Finset (Fin h)).powersetCard (2044 * t),
                  ((Nat.choose (2044 * t) 2048) ^ t * (Nat.choose h 2048) ^ (D - t)) := by
              apply Finset.sum_congr rfl; intro V hV
              rw [hbadPair_card, hUc, (Finset.mem_powersetCard.mp hV).2]
            _ = Nat.choose h (2044 * t) *
                  ((Nat.choose (2044 * t) 2048) ^ t * (Nat.choose h 2048) ^ (D - t)) := by
              simp [Finset.card_powersetCard]
        _ = Nat.choose D t * (Nat.choose h (2044 * t) *
              ((Nat.choose (2044 * t) 2048) ^ t * (Nat.choose h 2048) ^ (D - t))) := by
          simp [Finset.card_powersetCard]
    have hΩR_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr hΩ_pos
    rw [← div_le_iff₀ hΩR_pos]
    have hchR_pos : (0 : ℝ) < (Nat.choose h 2048 : ℝ) := Nat.cast_pos.mpr hch_pos
    have hfrac_eq :
        ((Nat.choose (2044 * t) 2048 : ℝ) ^ t * (Nat.choose h 2048 : ℝ) ^ (D - t)) /
          (Fintype.card Ω : ℝ) =
        ((Nat.choose (2044 * t) 2048 : ℝ) / (Nat.choose h 2048 : ℝ)) ^ t := by
      rw [hΩ_card, Nat.cast_pow, div_pow]
      have hpow : (Nat.choose h 2048 : ℝ) ^ D =
          (Nat.choose h 2048 : ℝ) ^ t * (Nat.choose h 2048 : ℝ) ^ (D - t) := by
        rw [← pow_add, Nat.add_sub_of_le hU_le]
      rw [hpow]
      field_simp [ne_of_gt hchR_pos]
    have h1 : ((badAt t).card : ℝ) / (Fintype.card Ω : ℝ) ≤
        (Nat.choose D t : ℝ) * (Nat.choose h (2044 * t) : ℝ) *
          ((Nat.choose (2044 * t) 2048 : ℝ) / (Nat.choose h 2048 : ℝ)) ^ t := by
      have hcast : ((badAt t).card : ℝ) ≤
          (Nat.choose D t : ℝ) * (Nat.choose h (2044 * t) : ℝ) *
            ((Nat.choose (2044 * t) 2048 : ℝ) ^ t * (Nat.choose h 2048 : ℝ) ^ (D - t)) := by
        have htmp : ((badAt t).card : ℝ) ≤
            (Nat.choose D t : ℝ) * ((Nat.choose h (2044 * t) : ℝ) *
              ((Nat.choose (2044 * t) 2048 : ℝ) ^ t * (Nat.choose h 2048 : ℝ) ^ (D - t))) := by
          exact_mod_cast hcard_union
        linarith
      calc
        ((badAt t).card : ℝ) / (Fintype.card Ω : ℝ)
            ≤ ((Nat.choose D t : ℝ) * (Nat.choose h (2044 * t) : ℝ) *
                ((Nat.choose (2044 * t) 2048 : ℝ) ^ t * (Nat.choose h 2048 : ℝ) ^ (D - t))) /
                (Fintype.card Ω : ℝ) := div_le_div_of_nonneg_right hcast (le_of_lt hΩR_pos)
        _ = (Nat.choose D t : ℝ) * (Nat.choose h (2044 * t) : ℝ) *
              (((Nat.choose (2044 * t) 2048 : ℝ) ^ t * (Nat.choose h 2048 : ℝ) ^ (D - t)) /
                (Fintype.card Ω : ℝ)) := by ring
        _ = _ := by rw [hfrac_eq]
    have hc1 : (Nat.choose D t : ℝ) ≤ (3 * (D : ℝ) / (t : ℝ)) ^ t := choose_le_three_div_pow ht.1
    have hc2 : (Nat.choose h (2044 * t) : ℝ) ≤ (3 * (h : ℝ) / ((2044 * t : ℕ) : ℝ)) ^ (2044 * t) :=
      choose_le_three_div_pow (by omega)
    have hc3 : ((Nat.choose (2044 * t) 2048 : ℝ) / (Nat.choose h 2048 : ℝ)) ^ t ≤
        ((((2044 * t : ℕ) : ℝ) / (h : ℝ)) ^ 2048) ^ t :=
      pow_le_pow_left₀ (by positivity) (choose_div_choose_le_pow h2044t_le_h hh_ge) t
    have hprod_le :
        (Nat.choose D t : ℝ) * (Nat.choose h (2044 * t) : ℝ) *
          ((Nat.choose (2044 * t) 2048 : ℝ) / (Nat.choose h 2048 : ℝ)) ^ t ≤
        (C_loc * ((t : ℝ) / (D : ℝ)) ^ 3) ^ t := by
      have hmul1 : (Nat.choose D t : ℝ) * (Nat.choose h (2044 * t) : ℝ) *
            ((Nat.choose (2044 * t) 2048 : ℝ) / (Nat.choose h 2048 : ℝ)) ^ t ≤
          (3 * (D : ℝ) / (t : ℝ)) ^ t *
          (3 * (h : ℝ) / ((2044 * t : ℕ) : ℝ)) ^ (2044 * t) *
          ((((2044 * t : ℕ) : ℝ) / (h : ℝ)) ^ 2048) ^ t := by
        have hstep1 := mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)
        exact mul_le_mul hstep1 hc3 (by positivity) (by positivity)
      have hsimp :
          (3 * (D : ℝ) / (t : ℝ)) ^ t *
          (3 * (h : ℝ) / ((2044 * t : ℕ) : ℝ)) ^ (2044 * t) *
          ((((2044 * t : ℕ) : ℝ) / (h : ℝ)) ^ 2048) ^ t =
          ((3 : ℝ) ^ 2045 * (2044 : ℝ) ^ 4 * ((D : ℝ) / (h : ℝ)) ^ 4 *
            ((t : ℝ) / (D : ℝ)) ^ 3) ^ t := by
        have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_posR
        have hh_ne : (h : ℝ) ≠ 0 := ne_of_gt hh_posR
        rw [pow_mul (3 * (h : ℝ) / ((2044 * t : ℕ) : ℝ)) 2044 t, ← mul_pow, ← mul_pow]
        congr 1
        set x : ℝ := ((2044 * t : ℕ) : ℝ)
        have hx_eq : x = (2044 : ℝ) * (t : ℝ) := by dsimp [x]; push_cast; rfl
        have hx_ne : x ≠ 0 := by rw [hx_eq]; positivity
        have h1 : (3 * (h : ℝ) / x) ^ 2044 * (x / (h : ℝ)) ^ 2048 =
            (3 : ℝ) ^ 2044 * (x / (h : ℝ)) ^ 4 := by
          rw [mul_div_assoc, mul_pow, mul_assoc]
          congr 1
          rw [show (2048 : ℕ) = 2044 + 4 by rfl, pow_add, ← mul_assoc, ← mul_pow]
          have hcancel : ((h : ℝ) / x) * (x / (h : ℝ)) = 1 := by
            field_simp [hh_ne, hx_ne]
          rw [hcancel, one_pow, one_mul]
        calc
          (3 * (D : ℝ) / (t : ℝ)) * (3 * (h : ℝ) / x) ^ 2044 * (x / (h : ℝ)) ^ 2048
              = (3 * (D : ℝ) / (t : ℝ)) * ((3 * (h : ℝ) / x) ^ 2044 * (x / (h : ℝ)) ^ 2048) :=
                mul_assoc _ _ _
          _ = (3 * (D : ℝ) / (t : ℝ)) * ((3 : ℝ) ^ 2044 * (x / (h : ℝ)) ^ 4) := by rw [h1]
          _ = ((3 : ℝ) * (3 : ℝ) ^ 2044) * (((D : ℝ) / (t : ℝ)) * (x / (h : ℝ)) ^ 4) := by
                rw [mul_div_assoc 3 (D : ℝ) (t : ℝ)]
                ac_rfl
          _ = (3 : ℝ) ^ 2045 * ((2044 : ℝ) ^ 4 * ((D : ℝ) / (h : ℝ)) ^ 4 * ((t : ℝ) / (D : ℝ)) ^ 3) := by
                rw [← pow_succ', hx_eq]
                congr 1
                field_simp [ht_ne, hD_ne, hh_ne]
          _ = (3 : ℝ) ^ 2045 * (2044 : ℝ) ^ 4 * ((D : ℝ) / (h : ℝ)) ^ 4 * ((t : ℝ) / (D : ℝ)) ^ 3 := by
                simp only [mul_assoc]
      have hbase_le :
          (3 : ℝ) ^ 2045 * (2044 : ℝ) ^ 4 * ((D : ℝ) / (h : ℝ)) ^ 4 * ((t : ℝ) / (D : ℝ)) ^ 3 ≤
          C_loc * ((t : ℝ) / (D : ℝ)) ^ 3 := by
        have hDh : (D : ℝ) / (h : ℝ) ≤ 65536 := by
          rw [div_le_iff₀ hh_posR]; exact_mod_cast hD_le_65536h
        have hDh4 : ((D : ℝ) / (h : ℝ)) ^ 4 ≤ (65536 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hDh 4
        have h3_nn : (0 : ℝ) ≤ (3 : ℝ) ^ 2045 := pow_nonneg (by norm_num) 2045
        have hstep1 : (3 : ℝ) ^ 2045 * (2044 : ℝ) ^ 4 * ((D : ℝ) / (h : ℝ)) ^ 4 ≤ C_loc :=
          mul_le_mul_of_nonneg_left hDh4 (mul_nonneg h3_nn (by positivity))
        exact mul_le_mul_of_nonneg_right hstep1 (by positivity)
      have hbase_nn : (0 : ℝ) ≤
          (3 : ℝ) ^ 2045 * (2044 : ℝ) ^ 4 * ((D : ℝ) / (h : ℝ)) ^ 4 * ((t : ℝ) / (D : ℝ)) ^ 3 :=
        mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) 2045) (by positivity))
          (by positivity)) (by positivity)
      exact hmul1.trans (by rw [hsimp]; exact pow_le_pow_left₀ hbase_nn hbase_le t)
    have hhalf_le : (C_loc * ((t : ℝ) / (D : ℝ)) ^ 3) ^ t ≤ (1 / 2 : ℝ) ^ t := by
      apply pow_le_pow_left₀ (mul_nonneg (le_of_lt hCpos) (by positivity))
      have htD : (t : ℝ) / (D : ℝ) ≤ μ := (div_le_iff₀ hD_posR).mpr ht_le_μD
      have h3 : ((t : ℝ) / (D : ℝ)) ^ 3 ≤ μ ^ 3 := pow_le_pow_left₀ (by positivity) htD 3
      calc
        C_loc * ((t : ℝ) / (D : ℝ)) ^ 3 ≤ C_loc * μ ^ 3 :=
          mul_le_mul_of_nonneg_left h3 (le_of_lt hCpos)
        _ ≤ 1 / 2 := hCμ3
    exact h1.trans (hprod_le.trans hhalf_le)
  have hallBad_lt : allBad.card < Fintype.card Ω := by
    have hR : (allBad.card : ℝ) < (Fintype.card Ω : ℝ) := by
      have h1 : (allBad.card : ℝ) ≤ ∑ t ∈ Finset.Icc 1 m, ((badAt t).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have h2 : ∑ t ∈ Finset.Icc 1 m, ((badAt t).card : ℝ) ≤
          (∑ t ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ t) * (Fintype.card Ω : ℝ) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum hbadAt_le
      have h3 : (∑ t ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ t) * (Fintype.card Ω : ℝ) <
          1 * (Fintype.card Ω : ℝ) :=
        mul_lt_mul_of_pos_right (geom_half_sum_lt_one m) (Nat.cast_pos.mpr hΩ_pos)
      linarith
    exact_mod_cast hR
  have hlt_univ : allBad.card < (Finset.univ : Finset Ω).card := by
    rwa [Finset.card_univ]
  obtain ⟨f, -, hf_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
  refine ⟨fun x => (f x).1, fun x => (f x).2, ?_⟩
  intro U hU
  by_cases hU0 : U.card = 0
  · simp [hU0]
  have hU_ge1 : 1 ≤ U.card := Nat.pos_of_ne_zero hU0
  have hU_le_m : U.card ≤ m := Nat.le_floor hU
  by_contra hlt_nbr
  push Not at hlt_nbr
  have h2044_le_h : 2044 * U.card ≤ h := by
    have h1 : (2044 : ℝ) * (U.card : ℝ) ≤ (2044 : ℝ) * (μ * (D : ℝ)) := by nlinarith
    have h2 : (2044 : ℝ) * μ ≤ 1 / 65536 := by
      have := mul_le_mul_of_nonneg_left hμle1 (by norm_num : (0 : ℝ) ≤ 2044)
      linarith
    have h3 : (2044 : ℝ) * (U.card : ℝ) ≤ (D : ℝ) / 65536 := by nlinarith
    have h4 : (D : ℝ) ≤ 65536 * (h : ℝ) := by exact_mod_cast hD_le_65536h
    have h5 : (2044 : ℝ) * (U.card : ℝ) ≤ (h : ℝ) := by linarith
    exact_mod_cast h5
  have hsub_le : (U.biUnion (fun x => (f x).1)).card ≤ 2044 * U.card := le_of_lt hlt_nbr
  obtain ⟨V, hUV, hVcard⟩ := Finset.exists_superset_card_eq hsub_le (by simpa using h2044_le_h)
  apply hf_not_bad
  refine Finset.mem_biUnion.mpr ⟨U.card, Finset.mem_Icc.mpr ⟨hU_ge1, hU_le_m⟩, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨V, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hVcard⟩, ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
  exact Finset.subset_biUnion_of_mem (fun z => (f z).1) hx |>.trans hUV

/-! ## 3. Marked-walk incidence graph and lossless family for all `n ≥ n₀` -/

/-- Position of a `(k - 1)`-step walk on `(ZMod a)²` after `i` steps (using `s`-step Margulis words). -/
def walkPos {a s k : ℕ} [NeZero a] (w : Torus a × (Fin (k - 1) → Fin s → Fin 16)) :
    (i : ℕ) → i < k → Torus a
  | 0, _ => w.1
  | i + 1, hi =>
      lazyMargulisWordPerm a (w.2 ⟨i, by omega⟩) (walkPos w i (by omega))

/-- Stepping from position `i` to position `j` along `steps : Fin (k - 1) → Fin s → Fin 16`. -/
def walkShift {a s k : ℕ} [NeZero a] (steps : Fin (k - 1) → Fin s → Fin 16)
    (i : ℕ) : (d : ℕ) → i + d < k → Equiv.Perm (Torus a)
  | 0, _ => Equiv.refl _
  | d + 1, h =>
      (walkShift steps i d (by omega)).trans (lazyMargulisWordPerm a (steps ⟨i + d, by omega⟩))

private theorem walkPos_eq_walkShift {a s k : ℕ} [NeZero a]
    (w : Torus a × (Fin (k - 1) → Fin s → Fin 16)) (i d : ℕ) (h : i + d < k) :
    walkPos w (i + d) h = walkShift w.2 i d h (walkPos w i (by omega)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [walkShift, Equiv.trans_apply]
    change lazyMargulisWordPerm a (w.2 ⟨i + d, _⟩) (walkPos w (i + d) _) = _
    rw [ih (by omega)]

private theorem walkPos_eq_prefixPerm {a s k : ℕ} [NeZero a]
    (w : Torus a × (Fin (k - 1) → Fin s → Fin 16)) (i : ℕ) (hi : i < k) :
    walkPos w i hi = walkShift w.2 0 i (by simpa using hi) w.1 := by
  have h := walkPos_eq_walkShift w 0 i (by simpa using hi)
  have hpos : walkPos w (0 + i) (by simpa using hi) = walkPos w i hi := by
    congr 1; exact zero_add i
  exact hpos.symm.trans h

/-- Concatenation of `d` consecutive `s`-letter Margulis words into a `(d * s)`-letter word. -/
private def concatSteps {s : ℕ} (hs : 0 < s) {d : ℕ} (seg : Fin d → Fin s → Fin 16) :
    Fin (d * s) → Fin 16 :=
  fun idx => seg ⟨idx.val / s, Nat.div_lt_of_lt_mul (mul_comm d s ▸ idx.isLt)⟩
    ⟨idx.val % s, Nat.mod_lt _ hs⟩

private theorem concatSteps_bijective {s : ℕ} (hs : 0 < s) (d : ℕ) :
    Function.Bijective (concatSteps (s := s) hs (d := d)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro seg₁ seg₂ h
    funext i j
    have hidx : i.val * s + j.val < d * s := by
      have hi : i.val + 1 ≤ d := i.isLt
      have hj : j.val < s := j.isLt
      nlinarith
    have heq := congrFun h ⟨i.val * s + j.val, hidx⟩
    have hdiv : (i.val * s + j.val) / s = i.val := by
      rw [mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (i.val * s + j.val) % s = j.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    simpa [concatSteps, hdiv, hmod] using heq
  · simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm]

private theorem lazyMargulisWordPerm_cast {a m₁ m₂ : ℕ} [NeZero a] (hm : m₁ = m₂)
    (w : Fin m₁ → Fin 16) (q : Torus a) :
    lazyMargulisWordPerm a (fun idx : Fin m₂ => w (idx.cast hm.symm)) q =
      lazyMargulisWordPerm a w q := by
  subst hm; rfl

private theorem lazyMargulisWordPerm_append {a : ℕ} [NeZero a] :
    ∀ {m n : ℕ} (u : Fin m → Fin 16) (v : Fin n → Fin 16) (q : Torus a),
      lazyMargulisWordPerm a (Fin.append u v) q =
        lazyMargulisWordPerm a v (lazyMargulisWordPerm a u q)
  | 0, n, u, v, q => by
    have hv : Fin.append u v = fun idx : Fin (0 + n) => v (idx.cast (zero_add n)) := by
      funext idx; simp [Fin.append, Fin.addCases]
    rw [hv, lazyMargulisWordPerm_cast (zero_add n).symm v q]
    rfl
  | m + 1, n, u, v, q => by
    have hcast_eq : (m + 1) + n = (m + n) + 1 := by omega
    have hstep : Fin.append u v =
        fun idx : Fin ((m + 1) + n) =>
          (Fin.cons (α := fun _ => Fin 16) (u 0) (Fin.append (fun i : Fin m => u i.succ) v)) (idx.cast hcast_eq) := by
      funext idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · rw [Fin.append_left]
        refine Fin.cases ?_ (fun i' => ?_) i
        · have h0 : (Fin.castAdd n (0 : Fin (m + 1))).cast hcast_eq = 0 := by ext; rfl
          rw [h0, Fin.cons_zero]
        · have hne : (Fin.castAdd n i'.succ).cast hcast_eq =
              (Fin.castAdd n i').succ := by ext; simp
          rw [hne, Fin.cons_succ, Fin.append_left]
      · rw [Fin.append_right]
        have hne : (Fin.natAdd (m + 1) j).cast hcast_eq =
            (Fin.natAdd m j).succ := by ext; simp; omega
        rw [hne, Fin.cons_succ, Fin.append_right]
    rw [hstep, lazyMargulisWordPerm_cast hcast_eq.symm _ q]
    change lazyMargulisWordPerm a
        (fun idx : Fin (m + n) =>
          (Fin.cons (α := fun _ => Fin 16) (u 0) (Fin.append (fun i : Fin m => u i.succ) v)) idx.succ)
        (lazyMargulisPerm a
          (Fin.cons (α := fun _ => Fin 16) (u 0) (Fin.append (fun i : Fin m => u i.succ) v) 0) q) = _
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [lazyMargulisWordPerm_append (fun i : Fin m => u i.succ) v]
    rfl

private theorem lazyMargulisWordPerm_concatSteps {a s : ℕ} [NeZero a] (hs : 0 < s) :
    ∀ (d : ℕ) (seg : Fin d → Fin s → Fin 16) (p : Torus a),
      lazyMargulisWordPerm a (concatSteps hs seg) p =
        (walkShift (k := d + 1) seg 0 d (by omega)) p := by
  intro d
  induction d with
  | zero =>
    intro seg p
    have h0 : concatSteps hs seg =
        fun idx : Fin (0 * s) => (fun i : Fin 0 => Fin.elim0 i) (idx.cast (Nat.zero_mul s)) := by
      funext idx; exact Fin.elim0 (idx.cast (Nat.zero_mul s))
    rw [h0, lazyMargulisWordPerm_cast (Nat.zero_mul s).symm _ p]
    rfl
  | succ d ih =>
    intro seg p
    have hm_eq : d * s + s = (d + 1) * s := by ring
    have hfun : concatSteps hs seg =
        (fun idx : Fin ((d + 1) * s) =>
          (Fin.append (concatSteps hs (fun i : Fin d => seg i.castSucc))
            (seg (Fin.last d))) (idx.cast hm_eq.symm)) := by
      funext idx
      by_cases hlt : idx.val < d * s
      · have hcast_eq : idx.cast hm_eq.symm = Fin.castAdd s ⟨idx.val, hlt⟩ := by ext; rfl
        rw [hcast_eq, Fin.append_left]
        rfl
      · push Not at hlt
        have hlt_sub : idx.val - d * s < s := by
          have := idx.isLt
          have hmul : (d + 1) * s = d * s + s := by ring
          omega
        have hcast_eq : idx.cast hm_eq.symm = Fin.natAdd (d * s) ⟨idx.val - d * s, hlt_sub⟩ := by
          ext; simp; omega
        rw [hcast_eq, Fin.append_right]
        have hdiv : idx.val / s = d := by
          have hlt_all := idx.isLt
          apply Nat.div_eq_of_lt_le <;> nlinarith
        have hmod : idx.val % s = idx.val - d * s := by
          have hdm := Nat.div_add_mod idx.val s
          rw [hdiv] at hdm
          have hcomm : s * d = d * s := mul_comm s d
          omega
        simp only [concatSteps, hdiv, hmod]
        rfl
    rw [hfun, lazyMargulisWordPerm_cast hm_eq _ p, lazyMargulisWordPerm_append]
    rw [ih (fun i : Fin d => seg i.castSucc) p]
    simp only [walkShift, Equiv.trans_apply, zero_add]
    have hsame : walkShift (a := a) (k := d + 1) (fun i : Fin d => seg i.castSucc) 0 d (by omega) =
        walkShift (a := a) (k := d + 2) seg 0 d (by omega) := by
      clear hfun ih
      have hgen : ∀ (t : ℕ) (ht : t < d + 1),
          walkShift (a := a) (k := d + 1) (fun i : Fin d => seg i.castSucc) 0 t (by omega) =
          walkShift (a := a) (k := d + 2) seg 0 t (by omega) := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t iht =>
          simp only [walkShift, iht (by omega), zero_add]
          rfl
      exact hgen d (by omega)
    rw [hsame]
    rfl

/-- Joint hit count for two distinct positions `i < j` of a `(k - 1)`-step walk is bounded by
    the Margulis expander mixing inequality. -/
private theorem walk_joint_hit_le {a s k : ℕ} [NeZero a] (hs : 0 < s) {lam : ℝ}
    (hlam : lazyMargulisRate ^ s ≤ lam)
    {i j : ℕ} (hij : i < j) (hjk : j < k) (S₁ S₂ : Finset (Torus a)) :
    let N : ℝ := (a : ℝ) ^ 2
    let f₁ : ℝ := (S₁.card : ℝ) / N
    let f₂ : ℝ := (S₂.card : ℝ) / N
    let B : ℝ := N * ((16 : ℝ) ^ s) ^ (k - 1)
    (((Finset.univ.filter (fun w : Torus a × (Fin (k - 1) → Fin s → Fin 16) =>
        walkPos w i (by omega) ∈ S₁ ∧ walkPos w j hjk ∈ S₂)).card : ℝ) / B) ≤
      f₁ * f₂ + lam * Real.sqrt (f₁ * f₂) := by
  dsimp only
  set d := j - i
  have hd_pos : 1 ≤ d := by omega
  have hjd : i + d = j := by omega
  -- Split `steps : Fin (k-1) → Step` into the middle `d` steps `i..j-1` and the remaining `(k-1)-d` steps
  let Step := Fin s → Fin 16
  let MidIdx := {t : Fin (k - 1) // i ≤ t.val ∧ t.val < j}
  let OutIdx := {t : Fin (k - 1) // ¬ (i ≤ t.val ∧ t.val < j)}
  let eMid : Fin d ≃ MidIdx :=
    { toFun := fun r => ⟨⟨i + r.val, by omega⟩, ⟨Nat.le_add_right i r.val, by dsimp; omega⟩⟩
      invFun := fun t => ⟨t.1.val - i, by have := t.2; omega⟩
      left_inv := fun r => by ext; simp
      right_inv := fun t => by apply Subtype.ext; ext; dsimp; have := t.2; omega }
  let splitSteps : (Fin (k - 1) → Step) ≃ (OutIdx → Step) × (Fin d → Step) :=
    { toFun := fun f => (fun o => f o.1, fun r => f (eMid r).1)
      invFun := fun p t =>
        if h : i ≤ t.val ∧ t.val < j then p.2 ⟨t.val - i, by omega⟩
        else p.1 ⟨t, h⟩
      left_inv := fun f => by
        funext t
        by_cases h : i ≤ t.val ∧ t.val < j
        · simp only [h.1, h.2, and_self, ↓reduceDIte, eMid, Equiv.coe_fn_mk]
          have hEq : (⟨i + (t.val - i), by omega⟩ : Fin (k - 1)) = t :=
            Fin.ext (by dsimp; omega)
          rw [hEq]
        · simp [h]
      right_inv := by
        rintro ⟨fOut, fMid⟩
        refine Prod.ext ?_ ?_
        · funext o; simp [o.2]
        · funext r
          dsimp [eMid]
          have h1 : i ≤ i + r.val ∧ i + r.val < j := by omega
          simp only [h1.1, h1.2, and_self, ↓reduceDIte]
          have hEq : (⟨i + r.val - i, by omega⟩ : Fin d) = r := Fin.ext (by simp)
          rw [hEq] }
  -- Express `walkPos w j` in terms of `walkPos w i` and the middle `d` steps!
  have hshift_eq : ∀ (steps : Fin (k - 1) → Step) (p : Torus a),
      walkShift steps i d (by omega) p =
        lazyMargulisWordPerm a (concatSteps hs (splitSteps steps).2) p := by
    intro steps p
    rw [lazyMargulisWordPerm_concatSteps hs d (splitSteps steps).2 p]
    have hgen : ∀ (t : ℕ) (ht : t ≤ d),
        walkShift (a := a) steps i t (by omega) =
        walkShift (a := a) (k := d + 1) (splitSteps steps).2 0 t (by omega) := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t iht =>
        simp only [walkShift, iht (by omega), zero_add]
        rfl
    exact congrArg (fun e : Equiv.Perm (Torus a) => e p) (hgen d le_rfl)
  -- Reindex the filtered sum over `(outSteps, p_i, midSteps)`!
  let Walk := Torus a × (Fin (k - 1) → Step)
  let eWalk : Walk ≃ (OutIdx → Step) × Torus a × (Fin d → Step) :=
    { toFun := fun w => ((splitSteps w.2).1, walkPos w i (by omega), (splitSteps w.2).2)
      invFun := fun ⟨o, x, m⟩ =>
        let steps := splitSteps.symm (o, m)
        ((walkShift steps 0 i (by omega)).symm x, steps)
      left_inv := fun ⟨v0, steps⟩ => by
        dsimp only
        have hs' : splitSteps.symm ((splitSteps steps).1, (splitSteps steps).2) = steps :=
          splitSteps.symm_apply_apply steps
        refine Prod.ext ?_ hs'
        simp only [hs', walkPos_eq_prefixPerm, Equiv.symm_apply_apply]
      right_inv := by
        rintro ⟨o, x, m⟩
        dsimp only
        have hs' : splitSteps (splitSteps.symm (o, m)) = (o, m) :=
          splitSteps.apply_symm_apply (o, m)
        rw [hs']
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        rw [walkPos_eq_prefixPerm]
        simp }
  have hcount_eq :
      ((Finset.univ.filter (fun w : Walk =>
          walkPos w i (by omega) ∈ S₁ ∧ walkPos w j hjk ∈ S₂)).card : ℝ) =
      ((Fintype.card (OutIdx → Step) : ℝ) *
        ∑ x : Torus a, if x ∈ S₁ then
          (∑ u : Fin (d * s) → Fin 16, if lazyMargulisWordPerm a u x ∈ S₂ then (1 : ℝ) else 0)
        else 0) := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hsum1 :
        ∑ w : Walk, (if walkPos w i (by omega) ∈ S₁ ∧ walkPos w j hjk ∈ S₂ then (1 : ℝ) else 0) =
        ∑ z : (OutIdx → Step) × Torus a × (Fin d → Step),
          if z.2.1 ∈ S₁ ∧ lazyMargulisWordPerm a (concatSteps hs z.2.2) z.2.1 ∈ S₂ then (1 : ℝ) else 0 := by
      refine Fintype.sum_equiv eWalk _ _ (fun w => ?_)
      have hjpos : walkPos w j hjk = lazyMargulisWordPerm a (concatSteps hs (splitSteps w.2).2)
          (walkPos w i (by omega)) := by
        have h1 := walkPos_eq_walkShift w i d (by omega)
        have h2 : walkPos w j hjk = walkPos w (i + d) (by omega) := by
          congr 1; exact hjd.symm
        rw [h2, h1, hshift_eq]
      simp [eWalk, hjpos]
    rw [hsum1, Fintype.sum_prod_type]
    have hconst : ∑ _o : OutIdx → Step,
        ∑ p : Torus a × (Fin d → Step),
          (if p.1 ∈ S₁ ∧ lazyMargulisWordPerm a (concatSteps hs p.2) p.1 ∈ S₂ then (1 : ℝ) else 0) =
        (Fintype.card (OutIdx → Step) : ℝ) *
          ∑ p : Torus a × (Fin d → Step),
            (if p.1 ∈ S₁ ∧ lazyMargulisWordPerm a (concatSteps hs p.2) p.1 ∈ S₂ then (1 : ℝ) else 0) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hconst]
    congr 1
    rw [Fintype.sum_prod_type (f := fun p : Torus a × (Fin d → Step) =>
      if p.1 ∈ S₁ ∧ lazyMargulisWordPerm a (concatSteps hs p.2) p.1 ∈ S₂ then (1 : ℝ) else 0)]
    apply Finset.sum_congr rfl; intro x _
    by_cases hx : x ∈ S₁
    · simp only [hx, true_and, ↓reduceIte]
      exact Fintype.sum_equiv (Equiv.ofBijective _ (concatSteps_bijective hs d)) _ _ (fun _ => rfl)
    · simp [hx]
  have hcard_out : (Fintype.card (OutIdx → Step) : ℝ) * ((16 : ℝ) ^ (d * s)) =
      ((16 : ℝ) ^ s) ^ (k - 1) := by
    have hcard_split : Fintype.card (OutIdx → Step) * Fintype.card (Fin d → Step) =
        Fintype.card (Fin (k - 1) → Step) := by
      rw [← Fintype.card_prod]
      exact (Fintype.card_congr splitSteps).symm
    have h1 : (Fintype.card (Fin d → Step) : ℝ) = (16 : ℝ) ^ (d * s) := by
      simp only [Step, Fintype.card_fun, Fintype.card_fin]
      rw [← pow_mul, mul_comm]; push_cast; rfl
    have h2 : (Fintype.card (Fin (k - 1) → Step) : ℝ) = ((16 : ℝ) ^ s) ^ (k - 1) := by
      simp only [Step, Fintype.card_fun, Fintype.card_fin]
      push_cast; rfl
    rw [← h1, ← h2]
    exact_mod_cast hcard_split
  rw [hcount_eq]
  have hNpos : (0 : ℝ) < (a : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne a)))
  have h16pos : (0 : ℝ) < (16 : ℝ) ^ (d * s) := by positivity
  have hOutpos : (0 : ℝ) < (Fintype.card (OutIdx → Step) : ℝ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hdiv_eq :
      ((Fintype.card (OutIdx → Step) : ℝ) *
        ∑ x : Torus a, if x ∈ S₁ then
          (∑ u : Fin (d * s) → Fin 16, if lazyMargulisWordPerm a u x ∈ S₂ then (1 : ℝ) else 0)
        else 0) / ((a : ℝ) ^ 2 * ((16 : ℝ) ^ s) ^ (k - 1)) =
      (∑ x : Torus a, if x ∈ S₁ then
          (∑ u : Fin (d * s) → Fin 16, if lazyMargulisWordPerm a u x ∈ S₂ then (1 : ℝ) else 0)
        else 0) / ((a : ℝ) ^ 2 * (16 : ℝ) ^ (d * s)) := by
    rw [← hcard_out]
    field_simp [ne_of_gt hNpos, ne_of_gt h16pos, ne_of_gt hOutpos]
  rw [hdiv_eq]
  exact lazyMargulis_joint_hit_le a hd_pos hlam S₁ S₂

/-- Second-moment bound for the number of crowded positions `Z(w)` visited by a `(k - 1)`-step
    Margulis walk. Kept polymorphic in `(a, s, k, D)` so `whnf` never unfolds large exponents. -/
private theorem walk_crowded_second_moment {a s k D : ℕ} [NeZero a] (hs : 0 < s) (hk : 1 ≤ k)
    (hD_eq : D = (16 ^ s) ^ (k - 1)) {lam : ℝ} (hlam_pos : 0 < lam)
    (hrate_s : lazyMargulisRate ^ s ≤ lam)
    (crowded : Fin k → Finset (Torus a)) :
    let Walk := Torus a × (Fin (k - 1) → Fin s → Fin 16)
    let N : ℝ := (a : ℝ) ^ 2
    let B : ℝ := N * (D : ℝ)
    let f_i : Fin k → ℝ := fun i => ((crowded i).card : ℝ) / N
    let f : ℝ := (∑ i : Fin k, f_i i) / (k : ℝ)
    let Z : Walk → ℝ := fun w =>
      ((Finset.univ.filter (fun i : Fin k => walkPos w i.val i.isLt ∈ crowded i)).card : ℝ)
    (∑ w : Walk, Z w * (Z w - 1)) / B ≤ (k : ℝ) ^ 2 * (f ^ 2 + lam * f) := by
  dsimp only
  set Walk := Torus a × (Fin (k - 1) → Fin s → Fin 16)
  set N : ℝ := (a : ℝ) ^ 2
  set B : ℝ := N * (D : ℝ)
  let f_i : Fin k → ℝ := fun i => ((crowded i).card : ℝ) / N
  set f : ℝ := (∑ i : Fin k, f_i i) / (k : ℝ)
  let Z : Walk → ℝ := fun w =>
    ((Finset.univ.filter (fun i : Fin k => walkPos w i.val i.isLt ∈ crowded i)).card : ℝ)
  have hfi_nn : ∀ i, 0 ≤ f_i i := fun i => by positivity
  have hZpair : ∀ w : Walk, Z w * (Z w - 1) =
      ∑ i : Fin k, ∑ j : Fin k,
        if i ≠ j ∧ walkPos w i.val i.isLt ∈ crowded i ∧ walkPos w j.val j.isLt ∈ crowded j
        then (1 : ℝ) else 0 := by
    intro w
    set S := Finset.univ.filter (fun i : Fin k => walkPos w i.val i.isLt ∈ crowded i)
    have h1 : (S.card : ℝ) * ((S.card : ℝ) - 1) =
        ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then (1 : ℝ) else 0 := by
      have hinner : ∀ i ∈ S, ∑ j ∈ S, (if i ≠ j then (1 : ℝ) else 0) = (S.card : ℝ) - 1 := by
        intro i hi
        have hfilt : (S.filter (fun j => i ≠ j)).card + 1 = S.card := by
          have h2 := Finset.card_filter_add_card_filter_not (s := S) (p := fun j => i ≠ j)
          have hnot : S.filter (fun j => ¬ i ≠ j) = {i} := by
            ext j; simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
            exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨h ▸ hi, h.symm⟩⟩
          rw [hnot, Finset.card_singleton] at h2
          exact h2
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have : ((S.filter (fun j => i ≠ j)).card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast hfilt
        linarith
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    rw [show Z w = (S.card : ℝ) from rfl, h1]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro i _
    by_cases hi : walkPos w i.val i.isLt ∈ crowded i
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro j _
      by_cases hj : walkPos w j.val j.isLt ∈ crowded j <;> by_cases hij : i ≠ j <;> simp [hj, hij]
    · simp [hi]
  have hswap : (∑ w : Walk, Z w * (Z w - 1)) / B =
      ∑ i : Fin k, ∑ j : Fin k,
        if i ≠ j then
          ((Finset.univ.filter (fun w : Walk =>
            walkPos w i.val i.isLt ∈ crowded i ∧ walkPos w j.val j.isLt ∈ crowded j)).card : ℝ) / B
        else 0 := by
    simp_rw [hZpair, div_eq_mul_inv, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    split_ifs with hij
    · have hpt : ∀ x : Walk,
          (if i ≠ j ∧ walkPos x i.val i.isLt ∈ crowded i ∧ walkPos x j.val j.isLt ∈ crowded j
            then (1 : ℝ) else 0) =
          if walkPos x i.val i.isLt ∈ crowded i ∧ walkPos x j.val j.isLt ∈ crowded j
            then (1 : ℝ) else 0 := fun x => by simp [hij]
      simp_rw [hpt, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Finset.sum_mul]
    · simp [hij]
  rw [hswap]
  have hB_rew : B = (a : ℝ) ^ 2 * ((16 : ℝ) ^ s) ^ (k - 1) := by
    dsimp [B, N]; rw [hD_eq]; push_cast; rfl
  have hpair_le : ∀ i j : Fin k,
      (if i ≠ j then
        ((Finset.univ.filter (fun w : Walk =>
          walkPos w i.val i.isLt ∈ crowded i ∧ walkPos w j.val j.isLt ∈ crowded j)).card : ℝ) / B
      else 0) ≤ f_i i * f_i j + lam * Real.sqrt (f_i i * f_i j) := by
    intro i j
    split_ifs with hij
    · rw [hB_rew]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact walk_joint_hit_le hs hrate_s hlt j.isLt (crowded i) (crowded j)
      · have hcomm : (Finset.univ.filter (fun w : Walk =>
            walkPos w i.val i.isLt ∈ crowded i ∧ walkPos w j.val j.isLt ∈ crowded j)) =
          (Finset.univ.filter (fun w : Walk =>
            walkPos w j.val j.isLt ∈ crowded j ∧ walkPos w i.val i.isLt ∈ crowded i)) := by
          ext w; simp [and_comm]
        rw [hcomm, mul_comm (f_i i) (f_i j)]
        exact walk_joint_hit_le hs hrate_s hgt i.isLt (crowded j) (crowded i)
    · positivity
  have hsum_le :
      (∑ i : Fin k, ∑ j : Fin k,
        if i ≠ j then
          ((Finset.univ.filter (fun w : Walk =>
            walkPos w i.val i.isLt ∈ crowded i ∧ walkPos w j.val j.isLt ∈ crowded j)).card : ℝ) / B
        else 0) ≤
      (∑ i : Fin k, f_i i) ^ 2 + lam * (∑ i : Fin k, Real.sqrt (f_i i)) ^ 2 := by
    have h1 : ∀ i : Fin k,
        ∑ j : Fin k, (f_i i * f_i j + lam * Real.sqrt (f_i i * f_i j)) =
        f_i i * (∑ j : Fin k, f_i j) + lam * Real.sqrt (f_i i) * (∑ j : Fin k, Real.sqrt (f_i j)) := by
      intro i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc, ← Finset.mul_sum]
      congr 1; congr 1; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [Real.sqrt_mul (hfi_nn i)]
    calc
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, (f_i i * f_i j + lam * Real.sqrt (f_i i * f_i j)) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpair_le i j))
      _ = ∑ i : Fin k, (f_i i * (∑ j : Fin k, f_i j) +
            lam * Real.sqrt (f_i i) * (∑ j : Fin k, Real.sqrt (f_i j))) :=
        Finset.sum_congr rfl (fun i _ => h1 i)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        have : ∑ i : Fin k, lam * Real.sqrt (f_i i) = lam * ∑ i : Fin k, Real.sqrt (f_i i) :=
          (Finset.mul_sum _ _ _).symm
        rw [this]; ring
  have hcs_sqrt : (∑ i : Fin k, Real.sqrt (f_i i)) ^ 2 ≤ (k : ℝ) * (∑ i : Fin k, f_i i) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
      (fun _ => (1 : ℝ)) (fun i => Real.sqrt (f_i i))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hsq : ∑ i : Fin k, Real.sqrt (f_i i) ^ 2 = ∑ i : Fin k, f_i i :=
      Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (hfi_nn i))
    rwa [hsq] at hcs
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsum_f : ∑ i : Fin k, f_i i = (k : ℝ) * f := by
    dsimp [f]; field_simp [ne_of_gt hk_pos]
  rw [hsum_f] at hsum_le hcs_sqrt
  have hlam_nn : 0 ≤ lam := le_of_lt hlam_pos
  nlinarith

/-- Abstract marked-walk lossless bipartite graph constructor: keeps `(k, ℓ, b, D, h)` abstract
    so Lean typechecks every step instantaneously without unfolding `16^s ^ 2047`. -/
private theorem walk_lossless_graph_of_local
    {a s k ℓ b D h n : ℕ} [NeZero a] (hs : 0 < s) (hk : 1 ≤ k) (hD_pos : 0 < D)
    (hD_eq : D = (16 ^ s) ^ (k - 1))
    {μ η lam α : ℝ} (hμ_pos : 0 < μ) (hlam_pos : 0 < lam) (hα_pos : 0 < α)
    (hrate_s : lazyMargulisRate ^ s ≤ lam)
    (hb_eq : (b : ℝ) = (1 - η / 2) * (ℓ : ℝ))
    (hvu_bound : 1 / (k : ℝ) + Real.sqrt (α / μ ^ 2 + lam / μ) ≤ η / 2)
    (G_loc : Fin D → Finset (Fin h))
    (hG_card : ∀ x, (G_loc x).card = ℓ)
    (hG_exp : ∀ U : Finset (Fin D), (U.card : ℝ) ≤ μ * (D : ℝ) → b * U.card ≤ (U.biUnion G_loc).card)
    (hn_le : n ≤ a ^ 2 * D)
    (hOut_le : k * a ^ 2 * h ≤ n / 4) :
    Nonempty (LosslessGraph n (n / 4) (k * ℓ) D α η) := by
  let Step := Fin s → Fin 16
  let Walk := Torus a × (Fin (k - 1) → Step)
  have hSteps_card : Fintype.card (Fin (k - 1) → Step) = D := by
    rw [hD_eq]; simp [Step]
  have hWalk_card : Fintype.card Walk = a ^ 2 * D := by
    simp [Walk, Torus, hSteps_card, sq]
  let eSteps : (Fin (k - 1) → Step) ≃ Fin D := Fintype.equivFinOfCardEq hSteps_card
  let Out := Fin k × Torus a × Fin h
  have hOut_card : Fintype.card Out ≤ n / 4 := by
    have h1 : Fintype.card Out = k * a ^ 2 * h := by
      simp [Out, Torus, sq]; ring
    omega
  let walkAdj (w : Walk) : Finset Out :=
    Finset.univ.biUnion fun i : Fin k =>
      (G_loc (eSteps w.2)).image fun y => (i, walkPos w i.val i.isLt, y)
  have hwalkAdj_card : ∀ w : Walk, (walkAdj w).card = k * ℓ := by
    intro w
    rw [Finset.card_biUnion]
    · have hterm : ∀ i : Fin k,
          ((G_loc (eSteps w.2)).image fun y => (i, walkPos w i.val i.isLt, y)).card = ℓ := by
        intro i
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2), hG_card]
      simp [hterm]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨_, _, heq⟩
      exact hij (Prod.mk.inj heq).1.symm
  have hwalk_right_deg : ∀ z : Out, (Finset.univ.filter (fun w : Walk => z ∈ walkAdj w)).card ≤ D := by
    rintro ⟨i, x, y⟩
    have hsub : Finset.univ.filter (fun w : Walk => (i, x, y) ∈ walkAdj w) ⊆
        Finset.univ.filter (fun w : Walk => walkPos w i.val i.isLt = x) := by
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_biUnion.mp hw.2 with ⟨i', _, hi'⟩
      rcases Finset.mem_image.mp hi' with ⟨_, _, heq⟩
      have h1 : i' = i := (Prod.mk.inj heq).1
      have h2 : walkPos w i'.val i'.isLt = x := (Prod.mk.inj (Prod.mk.inj heq).2).1
      subst h1; exact h2
    have hfiber_card : (Finset.univ.filter (fun w : Walk => walkPos w i.val i.isLt = x)).card = D := by
      let eFib : {w : Walk // w ∈ Finset.univ.filter (fun w : Walk => walkPos w i.val i.isLt = x)} ≃
          (Fin (k - 1) → Step) :=
        { toFun := fun w => w.1.2
          invFun := fun st => ⟨((walkShift st 0 i.val (by simp)).symm x, st), by
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            rw [walkPos_eq_prefixPerm]; simp⟩
          left_inv := by
            rintro ⟨⟨v0, st⟩, hw⟩
            apply Subtype.ext
            refine Prod.ext ?_ rfl
            have hx := (Finset.mem_filter.mp hw).2
            rw [walkPos_eq_prefixPerm] at hx
            dsimp only
            rw [← hx, Equiv.symm_apply_apply]
          right_inv := fun _ => rfl }
      rw [← Fintype.card_coe, Fintype.card_congr eFib, hSteps_card]
    exact (Finset.card_le_card hsub).trans_eq hfiber_card
  have hwalk_lossless : ∀ W : Finset Walk, (W.card : ℝ) ≤ α * ((a ^ 2 * D : ℕ) : ℝ) →
      (1 - η) * ((k * ℓ : ℕ) : ℝ) * (W.card : ℝ) ≤ ((W.biUnion walkAdj).card : ℝ) := by
    intro W hW
    by_cases hW0 : W.card = 0
    · simp [hW0]
    have ha_pos : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
    set N : ℝ := (a : ℝ) ^ 2
    set B : ℝ := N * (D : ℝ)
    have hN_pos : 0 < N := sq_pos_of_pos (Nat.cast_pos.mpr ha_pos)
    have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
    have hB_pos : 0 < B := mul_pos hN_pos hD_posR
    have hB_cast : ((a ^ 2 * D : ℕ) : ℝ) = B := by dsimp [B, N]; push_cast; rfl
    rw [hB_cast] at hW
    set u : ℝ := (W.card : ℝ) / B
    have hu_pos : 0 < u := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hW0)) hB_pos
    have hu_le : u ≤ α := (div_le_iff₀ hB_pos).mpr hW
    let fiber (i : Fin k) (x : Torus a) : Finset Walk :=
      W.filter (fun w => walkPos w i.val i.isLt = x)
    let crowded (i : Fin k) : Finset (Torus a) :=
      Finset.univ.filter (fun x => μ * (D : ℝ) < ((fiber i x).card : ℝ))
    let f_i (i : Fin k) : ℝ := ((crowded i).card : ℝ) / N
    set f : ℝ := (∑ i : Fin k, f_i i) / (k : ℝ)
    have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hfi_nn : ∀ i, 0 ≤ f_i i := fun i => by positivity
    have hf_nn : 0 ≤ f := div_nonneg (Finset.sum_nonneg (fun i _ => hfi_nn i)) (le_of_lt hk_posR)
    have hsum_fib_eq : ∀ i : Fin k, ∑ x : Torus a, ((fiber i x).card : ℝ) = (W.card : ℝ) := by
      intro i
      have hnat : ∑ x : Torus a, (fiber i x).card = W.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext w; simp [fiber]
        · intro x _ y _ hxy
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          exact hxy ((Finset.mem_filter.mp hw1).2.symm.trans (Finset.mem_filter.mp hw2).2)
      exact_mod_cast hnat
    have hfi_le : ∀ i : Fin k, f_i i ≤ u / μ := by
      intro i
      have hcr_le : ((crowded i).card : ℝ) * (μ * (D : ℝ)) ≤ (W.card : ℝ) := by
        calc
          ((crowded i).card : ℝ) * (μ * (D : ℝ))
              = ∑ _x ∈ crowded i, (μ * (D : ℝ)) := by simp
          _ ≤ ∑ x ∈ crowded i, ((fiber i x).card : ℝ) :=
              Finset.sum_le_sum (fun x hx => le_of_lt (Finset.mem_filter.mp hx).2)
          _ ≤ ∑ x : Torus a, ((fiber i x).card : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
          _ = (W.card : ℝ) := hsum_fib_eq i
      dsimp [f_i, u]
      rw [div_le_div_iff₀ hN_pos hμ_pos]
      have h1 : ((crowded i).card : ℝ) * μ = (((crowded i).card : ℝ) * (μ * (D : ℝ))) / (D : ℝ) := by
        field_simp [ne_of_gt hD_posR]
      rw [h1, div_le_iff₀ hD_posR]
      calc
        ((crowded i).card : ℝ) * (μ * (D : ℝ)) ≤ (W.card : ℝ) := hcr_le
        _ = (W.card : ℝ) / B * N * (D : ℝ) := by
            dsimp [B]; field_simp [ne_of_gt hN_pos, ne_of_gt hD_posR]
    have hf_le : f ≤ u / μ := by
      dsimp [f]
      rw [div_le_iff₀ hk_posR]
      calc
        ∑ i : Fin k, f_i i ≤ ∑ _i : Fin k, (u / μ) := Finset.sum_le_sum (fun i _ => hfi_le i)
        _ = (u / μ) * (k : ℝ) := by simp [mul_comm]
    let Z (w : Walk) : ℝ :=
      ((Finset.univ.filter (fun i : Fin k => walkPos w i.val i.isLt ∈ crowded i)).card : ℝ)
    set v : ℝ := (∑ w ∈ W, Z w) / ((k : ℝ) * B)
    have hv_nn : 0 ≤ v := div_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (by positivity)
    have hEZ2 : (∑ w : Walk, Z w * (Z w - 1)) / B ≤ (k : ℝ) ^ 2 * (f ^ 2 + lam * f) :=
      walk_crowded_second_moment hs hk hD_eq hlam_pos hrate_s crowded
    have hcs_v : v ^ 2 ≤ u * (v / (k : ℝ) + f ^ 2 + lam * f) := by
      have hcs_W : (∑ w ∈ W, Z w) ^ 2 ≤ (W.card : ℝ) * (∑ w ∈ W, Z w ^ 2) := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq W (fun _ => (1 : ℝ)) Z
        simpa using h1
      have hZ2_split : ∑ w ∈ W, Z w ^ 2 ≤ (∑ w ∈ W, Z w) + ∑ w : Walk, Z w * (Z w - 1) := by
        have h1 : ∑ w ∈ W, Z w ^ 2 = (∑ w ∈ W, Z w) + ∑ w ∈ W, Z w * (Z w - 1) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro w _; ring
        rw [h1]
        have h2 : ∑ w ∈ W, Z w * (Z w - 1) ≤ ∑ w : Walk, Z w * (Z w - 1) := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro w
          set c := (Finset.univ.filter (fun i : Fin k => walkPos w i.val i.isLt ∈ crowded i)).card
          change (c : ℝ) * ((c : ℝ) - 1) ≥ 0
          rcases Nat.eq_zero_or_pos c with hc | hc
          · simp [hc]
          · have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
            nlinarith
        linarith
      have hEZ2_mul : ∑ w : Walk, Z w * (Z w - 1) ≤ B * ((k : ℝ) ^ 2 * (f ^ 2 + lam * f)) :=
        ((div_le_iff₀ hB_pos).mp hEZ2).trans_eq (by ring)
      have hkB_pos : (0 : ℝ) < (k : ℝ) * B := mul_pos hk_posR hB_pos
      have hv_mul : ∑ w ∈ W, Z w = v * ((k : ℝ) * B) :=
        (div_mul_cancel₀ _ (ne_of_gt hkB_pos)).symm
      have hW_mul : (W.card : ℝ) = u * B :=
        (div_mul_cancel₀ _ (ne_of_gt hB_pos)).symm
      have hsq_bound : (v * ((k : ℝ) * B)) ^ 2 ≤
          (u * B) * (v * ((k : ℝ) * B) + B * ((k : ℝ) ^ 2 * (f ^ 2 + lam * f))) := by
        rw [← hv_mul, ← hW_mul]
        calc
          (∑ w ∈ W, Z w) ^ 2 ≤ (W.card : ℝ) * (∑ w ∈ W, Z w ^ 2) := hcs_W
          _ ≤ (W.card : ℝ) * ((∑ w ∈ W, Z w) + B * ((k : ℝ) ^ 2 * (f ^ 2 + lam * f))) :=
              mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have hfactor : (u * B) * (v * ((k : ℝ) * B) + B * ((k : ℝ) ^ 2 * (f ^ 2 + lam * f))) =
          u * (v / (k : ℝ) + f ^ 2 + lam * f) * ((k : ℝ) * B) ^ 2 := by
        field_simp [ne_of_gt hk_posR]; ring
      rw [mul_pow, hfactor] at hsq_bound
      exact le_of_mul_le_mul_right hsq_bound (sq_pos_of_pos hkB_pos)
    have hvu_half : v / u ≤ η / 2 :=
      (lossless_crowded_fraction_le hu_pos hv_nn hf_nn hk_posR hμ_pos (le_of_lt hlam_pos)
        hf_le hu_le hcs_v).trans hvu_bound
    have huncrowded_inc :
        (1 - η / 2) * (k : ℝ) * (W.card : ℝ) ≤
          ∑ i : Fin k, ∑ x ∈ Finset.univ \ crowded i, ((fiber i x).card : ℝ) := by
      have hcr_eq : ∑ w ∈ W, Z w = ∑ i : Fin k, ∑ x ∈ crowded i, ((fiber i x).card : ℝ) := by
        have h1 : ∀ w ∈ W, Z w = ∑ i : Fin k, if walkPos w i.val i.isLt ∈ crowded i then (1 : ℝ) else 0 := by
          intro w _
          dsimp [Z]
          rw [Finset.card_filter, Nat.cast_sum]
          simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        have h2 : ∑ x ∈ crowded i, ((fiber i x).card : ℝ) =
            ∑ w ∈ W, if walkPos w i.val i.isLt ∈ crowded i then (1 : ℝ) else 0 := by
          simp_rw [fiber, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro w _
          by_cases hmem : walkPos w i.val i.isLt ∈ crowded i
          · simp [hmem]
          · simp [hmem]
        exact h2.symm
      have htot : (∑ i : Fin k, ∑ x ∈ Finset.univ \ crowded i, ((fiber i x).card : ℝ)) +
          (∑ w ∈ W, Z w) = (k : ℝ) * (W.card : ℝ) := by
        rw [hcr_eq, ← Finset.sum_add_distrib]
        have hinner : ∀ i : Fin k,
            (∑ x ∈ Finset.univ \ crowded i, ((fiber i x).card : ℝ)) +
            (∑ x ∈ crowded i, ((fiber i x).card : ℝ)) = (W.card : ℝ) := by
          intro i
          rw [← Finset.sum_union Finset.sdiff_disjoint,
            Finset.sdiff_union_of_subset (Finset.subset_univ _)]
          exact hsum_fib_eq i
        rw [Finset.sum_congr rfl (fun i _ => hinner i)]
        simp
      have hcr_bound : ∑ w ∈ W, Z w ≤ (η / 2) * (k : ℝ) * (W.card : ℝ) := by
        have hvu_eq : v / u = (∑ w ∈ W, Z w) / ((k : ℝ) * (W.card : ℝ)) := by
          dsimp [v, u]
          field_simp [ne_of_gt hB_pos, show (W.card : ℝ) ≠ 0 by positivity]
        rw [hvu_eq, div_le_iff₀ (by positivity)] at hvu_half
        linarith
      linarith
    have hdisj_out :
        ∑ i : Fin k, ∑ x ∈ Finset.univ \ crowded i,
          (((fiber i x).image (fun w => eSteps w.2)).biUnion G_loc).card ≤
        (W.biUnion walkAdj).card := by
      let piece (i : Fin k) (x : Torus a) : Finset Out :=
        (((fiber i x).image (fun w => eSteps w.2)).biUnion G_loc).image fun y => (i, x, y)
      have hsub : (Finset.univ.biUnion fun i : Fin k =>
          (Finset.univ \ crowded i).biUnion fun x => piece i x) ⊆ W.biUnion walkAdj := by
        intro z hz
        rcases Finset.mem_biUnion.mp hz with ⟨i, _, hi⟩
        rcases Finset.mem_biUnion.mp hi with ⟨x, _, hx⟩
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        rcases Finset.mem_biUnion.mp hy with ⟨idx, hidx, hyG⟩
        rcases Finset.mem_image.mp hidx with ⟨w, hw, rfl⟩
        have hwW : w ∈ W := (Finset.mem_filter.mp hw).1
        have hwpos : walkPos w i.val i.isLt = x := (Finset.mem_filter.mp hw).2
        refine Finset.mem_biUnion.mpr ⟨w, hwW, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩⟩
        exact Finset.mem_image.mpr ⟨y, hyG, by rw [hwpos]⟩
      have hcard_piece : ∀ i x, (piece i x).card =
          (((fiber i x).image (fun w => eSteps w.2)).biUnion G_loc).card := fun i x =>
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)
      have hcard_lhs :
          (Finset.univ.biUnion fun i : Fin k =>
            (Finset.univ \ crowded i).biUnion fun x => piece i x).card =
          ∑ i : Fin k, ∑ x ∈ Finset.univ \ crowded i, (piece i x).card := by
        rw [Finset.card_biUnion]
        · apply Finset.sum_congr rfl; intro i _
          rw [Finset.card_biUnion]
          intro x _ y _ hxy
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro z hz1 hz2
          rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hz2 with ⟨_, _, heq⟩
          exact hxy (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
        · intro i _ j _ hij
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro z hz1 hz2
          rcases Finset.mem_biUnion.mp hz1 with ⟨_, _, h1⟩
          rcases Finset.mem_biUnion.mp hz2 with ⟨_, _, h2⟩
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
          exact hij (Prod.mk.inj heq).1.symm
      have hle := Finset.card_le_card hsub
      rw [hcard_lhs] at hle
      simpa only [hcard_piece] using hle
    have hlocal_step :
        (b : ℝ) * ∑ i : Fin k, ∑ x ∈ Finset.univ \ crowded i, ((fiber i x).card : ℝ) ≤
        ((W.biUnion walkAdj).card : ℝ) := by
      have hdisjR :
          ∑ i : Fin k, ∑ x ∈ Finset.univ \ crowded i,
            ((((fiber i x).image (fun w => eSteps w.2)).biUnion G_loc).card : ℝ) ≤
          ((W.biUnion walkAdj).card : ℝ) := by exact_mod_cast hdisj_out
      refine le_trans ?_ hdisjR
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro x hx
      have hnot_cr : ((fiber i x).card : ℝ) ≤ μ * (D : ℝ) := by
        have hmem := (Finset.mem_sdiff.mp hx).2
        simp only [crowded, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hmem
        exact hmem
      have hinj_fib : Set.InjOn (fun w : Walk => eSteps w.2) (fiber i x : Set Walk) := by
        intro w₁ hw₁ w₂ hw₂ heq
        have hst : w₁.2 = w₂.2 := eSteps.injective heq
        have hp₁ : walkPos w₁ i.val i.isLt = x := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₁)).2
        have hp₂ : walkPos w₂ i.val i.isLt = x := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₂)).2
        rw [walkPos_eq_prefixPerm] at hp₁ hp₂
        have hv : w₁.1 = w₂.1 := by
          rw [hst] at hp₁
          exact (walkShift w₂.2 0 i.val (by simp)).injective (hp₁.trans hp₂.symm)
        exact Prod.ext hv hst
      have hcard_img : ((fiber i x).image (fun w => eSteps w.2)).card = (fiber i x).card :=
        Finset.card_image_of_injOn hinj_fib
      have hexp := hG_exp ((fiber i x).image (fun w => eSteps w.2)) (by rwa [hcard_img])
      rw [hcard_img] at hexp
      exact_mod_cast hexp
    have h2stage := lossless_two_stage_factor η
    have hfin : (1 - η) * ((k * ℓ : ℕ) : ℝ) * (W.card : ℝ) ≤
        (b : ℝ) * ((1 - η / 2) * (k : ℝ) * (W.card : ℝ)) := by
      rw [hb_eq, Nat.cast_mul]
      have hnn : 0 ≤ (k : ℝ) * (ℓ : ℝ) * (W.card : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_right h2stage hnn
      linarith
    have h1 := mul_le_mul_of_nonneg_left huncrowded_inc (Nat.cast_nonneg b)
    linarith
  let eWalkFin : Fin (a ^ 2 * D) ≃ Walk := (Fintype.equivFinOfCardEq hWalk_card).symm
  let embIn : Fin n ↪ Walk := (Fin.castLEEmb hn_le).trans eWalkFin.toEmbedding
  let eOutFin : Out ≃ Fin (Fintype.card Out) := Fintype.equivFin Out
  let embOut : Out ↪ Fin (n / 4) := eOutFin.toEmbedding.trans (Fin.castLEEmb hOut_card)
  refine ⟨{
    adj := fun x => (walkAdj (embIn x)).map embOut
    left_deg := fun x => by rw [Finset.card_map, hwalkAdj_card]
    right_deg := fun y => by
      by_cases hy : ∃ z : Out, embOut z = y
      · rcases hy with ⟨z, rfl⟩
        have hsub : (Finset.univ.filter (fun x : Fin n => embOut z ∈ (walkAdj (embIn x)).map embOut)).map embIn ⊆
            Finset.univ.filter (fun w : Walk => z ∈ walkAdj w) := by
          intro w hw
          rcases Finset.mem_map.mp hw with ⟨x, hx, rfl⟩
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_map.mp hx.2 with ⟨z', hz', heq⟩
          exact (embOut.injective heq) ▸ hz'
        have hle := Finset.card_le_card hsub
        rw [Finset.card_map] at hle
        exact hle.trans (hwalk_right_deg z)
      · push Not at hy
        have hempty : Finset.univ.filter (fun x : Fin n => y ∈ (walkAdj (embIn x)).map embOut) = ∅ := by
          ext x; simp [hy]
        rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    lossless := fun U hU => by
      have hcard_map : (U.map embIn).card = U.card := Finset.card_map _
      have hU_B : ((U.map embIn).card : ℝ) ≤ α * ((a ^ 2 * D : ℕ) : ℝ) := by
        rw [hcard_map]
        have hn_leR : (n : ℝ) ≤ ((a ^ 2 * D : ℕ) : ℝ) := by exact_mod_cast hn_le
        nlinarith [hα_pos]
      have hbi : U.biUnion (fun x => (walkAdj (embIn x)).map embOut) =
          ((U.map embIn).biUnion walkAdj).map embOut := by
        ext y
        simp only [Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨x, hx, z, hz, rfl⟩
          exact ⟨z, ⟨embIn x, ⟨x, hx, rfl⟩, hz⟩, rfl⟩
        · rintro ⟨z, ⟨w, ⟨x, hx, rfl⟩, hz⟩, rfl⟩
          exact ⟨x, hx, z, hz, rfl⟩
      rw [hbi, Finset.card_map]
      simpa [hcard_map] using hwalk_lossless (U.map embIn) hU_B
  }⟩

/-- **Main Lossless Expander Family Theorem** (`lossless.md`):
    there exist absolute constants `d ≥ 64`, `D ≥ 2`, `n₀ ≥ 8`, `α > 0` such that for every
    `n ≥ n₀`, there exists a simple bipartite lossless expander on `n` inputs of degree `d`
    and `n / 4` outputs of degree at most `D` with loss at most `1 / 256` on sets of size
    at most `α n`. -/
theorem exists_lossless_family :
    ∃ (d D n₀ : ℕ) (α : ℝ),
      64 ≤ d ∧ 2 ≤ D ∧ 8 ≤ n₀ ∧ 0 < α ∧
      ∀ n : ℕ, n₀ ≤ n → Nonempty (LosslessGraph n (n / 4) d D α (1 / 256)) := by
  obtain ⟨μ, hμ_pos, _, hloc⟩ := exists_local_lossless_gadget
  set η : ℝ := 1 / 256
  set lam : ℝ := μ * η ^ 2 / 256
  set α : ℝ := μ ^ 2 * η ^ 2 / 256
  have hlam_pos : 0 < lam := by positivity
  have hα_pos : 0 < α := by positivity
  obtain ⟨s₁, hs₁⟩ := exists_pow_lt_of_lt_one hlam_pos lazyMargulisRate_lt_one
  set s : ℕ := max s₁ 1
  have hs_pos : 0 < s := by omega
  have hrate_s : lazyMargulisRate ^ s ≤ lam := by
    have hle : lazyMargulisRate ^ s ≤ lazyMargulisRate ^ s₁ :=
      pow_le_pow_of_le_one (le_of_lt lazyMargulisRate_pos) (le_of_lt lazyMargulisRate_lt_one)
        (le_max_left s₁ 1)
    exact hle.trans (le_of_lt hs₁)
  have h16 : 16 ≤ 16 ^ s := by
    have : 16 ^ 1 ≤ 16 ^ s := Nat.pow_le_pow_right (by norm_num) hs_pos
    simpa using this
  have hpow_aux : ∀ k : ℕ, 10 ≤ k → 16 ^ 10 ≤ (16 ^ s) ^ k := fun k hk =>
    (Nat.pow_le_pow_left h16 10).trans
      (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by norm_num) h16) hk)
  have hpow : 16 ^ 10 ≤ (16 ^ s) ^ (2048 - 1) := hpow_aux (2048 - 1) (by decide)
  have hnum : 65536 * 2048 ≤ 16 ^ 10 := by norm_num
  have hD_ge_raw : 65536 * 2048 ≤ (16 ^ s) ^ (2048 - 1) := hnum.trans hpow
  obtain ⟨D, hD_eq⟩ : ∃ D : ℕ, D = (16 ^ s) ^ (2048 - 1) := ⟨_, rfl⟩
  have hD_ge : 65536 * 2048 ≤ D := hD_eq.symm ▸ hD_ge_raw
  obtain ⟨G_loc, hG_card, hG_exp⟩ := hloc D hD_ge
  set n₀ : ℕ := 4 * D
  have hvu_bound : 1 / (2048 : ℝ) + Real.sqrt (α / μ ^ 2 + lam / μ) ≤ η / 2 := by
    have hrad : α / μ ^ 2 + lam / μ = η ^ 2 / 128 := by
      dsimp [α, lam]
      field_simp [ne_of_gt hμ_pos]; ring
    have hsqrt_le : Real.sqrt (α / μ ^ 2 + lam / μ) ≤ η / 4 := by
      rw [hrad]
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      dsimp [η]; norm_num
    have hk_le : 1 / (2048 : ℝ) ≤ η / 4 := by dsimp [η]; norm_num
    linarith
  have hD_ge2 : 2 ≤ D := le_trans (by norm_num) hD_ge
  have hn0_ge8 : 8 ≤ n₀ := le_trans (by norm_num) (Nat.mul_le_mul_left 4 hD_ge)
  refine ⟨2048 * 2048, D, n₀, α, by norm_num, hD_ge2, hn0_ge8, hα_pos, ?_⟩
  intro n hn
  have hD_pos : 0 < D := Nat.lt_of_lt_of_le (by norm_num) hD_ge
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (by norm_num) (hn0_ge8.trans hn)
  have hex_a : ∃ a : ℕ, 1 ≤ a ∧ n ≤ a ^ 2 * D := by
    refine ⟨n, hn_pos, ?_⟩
    have h1 : 1 ≤ n * D := Nat.mul_pos hn_pos hD_pos
    calc
      n = n * 1 := (mul_one n).symm
      _ ≤ n * (n * D) := Nat.mul_le_mul_left n h1
      _ = n ^ 2 * D := by ring
  classical
  set a : ℕ := Nat.find hex_a
  have ha_spec := Nat.find_spec hex_a
  have ha_pos : 1 ≤ a := ha_spec.1
  have hn_le_B : n ≤ a ^ 2 * D := ha_spec.2
  have ha_ge2 : 2 ≤ a := by
    by_contra hlt
    have ha1 : a = 1 := by clear hD_eq hpow hD_ge_raw; omega
    rw [ha1, one_pow, one_mul] at hn_le_B
    clear hD_eq hpow hD_ge_raw; omega
  have ha_min : (a - 1) ^ 2 * D < n := by
    have hnot := Nat.find_min hex_a (show a - 1 < a by clear hD_eq hpow hD_ge_raw; omega)
    push Not at hnot
    exact hnot (by clear hD_eq hpow hD_ge_raw; omega)
  have hB_le_4n : a ^ 2 * D ≤ 4 * n := by
    have hsq : a ^ 2 ≤ 4 * (a - 1) ^ 2 := by
      have : a ≤ 2 * (a - 1) := by clear hD_eq hpow hD_ge_raw; omega
      nlinarith
    nlinarith
  have : NeZero a := ⟨Nat.ne_of_gt ha_pos⟩
  have hOut_le : 2048 * a ^ 2 * (D / 32768) ≤ n / 4 := by
    have h1 : 2048 * (D / 32768) * 16 ≤ D := by clear hD_eq hpow hD_ge_raw; omega
    have h2 : 2048 * a ^ 2 * (D / 32768) * 16 ≤ a ^ 2 * D := by nlinarith
    clear hD_eq hpow hD_ge_raw; omega
  exact walk_lossless_graph_of_local (a := a) (s := s) (k := 2048) (ℓ := 2048) (b := 2044)
    (D := D) (h := D / 32768) hs_pos (by norm_num) hD_pos hD_eq hμ_pos hlam_pos hα_pos
    hrate_s (by dsimp [η]; norm_num) hvu_bound G_loc hG_card hG_exp hn_le_B hOut_le

end JalanMoshkovitz
