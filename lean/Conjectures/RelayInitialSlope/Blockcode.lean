import Conjectures.RelayInitialSlope.PiLaw

/-!
# Codes made of repeated active blocks and idle letters

A test on a block is repeated independently, and the remaining letters use an input law without any
report. Chebyshev's inequality controls the information densities.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

/-- The joint law of input and the two outputs. -/
def triLaw {𝒳 𝒴 𝒵 : Type*} (P : 𝒳 → ℝ) (W : 𝒳 → 𝒴 → ℝ) (V : 𝒳 → 𝒵 → ℝ) (ω : 𝒳 × 𝒴 × 𝒵) : ℝ :=
  P ω.1 * (W ω.1 ω.2.1 * V ω.1 ω.2.2)

lemma triLaw_isLaw {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] {P : 𝒳 → ℝ} {W : 𝒳 → 𝒴 → ℝ}
    {V : 𝒳 → 𝒵 → ℝ} (hP : IsLaw P) (hW : IsChannel W) (hV : IsChannel V) :
    IsLaw (triLaw P W V) where
  nonneg ω := mul_nonneg (hP.nonneg _) (mul_nonneg ((hW _).nonneg _) ((hV _).nonneg _))
  sum_one := by
    simp only [triLaw, Fintype.sum_prod_type, ← mul_sum, (hV _).sum_one, mul_one, (hW _).sum_one,
      hP.sum_one]

lemma tri_sum {ι A B C : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype B] [Fintype C]
    (f : (ι → A) → (ι → B) → (ι → C) → ℝ) :
    ∑ x, ∑ y, ∑ z, f x y z =
      ∑ ω : ι → A × B × C, f (fun t => (ω t).1) (fun t => (ω t).2.1) fun t => (ω t).2.2 := by
  let e : (ι → A × B × C) ≃ (ι → A) × (ι → B) × (ι → C) :=
    { toFun ω := (fun t => (ω t).1, fun t => (ω t).2.1, fun t => (ω t).2.2)
      invFun v t := (v.1 t, v.2.1 t, v.2.2 t)
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type]
  rfl

lemma split_sum {A₁ A₂ B₁ B₂ C₁ C₂ : Type*} [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
    [Fintype C₁] [Fintype C₂] (f : A₁ → B₁ → C₁ → ℝ) (g : A₂ → B₂ → C₂ → ℝ) :
    ∑ x : A₁ × A₂, ∑ y : B₁ × B₂, ∑ z : C₁ × C₂, f x.1 y.1 z.1 * g x.2 y.2 z.2 =
      (∑ x, ∑ y, ∑ z, f x y z) * ∑ x, ∑ y, ∑ z, g x y z := by
  simp only [Fintype.sum_prod_type, ← mul_sum, ← sum_mul]

/-- The weights of a code: `G` plays the role of the ratio of the conditional law of the input to its
law, and `h` of the conditional law of the relay report. -/
structure Weights {𝒳 𝒴 𝒵 𝒥 : Type*} [Fintype 𝒳] [Fintype 𝒥] (P : 𝒳 → ℝ) (W : 𝒳 → 𝒴 → ℝ)
    (V : 𝒳 → 𝒵 → ℝ) (J : 𝒵 → 𝒥) (G : 𝒳 → 𝒴 → 𝒥 → ℝ) (h : 𝒴 → 𝒥 → ℝ) : Prop where
  G_nonneg : ∀ x y j, 0 ≤ G x y j
  G_sum : ∀ y j, ∑ x, P x * G x y j ≤ 1
  h_nonneg : ∀ y j, 0 ≤ h y j
  h_sum : ∀ y, ∑ j, h y j ≤ 1
  G_pos : ∀ x y z, 0 < P x * (W x y * V x z) → 0 < G x y (J z)
  h_pos : ∀ x y z, 0 < P x * (W x y * V x z) → 0 < h y (J z)

/-- The mean of `f` under a law. -/
noncomputable def mean {Ω : Type*} [Fintype Ω] (p f : Ω → ℝ) : ℝ := ∑ ω, p ω * f ω

/-- The variance of `f` under a law. -/
noncomputable def vari {Ω : Type*} [Fintype Ω] (p f : Ω → ℝ) : ℝ := ∑ ω, p ω * (f ω - mean p f) ^ 2

lemma vari_nonneg {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsLaw p) (f : Ω → ℝ) : 0 ≤ vari p f :=
  sum_nonneg fun _ _ => mul_nonneg (hp.nonneg _) (sq_nonneg _)

section product
variable {𝒳 𝒴 𝒵 𝒥 X Y Z : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] [Fintype 𝒥] [Fintype X]
  [Fintype Y] [Fintype Z]

/-- The product channel over a finite index set. -/
def blk {ι S S' : Type*} [Fintype ι] (W : S → S' → ℝ) (x : ι → S) (y : ι → S') : ℝ :=
  ∏ i, W (x i) (y i)

lemma blk_isChannel {ι S S' : Type*} [Fintype ι] [DecidableEq ι] [Fintype S'] {W : S → S' → ℝ}
    (hW : IsChannel W) : IsChannel (blk (ι := ι) W) := fun x =>
  piLaw_isLaw (w := fun i => W (x i)) fun i => hW (x i)

lemma logb_prod_of_pos {ι : Type*} [Fintype ι] {f : ι → ℝ} (h : ∀ i, 0 < f i) :
    Real.logb 2 (∏ i, f i) = ∑ i, Real.logb 2 (f i) :=
  Real.logb_prod _ _ fun i _ => (h i).ne'

/-- **A code from `N` active super-letters and `k` idle letters.** -/
theorem product_code {W : 𝒳 → 𝒴 → ℝ} {V : 𝒳 → 𝒵 → ℝ} (hW : IsChannel W) (hV : IsChannel V)
    {P : 𝒳 → ℝ} (hP : IsLaw P) {J : 𝒵 → 𝒥} {G : 𝒳 → 𝒴 → 𝒥 → ℝ} {h : 𝒴 → 𝒥 → ℝ}
    (hg : Weights P W V J G h) {W₀ : X → Y → ℝ} {V₀ : X → Z → ℝ} (hW₀ : IsChannel W₀)
    (hV₀ : IsChannel V₀) {P₀ : X → ℝ} (hP₀ : IsLaw P₀) {G₀ : X → Y → Unit → ℝ} {h₀ : Y → Unit → ℝ}
    (hg₀ : Weights P₀ W₀ V₀ (fun _ => ()) G₀ h₀) (N k : ℕ) {M B : ℕ} (hM : 0 < M) (hB : 0 < B)
    {c β : ℝ} (hc : 0 < c) (hβ0 : 0 ≤ β)
    (hβ : (β = 0 ∧ N = 0) ∨
      N * mean (triLaw P W V) (fun ω => -Real.logb 2 (h ω.2.1 (J ω.2.2))) + c ≤ β) :
    ∃ (enc : Fin M → (Fin N → 𝒳) × (Fin k → X)) (bin : (Fin N → 𝒥) → Fin B)
      (dec : (Fin N → 𝒴) × (Fin k → Y) → Fin B → Fin M),
      ∑ m, (M : ℝ)⁻¹ * ∑ y, ∑ z : (Fin N → 𝒵) × (Fin k → Z),
        (if dec y (bin fun t => J (z.1 t)) = m then 0 else
          (blk W (enc m).1 y.1 * blk W₀ (enc m).2 y.2) *
            (blk V (enc m).1 z.1 * blk V₀ (enc m).2 z.2)) ≤
      N * vari (triLaw P W V) (fun ω => Real.logb 2 (G ω.1 ω.2.1 (J ω.2.2))) / c ^ 2 +
      k * vari (triLaw P₀ W₀ V₀) (fun ω => Real.logb 2 (G₀ ω.1 ω.2.1 ())) / c ^ 2 +
      N * vari (triLaw P W V) (fun ω => -Real.logb 2 (h ω.2.1 (J ω.2.2))) / c ^ 2 +
      M / 2 ^ (N * mean (triLaw P W V) (fun ω => Real.logb 2 (G ω.1 ω.2.1 (J ω.2.2))) +
        k * mean (triLaw P₀ W₀ V₀) (fun ω => Real.logb 2 (G₀ ω.1 ω.2.1 ())) - 2 * c) +
      (2 ^ β - 1) / B := by
  set p := triLaw P W V with hp
  set p₀ := triLaw P₀ W₀ V₀ with hp₀
  have lp : IsLaw p := triLaw_isLaw hP hW hV
  have lp₀ : IsLaw p₀ := triLaw_isLaw hP₀ hW₀ hV₀
  set f₁ : 𝒳 × 𝒴 × 𝒵 → ℝ := fun ω => Real.logb 2 (G ω.1 ω.2.1 (J ω.2.2)) with hf₁
  set f₂ : X × Y × Z → ℝ := fun ω => Real.logb 2 (G₀ ω.1 ω.2.1 ()) with hf₂
  set f₃ : 𝒳 × 𝒴 × 𝒵 → ℝ := fun ω => -Real.logb 2 (h ω.2.1 (J ω.2.2)) with hf₃
  set a := N * mean p f₁ + k * mean p₀ f₂ - 2 * c
  let W' : (Fin N → 𝒳) × (Fin k → X) → (Fin N → 𝒴) × (Fin k → Y) → ℝ := fun x y =>
    blk W x.1 y.1 * blk W₀ x.2 y.2
  let V' : (Fin N → 𝒳) × (Fin k → X) → (Fin N → 𝒵) × (Fin k → Z) → ℝ := fun x y =>
    blk V x.1 y.1 * blk V₀ x.2 y.2
  let P' : (Fin N → 𝒳) × (Fin k → X) → ℝ := fun x => piLaw (fun _ => P) x.1 * piLaw (fun _ => P₀) x.2
  have bw := blk_isChannel (ι := Fin N) hW
  have bv := blk_isChannel (ι := Fin N) hV
  have bw₀ := blk_isChannel (ι := Fin k) hW₀
  have bv₀ := blk_isChannel (ι := Fin k) hV₀
  have hW' : IsChannel W' := fun x => ⟨fun y => mul_nonneg ((bw _).nonneg _) ((bw₀ _).nonneg _), by
    rw [Fintype.sum_prod_type]
    simp only [W', ← mul_sum, (bw₀ _).sum_one, mul_one, (bw _).sum_one]⟩
  have hV' : IsChannel V' := fun x => ⟨fun y => mul_nonneg ((bv _).nonneg _) ((bv₀ _).nonneg _), by
    rw [Fintype.sum_prod_type]
    simp only [V', ← mul_sum, (bv₀ _).sum_one, mul_one, (bv _).sum_one]⟩
  have lP := piLaw_isLaw fun _ : Fin N => hP
  have lP₀ := piLaw_isLaw fun _ : Fin k => hP₀
  have hP' : IsLaw P' := ⟨fun y => mul_nonneg (lP.nonneg _) (lP₀.nonneg _), by
    rw [Fintype.sum_prod_type]
    simp only [P', ← mul_sum, lP₀.sum_one, mul_one, lP.sum_one]⟩
  let J' : (Fin N → 𝒵) × (Fin k → Z) → Fin N → 𝒥 := fun z t => J (z.1 t)
  let G' : (Fin N → 𝒳) × (Fin k → X) → (Fin N → 𝒴) × (Fin k → Y) → (Fin N → 𝒥) → ℝ := fun x y j =>
    (∏ t, G (x.1 t) (y.1 t) (j t)) * ∏ s, G₀ (x.2 s) (y.2 s) ()
  let h' : (Fin N → 𝒴) × (Fin k → Y) → (Fin N → 𝒥) → ℝ := fun y j => ∏ t, h (y.1 t) (j t)
  obtain ⟨enc, bin, dec, he⟩ := oneshot hW' hV' hP' J' G' h'
    (fun x y j => mul_nonneg (prod_nonneg fun _ _ => hg.G_nonneg _ _ _)
      (prod_nonneg fun _ _ => hg₀.G_nonneg _ _ _))
    (fun y j => by
      have e : ∀ x, P' x * G' x y j = (∏ t, P (x.1 t) * G (x.1 t) (y.1 t) (j t)) *
          ∏ s, P₀ (x.2 s) * G₀ (x.2 s) (y.2 s) () := fun x => by
        simp only [P', G', piLaw, prod_mul_distrib]; ring
      simp only [e]
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum, ← sum_mul]
      rw [sum_pi_prod (fun t x => P x * G x (y.1 t) (j t)),
        sum_pi_prod (fun s x => P₀ x * G₀ x (y.2 s) ())]
      refine le_trans (mul_le_mul ?_ ?_ ?_ zero_le_one) (one_mul 1).le
      · exact prod_le_one₀ (fun t _ => sum_nonneg fun x _ =>
          mul_nonneg (hP.nonneg x) (hg.G_nonneg _ _ _)) fun t _ => hg.G_sum _ _
      · exact prod_le_one₀ (fun t _ => sum_nonneg fun x _ =>
          mul_nonneg (hP₀.nonneg x) (hg₀.G_nonneg _ _ _)) fun t _ => hg₀.G_sum _ _
      · exact prod_nonneg fun t _ => sum_nonneg fun x _ => mul_nonneg (hP₀.nonneg x)
          (hg₀.G_nonneg _ _ _))
    (fun y j => prod_nonneg fun _ _ => hg.h_nonneg _ _)
    (fun y => by
      simp only [h']
      rw [sum_pi_prod (fun t j => h (y.1 t) j)]
      exact prod_le_one₀ (fun t _ => sum_nonneg fun j _ => hg.h_nonneg _ _) fun t _ => hg.h_sum _)
    hM hB (a := 2 ^ a) (b := 2 ^ β) (by positivity) (Real.one_le_rpow (by norm_num) hβ0)
  refine ⟨enc, bin, dec, he.trans ?_⟩
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  -- the three deviations
  let D₁ : (Fin N → 𝒳) → (Fin N → 𝒴) → (Fin N → 𝒵) → Prop := fun x y z =>
    c ≤ |∑ t, (f₁ (x t, y t, z t) - ∑ ω, p ω * f₁ ω)|
  let D₂ : (Fin k → X) → (Fin k → Y) → (Fin k → Z) → Prop := fun x y z =>
    c ≤ |∑ t, (f₂ (x t, y t, z t) - ∑ ω, p₀ ω * f₂ ω)|
  let D₃ : (Fin N → 𝒳) → (Fin N → 𝒴) → (Fin N → 𝒵) → Prop := fun x y z =>
    c ≤ |∑ t, (f₃ (x t, y t, z t) - ∑ ω, p ω * f₃ ω)|
  let q : (Fin N → 𝒳) → (Fin N → 𝒴) → (Fin N → 𝒵) → ℝ := fun x y z =>
    piLaw (fun _ => p) fun t => (x t, y t, z t)
  let q₀ : (Fin k → X) → (Fin k → Y) → (Fin k → Z) → ℝ := fun x y z =>
    piLaw (fun _ => p₀) fun t => (x t, y t, z t)
  have q0 : ∀ x y z, 0 ≤ q x y z := fun x y z => (piLaw_isLaw fun _ => lp).nonneg _
  have q₀0 : ∀ x y z, 0 ≤ q₀ x y z := fun x y z => (piLaw_isLaw fun _ => lp₀).nonneg _
  have q1 : ∑ x, ∑ y, ∑ z, q x y z = 1 := by
    rw [tri_sum]; exact (piLaw_isLaw fun _ => lp).sum_one
  have q₀1 : ∑ x, ∑ y, ∑ z, q₀ x y z = 1 := by
    rw [tri_sum]; exact (piLaw_isLaw fun _ => lp₀).sum_one
  have hq : ∀ x y z, P' x * (W' x y * V' x z) = q x.1 y.1 z.1 * q₀ x.2 y.2 z.2 := fun x y z => by
    simp only [P', W', V', q, q₀, piLaw, blk, hp, hp₀, triLaw, prod_mul_distrib]; ring
  have c1 : ∑ x, ∑ y, ∑ z, (if D₁ x y z then q x y z else 0) ≤ N * vari p f₁ / c ^ 2 := by
    rw [tri_sum]; exact chebyshev lp f₁ N hc
  have c2 : ∑ x, ∑ y, ∑ z, (if D₂ x y z then q₀ x y z else 0) ≤ k * vari p₀ f₂ / c ^ 2 := by
    rw [tri_sum]; exact chebyshev lp₀ f₂ k hc
  have c3 : ∑ x, ∑ y, ∑ z, (if D₃ x y z then q x y z else 0) ≤ N * vari p f₃ / c ^ 2 := by
    rw [tri_sum]; exact chebyshev lp f₃ N hc
  have key : ∀ x y z, (if G' x y (J' z) < 2 ^ a ∨ h' y (J' z) < 1 / 2 ^ β then
      P' x * (W' x y * V' x z) else 0) ≤
      (if D₁ x.1 y.1 z.1 then q x.1 y.1 z.1 else 0) * q₀ x.2 y.2 z.2 +
      q x.1 y.1 z.1 * (if D₂ x.2 y.2 z.2 then q₀ x.2 y.2 z.2 else 0) +
      (if D₃ x.1 y.1 z.1 then q x.1 y.1 z.1 else 0) * q₀ x.2 y.2 z.2 := by
    intro x y z
    rw [hq]
    have Q := q0 x.1 y.1 z.1
    have Q₀ := q₀0 x.2 y.2 z.2
    have n1 : 0 ≤ (if D₁ x.1 y.1 z.1 then q x.1 y.1 z.1 else 0) * q₀ x.2 y.2 z.2 :=
      mul_nonneg (by split_ifs; exacts [Q, le_rfl]) Q₀
    have n2 : 0 ≤ q x.1 y.1 z.1 * (if D₂ x.2 y.2 z.2 then q₀ x.2 y.2 z.2 else 0) :=
      mul_nonneg Q (by split_ifs; exacts [Q₀, le_rfl])
    have n3 : 0 ≤ (if D₃ x.1 y.1 z.1 then q x.1 y.1 z.1 else 0) * q₀ x.2 y.2 z.2 :=
      mul_nonneg (by split_ifs; exacts [Q, le_rfl]) Q₀
    by_cases hz : q x.1 y.1 z.1 * q₀ x.2 y.2 z.2 = 0
    · rw [hz, ite_self]; linarith
    by_cases hev : G' x y (J' z) < 2 ^ a ∨ h' y (J' z) < 1 / 2 ^ β
    swap
    · rw [ite_eq_right hev]; linarith
    rw [ite_eq_left hev]
    have pos1 : ∀ t, 0 < p (x.1 t, y.1 t, z.1 t) := fun t =>
      (lp.nonneg _).lt_of_ne (prod_ne_zero_iff.1 (left_ne_zero_of_mul hz) t (mem_univ t)).symm
    have pos2 : ∀ t, 0 < p₀ (x.2 t, y.2 t, z.2 t) := fun t =>
      (lp₀.nonneg _).lt_of_ne (prod_ne_zero_iff.1 (right_ne_zero_of_mul hz) t (mem_univ t)).symm
    by_cases d1 : D₁ x.1 y.1 z.1
    · rw [ite_eq_left d1]; linarith
    by_cases d2 : D₂ x.2 y.2 z.2
    · rw [ite_eq_left d2]; linarith
    by_cases d3 : D₃ x.1 y.1 z.1
    · rw [ite_eq_left d3]; linarith
    exfalso
    have d1 := abs_lt.1 (not_le.1 d1)
    have d2 := abs_lt.1 (not_le.1 d2)
    have d3 := abs_lt.1 (not_le.1 d3)
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at d1 d2 d3
    have g1 : ∀ t, 0 < G (x.1 t) (y.1 t) (J (z.1 t)) := fun t => hg.G_pos _ _ _ (pos1 t)
    have g2 : ∀ t, 0 < G₀ (x.2 t) (y.2 t) () := fun t => hg₀.G_pos _ _ _ (pos2 t)
    have g3 : ∀ t, 0 < h (y.1 t) (J (z.1 t)) := fun t => hg.h_pos _ _ _ (pos1 t)
    have gp : 0 < ∏ t, G (x.1 t) (y.1 t) (J (z.1 t)) := prod_pos fun t _ => g1 t
    have gp₀ : 0 < ∏ t, G₀ (x.2 t) (y.2 t) () := prod_pos fun t _ => g2 t
    have gp3 : 0 < ∏ t, h (y.1 t) (J (z.1 t)) := prod_pos fun t _ => g3 t
    rcases hev with h1 | h1
    · change (∏ t, G (x.1 t) (y.1 t) (J (z.1 t))) * ∏ t, G₀ (x.2 t) (y.2 t) () < 2 ^ a at h1
      rw [← Real.logb_lt_iff_lt_rpow (by norm_num) (mul_pos gp gp₀), Real.logb_mul gp.ne' gp₀.ne',
        logb_prod_of_pos g1, logb_prod_of_pos g2] at h1
      have : N * mean p f₁ + k * mean p₀ f₂ - 2 * c <
          ∑ t, f₁ (x.1 t, y.1 t, z.1 t) + ∑ t, f₂ (x.2 t, y.2 t, z.2 t) := by
        unfold mean; linarith [d1.1, d2.1]
      exact absurd h1 (not_lt.2 this.le)
    · change ∏ t, h (y.1 t) (J (z.1 t)) < 1 / 2 ^ β at h1
      rcases hβ with ⟨h2, h3⟩ | h2
      · subst h3; simp [h2] at h1
      · rw [one_div, ← Real.rpow_neg (by norm_num), ← Real.logb_lt_iff_lt_rpow (by norm_num) gp3,
          logb_prod_of_pos g3] at h1
        have h3 : ∑ t, f₃ (x.1 t, y.1 t, z.1 t) = -∑ t, Real.logb 2 (h (y.1 t) (J (z.1 t))) := by
          rw [← sum_neg_distrib]
        unfold mean at h2
        linarith [d3.2]
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => key x y z).trans ?_
  simp only [sum_add_distrib]
  rw [split_sum (fun x y z => if D₁ x y z then q x y z else 0) q₀,
    split_sum q (fun x y z => if D₂ x y z then q₀ x y z else 0),
    split_sum (fun x y z => if D₃ x y z then q x y z else 0) q₀, q1, q₀1, mul_one, mul_one, one_mul]
  linarith

end product

end RelayInitialSlope
