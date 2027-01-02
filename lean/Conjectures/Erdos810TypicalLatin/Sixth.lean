import Conjectures.Erdos810TypicalLatin.Defs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The sixth-power inequality `h(F) ≥ q(F)^6`

Section 1 of `LATIN-EXPONENT.md`: restrict to pairs of large marginal, apply the four-cycle
inequality in every symbol slice, and remove the constant by the tensor-power trick.
Consequences: `σ ≤ 6` and the bound `P_n ≤ (24/n)^{1/5}` of `LATIN-PROFILE.md`, Section 3.
-/

namespace Erdos810TypicalLatin

open Finset

section Jensen

variable {Ω : Type*} [Fintype Ω]

lemma sq_ex_le (f : Ω → ℝ) : ex f ^ 2 ≤ ex (fun ω => f ω ^ 2) := by
  unfold ex
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | h0
  · simp [h0]
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast h0
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset Ω)) (f := f)
  rw [card_univ] at hcs
  rw [div_pow, div_le_div_iff₀ (by positivity) hN]
  calc (∑ ω, f ω) ^ 2 * (Fintype.card Ω : ℝ) ≤ (Fintype.card Ω * ∑ ω, f ω ^ 2) * Fintype.card Ω := by
        gcongr
    _ = (∑ ω, f ω ^ 2) * (Fintype.card Ω : ℝ) ^ 2 := by ring

lemma pow_four_ex_le (f : Ω → ℝ) : ex f ^ 4 ≤ ex (fun ω => f ω ^ 4) := by
  have h1 := sq_ex_le f
  have h2 := sq_ex_le (fun ω => f ω ^ 2)
  calc ex f ^ 4 = (ex f ^ 2) ^ 2 := by ring
    _ ≤ (ex (fun ω => f ω ^ 2)) ^ 2 := by gcongr
    _ ≤ ex (fun ω => (f ω ^ 2) ^ 2) := h2
    _ = ex (fun ω => f ω ^ 4) := ex_congr fun ω => by ring

end Jensen

section FourCycle

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The four-cycle inequality: `𝔼 g(x,y) g(u,v) g(x,v) g(u,y) ≥ (𝔼 g)^4`. -/
lemma four_cycle (g : X → Y → ℝ) :
    ex (fun p : X × Y => g p.1 p.2) ^ 4 ≤
      ex (fun x : X => ex (fun u : X => ex (fun y : Y => ex (fun v : Y =>
        g x y * g u v * g x v * g u y)))) := by
  -- the inner average over `y, v` is a square
  have e1 : ∀ x u : X, ex (fun y : Y => ex (fun v : Y => g x y * g u v * g x v * g u y)) =
      (ex (fun y : Y => g x y * g u y)) ^ 2 := by
    intro x u
    have : ∀ y : Y, ex (fun v : Y => g x y * g u v * g x v * g u y) =
        (g x y * g u y) * ex (fun v : Y => g x v * g u v) := by
      intro y
      rw [← ex_mul_left]
      exact ex_congr fun v => by ring
    rw [ex_congr this, ex_mul_right, sq]
  simp only [e1]
  -- first Cauchy–Schwarz over the pair `x, u`
  have e2 : ex (fun x : X => ex (fun u : X => ex (fun y : Y => g x y * g u y))) =
      ex (fun y : Y => (ex (fun x : X => g x y)) ^ 2) := by
    have s : ∀ x : X, ex (fun u : X => ex (fun y : Y => g x y * g u y)) =
        ex (fun y : Y => ex (fun u : X => g x y * g u y)) := fun x => ex_comm _
    simp only [s]
    rw [ex_comm]
    refine ex_congr fun y => ?_
    rw [sq, ← ex_mul_right]
    refine ex_congr fun x => ?_
    rw [ex_mul_left]
  have e3 : ex (fun p : X × Y => g p.1 p.2) = ex (fun y : Y => ex (fun x : X => g x y)) := by
    rw [ex_prod, ex_comm]
  have c1 : (ex (fun x : X => ex (fun u : X => ex (fun y : Y => g x y * g u y)))) ^ 2 ≤
      ex (fun x : X => ex (fun u : X => (ex (fun y : Y => g x y * g u y)) ^ 2)) := by
    refine (sq_ex_le _).trans (ex_mono fun x => sq_ex_le _)
  have c2 : (ex (fun p : X × Y => g p.1 p.2)) ^ 2 ≤
      ex (fun y : Y => (ex (fun x : X => g x y)) ^ 2) := by
    rw [e3]; exact sq_ex_le _
  rw [e2] at c1
  calc ex (fun p : X × Y => g p.1 p.2) ^ 4 = ((ex (fun p : X × Y => g p.1 p.2)) ^ 2) ^ 2 := by ring
    _ ≤ (ex (fun y : Y => (ex (fun x : X => g x y)) ^ 2)) ^ 2 := by gcongr
    _ ≤ _ := c1

end FourCycle

section Sixth

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- The pair marginal `a(x,y) = 𝔼_z F(x,y,z)`. -/
noncomputable def marg (F : Set (X × Y × Z)) (x : X) (y : Y) : ℝ := ex fun z : Z => ind F x y z

omit [Fintype X] [Fintype Y] in
lemma marg_nonneg (F : Set (X × Y × Z)) (x : X) (y : Y) : 0 ≤ marg F x y :=
  ex_nonneg fun _ => ind_nonneg F _ _ _

lemma q_eq_marg (F : Set (X × Y × Z)) :
    q F = ex (fun x : X => ex (fun y : Y => marg F x y)) := by
  unfold q marg
  rw [ex_prod]
  refine ex_congr fun x => ?_
  rw [ex_prod]

/-- Averaging out the two free cross symbols. -/
lemma h_eq_marg (F : Set (X × Y × Z)) :
    h F = ex (fun x : X => ex (fun u : X => ex (fun y : Y => ex (fun v : Y => ex (fun z : Z =>
      ind F x y z * ind F u v z * marg F x v * marg F u y))))) := by
  unfold h
  simp only [ex_prod (Ω := X), ex_prod (Ω := Y), ex_prod (Ω := Z)]
  refine ex_congr fun x => ex_congr fun u => ex_congr fun y => ex_congr fun v =>
    ex_congr fun z => ?_
  unfold hterm marg
  simp only [ex_mul_left]
  rw [ex_mul_right, ex_mul_left]

/-- The restricted template `G`: keep `(x,y,z)` when `a(x,y) ≥ q/2`. -/
noncomputable def gtrunc (F : Set (X × Y × Z)) (x : X) (y : Y) (z : Z) : ℝ :=
  ind F x y z * if q F / 2 ≤ marg F x y then 1 else 0

lemma gtrunc_nonneg (F : Set (X × Y × Z)) (x : X) (y : Y) (z : Z) : 0 ≤ gtrunc F x y z := by
  unfold gtrunc
  have := ind_nonneg F x y z
  split_ifs <;> simp [this]

lemma mul4_le {a b c d a' b' c' d' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') (h4 : d ≤ d') : a * b * c * d ≤ a' * b' * c' * d' := by
  have e1 : a * b ≤ a' * b' := mul_le_mul h1 h2 hb (ha.trans h1)
  have e2 : a * b * c ≤ a' * b' * c' :=
    mul_le_mul e1 h3 hc (mul_nonneg (ha.trans h1) (hb.trans h2))
  exact mul_le_mul e2 h4 hd (mul_nonneg (mul_nonneg (ha.trans h1) (hb.trans h2)) (hc.trans h3))

/-- `h(F) ≥ (q/2)^2 𝔼 G(x,y,z) G(u,v,z) G(x,v,z) G(u,y,z)`, pointwise. -/
lemma trunc_le (F : Set (X × Y × Z)) (x u : X) (y v : Y) (z : Z) :
    (q F / 2) ^ 2 * (gtrunc F x y z * gtrunc F u v z * gtrunc F x v z * gtrunc F u y z) ≤
      ind F x y z * ind F u v z * marg F x v * marg F u y := by
  have hq : 0 ≤ q F / 2 := by have := q_nonneg F; positivity
  have hi := ind_nonneg F
  have hi1 := ind_le_one F
  have g0 : ∀ a b, (0 : ℝ) ≤ if q F / 2 ≤ marg F a b then 1 else 0 := by
    intro a b; split_ifs <;> norm_num
  have g1 : ∀ a b, (if q F / 2 ≤ marg F a b then 1 else 0 : ℝ) ≤ 1 := by
    intro a b; split_ifs <;> norm_num
  have k : ∀ a b, q F / 2 * (if q F / 2 ≤ marg F a b then 1 else 0 : ℝ) ≤ marg F a b := by
    intro a b; split_ifs with hh
    · simpa using hh
    · simpa using marg_nonneg F a b
  have k' : ∀ a b c, q F / 2 * (ind F a b c * if q F / 2 ≤ marg F a b then 1 else 0 : ℝ) ≤
      marg F a b := by
    intro a b c
    refine le_trans ?_ (k a b)
    gcongr
    exact mul_le_of_le_one_left (g0 a b) (hi1 a b c)
  have e : (q F / 2) ^ 2 * (gtrunc F x y z * gtrunc F u v z * gtrunc F x v z * gtrunc F u y z) =
      (ind F x y z * (if q F / 2 ≤ marg F x y then 1 else 0)) *
      (ind F u v z * (if q F / 2 ≤ marg F u v then 1 else 0)) *
      (q F / 2 * (ind F x v z * if q F / 2 ≤ marg F x v then 1 else 0)) *
      (q F / 2 * (ind F u y z * if q F / 2 ≤ marg F u y then 1 else 0)) := by
    unfold gtrunc; ring
  rw [e]
  exact mul4_le (mul_nonneg (hi _ _ _) (g0 _ _)) (mul_nonneg (hi _ _ _) (g0 _ _))
    (mul_nonneg hq (mul_nonneg (hi _ _ _) (g0 _ _))) (mul_nonneg hq (mul_nonneg (hi _ _ _) (g0 _ _)))
    (mul_le_of_le_one_right (hi _ _ _) (g1 _ _)) (mul_le_of_le_one_right (hi _ _ _) (g1 _ _))
    (k' _ _ _) (k' _ _ _)

lemma ex_gtrunc_ge (F : Set (X × Y × Z)) [Nonempty X] [Nonempty Y] [Nonempty Z] :
    q F / 2 ≤ ex (fun x : X => ex (fun y : Y => ex (fun z : Z => gtrunc F x y z))) := by
  have e : ∀ x y, ex (fun z : Z => gtrunc F x y z) =
      marg F x y - marg F x y * (if q F / 2 ≤ marg F x y then 0 else 1) := by
    intro x y
    unfold gtrunc
    rw [ex_mul_right]
    unfold marg
    split_ifs <;> ring
  simp only [e, ex_sub]
  rw [← q_eq_marg]
  have hb : ∀ x y, marg F x y * (if q F / 2 ≤ marg F x y then 0 else 1) ≤ q F / 2 := by
    intro x y
    split_ifs with hh
    · have := q_nonneg F; simp; linarith
    · push Not at hh; simpa using hh.le
  have : ex (fun x : X => ex (fun y : Y =>
      marg F x y * (if q F / 2 ≤ marg F x y then 0 else 1))) ≤ q F / 2 :=
    ex_le_const fun x => ex_le_const fun y => hb x y
  linarith

/-- `h(F) ≥ (q(F)/2)^6`. -/
lemma h_ge_half (F : Set (X × Y × Z)) : (q F / 2) ^ 6 ≤ h F := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have : q F = 0 := by simp [q, ex, Fintype.card_eq_zero]
    rw [this]; simpa using h_nonneg F
  rcases isEmpty_or_nonempty Y with hY | hY
  · have : q F = 0 := by simp [q, ex, Fintype.card_eq_zero]
    rw [this]; simpa using h_nonneg F
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · have : q F = 0 := by simp [q, ex, Fintype.card_eq_zero]
    rw [this]; simpa using h_nonneg F
  set G := gtrunc F
  have step1 : (q F / 2) ^ 2 * ex (fun x : X => ex (fun u : X => ex (fun y : Y =>
      ex (fun v : Y => ex (fun z : Z => G x y z * G u v z * G x v z * G u y z))))) ≤ h F := by
    rw [h_eq_marg]
    simp only [← ex_mul_left]
    exact ex_mono fun x => ex_mono fun u => ex_mono fun y => ex_mono fun v => ex_mono fun z =>
      trunc_le F x u y v z
  -- move the symbol average outside
  have swap : ex (fun x : X => ex (fun u : X => ex (fun y : Y =>
      ex (fun v : Y => ex (fun z : Z => G x y z * G u v z * G x v z * G u y z))))) =
      ex (fun z : Z => ex (fun x : X => ex (fun u : X => ex (fun y : Y =>
      ex (fun v : Y => G x y z * G u v z * G x v z * G u y z))))) := by
    have s1 : ∀ x u y, ex (fun v : Y => ex (fun z : Z => G x y z * G u v z * G x v z * G u y z)) =
        ex (fun z : Z => ex (fun v : Y => G x y z * G u v z * G x v z * G u y z)) :=
      fun x u y => ex_comm _
    simp only [s1]
    have s2 : ∀ x u, ex (fun y : Y => ex (fun z : Z => ex (fun v : Y =>
        G x y z * G u v z * G x v z * G u y z))) = ex (fun z : Z => ex (fun y : Y =>
        ex (fun v : Y => G x y z * G u v z * G x v z * G u y z))) := fun x u => ex_comm _
    simp only [s2]
    have s3 : ∀ x, ex (fun u : X => ex (fun z : Z => ex (fun y : Y => ex (fun v : Y =>
        G x y z * G u v z * G x v z * G u y z)))) = ex (fun z : Z => ex (fun u : X =>
        ex (fun y : Y => ex (fun v : Y => G x y z * G u v z * G x v z * G u y z)))) :=
      fun x => ex_comm _
    simp only [s3]
    exact ex_comm _
  have step2 : ex (fun z : Z => (ex (fun p : X × Y => G p.1 p.2 z)) ^ 4) ≤
      ex (fun z : Z => ex (fun x : X => ex (fun u : X => ex (fun y : Y =>
      ex (fun v : Y => G x y z * G u v z * G x v z * G u y z))))) :=
    ex_mono fun z => four_cycle (fun x y => G x y z)
  have step3 : (ex (fun z : Z => ex (fun p : X × Y => G p.1 p.2 z))) ^ 4 ≤
      ex (fun z : Z => (ex (fun p : X × Y => G p.1 p.2 z)) ^ 4) := pow_four_ex_le _
  have step4 : q F / 2 ≤ ex (fun z : Z => ex (fun p : X × Y => G p.1 p.2 z)) := by
    have := ex_gtrunc_ge F
    have e : ex (fun z : Z => ex (fun p : X × Y => G p.1 p.2 z)) =
        ex (fun x : X => ex (fun y : Y => ex (fun z : Z => G x y z))) := by
      simp only [ex_prod (Ω := X)]
      rw [ex_comm]
      refine ex_congr fun x => ?_
      rw [ex_comm]
    rw [e]; exact this
  have hq := q_nonneg F
  calc (q F / 2) ^ 6 = (q F / 2) ^ 2 * (q F / 2) ^ 4 := by ring
    _ ≤ (q F / 2) ^ 2 * (ex (fun z : Z => ex (fun p : X × Y => G p.1 p.2 z))) ^ 4 := by
        gcongr
    _ ≤ (q F / 2) ^ 2 * ex (fun x : X => ex (fun u : X => ex (fun y : Y =>
      ex (fun v : Y => ex (fun z : Z => G x y z * G u v z * G x v z * G u y z))))) := by
        rw [swap]; gcongr; exact step3.trans step2
    _ ≤ h F := step1

/-- **The sixth-power inequality** `h(F) ≥ q(F)^6`, for every template. -/
theorem q_pow_six_le_h (F : Set (X × Y × Z)) : q F ^ 6 ≤ h F := by
  have hq := q_nonneg F
  have hh := h_nonneg F
  rcases hq.eq_or_lt with h0 | hpos
  · rw [← h0]; simpa using hh
  by_contra hlt
  push Not at hlt
  set r := h F / q F ^ 6 with hr
  have hq6 : 0 < q F ^ 6 := by positivity
  have hr0 : 0 ≤ r := div_nonneg hh hq6.le
  have hr1 : r < 1 := (div_lt_one hq6).2 hlt
  have key : ∀ k : ℕ, (1 : ℝ) / 64 ≤ r ^ k := by
    intro k
    have h1 := h_ge_half (tpow F k)
    rw [q_tpow, h_tpow] at h1
    rw [hr, div_pow, le_div_iff₀ (by positivity)]
    calc 1 / 64 * (q F ^ 6) ^ k = (q F ^ k / 2) ^ 6 := by ring
      _ ≤ h F ^ k := h1
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 64 by norm_num))
  obtain ⟨k, hk⟩ := hev.exists
  linarith [key k]

lemma h_pos (F : Set (X × Y × Z)) (hq : 0 < q F) : 0 < h F :=
  lt_of_lt_of_le (by positivity) (q_pow_six_le_h F)

/-- For `0 < q < 1`: `log h / log q ≤ 6`. -/
lemma ratio_le_six (F : Set (X × Y × Z)) (hq : 0 < q F) (hq1 : q F < 1) :
    Real.log (h F) / Real.log (q F) ≤ 6 := by
  have hl : Real.log (q F) < 0 := Real.log_neg hq hq1
  rw [div_le_iff_of_neg hl]
  have := Real.log_le_log (by positivity) (q_pow_six_le_h F)
  rw [Real.log_pow] at this
  push_cast at this
  linarith

end Sixth

lemma ratios_bddAbove : BddAbove ratios := by
  refine ⟨6, ?_⟩
  rintro r ⟨X, Y, Z, _, _, _, F, hq, hq1, rfl⟩
  exact ratio_le_six F hq hq1

/-- A template with `0 < q < 1`: one triple out of eight. -/
lemma ratios_nonempty : ratios.Nonempty := by
  refine ⟨_, Fin 2, Fin 2, Fin 2, inferInstance, inferInstance, inferInstance,
    {((0 : Fin 2), (0 : Fin 2), (0 : Fin 2))}, ?_, ?_, rfl⟩
  all_goals
    simp only [q, ex, ind]
    simp [Set.indicator]
  norm_num

/-- `σ ≤ 6`. -/
theorem sigma_le_six : sigma ≤ 6 := by
  refine csSup_le ratios_nonempty ?_
  rintro r ⟨X, Y, Z, _, _, _, F, hq, hq1, rfl⟩
  exact ratio_le_six F hq hq1

/-- `P_n ≤ (24/n)^{1/5}`, from the sixth-power inequality (`LATIN-PROFILE.md`, Section 3). -/
theorem Pn_le (n : ℕ) (hn : 0 < n) : Pn n ≤ (24 / n : ℝ) ^ ((1 : ℝ) / 5) := by
  obtain ⟨F, hF, he⟩ := Pn_mem n
  rw [he]
  have hq := q_nonneg F
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases hq.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  have h6 := q_pow_six_le_h F
  have h5 : q F ^ 5 ≤ 24 / n := by
    rw [le_div_iff₀ hn']
    have : (n : ℝ) * q F ^ 6 ≤ 24 * q F := (mul_le_mul_of_nonneg_left h6 hn'.le).trans hF
    nlinarith
  have := Real.rpow_le_rpow (by positivity) h5 (show (0 : ℝ) ≤ 1 / 5 by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq] at this
  norm_num at this
  exact this

end Erdos810TypicalLatin
