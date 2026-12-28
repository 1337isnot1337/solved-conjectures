import Conjectures.ErdosStretchedExponentialFrequencies.Blocks
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The limit against smooth weights

A fixed number of long blocks separated by short gaps gives the Gaussian factor in the limit. The
frequencies need only the tail gap property and a bound on the number of signed four-term relations.
-/

open Finset Filter Topology MeasureTheory

namespace ErdosStretchedExponentialFrequencies

lemma integral_abs_le (f : ℝ → ℝ) (hf : Continuous f) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x in (0 : ℝ)..1, |f x| ≤ (ρ + (∫ x in (0 : ℝ)..1, f x ^ 2) / ρ) / 2 := by
  have h1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ ρ / 2 + 1 / (2 * ρ) * f x ^ 2 := by
    intro x _
    have e : ρ / 2 + 1 / (2 * ρ) * f x ^ 2 - |f x| = (|f x| - ρ) ^ 2 / (2 * ρ) := by
      rw [← sq_abs (f x)]; field_simp; ring
    have : 0 ≤ (|f x| - ρ) ^ 2 / (2 * ρ) := by positivity
    linarith
  have h2 : ∫ x in (0 : ℝ)..1, |f x| ≤ ∫ x in (0 : ℝ)..1, (ρ / 2 + 1 / (2 * ρ) * f x ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) h1
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul] at h2
  refine h2.trans (le_of_eq ?_)
  simp only [sub_zero, one_smul]
  field_simp

lemma integral_abs_cube_le (f : ℝ → ℝ) (hf : Continuous f) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x in (0 : ℝ)..1, |f x| ^ 3 ≤
      (ρ * (∫ x in (0 : ℝ)..1, f x ^ 2) + (∫ x in (0 : ℝ)..1, f x ^ 4) / ρ) / 2 := by
  have h1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ^ 3 ≤ ρ / 2 * f x ^ 2 + 1 / (2 * ρ) * f x ^ 4 := by
    intro x _
    have e : ρ / 2 * f x ^ 2 + 1 / (2 * ρ) * f x ^ 4 - |f x| ^ 3 =
        |f x| ^ 2 * (|f x| - ρ) ^ 2 / (2 * ρ) := by
      rw [show f x ^ 4 = (f x ^ 2) ^ 2 by ring, ← sq_abs (f x)]; field_simp; ring
    have : 0 ≤ |f x| ^ 2 * (|f x| - ρ) ^ 2 / (2 * ρ) := by positivity
    linarith
  have h2 : ∫ x in (0 : ℝ)..1, |f x| ^ 3 ≤ ∫ x in (0 : ℝ)..1, (ρ / 2 * f x ^ 2 + 1 / (2 * ρ) * f x ^ 4) :=
    intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) h1
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h2
  refine h2.trans (le_of_eq ?_)
  field_simp

/-- Changing the frequency set changes the weighted integral by at most the uniform size of the
omitted terms. -/
lemma wexp_drop {h : ℝ → ℝ} (hh : Continuous h) {H : ℝ}
    (hH : ∀ x ∈ Set.Icc (0 : ℝ) 1, |h x| ≤ H) (t : ℝ) (m : ℕ → ℤ) (θ : ℕ → ℝ) {I J : Finset ℕ}
    (hIJ : I ⊆ J) :
    ‖(∫ x in (0 : ℝ)..1, wexp h t m θ J x) - ∫ x in (0 : ℝ)..1, wexp h t m θ I x‖ ≤
      H * |t| * (J \ I).card := by
  classical
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0 (by simp))
  rw [← intervalIntegral.integral_sub ((wexp_continuous hh t m θ J).intervalIntegrable _ _)
    ((wexp_continuous hh t m θ I).intervalIntegrable _ _)]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun x => wexp h t m θ J x - wexp h t m θ I x) (C := H * |t| * (J \ I).card)
    (fun x hx => by
      rw [Set.uIoc_of_le zero_le_one] at hx
      have e1 : trig m θ J x = trig m θ I x + trig m θ (J \ I) x := by
        rw [← trig_union m θ disjoint_sdiff, union_sdiff_of_subset hIJ]
      have e2 : wexp h t m θ J x - wexp h t m θ I x = wexp h t m θ I x *
          (Complex.exp (Complex.I * ((t * trig m θ (J \ I) x : ℝ) : ℂ)) - 1) := by
        simp only [wexp]
        rw [e1, mul_sub, mul_one, mul_assoc, ← Complex.exp_add]
        congr 3
        push_cast
        ring
      have e3 : |trig m θ (J \ I) x| ≤ (J \ I).card := by
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1
          fun k _ => Real.abs_cos_le_one _).trans ?_)
        simp
      rw [e2, norm_mul, norm_wexp, mul_assoc]
      refine mul_le_mul (hH x (Set.Ioc_subset_Icc_self hx))
        (Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_) (norm_nonneg _) hH0
      rw [Real.norm_eq_abs, abs_mul]
      gcongr)
  simpa using h1

/-- Iterating an approximate multiplication by a factor in `[0, 1]`. -/
lemma iterate_factor (Φ : ℕ → ℂ) {κ e : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (J : ℕ)
    (h : ∀ j < J, ‖Φ (j + 1) - (κ : ℂ) * Φ j‖ ≤ e) :
    ‖Φ J - (κ : ℂ) ^ J * Φ 0‖ ≤ J * e := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h1 := ih fun j hj => h j (by omega)
    have h2 := h J (by omega)
    have e1 : Φ (J + 1) - (κ : ℂ) ^ (J + 1) * Φ 0 =
        (Φ (J + 1) - κ * Φ J) + κ * (Φ J - (κ : ℂ) ^ J * Φ 0) := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ0]
    have h3 : κ * ‖Φ J - (κ : ℂ) ^ J * Φ 0‖ ≤ 1 * (J * e) :=
      mul_le_mul hκ1 h1 (norm_nonneg _) zero_le_one
    push_cast
    linarith

section core

variable {α c₀ : ℝ} {k₀ : ℕ} {m : ℕ → ℤ}

/-- The length of the gaps between blocks. -/
noncomputable def gapLen (b : ℝ) (N : ℕ) : ℕ := ⌈(N : ℝ) ^ (1 - b / 2)⌉₊

/-- The length of a block together with its gap. -/
def blockLen (k₀ J N : ℕ) : ℕ := (N + 1 - k₀) / J

/-- The contributions of one gap `G` and of the cubic Taylor remainder of one block `R`, bounded
through the second and fourth moments. -/
lemma block_moments (h : TailGap α c₀ k₀ m) (θ : ℕ → ℝ) {K β : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ N : ℕ, 1 ≤ N → ∀ I : Finset ℕ, (∀ k ∈ I, k₀ ≤ k ∧ k ≤ N) →
      ((relSet 4 m I).card : ℝ) ≤ K * (N : ℝ) ^ (2 - β) + 384 * (I.card : ℝ) ^ 2)
    {J N g : ℕ} (hJ : 1 ≤ J) (hN : 1 ≤ N) (hg : 1 ≤ g) {G R : Finset ℕ}
    (hG : ∀ k ∈ G, k₀ ≤ k) (hGg : G.card ≤ g) (hR : ∀ k ∈ R, k₀ ≤ k ∧ k ≤ N)
    (hRc : (R.card : ℝ) ≤ N / J) (l : ℝ) :
    |l * √(2 / N)| * (∫ x in (0 : ℝ)..1, |trig m θ G x|) ≤ |l| * √(2 * (g / N)) ∧
    |l * √(2 / N)| ^ 3 * (∫ x in (0 : ℝ)..1, |trig m θ R x| ^ 3) ≤
      |l| ^ 3 * (52 / √J + 4 * K * √J * J * (N : ℝ) ^ (-β)) / J := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hs : 0 ≤ √(2 / (N : ℝ)) := Real.sqrt_nonneg _
  constructor
  · have h1 := integral_abs_le _ (trig_continuous m θ G) (Real.sqrt_pos.2 hg0)
    have h2 := second_moment h θ G hG
    have h3 : (G.card : ℝ) ≤ g := by exact_mod_cast hGg
    have h4 : ∫ x in (0 : ℝ)..1, |trig m θ G x| ≤ √g := by
      refine h1.trans ?_
      have h5 : (∫ x in (0 : ℝ)..1, trig m θ G x ^ 2) / √g ≤ √g := by
        rw [div_le_iff₀ (Real.sqrt_pos.2 hg0), Real.mul_self_sqrt hg0.le]
        linarith
      linarith
    rw [abs_mul, abs_of_nonneg hs, mul_assoc]
    have e : √(2 * ((g : ℝ) / N)) = √(2 / N) * √g := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    rw [e]
    gcongr
  · set r := √(N / J : ℝ) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hr2 : r * r = N / J := Real.mul_self_sqrt (by positivity)
    have h1 := integral_abs_cube_le _ (trig_continuous m θ R) hr0
    have h2 := second_moment h θ R fun k hk => (hR k hk).1
    have h3 := (moment_le 4 m θ R).trans (div_le_div_of_nonneg_right (hK N hN R hR) (by norm_num))
    have h4 : (R.card : ℝ) ^ 2 ≤ (N / J) ^ 2 := by gcongr
    have h5 : ∫ x in (0 : ℝ)..1, |trig m θ R x| ^ 3 ≤
        13 * (r * (N / J)) + K * (N : ℝ) ^ (2 - β) / r := by
      refine h1.trans ?_
      have a1 : r * (∫ x in (0 : ℝ)..1, trig m θ R x ^ 2) ≤ r * ((N / J) / 2) := by
        gcongr; linarith
      have a2 : (∫ x in (0 : ℝ)..1, trig m θ R x ^ 4) / r ≤
          (K * (N : ℝ) ^ (2 - β) / 16 + 24 * (N / J) ^ 2) / r := by
        gcongr
        refine h3.trans ?_
        norm_num
        linarith
      have a3 : (K * (N : ℝ) ^ (2 - β) / 16 + 24 * (N / J) ^ 2) / r =
          K * (N : ℝ) ^ (2 - β) / r / 16 + 24 * (r * (N / J)) := by
        rw [← hr2]; field_simp
      rw [a3] at a2
      have a4 : 0 ≤ K * (N : ℝ) ^ (2 - β) / r := by positivity
      have a5 : 0 ≤ r * (N / J : ℝ) := by positivity
      linarith
    set s := √(2 / (N : ℝ)) with hsdef
    have hs2 : s * s = 2 / N := Real.mul_self_sqrt (by positivity)
    have hsr : s * r = √2 / √J := by
      rw [hsdef, hr, ← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by norm_num)]
      congr 1; field_simp
    have h2sq : √2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hsJ : 0 < √(J : ℝ) := Real.sqrt_pos.2 hJ0
    have hsJ2 : √(J : ℝ) * √J = J := Real.mul_self_sqrt hJ0.le
    rw [abs_mul, abs_of_nonneg hs, mul_pow, mul_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have b1 : s ^ 3 * (13 * (r * (N / J))) = 26 * (√2 / √J) / J := by
      rw [← hsr, show s ^ 3 = s * s * s by ring, hs2]; field_simp; ring
    have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
    have b2 : s ^ 3 * (K * (N : ℝ) ^ (2 - β) / r) = K * (N : ℝ) ^ (-β) * (2 * √2 * √J) := by
      have e1 : (N : ℝ) ^ (2 - β) = N ^ 2 * (N : ℝ) ^ (-β) := by
        rw [sub_eq_add_neg, Real.rpow_add hN0]; norm_cast
      have e2 : r = √2 / √J / s := by rw [← hsr]; field_simp
      have hs4 : s ^ 4 * N ^ 2 = 4 := by
        rw [show s ^ 4 = (s * s) * (s * s) by ring, hs2]; field_simp; norm_num
      have h22 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
      have h20 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
      rw [e1, e2]
      calc s ^ 3 * (K * (N ^ 2 * (N : ℝ) ^ (-β)) / (√2 / √J / s))
          = (s ^ 4 * N ^ 2) * (K * (N : ℝ) ^ (-β) * √J) / √2 := by field_simp
        _ = _ := by
            rw [hs4, div_eq_iff h20.ne']
            linear_combination (-2 * (K * (N : ℝ) ^ (-β) * √J)) * h22
    calc _ ≤ s ^ 3 * (13 * (r * (N / J)) + K * (N : ℝ) ^ (2 - β) / r) := by gcongr
      _ = 26 * (√2 / √J) / J + K * (N : ℝ) ^ (-β) * (2 * √2 * √J) := by rw [mul_add, b1, b2]
      _ ≤ 26 * (2 / √J) / J + K * (N : ℝ) ^ (-β) * (2 * √2 * √J) := by gcongr
      _ ≤ 26 * (2 / √J) / J + K * (N : ℝ) ^ (-β) * (2 * 2 * √J) := by gcongr
      _ = _ := by field_simp; ring

/-- The bound for the distance to the Gaussian factor when `J` blocks are used. -/
noncomputable def errBound (H l K β b : ℝ) (k₀ J N : ℕ) : ℝ :=
  H * |l * √(2 / N)| * (k₀ + J) +
    J * (H * (|l| * √(2 * (gapLen b N / N))) +
      4 * H * (|l| ^ 3 * (52 / √J + 4 * K * √J * J * (N : ℝ) ^ (-β)) / J) +
      (2 * |l| + 4 * l ^ 2) * ((3 * H + 14 * H * |l|) / N)) +
    H * |(1 - l ^ 2 * (blockLen k₀ J N - gapLen b N) / (2 * N)) ^ J - Real.exp (-l ^ 2 / 2)|

/-- The characteristic function bound for a fixed number `J` of blocks and large `N`. -/
lemma char_bound (h : TailGap α c₀ k₀ m) (hα : 0 < α) (hc₀ : 0 < c₀) (hk₀ : 1 ≤ k₀) (θ : ℕ → ℝ)
    {K β : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ N : ℕ, 1 ≤ N → ∀ I : Finset ℕ, (∀ k ∈ I, k₀ ≤ k ∧ k ≤ N) →
      ((relSet 4 m I).card : ℝ) ≤ K * (N : ℝ) ^ (2 - β) + 384 * (I.card : ℝ) ^ 2)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {H : ℝ} (hH : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ H)
    (hH1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv f x| ≤ H) (l : ℝ) {J N : ℕ} (hJ : 1 ≤ J)
    (hlJ : l ^ 2 ≤ 2 * J) (hN : k₀ ≤ N) (hNc : 1 / c₀ ≤ N)
    (hgap : 6 * Real.log N ≤ c₀ * (N : ℝ) ^ (min α 1 / 2))
    (hgq : gapLen (min α 1) N ≤ blockLen k₀ J N) :
    ‖(∫ x in (0 : ℝ)..1, wexp f (l * √(2 / N)) m θ (Icc 1 N) x) -
      Real.exp (-l ^ 2 / 2) * ∫ x in (0 : ℝ)..1, (f x : ℂ)‖ ≤
        errBound H l K β (min α 1) k₀ J N := by
  classical
  set b := min α 1 with hb
  set g := gapLen b N with hgdef
  set q := blockLen k₀ J N with hqdef
  set t := l * √(2 / (N : ℝ)) with ht
  have hN1 : 1 ≤ N := hk₀.trans hN
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0 (by simp))
  have hg1 : 1 ≤ g := Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos hN0 _)
  have hJq : J * q ≤ N + 1 - k₀ := Nat.mul_div_le _ _
  have hJq' : N + 1 - k₀ < J * q + J := by
    have := Nat.lt_mul_div_succ (N + 1 - k₀) (show 0 < J by omega)
    rw [Nat.mul_add, mul_one] at this
    exact this
  have hqN : (q : ℝ) ≤ N / J := by
    rw [le_div_iff₀ hJ0]
    have : q * J ≤ N := by rw [mul_comm]; omega
    exact_mod_cast this
  have ht2 : t ^ 2 = 2 * l ^ 2 / N := by
    rw [ht, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have htl : |t| ≤ 2 * |l| := by
    rw [ht, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg l)
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ hN0]
    linarith
  let a : ℕ → ℕ := fun j => k₀ + j * q
  let Φ : ℕ → ℂ := fun j => ∫ x in (0 : ℝ)..1, wexp f t m θ (Ico k₀ (a j)) x
  set κ : ℝ := 1 - l ^ 2 * (q - g) / (2 * N) with hκ
  have hgq' : (g : ℝ) ≤ q := by exact_mod_cast hgq
  have hκ1 : κ ≤ 1 := by
    have : 0 ≤ l ^ 2 * ((q : ℝ) - g) / (2 * N) :=
      div_nonneg (mul_nonneg (sq_nonneg l) (by linarith)) (by positivity)
    linarith
  have hκ0 : 0 ≤ κ := by
    have h1 : l ^ 2 * ((q : ℝ) - g) ≤ 2 * J * (N / J) :=
      mul_le_mul hlJ (by linarith [Nat.cast_nonneg (α := ℝ) g]) (by linarith) (by positivity)
    have h2 : 2 * J * ((N : ℝ) / J) = 2 * N := by field_simp
    have : l ^ 2 * ((q : ℝ) - g) / (2 * N) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  set e := H * (|l| * √(2 * (g / N))) +
      4 * H * (|l| ^ 3 * (52 / √J + 4 * K * √J * J * (N : ℝ) ^ (-β)) / J) +
      (2 * |l| + 4 * l ^ 2) * ((3 * H + 14 * H * |l|) / N) with he
  have hstep : ∀ j < J, ‖Φ (j + 1) - (κ : ℂ) * Φ j‖ ≤ e := by
    intro j hj
    have haj : a j + q ≤ N + 1 := by
      have : (j + 1) * q ≤ J * q := Nat.mul_le_mul_right q hj
      have : (j + 1) * q = j * q + q := by ring
      simp only [a]; omega
    have hka : k₀ ≤ a j := Nat.le_add_right _ _
    set P := Ico k₀ (a j)
    set G := Ico (a j) (a j + g)
    set R := Ico (a j + g) (a j + q)
    have hunion : Ico k₀ (a (j + 1)) = P ∪ G ∪ R := by
      have e1 : a (j + 1) = a j + q := by simp only [a]; ring
      rw [e1, Ico_union_Ico_eq_Ico hka (Nat.le_add_right _ _),
        Ico_union_Ico_eq_Ico (hka.trans (Nat.le_add_right _ _)) (by omega)]
    have hRmem : ∀ k ∈ R, a j + g ≤ k ∧ k ≤ N := fun k hk => by
      have := mem_Ico.1 hk; omega
    have hRcard : (R.card : ℝ) = q - g := by
      rw [Nat.card_Ico, Nat.add_sub_add_left, Nat.cast_sub hgq]
    have hμ1 : (1 : ℝ) ≤ m (a j) := by exact_mod_cast (h (a j) hka).1
    have hR1' : ∀ k ∈ R, (N : ℝ) ^ 6 * m (a j) ≤ m k := by
      intro k hk
      obtain ⟨k1, k2⟩ := hRmem k hk
      have g1 := h.log_gap hc₀ hk₀ hka (by omega : a j ≤ k) k2
      have g2 : (N : ℝ) ^ (1 - b / 2) ≤ (k : ℝ) - a j := by
        have g3 : (g : ℝ) ≤ (k : ℝ) - a j := by
          have : ((a j : ℕ) : ℝ) + g ≤ k := by exact_mod_cast k1
          linarith
        exact (Nat.le_ceil _).trans g3
      have g4 : (N : ℝ) ^ (b / 2) = (N : ℝ) ^ (b - 1) * (N : ℝ) ^ (1 - b / 2) := by
        rw [← Real.rpow_add hN0]; ring_nf
      have g5 : c₀ * (N : ℝ) ^ (b / 2) ≤ Real.log (m k) - Real.log (m (a j)) := by
        refine le_trans ?_ g1
        rw [g4, ← mul_assoc]
        gcongr
      have p1 := h.pos hka
      have p2 := h.pos (show k₀ ≤ k by omega)
      have g6 : Real.log ((N : ℝ) ^ 6 * m (a j)) ≤ Real.log (m k) := by
        rw [Real.log_mul (by positivity) p1.ne', Real.log_pow]
        push_cast
        linarith
      exact (Real.log_le_log_iff (by positivity) p2).1 g6
    have hR1 : ∀ k ∈ R, (N : ℝ) ^ 4 * m (a j) ≤ m k := fun k hk => by
      refine le_trans ?_ (hR1' k hk)
      gcongr; norm_num
    have hR2' : ∀ k ∈ R, ∀ i ∈ R, k < i → (N : ℝ) ^ 4 * m (a j) ≤ m i - m k := by
      intro k hk i hi hki
      have g1 := h.sub_lower hα hc₀ hk₀ (by have := (hRmem k hk).1; omega : k₀ ≤ k) hki
        (hRmem i hi).2
      refine le_trans ?_ g1
      have g2 : 1 / (N : ℝ) ^ 2 ≤ c₀ / N := by
        rw [div_le_iff₀ hc₀] at hNc
        rw [div_le_div_iff₀ (by positivity) hN0]
        nlinarith
      calc (N : ℝ) ^ 4 * m (a j) = (N : ℝ) ^ 6 * m (a j) * (1 / (N : ℝ) ^ 2) := by field_simp
        _ ≤ _ := mul_le_mul (hR1' k hk) g2 (by positivity)
              (h.pos (by have := (hRmem k hk).1; omega)).le
    have hR2 : ∀ k ∈ R, ∀ i ∈ R, k ≠ i →
        (N : ℝ) ^ 4 * m (a j) ≤ |((m k - m i : ℤ) : ℝ)| := by
      intro k hk i hi hki
      push_cast
      rcases lt_or_gt_of_ne hki with hlt | hlt
      · rw [abs_sub_comm]; exact (hR2' k hk i hi hlt).trans (le_abs_self _)
      · exact (hR2' i hi k hk hlt).trans (le_abs_self _)
    have hPG : Disjoint P G := Ico_disjoint_Ico_consecutive _ _ _
    have hPR : Disjoint (P ∪ G) R := by
      rw [Ico_union_Ico_eq_Ico hka (Nat.le_add_right _ _)]
      exact Ico_disjoint_Ico_consecutive _ _ _
    have hPn : (P.card : ℝ) ≤ N := by
      rw [Nat.card_Ico]
      exact_mod_cast (show a j - k₀ ≤ N by omega)
    have hRn : (R.card : ℝ) ≤ N := by
      rw [Nat.card_Ico]
      exact_mod_cast (show a j + q - (a j + g) ≤ N by omega)
    have hstep := block_step hf hH hH1 t m θ hPG hPR (μ := m (a j)) (Q := (N : ℝ) ^ 4) (n := N)
      hμ1 (by positivity) (fun i hi => by
        have hi' := mem_Ico.1 hi
        rw [abs_of_pos (h.pos hi'.1)]
        exact_mod_cast h.strictMonoOn.monotoneOn hi'.1 hka hi'.2.le) hPn hRn hR1 hR2
    have hmom := block_moments h θ hK0 hK hJ hN1 hg1 (G := G) (R := R)
      (fun k hk => hka.trans (mem_Ico.1 hk).1) (by rw [Nat.card_Ico]; omega)
      (fun k hk => ⟨by have := (hRmem k hk).1; omega, (hRmem k hk).2⟩)
      (by rw [hRcard]; linarith [Nat.cast_nonneg (α := ℝ) g]) l
    have hκt : (1 - t ^ 2 * R.card / 4 : ℝ) = κ := by
      rw [ht2, hRcard, hκ]; field_simp; ring
    rw [hκt] at hstep
    simp only [Φ]
    rw [hunion]
    refine hstep.trans ?_
    rw [he]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hmom.1 hH0
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hmom.2 (by positivity)
    · have d1 : |t| * N + t ^ 2 * (N : ℝ) ^ 2 ≤ (2 * |l| + 4 * l ^ 2) * N ^ 2 := by
        have e1 : t ^ 2 * (N : ℝ) ^ 2 = 2 * l ^ 2 * N := by rw [ht2]; field_simp
        have e2 : (N : ℝ) ≤ N ^ 2 := by nlinarith
        rw [e1]
        have e3 : |t| * N ≤ 2 * |l| * N ^ 2 := by gcongr
        have e4 : 2 * l ^ 2 * N ≤ 4 * l ^ 2 * (N : ℝ) ^ 2 := by gcongr; norm_num
        linarith
      have d2 : 3 * H + H * (|t| * (N * (2 * Real.pi))) ≤ (3 * H + 14 * H * |l|) * N := by
        have hpi : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
        have e1 : H * (|t| * (N * (2 * Real.pi))) ≤ H * (2 * |l| * (N * 7)) := by gcongr
        have e2 : 3 * H ≤ 3 * H * N := le_mul_of_one_le_right (by positivity) hN1'
        linarith
      calc _ ≤ (2 * |l| + 4 * l ^ 2) * N ^ 2 * ((3 * H + 14 * H * |l|) * N / (N : ℝ) ^ 4) := by
            gcongr
        _ = _ := by field_simp
  have hiter := iterate_factor Φ hκ0 hκ1 J hstep
  have hΦ0 : Φ 0 = ∫ x in (0 : ℝ)..1, (f x : ℂ) := by
    simp only [Φ, a, zero_mul, add_zero, Ico_self]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [wexp, trig]
  rw [hΦ0] at hiter
  have hdrop : ‖(∫ x in (0 : ℝ)..1, wexp f t m θ (Icc 1 N) x) - Φ J‖ ≤ H * |t| * (k₀ + J) := by
    have hsub : Ico k₀ (a J) ⊆ Icc 1 N := by
      intro k hk
      have := mem_Ico.1 hk
      simp only [a] at this
      exact mem_Icc.2 ⟨by omega, by omega⟩
    refine (wexp_drop hf.continuous hH t m θ hsub).trans ?_
    have hc : (Icc 1 N \ Ico k₀ (a J)).card ≤ k₀ + J := by
      rw [card_sdiff_of_subset hsub, Nat.card_Icc, Nat.card_Ico]
      simp only [a]
      omega
    have : ((Icc 1 N \ Ico k₀ (a J)).card : ℝ) ≤ k₀ + J := by exact_mod_cast hc
    gcongr
  have hI : ‖∫ x in (0 : ℝ)..1, (f x : ℂ)‖ ≤ H := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun x => (f x : ℂ)) (C := H) (fun x hx => by
        rw [Set.uIoc_of_le zero_le_one] at hx
        rw [Complex.norm_real]
        exact hH x (Set.Ioc_subset_Icc_self hx))
    simpa using this
  have hfac : ‖((κ : ℂ) ^ J - Real.exp (-l ^ 2 / 2)) * ∫ x in (0 : ℝ)..1, (f x : ℂ)‖ ≤
      H * |κ ^ J - Real.exp (-l ^ 2 / 2)| := by
    rw [norm_mul, mul_comm]
    have e1 : ((κ : ℂ) ^ J - Real.exp (-l ^ 2 / 2)) = ((κ ^ J - Real.exp (-l ^ 2 / 2) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [e1, Complex.norm_real, Real.norm_eq_abs]
    gcongr
  have hsum := norm_add_le_of_le (norm_add_le_of_le hdrop hiter) hfac
  refine le_trans (le_of_eq ?_) hsum
  congr 1
  ring

/-- **Limit against smooth weights.** For tail frequencies whose fourth-order relations are bounded
as in `hK` and a continuously differentiable weight `f`, the integral over `[0, 1]` of `f` times the
exponential of `i l` times the normalized sum tends to `exp (-l ^ 2 / 2)` times the integral of
`f`. -/
theorem smooth_limit (h : TailGap α c₀ k₀ m) (hα : 0 < α) (hc₀ : 0 < c₀) (hk₀ : 1 ≤ k₀)
    (θ : ℕ → ℝ) {K β : ℝ} (hK0 : 0 ≤ K) (hβ : 0 < β)
    (hK : ∀ N : ℕ, 1 ≤ N → ∀ I : Finset ℕ, (∀ k ∈ I, k₀ ≤ k ∧ k ≤ N) →
      ((relSet 4 m I).card : ℝ) ≤ K * (N : ℝ) ^ (2 - β) + 384 * (I.card : ℝ) ^ 2)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (l : ℝ) :
    Tendsto (fun N : ℕ => ∫ x in (0 : ℝ)..1, wexp f (l * √(2 / N)) m θ (Icc 1 N) x) atTop
      (𝓝 (Real.exp (-l ^ 2 / 2) * ∫ x in (0 : ℝ)..1, (f x : ℂ))) := by
  set b := min α 1 with hb
  have hb0 : 0 < b := lt_min hα one_pos
  have hb1 : b ≤ 1 := min_le_right _ _
  obtain ⟨H, hH, hH1⟩ : ∃ H, (∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ H) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv f x| ≤ H := by
    obtain ⟨H1, h1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    obtain ⟨H2, h2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hf.continuous_deriv (by simp)).continuousOn
    exact ⟨max H1 H2, fun x hx => (h1 x hx).trans (le_max_left _ _),
      fun x hx => (h2 x hx).trans (le_max_right _ _)⟩
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hcast
  -- relative lengths of gaps and blocks
  have hgN : Tendsto (fun N : ℕ => (gapLen b N : ℝ) / N) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(b / 2)) + (N : ℝ)⁻¹) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (by positivity : 0 < b / 2)).comp hcast).add hinv
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ h1
    filter_upwards [hcast.eventually_gt_atTop 0] with N hN
    have h2 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hN.le (1 - b / 2))).le
    have h3 : (N : ℝ) ^ (1 - b / 2) = N * (N : ℝ) ^ (-(b / 2)) := by
      rw [sub_eq_add_neg, Real.rpow_add hN, Real.rpow_one]
    rw [div_le_iff₀ hN]
    calc (gapLen b N : ℝ) ≤ (N : ℝ) ^ (1 - b / 2) + 1 := h2
      _ = _ := by rw [h3]; field_simp
  have hqN : ∀ J : ℕ, 1 ≤ J →
      Tendsto (fun N : ℕ => (blockLen k₀ J N : ℝ) / N) atTop (𝓝 (1 / J)) := by
    intro J hJ
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
    have hlow : Tendsto (fun N : ℕ => 1 / (J : ℝ) - (k₀ + J) * (N : ℝ)⁻¹) atTop
        (𝓝 (1 / J)) := by
      simpa using (hinv.const_mul ((k₀ : ℝ) + J)).const_sub (1 / (J : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop k₀, hcast.eventually_gt_atTop 0] with N hN hN0
      have h1 := Nat.lt_mul_div_succ (N + 1 - k₀) (show 0 < J by omega)
      have h2 : N ≤ J * blockLen k₀ J N + (k₀ + J) := by
        rw [Nat.mul_add, mul_one] at h1
        simp only [blockLen]
        omega
      have h3 : (N : ℝ) ≤ J * blockLen k₀ J N + (k₀ + J) := by exact_mod_cast h2
      have hkJ : (0 : ℝ) ≤ k₀ + J := by positivity
      have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
      rw [le_div_iff₀ hN0, sub_mul, mul_assoc, inv_mul_cancel₀ hN0.ne', mul_one,
        div_mul_eq_mul_div, one_mul, sub_le_iff_le_add, div_le_iff₀ hJ0]
      nlinarith
    · filter_upwards [hcast.eventually_gt_atTop 0, eventually_ge_atTop 1] with N hN0 hN1
      have h1 : blockLen k₀ J N * J ≤ N + 1 - k₀ := Nat.div_mul_le_self _ _
      have h2 : blockLen k₀ J N * J ≤ N := by omega
      have h3 : (blockLen k₀ J N : ℝ) * J ≤ N := by exact_mod_cast h2
      rw [div_le_div_iff₀ hN0 hJ0]
      linarith
  -- the error for a fixed number of blocks
  let F : ℕ → ℝ := fun J => 208 * H * |l| ^ 3 / √J +
    H * |(1 + (-l ^ 2 / 2) / J) ^ J - Real.exp (-l ^ 2 / 2)|
  have hlimN : ∀ J : ℕ, 1 ≤ J →
      Tendsto (fun N : ℕ => errBound H l K β b k₀ J N) atTop (𝓝 (F J)) := by
    intro J hJ
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
    have a1 : Tendsto (fun N : ℕ => |l * √(2 / (N : ℝ))|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => 2 / (N : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hinv.const_mul 2
      have h2 := ((Real.continuous_sqrt.tendsto 0).comp h1).const_mul l
      simpa using h2.abs
    have a2 : Tendsto (fun N : ℕ => √(2 * ((gapLen b N : ℝ) / N))) atTop (𝓝 0) := by
      have h1 := hgN.const_mul 2
      rw [mul_zero] at h1
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
      rwa [Real.sqrt_zero] at h2
    have a3 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-β)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hβ).comp hcast
    have a4 : Tendsto (fun N : ℕ => (3 * H + 14 * H * |l|) / (N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv.const_mul (3 * H + 14 * H * |l|)
    have a5 : Tendsto (fun N : ℕ => (1 - l ^ 2 * ((blockLen k₀ J N : ℝ) - gapLen b N) /
        (2 * N)) ^ J) atTop (𝓝 ((1 + (-l ^ 2 / 2) / J) ^ J)) := by
      have h1 := (((hqN J hJ).sub hgN).const_mul (l ^ 2 / 2)).const_sub 1
      have h2 := h1.pow J
      have e : 1 - l ^ 2 / 2 * (1 / (J : ℝ) - 0) = 1 + (-l ^ 2 / 2) / J := by ring
      rw [e] at h2
      refine h2.congr fun N => ?_
      congr 2
      ring
    have t1 := (a1.const_mul H).mul_const ((k₀ : ℝ) + J)
    have t2 := (a2.const_mul |l|).const_mul H
    have t3 := (((((a3.const_mul (4 * K * √J * J)).const_add (52 / √J)).const_mul
      (|l| ^ 3)).div_const (J : ℝ)).const_mul (4 * H))
    have t4 := a4.const_mul (2 * |l| + 4 * l ^ 2)
    have t5 := ((a5.sub_const (Real.exp (-l ^ 2 / 2))).abs).const_mul H
    have t := (t1.add (((t2.add t3).add t4).const_mul (J : ℝ))).add t5
    have e : H * 0 * ((k₀ : ℝ) + J) + J * (H * (|l| * 0) +
        4 * H * (|l| ^ 3 * (52 / √J + 4 * K * √J * J * 0) / J) + (2 * |l| + 4 * l ^ 2) * 0) +
        H * |(1 + (-l ^ 2 / 2) / J) ^ J - Real.exp (-l ^ 2 / 2)| = F J := by
      simp only [F, mul_zero, zero_mul, add_zero, zero_add]
      congr 1
      field_simp
      ring
    rw [e] at t
    exact t
  have hlimJ : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun J : ℕ => 208 * H * |l| ^ 3 / √(J : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hcast)
    have h2 := (((Real.tendsto_one_add_div_pow_exp (-l ^ 2 / 2)).sub_const
      (Real.exp (-l ^ 2 / 2))).abs).const_mul H
    have h3 := h1.add h2
    simpa using h3
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨J, hJ, hJ1, hJl⟩ := ((hlimJ.eventually_lt_const hε).and
    ((eventually_ge_atTop 1).and (hcast.eventually_ge_atTop (l ^ 2 / 2)))).exists
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hlog : ∀ᶠ N : ℕ in atTop, 6 * Real.log N ≤ c₀ * (N : ℝ) ^ (b / 2) := by
    have h1 := (isLittleO_log_rpow_atTop (by positivity : 0 < b / 2)).bound
      (by positivity : 0 < c₀ / 6)
    filter_upwards [hcast.eventually h1, hcast.eventually_ge_atTop 1] with N h2 h3
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h3),
      abs_of_nonneg (by positivity)] at h2
    linarith
  have hgq : ∀ᶠ N : ℕ in atTop, gapLen b N ≤ blockLen k₀ J N := by
    have h1 := hgN.eventually_lt (hqN J hJ1) (by positivity)
    filter_upwards [h1, hcast.eventually_gt_atTop 0] with N h2 h3
    rw [div_lt_div_iff_of_pos_right h3] at h2
    exact_mod_cast h2.le
  filter_upwards [(hlimN J hJ1).eventually_lt_const hJ, hlog, hgq, eventually_ge_atTop k₀,
    hcast.eventually_ge_atTop (1 / c₀)] with N h1 h2 h3 h4 h5
  rw [dist_eq_norm]
  exact (char_bound h hα hc₀ hk₀ θ hK0 hK hf hH hH1 l hJ1 (by linarith) h4 h5 h2 h3).trans_lt h1

end core

end ErdosStretchedExponentialFrequencies
