import Conjectures.BukhIndependentDistances.Fourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Bukh independent distances: exponential sums and the scale lemma

Section 2 of `finite.md`: Dirichlet-kernel bounds, the cancellation estimate and the scale lemma
(for every frequency, at most two scales are neither small nor nonresonant).
-/

namespace BukhIndependentDistances

open Complex Finset

lemma e_eq_exp (t : ℝ) : e t = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
  unfold e; congr 1; push_cast; ring

lemma norm_e_sub_one_le (t : ℝ) : ‖e t - 1‖ ≤ 2 * Real.pi * |t| := by
  rw [e_eq_exp]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos]; norm_num

lemma norm_e_sub_one_eq (t : ℝ) : ‖e t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  rw [e_eq_exp, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul]
  congr 2
  · norm_num
  · ring_nf

/-- Distance to the nearest integer. -/
noncomputable def dZ (t : ℝ) : ℝ := |t - round t|

lemma dZ_nonneg (t : ℝ) : 0 ≤ dZ t := abs_nonneg _

lemma dZ_add_int (t : ℝ) (n : ℤ) : dZ (t + n) = dZ t := by
  unfold dZ; rw [round_add_intCast]; push_cast; ring_nf

lemma dZ_int_add (t : ℝ) (n : ℤ) : dZ (n + t) = dZ t := by rw [add_comm]; exact dZ_add_int t n

lemma dZ_of_abs_lt (t : ℝ) (h : |t| < 1 / 2) : dZ t = |t| := by
  unfold dZ
  have : round t = 0 := by
    rw [round_eq_zero_iff]
    rw [abs_lt] at h
    exact ⟨by linarith, h.2⟩
  rw [this]; simp

lemma four_dZ_le (t : ℝ) : 4 * dZ t ≤ ‖e t - 1‖ := by
  set s := t - round t with hs
  have hts : t = s + (round t : ℤ) := by rw [hs]; ring
  have he : e t = e s := by rw [hts, e_add_int]
  rw [he, norm_e_sub_one_eq]
  have hs2 : |s| ≤ 1 / 2 := abs_sub_round t
  unfold dZ
  rw [← hs]
  have key : 2 * |s| ≤ |Real.sin (Real.pi * s)| := by
    rcases le_or_gt 0 s with h0 | h0
    · have h1 : 0 ≤ Real.pi * s := by positivity
      have h2 : Real.pi * s ≤ Real.pi / 2 := by
        rw [abs_of_nonneg h0] at hs2; nlinarith [Real.pi_pos]
      have h3 := Real.mul_le_sin h1 h2
      have h4 : 2 / Real.pi * (Real.pi * s) = 2 * s := by field_simp
      rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]
      linarith
    · have h1 : 0 ≤ Real.pi * (-s) := by nlinarith [Real.pi_pos]
      have h2 : Real.pi * (-s) ≤ Real.pi / 2 := by
        rw [abs_of_neg h0] at hs2; nlinarith [Real.pi_pos]
      have h3 := Real.mul_le_sin h1 h2
      have hsin : Real.sin (Real.pi * s) = - Real.sin (Real.pi * (-s)) := by
        rw [mul_neg, Real.sin_neg, neg_neg]
      have h4 : 2 / Real.pi * (Real.pi * (-s)) = 2 * (-s) := by field_simp
      rw [abs_of_neg h0, hsin, abs_neg, abs_of_nonneg (by linarith)]
      linarith
  linarith

/-- Dirichlet kernel bound. -/
lemma norm_sum_e_le (γ : ℝ) (N : ℕ) (h : 0 < dZ γ) :
    ‖∑ t : Fin N, e (γ * ((t : ℝ) + 1))‖ ≤ 1 / (2 * dZ γ) := by
  have hne : e γ ≠ 1 := by
    intro h1
    have := four_dZ_le γ
    rw [h1, sub_self, norm_zero] at this
    linarith
  have hrw : ∀ t : Fin N, e (γ * ((t : ℝ) + 1)) = e γ * e γ ^ (t : ℕ) := by
    intro t; rw [← e_nat_mul, ← e_add]; congr 1; ring
  simp_rw [hrw]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun t => e γ ^ t) N, geom_sum_eq hne,
    norm_mul, norm_e, one_mul, norm_div]
  have h1 : ‖e γ ^ N - 1‖ ≤ 2 := by
    calc ‖e γ ^ N - 1‖ ≤ ‖e γ ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_e]; norm_num
  have h2 := four_dZ_le γ
  have h3 : 0 < ‖e γ - 1‖ := by linarith
  rw [div_le_div_iff₀ h3 (by linarith)]
  nlinarith

lemma norm_sum_e_le_card (γ : ℝ) (N : ℕ) : ‖∑ t : Fin N, e (γ * ((t : ℝ) + 1))‖ ≤ N := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_e]

variable {d : ℕ}

/-- Box average bound. -/
lemma box_sum_le (N : ℕ) (hN : 0 < N) (γ : Fin d → ℝ) (k : Fin d) (hk : 0 < dZ (γ k)) :
    ‖∑ y : Fin d → Fin N, e (∑ l, γ l * ((y l : ℝ) + 1))‖ ≤
      (N : ℝ) ^ d / (2 * N * dZ (γ k)) := by
  simp_rw [e_sum]
  rw [← Fintype.prod_sum (fun l (t : Fin N) => e (γ l * ((t : ℝ) + 1))), norm_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := norm_sum_e_le (γ k) N hk
  have h2 : ∏ l ∈ Finset.univ.erase k, ‖∑ t : Fin N, e (γ l * ((t : ℝ) + 1))‖ ≤
      ∏ l ∈ Finset.univ.erase k, (N : ℝ) :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => norm_sum_e_le_card (γ l) N)
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
    Fintype.card_fin] at h2
  have hd : d = (d - 1) + 1 := by have := k.isLt; omega
  have : (N : ℝ) ^ d / (2 * N * dZ (γ k)) = (1 / (2 * dZ (γ k))) * (N : ℝ) ^ (d - 1) := by
    conv_lhs => rw [hd, pow_succ]
    field_simp
  rw [this]
  exact mul_le_mul h1 h2 (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)

/-! ### Matrices and frequencies -/

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℤ

/-- The lattice point `x = y + 1 ∈ {1, …, N}^d`. -/
def xv {N : ℕ} (y : Fin d → Fin N) : Fin d → ℤ := fun k => (y k : ℤ) + 1

noncomputable def dotZ (α : Fin d → ℝ) (w : Fin d → ℤ) : ℝ := ∑ k, α k * w k

/-- Adjugate of an integer matrix. -/
def adjZ (B : Mat d) : Mat d := Matrix.adjugate B

noncomputable def vm (α : Fin d → ℝ) (B : Mat d) : Fin d → ℝ := fun l => ∑ k, α k * B k l

lemma dotZ_mulVec (α : Fin d → ℝ) (B : Mat d) (x : Fin d → ℤ) :
    dotZ α (B.mulVec x) = ∑ l, vm α B l * x l := by
  unfold dotZ vm Matrix.mulVec dotProduct
  push_cast
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

lemma dotZ_smul (c : ℝ) (α : Fin d → ℝ) (w : Fin d → ℤ) : c * dotZ α w = dotZ (c • α) w := by
  unfold dotZ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by simp; ring)

lemma dotZ_add (α β : Fin d → ℝ) (w : Fin d → ℤ) : dotZ (α + β) w = dotZ α w + dotZ β w := by
  unfold dotZ; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ => by simp; ring)

lemma dotZ_sub_right (α : Fin d → ℝ) (w w' : Fin d → ℤ) :
    dotZ α (w - w') = dotZ α w - dotZ α w' := by
  unfold dotZ; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by simp; ring)

lemma dotZ_intCast (z w : Fin d → ℤ) : dotZ (fun k => (z k : ℝ)) w = ((∑ k, z k * w k : ℤ) : ℝ) := by
  unfold dotZ; push_cast; rfl

lemma vm_add (a b : Fin d → ℝ) (B : Mat d) : vm (a + b) B = vm a B + vm b B := by
  funext l; simp only [vm, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma vm_smul (c : ℝ) (a : Fin d → ℝ) (B : Mat d) : vm (c • a) B = c • vm a B := by
  funext l; simp only [vm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma vm_intCast (z : Fin d → ℤ) (B : Mat d) :
    vm (fun k => (z k : ℝ)) B = fun l => ((∑ k, z k * B k l : ℤ) : ℝ) := by
  funext l; simp [vm]

lemma vm_adj (y : Fin d → ℝ) (B : Mat d) :
    vm (vm y B) (adjZ B) = (B.det : ℝ) • y := by
  funext m
  simp only [vm, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold adjZ
  have : ∀ k, ∑ l, y k * (B k l : ℝ) * ((Matrix.adjugate B l m : ℤ) : ℝ) =
      y k * (((B * Matrix.adjugate B) k m : ℤ) : ℝ) := by
    intro k; rw [Matrix.mul_apply]; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp_rw [this, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply]
  simp [Finset.sum_ite_eq']
  ring

lemma norm_vm_le (y : Fin d → ℝ) (B : Mat d) (H : ℝ) (hH : ∀ k l, |(B k l : ℝ)| ≤ H) :
    ‖vm y B‖ ≤ d * H * ‖y‖ := by
  have hH0 : 0 ≤ H ∨ d = 0 := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exact Or.inr h
    · exact Or.inl ((abs_nonneg _).trans (hH ⟨0, h⟩ ⟨0, h⟩))
  rcases hH0 with hH0 | hd
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun l => ?_)
    rw [Real.norm_eq_abs]
    calc |vm y B l| = |∑ k, y k * B k l| := rfl
      _ ≤ ∑ k, |y k * B k l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin d, ‖y‖ * H := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          rw [abs_mul]
          exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm y k) (hH k l)
            (abs_nonneg _) (norm_nonneg _)
      _ = d * H * ‖y‖ := by simp; ring
  · subst hd
    have : vm y B = 0 := by funext l; exact Fin.elim0 l
    rw [this, norm_zero]; simp

lemma abs_dotZ_le (v : Fin d → ℝ) (w : Fin d → ℤ) (c : ℝ) (hw : ∀ k, |(w k : ℝ)| ≤ c) :
    |dotZ v w| ≤ d * ‖v‖ * c := by
  calc |dotZ v w| ≤ ∑ k, |v k * w k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin d, ‖v‖ * c := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v k) (hw k)
          (abs_nonneg _) (norm_nonneg _)
    _ = d * ‖v‖ * c := by simp; ring

lemma abs_mulVec_xv_le {N : ℕ} (A : Mat d) (H : ℝ) (hA : ∀ k l, |(A k l : ℝ)| ≤ H)
    (y : Fin d → Fin N) (k : Fin d) : |((A.mulVec (xv y)) k : ℝ)| ≤ d * H * N := by
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hA k k)
  unfold Matrix.mulVec dotProduct xv
  push_cast
  calc |∑ l, (A k l : ℝ) * ((y l : ℝ) + 1)| ≤ ∑ l, |(A k l : ℝ) * ((y l : ℝ) + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin d, H * N := by
        refine Finset.sum_le_sum (fun l _ => ?_)
        rw [abs_mul]
        have h1 : |((y l : ℕ) : ℝ) + 1| ≤ N := by
          rw [abs_of_nonneg (by positivity)]
          have := (y l).isLt
          have : ((y l : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast this
          linarith
        exact mul_le_mul (hA k l) h1 (abs_nonneg _) hH0
    _ = d * H * N := by simp; ring

/-! ### Small and resonant scales -/

/-- All listed phases at scale `j` are within `ε` of one. -/
def Small (ε : ℝ) (L N j : ℕ) (𝓐 : Finset (Mat d)) (α : Fin d → ℝ) : Prop :=
  ∀ A ∈ 𝓐, ∀ y : Fin d → Fin N, ‖e ((L : ℝ) ^ j * dotZ α (A.mulVec (xv y))) - 1‖ ≤ ε

/-- Some listed difference matrix sees the frequency within `K/N` of an integer point. -/
def Resonant (K : ℝ) (L N j : ℕ) (𝓑 : Finset (Mat d)) (α : Fin d → ℝ) : Prop :=
  ∃ B ∈ 𝓑, ∀ k, dZ (vm ((L : ℝ) ^ j • α) B k) ≤ K / N

open Classical in
/-- **Scale lemma.** At most two scales are neither small nor nonresonant. -/
theorem scale_lemma (ε K H a0 : ℝ) (L N J : ℕ) (𝓐 𝓑 : Finset (Mat d)) (α : Fin d → ℝ)
    (hK : 0 < K) (hN : 0 < N) (hL : 1 ≤ L) (ha0 : 0 < a0)
    (hA : ∀ A ∈ 𝓐, ∀ k l, |(A k l : ℝ)| ≤ H)
    (hBadj : ∀ B ∈ 𝓑, ∀ k l, |(adjZ B k l : ℝ)| ≤ H)
    (hBent : ∀ B ∈ 𝓑, ∀ k l, |(B k l : ℝ)| ≤ H)
    (hdet : ∀ B ∈ 𝓑, B.det ≠ 0 ∧ B.det ∣ (L : ℤ))
    (hsmall : 2 * Real.pi * (d * d * H * a0) ≤ ε)
    (hLa : d * H * K < L * a0)
    (hNbig : 2 * (d * H) * (L : ℝ) ^ J * (d * H * K) < N) :
    ((Finset.range J).filter (fun j => ¬ Small ε L N j 𝓐 α ∧ Resonant K L N j 𝓑 α)).card ≤ 2 := by
  classical
  set S := (Finset.range J).filter (fun j => ¬ Small ε L N j 𝓐 α ∧ Resonant K L N j 𝓑 α)
    with hS
  set R := (Finset.range J).filter (fun j => Resonant K L N j 𝓑 α) with hR
  have hSR : S ⊆ R := fun j hj => by
    simp only [hS, hR, mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩
  rcases R.eq_empty_or_nonempty with hRe | hRne
  · rw [hRe, subset_empty] at hSR; rw [hSR]; simp
  set j0 := R.min' hRne with hj0def
  have hj0R : j0 ∈ R := R.min'_mem hRne
  have hj0min : ∀ j ∈ R, j0 ≤ j := fun j hj => R.min'_le j hj
  obtain ⟨B, hB𝓑, hBres⟩ := (mem_filter.1 hj0R).2
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hH : 0 ≤ H ∨ d = 0 := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exact Or.inr h
    · exact Or.inl ((abs_nonneg _).trans (hBent B hB𝓑 ⟨0, h⟩ ⟨0, h⟩))
  set y0 : Fin d → ℝ := (L : ℝ) ^ j0 • α with hy0def
  set γ := vm y0 B with hγdef
  set z : Fin d → ℤ := fun k => round (γ k) with hzdef
  set err : Fin d → ℝ := fun k => γ k - z k with herrdef
  have herr : ‖err‖ ≤ K / N := (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun k => by
      rw [Real.norm_eq_abs]; exact hBres k)
  have hdetB := hdet B hB𝓑
  set D : ℝ := (B.det : ℝ) with hDdef
  have hD : D ≠ 0 := by simp [D, hdetB.1]
  have hD1 : 1 ≤ |D| := by
    have : (1 : ℤ) ≤ |B.det| := Int.one_le_abs hdetB.1
    simp only [D]; rw [← Int.cast_abs]; exact_mod_cast this
  set v : Fin d → ℝ := D⁻¹ • vm err (adjZ B) with hvdef
  set r : Fin d → ℝ := D⁻¹ • vm (fun k => (z k : ℝ)) (adjZ B) with hrdef
  have hγ : γ = (fun k => (z k : ℝ)) + err := by funext k; simp [err]
  have hy0 : y0 = r + v := by
    have h1 := vm_adj y0 B
    rw [← hγdef, hγ, vm_add] at h1
    funext k
    have := congrFun h1 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [r, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    linarith
  have hv : ‖v‖ ≤ d * H * K / N := by
    rcases hH with hH0 | hd0
    · have h1 : ‖vm err (adjZ B)‖ ≤ d * H * ‖err‖ := norm_vm_le _ _ H (hBadj B hB𝓑)
      calc ‖v‖ = |D|⁻¹ * ‖vm err (adjZ B)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_inv]
        _ ≤ 1 * (d * H * (K / N)) := by
            refine mul_le_mul (inv_le_one_of_one_le₀ hD1) (h1.trans ?_) (norm_nonneg _)
              zero_le_one
            exact mul_le_mul_of_nonneg_left herr (by positivity)
        _ = d * H * K / N := by ring
    · subst hd0
      have : v = 0 := by funext l; exact Fin.elim0 l
      rw [this, norm_zero]; simp
  -- later scales
  have hint : ∀ j, j0 < j → ∃ w : Fin d → ℤ,
      (L : ℝ) ^ j • α = (fun k => (w k : ℝ)) + (L : ℝ) ^ (j - j0) • v := by
    intro j hj
    obtain ⟨c, hc⟩ := hdetB.2
    refine ⟨fun k => (L : ℤ) ^ (j - j0 - 1) * c * ∑ m, z m * adjZ B m k, ?_⟩
    have hpow : (L : ℝ) ^ j = (L : ℝ) ^ (j - j0) * (L : ℝ) ^ j0 := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, mul_smul, ← hy0def, hy0, smul_add]
    congr 1
    funext k
    simp only [r, Pi.smul_apply, smul_eq_mul, vm_intCast]
    have hLc : (L : ℝ) = D * c := by simp only [D]; exact_mod_cast hc
    have : (L : ℝ) ^ (j - j0) = (L : ℝ) ^ (j - j0 - 1) * (D * c) := by
      rw [← hLc, ← pow_succ]; congr 1; omega
    rw [this]; push_cast; field_simp
  have hphase : ∀ j, j0 < j → ∀ x : Fin d → ℤ, ∃ n : ℤ,
      (L : ℝ) ^ j * dotZ α x = n + dotZ ((L : ℝ) ^ (j - j0) • v) x := by
    intro j hj x
    obtain ⟨w, hw⟩ := hint j hj
    refine ⟨∑ k, w k * x k, ?_⟩
    rw [dotZ_smul, hw, dotZ_add, dotZ_intCast]
  have hnormvj : ∀ j, ‖(L : ℝ) ^ (j - j0) • v‖ = (L : ℝ) ^ (j - j0) * ‖v‖ := by
    intro j; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  -- (b) smallness
  have hsm : ∀ j, j0 < j → ‖(L : ℝ) ^ (j - j0) • v‖ ≤ a0 / N → Small ε L N j 𝓐 α := by
    intro j hj hvj A hA𝓐 y
    obtain ⟨n, hn⟩ := hphase j hj (A.mulVec (xv y))
    rw [hn, add_comm, e_add_int]
    refine (norm_e_sub_one_le _).trans ?_
    rcases hH with hH0 | hd0
    · have h1 := abs_dotZ_le ((L : ℝ) ^ (j - j0) • v) (A.mulVec (xv y)) (d * H * N)
        (abs_mulVec_xv_le A H (hA A hA𝓐) y)
      have h2 : |dotZ ((L : ℝ) ^ (j - j0) • v) (A.mulVec (xv y))| ≤ d * d * H * a0 := by
        refine h1.trans ?_
        calc (d : ℝ) * ‖(L : ℝ) ^ (j - j0) • v‖ * (d * H * N) ≤ d * (a0 / N) * (d * H * N) := by
              gcongr
          _ = d * d * H * a0 := by field_simp
      calc 2 * Real.pi * |dotZ ((L : ℝ) ^ (j - j0) • v) (A.mulVec (xv y))|
          ≤ 2 * Real.pi * (d * d * H * a0) := by gcongr
        _ ≤ ε := hsmall
    · subst hd0
      have : dotZ ((L : ℝ) ^ (j - j0) • v) (A.mulVec (xv y)) = 0 := by simp [dotZ]
      rw [this]; simpa using hsmall
  -- (c) resonance bound
  have hres : ∀ j, j0 < j → j < J → Resonant K L N j 𝓑 α →
      ‖(L : ℝ) ^ (j - j0) • v‖ ≤ d * H * K / N := by
    intro j hj hjJ ⟨B', hB', hres'⟩
    obtain ⟨w, hw⟩ := hint j hj
    set vj := (L : ℝ) ^ (j - j0) • v with hvj
    rcases hH with hH0 | hd0
    swap
    · subst hd0
      have : vj = 0 := by funext l; exact Fin.elim0 l
      rw [this, norm_zero]; simp
    have hvjJ : ‖vj‖ ≤ (L : ℝ) ^ J * (d * H * K / N) := by
      rw [hnormvj]
      exact mul_le_mul (pow_le_pow_right₀ hLr (by omega)) hv (norm_nonneg _) (by positivity)
    have hsmallvm : ‖vm vj B'‖ < 1 / 2 := by
      refine (norm_vm_le vj B' H (hBent B' hB')).trans_lt ?_
      calc (d : ℝ) * H * ‖vj‖ ≤ d * H * ((L : ℝ) ^ J * (d * H * K / N)) := by gcongr
        _ < 1 / 2 := by
          rw [show (d : ℝ) * H * ((L : ℝ) ^ J * (d * H * K / N)) =
            ((d * H) * (L : ℝ) ^ J * (d * H * K)) / N by ring]
          rw [div_lt_iff₀ hNr]; linarith
    have hbound : ‖vm vj B'‖ ≤ K / N := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun k => ?_)
      have hk := hres' k
      rw [hw, vm_add, vm_intCast] at hk
      simp only [Pi.add_apply] at hk
      rw [dZ_int_add] at hk
      have hlt : |vm vj B' k| < 1 / 2 := by
        rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ k).trans_lt hsmallvm
      rw [dZ_of_abs_lt _ hlt] at hk
      rw [Real.norm_eq_abs]; exact hk
    have hdetB' := hdet B' hB'
    set D' : ℝ := (B'.det : ℝ)
    have hD' : D' ≠ 0 := by simp [D', hdetB'.1]
    have hD1' : 1 ≤ |D'| := by
      have : (1 : ℤ) ≤ |B'.det| := Int.one_le_abs hdetB'.1
      simp only [D']; rw [← Int.cast_abs]; exact_mod_cast this
    have hrec : vj = D'⁻¹ • vm (vm vj B') (adjZ B') := by
      rw [vm_adj, smul_smul, inv_mul_cancel₀ hD', one_smul]
    rw [hrec]
    have h1 : ‖vm (vm vj B') (adjZ B')‖ ≤ d * H * ‖vm vj B'‖ := norm_vm_le _ _ H (hBadj B' hB')
    calc ‖D'⁻¹ • vm (vm vj B') (adjZ B')‖ = |D'|⁻¹ * ‖vm (vm vj B') (adjZ B')‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv]
      _ ≤ 1 * (d * H * (K / N)) := by
          refine mul_le_mul (inv_le_one_of_one_le₀ hD1') (h1.trans ?_) (norm_nonneg _) zero_le_one
          exact mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = d * H * K / N := by ring
  -- (d) counting
  have key : ∀ j ∈ S.erase j0, j0 < j ∧ a0 / N < ‖(L : ℝ) ^ (j - j0) • v‖ ∧
      ‖(L : ℝ) ^ (j - j0) • v‖ ≤ d * H * K / N := by
    intro j hj
    rw [mem_erase] at hj
    have hjR := hSR hj.2
    have hj0j : j0 < j := lt_of_le_of_ne (hj0min j hjR) (Ne.symm hj.1)
    have hjS := mem_filter.1 hj.2
    refine ⟨hj0j, ?_, hres j hj0j (mem_range.1 hjS.1) hjS.2.2⟩
    by_contra hle
    push Not at hle
    exact hjS.2.1 (hsm j hj0j hle)
  have hcard : (S.erase j0).card ≤ 1 := by
    refine Finset.card_le_one.2 (fun j1 h1 j2 h2 => ?_)
    by_contra hne
    have grow : ∀ a b, a ∈ S.erase j0 → b ∈ S.erase j0 → a < b → False := by
      intro a b ha hb hab
      obtain ⟨ha0', ha1, ha2⟩ := key a ha
      obtain ⟨hb0', hb1, hb2⟩ := key b hb
      have hnv : ‖(L : ℝ) ^ (b - j0) • v‖ = (L : ℝ) ^ (b - a) * ‖(L : ℝ) ^ (a - j0) • v‖ := by
        rw [hnormvj, hnormvj, ← mul_assoc, ← pow_add]; congr 2; omega
      have hge : (L : ℝ) * ‖(L : ℝ) ^ (a - j0) • v‖ ≤ ‖(L : ℝ) ^ (b - j0) • v‖ := by
        rw [hnv]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (L : ℝ) ^ (b - a) := pow_le_pow_right₀ hLr (by omega)
      have : (L : ℝ) * (a0 / N) < (L : ℝ) * ‖(L : ℝ) ^ (a - j0) • v‖ :=
        mul_lt_mul_of_pos_left ha1 (by linarith)
      have h3 : d * H * K / N < (L : ℝ) * (a0 / N) := by
        rw [div_lt_iff₀ hNr]; field_simp; linarith
      linarith
    rcases lt_trichotomy j1 j2 with h | h | h
    · exact grow j1 j2 h1 h2 h
    · exact hne h
    · exact grow j2 j1 h2 h1 h
  have := Finset.pred_card_le_card_erase (s := S) (a := j0)
  omega

/-! ### Cancellation -/

/-- Average over rotations of the phases at scale `j` and lattice point `y`. -/
noncomputable def Pav (L N j : ℕ) {nU : ℕ} (F : Fin nU → Mat d) (α : Fin d → ℝ)
    (y : Fin d → Fin N) : ℂ :=
  (1 / (nU : ℂ)) * ∑ u, e ((L : ℝ) ^ j * dotZ α ((F u).mulVec (xv y)))

lemma norm_Pav_le_one (L N j : ℕ) {nU : ℕ} (hnU : 0 < nU) (F : Fin nU → Mat d)
    (α : Fin d → ℝ) (y : Fin d → Fin N) : ‖Pav L N j F α y‖ ≤ 1 := by
  unfold Pav
  rw [norm_mul]
  have h1 : ‖∑ u, e ((L : ℝ) ^ j * dotZ α ((F u).mulVec (xv y)))‖ ≤ nU := by
    refine (norm_sum_le _ _).trans ?_; simp [norm_e]
  have hn : (0 : ℝ) < nU := by exact_mod_cast hnU
  calc ‖(1 / (nU : ℂ))‖ * ‖∑ u, e ((L : ℝ) ^ j * dotZ α ((F u).mulVec (xv y)))‖
      ≤ (1 / nU) * nU := by
        gcongr
        · simp
    _ = 1 := by field_simp

theorem cancel_sq (K : ℝ) (L N j : ℕ) (𝓑 : Finset (Mat d)) {nU : ℕ} (hnU : 0 < nU)
    (F : Fin nU → Mat d) (α : Fin d → ℝ) (hK : 0 < K) (hN : 0 < N)
    (hF : ∀ u u', u ≠ u' → F u - F u' ∈ 𝓑) (hnr : ¬ Resonant K L N j 𝓑 α) :
    ∑ y : Fin d → Fin N, ‖Pav L N j F α y‖ ^ 2 ≤ (N : ℝ) ^ d * (1 / nU + 1 / (2 * K)) := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hn : (0 : ℝ) < nU := by exact_mod_cast hnU
  set ph : Fin nU → (Fin d → Fin N) → ℝ :=
    fun u y => (L : ℝ) ^ j * dotZ α ((F u).mulVec (xv y)) with hph
  have hPP : ∀ y, Pav L N j F α y * (starRingEnd ℂ) (Pav L N j F α y) =
      (1 / (nU : ℂ)) ^ 2 * ∑ u, ∑ u', e (ph u y - ph u' y) := by
    intro y
    unfold Pav
    rw [map_mul, map_sum]
    have hc : (starRingEnd ℂ) (1 / (nU : ℂ)) = 1 / (nU : ℂ) := by simp
    rw [hc, mul_mul_mul_comm, ← sq, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun u' _ => ?_))
    rw [e_sub]
  have hsq : ∀ y, (‖Pav L N j F α y‖ ^ 2 : ℝ) =
      ((1 / (nU : ℂ)) ^ 2 * ∑ u, ∑ u', e (ph u y - ph u' y)).re := by
    intro y
    rw [← hPP, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hsq]
  rw [← Complex.re_sum, ← Finset.mul_sum]
  have hswap : ∑ y : Fin d → Fin N, ∑ u, ∑ u', e (ph u y - ph u' y) =
      ∑ u, ∑ u', ∑ y : Fin d → Fin N, e (ph u y - ph u' y) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [hswap]
  have hT : ∀ u u', ‖∑ y : Fin d → Fin N, e (ph u y - ph u' y)‖ ≤
      (if u = u' then (N : ℝ) ^ d else 0) + (N : ℝ) ^ d / (2 * K) := by
    intro u u'
    by_cases huu : u = u'
    · subst huu
      simp only [sub_self, e_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ↓reduceIte]
      have : (0 : ℝ) ≤ (N : ℝ) ^ d / (2 * K) := by positivity
      simp only [Nat.cast_pow, norm_pow, Complex.norm_natCast]
      linarith
    · simp only [huu, ↓reduceIte, zero_add]
      have hB := hF u u' huu
      have hk : ∃ k, K / N < dZ (vm ((L : ℝ) ^ j • α) (F u - F u') k) := by
        by_contra hc
        push Not at hc
        exact hnr ⟨_, hB, hc⟩
      obtain ⟨k, hk⟩ := hk
      have hpos : 0 < dZ (vm ((L : ℝ) ^ j • α) (F u - F u') k) :=
        lt_trans (by positivity) hk
      have hrw : ∀ y : Fin d → Fin N, ph u y - ph u' y =
          ∑ l, vm ((L : ℝ) ^ j • α) (F u - F u') l * (((y l : ℕ) : ℝ) + 1) := by
        intro y
        simp only [hph]
        rw [← mul_sub, ← dotZ_sub_right, ← Matrix.sub_mulVec, dotZ_smul, dotZ_mulVec]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        simp [xv]
      simp_rw [hrw]
      refine (box_sum_le N hN _ k hpos).trans ?_
      have h2 : 2 * K ≤ 2 * N * dZ (vm ((L : ℝ) ^ j • α) (F u - F u') k) := by
        rw [div_lt_iff₀ hNr] at hk; linarith
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, norm_pow, norm_div, norm_one, Complex.norm_natCast]
  have hsum : ‖∑ u, ∑ u', ∑ y : Fin d → Fin N, e (ph u y - ph u' y)‖ ≤
      nU * (N : ℝ) ^ d + nU * nU * ((N : ℝ) ^ d / (2 * K)) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun u _ => norm_sum_le _ _)).trans ?_
    refine (Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun u' _ => hT u u'))).trans ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring_nf; rfl
  calc (1 / (nU : ℝ)) ^ 2 * ‖∑ u, ∑ u', ∑ y : Fin d → Fin N, e (ph u y - ph u' y)‖
      ≤ (1 / (nU : ℝ)) ^ 2 * (nU * (N : ℝ) ^ d + nU * nU * ((N : ℝ) ^ d / (2 * K))) := by
        gcongr
    _ = (N : ℝ) ^ d * (1 / nU + 1 / (2 * K)) := by field_simp

/-- Cancellation in mean: from the mean-square bound. -/
theorem cancel_mean (K ε : ℝ) (L N j : ℕ) (𝓑 : Finset (Mat d)) {nU : ℕ} (hnU : 0 < nU)
    (F : Fin nU → Mat d) (α : Fin d → ℝ) (hK : 0 < K) (hN : 0 < N) (hε : 0 ≤ ε)
    (hKε : 1 / nU + 1 / (2 * K) ≤ ε ^ 2)
    (hF : ∀ u u', u ≠ u' → F u - F u' ∈ 𝓑) (hnr : ¬ Resonant K L N j 𝓑 α) :
    ∑ y : Fin d → Fin N, ‖Pav L N j F α y‖ ≤ (N : ℝ) ^ d * ε := by
  have h1 := cancel_sq K L N j 𝓑 hnU F α hK hN hF hnr
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d → Fin N))
    (fun y => ‖Pav L N j F α y‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at hCS
  have hNd : (0 : ℝ) ≤ (N : ℝ) ^ d := by positivity
  have h2 : (∑ y : Fin d → Fin N, ‖Pav L N j F α y‖) ^ 2 ≤ ((N : ℝ) ^ d * ε) ^ 2 := by
    calc (∑ y : Fin d → Fin N, ‖Pav L N j F α y‖) ^ 2
        ≤ (∑ y : Fin d → Fin N, ‖Pav L N j F α y‖ ^ 2) * (N : ℝ) ^ d := hCS
      _ ≤ ((N : ℝ) ^ d * (1 / nU + 1 / (2 * K))) * (N : ℝ) ^ d := by gcongr
      _ ≤ ((N : ℝ) ^ d * ε ^ 2) * (N : ℝ) ^ d := by gcongr
      _ = ((N : ℝ) ^ d * ε) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    (by positivity) two_ne_zero).1 h2

end BukhIndependentDistances
