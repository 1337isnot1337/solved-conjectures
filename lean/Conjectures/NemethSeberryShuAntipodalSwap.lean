import Conjectures.NemethSeberryShuFourierSampling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Deterministic 12-sector antipodal swap engine for Németh–Seberry–Shu

Formalizes the deterministic antipodal swap refinement from Section 1 of
`docs/nss/quadratic-refinement.md`, credited to Cinna Davis and GPT-6.2 Astra:

1. Twelve equally spaced unit vectors `sectorUnit m = exp(2π i m / 12)` (`m : Fin 12`)
   satisfying `sectorUnit ((m + 6) % 12) = -sectorUnit m`.
2. Every nonzero complex residual `z ≠ 0` aligns with at least one `sectorUnit m`
   with inner product `Re(z * conj(sectorUnit m)) ≥ (24 / 25) * ‖z‖`.
3. Using the `(7, 24, 25)` Pythagorean bound, adding `s_+ ∉ S` from a cap aligned
   to `(24 / 25)` with `sectorUnit m` and removing `s_- ∈ S` from its antipodal cap
   strictly contracts any residual `‖z‖ ≥ 4` by at least `1`:
   `‖z - (ψ(s_+) - ψ(s_-))‖ ≤ ‖z‖ - 1`, while preserving `S.card` and changing
   every Fourier mode by at most `2`.
4. Iterating at most `N` swaps reduces `‖target - supportFourier S 1‖` from
   `< N + 4` down to `< 4` whenever each of the 12 caps initially holds at least
   `N` selected and `N` unselected elements.
-/

open Finset
open scoped ComplexConjugate

namespace NemethSeberryShu

noncomputable section

/-- The 12th roots of unity `exp(2π i m / 12)` used as sector reference directions. -/
def sectorUnit (m : Fin 12) : ℂ :=
  (Circle.exp (2 * Real.pi * (m.val : ℝ) / 12) : ℂ)

/-- Antipodal sector index `(m + 6) mod 12`. -/
def antipodalSector (m : Fin 12) : Fin 12 :=
  ⟨(m.val + 6) % 12, Nat.mod_lt _ (by decide)⟩

theorem sectorUnit_norm (m : Fin 12) : ‖sectorUnit m‖ = 1 :=
  Circle.norm_coe _

theorem sectorUnit_antipodal (m : Fin 12) :
    sectorUnit (antipodalSector m) = -sectorUnit m := by
  unfold sectorUnit antipodalSector
  simp only [Circle.coe_exp]
  by_cases hlt : m.val < 6
  · have hmod : (m.val + 6) % 12 = m.val + 6 := Nat.mod_eq_of_lt (by omega)
    rw [hmod, Nat.cast_add]
    have hang : ((2 * Real.pi * ((m.val : ℝ) + (6 : ℕ)) / 12 : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * (m.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I := by
      push_cast
      ring
    rw [hang, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  · have hge : 6 ≤ m.val := Nat.le_of_not_lt hlt
    have hm12 := m.isLt
    have hmod : (m.val + 6) % 12 = m.val - 6 := by omega
    rw [hmod, Nat.cast_sub hge]
    have hang : ((2 * Real.pi * ((m.val : ℝ) - (6 : ℕ)) / 12 : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * (m.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I - Real.pi * Complex.I := by
      push_cast
      ring
    rw [hang, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]

/-- Every nonzero complex vector `z` has projection at least `(24 / 25) * ‖z‖`
along one of the 12 reference directions `sectorUnit m`. -/
theorem exists_sectorUnit_align {z : ℂ} (_hz : z ≠ 0) :
    ∃ m : Fin 12, (24 / 25 : ℝ) * ‖z‖ ≤ (z * conj (sectorUnit m)).re := by
  let θ : ℝ := Complex.arg z
  let k : ℤ := ⌊12 * (θ / (2 * Real.pi)) + 1 / 2⌋
  have hk_mod0 : 0 ≤ k % 12 := Int.emod_nonneg k (by decide)
  have hk_mod12 : k % 12 < 12 := Int.emod_lt_of_pos k (by decide)
  let mNat : ℕ := (k % 12).toNat
  have hmNat_cast : (mNat : ℤ) = k % 12 := Int.toNat_of_nonneg hk_mod0
  have hmNat_lt : mNat < 12 := by omega
  let m : Fin 12 := ⟨mNat, hmNat_lt⟩
  refine ⟨m, ?_⟩
  have hk_decomp : (k : ℝ) = (m.val : ℝ) + 12 * ((k / 12 : ℤ) : ℝ) := by
    have hid := (Int.emod_add_mul_ediv k 12).symm
    have hcast : (k : ℝ) = ((k % 12 : ℤ) : ℝ) + 12 * ((k / 12 : ℤ) : ℝ) := by
      exact_mod_cast hid
    have hm_real : ((k % 12 : ℤ) : ℝ) = (m.val : ℝ) := by
      dsimp [m]
      exact_mod_cast hmNat_cast.symm
    linarith
  have hunit_eq : sectorUnit m = (Circle.exp (2 * Real.pi * (k : ℝ) / 12) : ℂ) := by
    unfold sectorUnit
    have hper : Circle.exp (2 * Real.pi * (k : ℝ) / 12) =
        Circle.exp (2 * Real.pi * (m.val : ℝ) / 12) := by
      have harg : 2 * Real.pi * (k : ℝ) / 12 =
          2 * Real.pi * (m.val : ℝ) / 12 + ((k / 12 : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hk_decomp]
        ring
      rw [harg, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    rw [hper]
  have hz_polar : z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  have hconj_exp : conj (Circle.exp (2 * Real.pi * (k : ℝ) / 12) : ℂ) =
      Complex.exp (((-(2 * Real.pi * (k : ℝ) / 12)) : ℝ) * Complex.I) := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.exp_neg, Circle.coe_exp]
  have hre : (z * conj (sectorUnit m)).re =
      ‖z‖ * Real.cos (θ - 2 * Real.pi * (k : ℝ) / 12) := by
    let φ : ℝ := θ - 2 * Real.pi * (k : ℝ) / 12
    have hexp_arg : (θ : ℂ) * Complex.I + (((-(2 * Real.pi * (k : ℝ) / 12)) : ℝ) : ℂ) * Complex.I =
        (φ : ℂ) * Complex.I := by
      dsimp [φ]
      push_cast
      ring
    have hcs_re : (Complex.exp ((φ : ℂ) * Complex.I)).re = Real.cos φ := by
      rw [Complex.exp_mul_I]
      have h1 : (Complex.cos (φ : ℂ)).re = Real.cos φ := by
        rw [← Complex.ofReal_cos, Complex.ofReal_re]
      have h2 : (Complex.sin (φ : ℂ) * Complex.I).re = 0 := by
        rw [← Complex.ofReal_sin, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im]
        ring
      rw [Complex.add_re, h1, h2, add_zero]
    have hm_re : ((‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)).re =
        ‖z‖ * (Complex.exp ((φ : ℂ) * Complex.I)).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    conv_lhs => rw [hunit_eq, hconj_exp, hz_polar, mul_assoc, ← Complex.exp_add, hexp_arg]
    rw [hm_re, hcs_re]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hk_le : (k : ℝ) ≤ 12 * (θ / (2 * Real.pi)) + 1 / 2 := Int.floor_le _
  have hk_gt : 12 * (θ / (2 * Real.pi)) + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hdiff_lo : -(Real.pi / 12) ≤ θ - 2 * Real.pi * (k : ℝ) / 12 := by
    have hm := mul_le_mul_of_nonneg_left hk_le (show 0 ≤ Real.pi / 6 by positivity)
    have hpi0 : Real.pi ≠ 0 := hpi_pos.ne'
    have hsimp : (Real.pi / 6) * (12 * (θ / (2 * Real.pi)) + 1 / 2) = θ + Real.pi / 12 := by
      field_simp
      ring
    rw [hsimp] at hm
    linarith
  have hdiff_hi : θ - 2 * Real.pi * (k : ℝ) / 12 ≤ Real.pi / 12 := by
    have hm := mul_le_mul_of_nonneg_left hk_gt.le (show 0 ≤ Real.pi / 6 by positivity)
    have hpi0 : Real.pi ≠ 0 := hpi_pos.ne'
    have hsimp : (Real.pi / 6) * (12 * (θ / (2 * Real.pi)) + 1 / 2) = θ + Real.pi / 12 := by
      field_simp
      ring
    rw [hsimp] at hm
    linarith
  have hpi_bound : Real.pi / 12 ≤ 27 / 100 := by
    linarith [Real.pi_lt_d2]
  have hsq : (θ - 2 * Real.pi * (k : ℝ) / 12) ^ 2 ≤ (27 / 100 : ℝ) ^ 2 := by
    have hlo : -(27 / 100 : ℝ) ≤ θ - 2 * Real.pi * (k : ℝ) / 12 := by linarith
    have hhi : θ - 2 * Real.pi * (k : ℝ) / 12 ≤ 27 / 100 := by linarith
    nlinarith
  have hcos : (24 / 25 : ℝ) ≤ Real.cos (θ - 2 * Real.pi * (k : ℝ) / 12) := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := θ - 2 * Real.pi * (k : ℝ) / 12)
    linarith
  rw [hre, mul_comm (24 / 25 : ℝ) ‖z‖]
  exact mul_le_mul_of_nonneg_left hcos (norm_nonneg z)

private theorem aligned_inner_lower {z u w : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hz_align : (24 / 25 : ℝ) * ‖z‖ ≤ (z * conj u).re)
    (hw_align : (24 / 25 : ℝ) ≤ (w * conj u).re) :
    (527 / 625 : ℝ) * ‖z‖ ≤ (w * conj z).re := by
  let a := z * conj u
  let b := w * conj u
  have ha_norm : a.re ^ 2 + a.im ^ 2 = ‖z‖ ^ 2 := by
    have hn : ‖a‖ = ‖z‖ := by simp [a, hu]
    rw [← hn, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hb_norm : b.re ^ 2 + b.im ^ 2 = 1 := by
    have hn : ‖b‖ = 1 := by simp [b, hu, hw]
    have hn2 : ‖b‖ ^ 2 = 1 := by rw [hn]; norm_num
    rw [← hn2, Complex.sq_norm, Complex.normSq_apply]
    ring
  have ha_re : (24 / 25 : ℝ) * ‖z‖ ≤ a.re := hz_align
  have hb_re : (24 / 25 : ℝ) ≤ b.re := hw_align
  have hznn : 0 ≤ ‖z‖ := norm_nonneg z
  have ha_im_sq : a.im ^ 2 ≤ ((7 / 25 : ℝ) * ‖z‖) ^ 2 := by
    have : ((24 / 25 : ℝ) * ‖z‖) ^ 2 ≤ a.re ^ 2 := by nlinarith
    linarith
  have hb_im_sq : b.im ^ 2 ≤ (7 / 25 : ℝ) ^ 2 := by
    have : (24 / 25 : ℝ) ^ 2 ≤ b.re ^ 2 := by nlinarith
    linarith
  have ha_im_lo : -((7 / 25 : ℝ) * ‖z‖) ≤ a.im := by
    nlinarith [sq_nonneg (a.im + (7 / 25 : ℝ) * ‖z‖)]
  have ha_im_hi : a.im ≤ (7 / 25 : ℝ) * ‖z‖ := by
    nlinarith [sq_nonneg ((7 / 25 : ℝ) * ‖z‖ - a.im)]
  have hb_im_lo : -(7 / 25 : ℝ) ≤ b.im := by
    nlinarith [sq_nonneg (b.im + 7 / 25)]
  have hb_im_hi : b.im ≤ 7 / 25 := by
    nlinarith [sq_nonneg (7 / 25 - b.im)]
  have hprod_eq : b * conj a = w * conj z := by
    dsimp [a, b]
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hu_mul : conj u * u = 1 := by
      rw [mul_comm, RCLike.mul_conj, hu]
      norm_num
    calc
      (w * conj u) * (conj z * u) = w * (conj u * u) * conj z := by ring
      _ = w * conj z := by rw [hu_mul, mul_one]
  have hre_eq : (w * conj z).re = b.re * a.re + b.im * a.im := by
    rw [← hprod_eq]
    simp [Complex.mul_re]
  have him_prod : -((7 / 25 : ℝ) * ((7 / 25 : ℝ) * ‖z‖)) ≤ b.im * a.im := by
    nlinarith [mul_nonneg (show 0 ≤ b.im + 7 / 25 by linarith)
        (show 0 ≤ a.im + (7 / 25 : ℝ) * ‖z‖ by linarith),
      mul_nonneg (show 0 ≤ 7 / 25 - b.im by linarith)
        (show 0 ≤ (7 / 25 : ℝ) * ‖z‖ - a.im by linarith)]
  have hre_prod : (24 / 25 : ℝ) * ((24 / 25 : ℝ) * ‖z‖) ≤ b.re * a.re :=
    mul_le_mul hb_re ha_re (by positivity) (by linarith)
  rw [hre_eq]
  linarith

/-- Single-swap contraction lemma: if `‖z‖ ≥ 4`, `z` aligns with `u`, `w_+` aligns
with `u`, and `w_-` aligns with `-u`, then `‖z - (w_+ - w_-)‖ ≤ ‖z‖ - 1`. -/
theorem antipodal_swap_step_norm_le {z u w_pos w_neg : ℂ}
    (hu : ‖u‖ = 1) (hw_pos : ‖w_pos‖ = 1) (hw_neg : ‖w_neg‖ = 1)
    (hz4 : 4 ≤ ‖z‖)
    (hz_align : (24 / 25 : ℝ) * ‖z‖ ≤ (z * conj u).re)
    (hpos_align : (24 / 25 : ℝ) ≤ (w_pos * conj u).re)
    (hneg_align : (24 / 25 : ℝ) ≤ (w_neg * conj (-u)).re) :
    ‖z - (w_pos - w_neg)‖ ≤ ‖z‖ - 1 := by
  have hpos_in : (527 / 625 : ℝ) * ‖z‖ ≤ (w_pos * conj z).re :=
    aligned_inner_lower hu hw_pos hz_align hpos_align
  have hneg_align' : (24 / 25 : ℝ) ≤ ((-w_neg) * conj u).re := by
    have heq : (-w_neg) * conj u = w_neg * conj (-u) := by simp
    rw [heq]
    exact hneg_align
  have hneg_in : (527 / 625 : ℝ) * ‖z‖ ≤ ((-w_neg) * conj z).re :=
    aligned_inner_lower hu (by simpa using hw_neg) hz_align hneg_align'
  let δ := w_pos - w_neg
  have hδ_in : (1054 / 625 : ℝ) * ‖z‖ ≤ (δ * conj z).re := by
    have heq : (δ * conj z).re = (w_pos * conj z).re + ((-w_neg) * conj z).re := by
      dsimp [δ]
      rw [sub_eq_add_neg, add_mul, Complex.add_re]
    linarith
  have hδ_norm : ‖δ‖ ≤ 2 := by
    dsimp [δ]
    calc
      ‖w_pos - w_neg‖ ≤ ‖w_pos‖ + ‖w_neg‖ := norm_sub_le _ _
      _ = 2 := by rw [hw_pos, hw_neg]; norm_num
  have hδ_sq : ‖δ‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg δ]
  have hsub_sq : ‖z - δ‖ ^ 2 = ‖z‖ ^ 2 - 2 * (δ * conj z).re + ‖δ‖ ^ 2 := by
    have h1 : ‖z - δ‖ ^ 2 = (z - δ).re ^ 2 + (z - δ).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h3 : ‖δ‖ ^ 2 = δ.re ^ 2 + δ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h1, h2, h3]
    simp [Complex.sub_re, Complex.sub_im, Complex.mul_re]
    ring
  have hsq_le : ‖z - δ‖ ^ 2 ≤ (‖z‖ - 1) ^ 2 := by
    rw [hsub_sq]
    nlinarith
  exact le_of_sq_le_sq hsq_le (by linarith)

/-- Iterated antipodal swap theorem: given 12 circle caps `cap m ⊆ ZMod p` each
aligned to `24 / 25` with `sectorUnit m` and containing at least `N` elements inside
and `N` elements outside `S₀`, if `‖target - supportFourier S₀ 1‖ < N + 4`, then
at most `N` swaps produce `S` with `S.card = S₀.card`,
`‖supportFourier S 1 - target‖ < 4`, and uniform mode drift at most `2 * N`. -/
theorem antipodal_swap_refinement {p : ℕ} [NeZero p]
    (cap : Fin 12 → Finset (ZMod p))
    (hcap : ∀ m : Fin 12, ∀ s ∈ cap m,
      (24 / 25 : ℝ) ≤ (ZMod.stdAddChar s * conj (sectorUnit m)).re)
    (N : ℕ) :
    ∀ (S₀ : Finset (ZMod p)) (target : ℂ),
      ‖target - supportFourier S₀ 1‖ < (N : ℝ) + 4 →
      (∀ m : Fin 12, N ≤ (cap m ∩ S₀).card ∧ N ≤ (cap m \ S₀).card) →
      ∃ S : Finset (ZMod p), S.card = S₀.card ∧
        ‖supportFourier S 1 - target‖ < 4 ∧
        ∀ l : ZMod p, ‖supportFourier S l - supportFourier S₀ l‖ ≤ 2 * (N : ℝ) := by
  induction N with
  | zero =>
    intro S₀ target hlt _
    refine ⟨S₀, rfl, ?_, fun _ => by simp⟩
    rw [norm_sub_rev]
    simpa using hlt
  | succ N ih =>
    intro S₀ target hlt hpool
    by_cases hdone : ‖target - supportFourier S₀ 1‖ < 4
    · refine ⟨S₀, rfl, ?_, fun _ => by simp; positivity⟩
      rwa [norm_sub_rev]
    · have hz4 : 4 ≤ ‖target - supportFourier S₀ 1‖ := le_of_not_gt hdone
      let z := target - supportFourier S₀ 1
      have hz_ne : z ≠ 0 := by
        intro hz0
        dsimp [z] at hz0
        rw [hz0, norm_zero] at hz4
        norm_num at hz4
      obtain ⟨m, hm_align⟩ := exists_sectorUnit_align hz_ne
      have hpos_ne : (cap m \ S₀).Nonempty := by
        apply Finset.card_pos.mp
        have := (hpool m).2
        omega
      obtain ⟨s_pos, hs_pos_mem⟩ := hpos_ne
      obtain ⟨hs_pos_cap, hs_pos_notS⟩ := mem_sdiff.mp hs_pos_mem
      let m_opp := antipodalSector m
      have hneg_ne : (cap m_opp ∩ S₀).Nonempty := by
        apply Finset.card_pos.mp
        have := (hpool m_opp).1
        omega
      obtain ⟨s_neg, hs_neg_mem⟩ := hneg_ne
      obtain ⟨hs_neg_cap, hs_neg_S⟩ := mem_inter.mp hs_neg_mem
      have hs_ne : s_pos ≠ s_neg := fun heq => hs_pos_notS (heq ▸ hs_neg_S)
      let S₁ : Finset (ZMod p) := insert s_pos (S₀.erase s_neg)
      have hs_pos_not_erase : s_pos ∉ S₀.erase s_neg :=
        fun h => hs_pos_notS (mem_of_mem_erase h)
      have hS₁_card : S₁.card = S₀.card := by
        dsimp [S₁]
        rw [card_insert_of_notMem hs_pos_not_erase, card_erase_of_mem hs_neg_S]
        exact Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨s_neg, hs_neg_S⟩)
      have hS₁_fourier (l : ZMod p) :
          supportFourier S₁ l = supportFourier S₀ l +
            (ZMod.stdAddChar (l * s_pos) - ZMod.stdAddChar (l * s_neg)) := by
        dsimp [S₁, supportFourier]
        rw [sum_insert hs_pos_not_erase, sum_erase_eq_sub hs_neg_S]
        ring
      have hS₁_step (l : ZMod p) :
          ‖supportFourier S₁ l - supportFourier S₀ l‖ ≤ 2 := by
        rw [hS₁_fourier l, add_sub_cancel_left]
        calc
          ‖ZMod.stdAddChar (l * s_pos) - ZMod.stdAddChar (l * s_neg)‖
            ≤ ‖ZMod.stdAddChar (l * s_pos)‖ + ‖ZMod.stdAddChar (l * s_neg)‖ := norm_sub_le _ _
          _ = 2 := by simp [ZMod.stdAddChar_apply]; norm_num
      have hnorm_contract : ‖target - supportFourier S₁ 1‖ < (N : ℝ) + 4 := by
        have hdiff1 : target - supportFourier S₁ 1 =
            z - (ZMod.stdAddChar s_pos - ZMod.stdAddChar s_neg) := by
          dsimp [z]
          rw [hS₁_fourier 1, one_mul, one_mul]
          ring
        rw [hdiff1]
        have hneg_antipodal : (24 / 25 : ℝ) ≤
            (ZMod.stdAddChar s_neg * conj (-sectorUnit m)).re := by
          rw [← sectorUnit_antipodal m]
          exact hcap m_opp s_neg hs_neg_cap
        have hle := antipodal_swap_step_norm_le
          (sectorUnit_norm m)
          (by simp [ZMod.stdAddChar_apply])
          (by simp [ZMod.stdAddChar_apply])
          hz4 hm_align (hcap m s_pos hs_pos_cap) hneg_antipodal
        have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
        rw [hcast] at hlt
        linarith
      have hpool₁ (m' : Fin 12) :
          N ≤ (cap m' ∩ S₁).card ∧ N ≤ (cap m' \ S₁).card := by
        constructor
        · have hsub : (cap m' ∩ S₀).erase s_neg ⊆ cap m' ∩ S₁ := by
            intro x hx
            obtain ⟨hx_ne, hx_inter⟩ := mem_erase.mp hx
            obtain ⟨hx_cap, hx_S₀⟩ := mem_inter.mp hx_inter
            exact mem_inter.mpr ⟨hx_cap, mem_insert.mpr (Or.inr (mem_erase.mpr ⟨hx_ne, hx_S₀⟩))⟩
          have hc1 : (cap m' ∩ S₀).card - 1 ≤ ((cap m' ∩ S₀).erase s_neg).card :=
            Finset.pred_card_le_card_erase
          have hc2 := Finset.card_le_card hsub
          have hp0 := (hpool m').1
          omega
        · have hsub : (cap m' \ S₀).erase s_pos ⊆ cap m' \ S₁ := by
            intro x hx
            obtain ⟨hx_ne, hx_sd⟩ := mem_erase.mp hx
            obtain ⟨hx_cap, hx_notS₀⟩ := mem_sdiff.mp hx_sd
            refine mem_sdiff.mpr ⟨hx_cap, fun hx_S₁ => ?_⟩
            rcases mem_insert.mp hx_S₁ with rfl | hx_er
            · exact hx_ne rfl
            · exact hx_notS₀ (mem_of_mem_erase hx_er)
          have hc1 : (cap m' \ S₀).card - 1 ≤ ((cap m' \ S₀).erase s_pos).card :=
            Finset.pred_card_le_card_erase
          have hc2 := Finset.card_le_card hsub
          have hp0 := (hpool m').2
          omega
      obtain ⟨S, hScard, hS1, hSdrift⟩ := ih S₁ target hnorm_contract hpool₁
      refine ⟨S, hScard.trans hS₁_card, hS1, fun l => ?_⟩
      have htri : supportFourier S l - supportFourier S₀ l =
          (supportFourier S l - supportFourier S₁ l) +
            (supportFourier S₁ l - supportFourier S₀ l) := by abel
      rw [htri]
      have hcast : 2 * ((N + 1 : ℕ) : ℝ) = 2 * (N : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      exact (norm_add_le _ _).trans (add_le_add (hSdrift l) (hS₁_step l))

end

end NemethSeberryShu
