import Conjectures.PermExpandersAccounting
import Conjectures.PermExpandersSpectral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Explicit Fourier Analysis and Constant-Bias Lists on Cyclic Products

Provides the abelian constant-bias interface used by `synchronization.md` §1 and
`alternating.md` §2 on finite products of cyclic groups `CyclicProd b m = Multiplicative (Π i, ZMod (m i))`:
1. Explicit unitary characters `cyclicChar y x = ∏ i, exp (2πi * y_i * x_i / m_i)`.
2. Exact orthogonality & Parseval identity on `CyclicProd b m`, giving the exact equivalence
   between `HasBias S b` on `L²₀(CyclicProd b m)` and character bias `max_{y ≠ 0} ‖E_{s ∈ S} χ_y(s)‖ ≤ b`.
3. Parametric `AbelianBiasProvider` interface (compatible with `jalan-moshkovitz-abelian-bias`'s
   deterministic construction).
4. Unconditional Hoeffding existence theorem `exists_good_list_cyclicProd`:
   for every `b` and `m : Fin b → ℕ` (`∀ i, 0 < m i`), there exists a list `S` of length
   `64 * (Nat.log 2 (∏ i, m i) + 3)` in `CyclicProd b m` with `HasBias S (1 / 2)`!
-/

namespace PermExpanders

open scoped BigOperators

/-- Finite product of cyclic groups `∏_{i : Fin b} ℤ / (m i) ℤ` written multiplicatively. -/
abbrev CyclicProd (b : ℕ) (m : Fin b → ℕ) := Multiplicative (∀ i : Fin b, ZMod (m i))

section CyclicFourier

variable {b : ℕ} {m : Fin b → ℕ} [∀ i, NeZero (m i)]

/-- Explicit additive character `χ_y(x) = ∏ i, exp (2 π i * (y i).val * (x i).val / m i)`. -/
noncomputable def cyclicChar (y x : ∀ i : Fin b, ZMod (m i)) : ℂ :=
  ∏ i : Fin b, Complex.exp (2 * Real.pi * Complex.I *
    (((y i).val * (x i).val : ℕ) : ℂ) / ((m i : ℕ) : ℂ))

omit [∀ i, NeZero (m i)] in
lemma cyclicChar_norm (y x : ∀ i : Fin b, ZMod (m i)) : ‖cyclicChar y x‖ = 1 := by
  unfold cyclicChar
  rw [norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  have hrew : 2 * ↑Real.pi * Complex.I * (((y i).val * (x i).val : ℕ) : ℂ) / ((m i : ℕ) : ℂ) =
      ((2 * Real.pi * (((y i).val * (x i).val : ℕ) : ℝ) / ((m i : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

omit [∀ i, NeZero (m i)] in
lemma cyclicChar_zero_left (x : ∀ i : Fin b, ZMod (m i)) : cyclicChar 0 x = 1 := by
  unfold cyclicChar
  refine Finset.prod_eq_one fun i _ => ?_
  simp [ZMod.val_zero]

lemma cyclicChar_add_right (y x₁ x₂ : ∀ i : Fin b, ZMod (m i)) :
    cyclicChar y (x₁ + x₂) = cyclicChar y x₁ * cyclicChar y x₂ := by
  unfold cyclicChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Complex.exp_add]
  have hm_ne : ((m i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (m i))
  have hmod : ((x₁ i + x₂ i).val : ℕ) = ((x₁ i).val + (x₂ i).val) % (m i) := by
    simpa [Pi.add_apply] using ZMod.val_add (x₁ i) (x₂ i)
  let q : ℕ := ((x₁ i).val + (x₂ i).val) / (m i)
  have hdiv : ((x₁ i).val + (x₂ i).val) = q * (m i) + (x₁ i + x₂ i).val := by
    rw [hmod]
    have h := Nat.div_add_mod ((x₁ i).val + (x₂ i).val) (m i)
    rw [mul_comm] at h
    exact h.symm
  have hdiff :
      (2 * ↑Real.pi * Complex.I * (((y i).val * (x₁ i).val : ℕ) : ℂ) / ((m i : ℕ) : ℂ) +
       2 * ↑Real.pi * Complex.I * (((y i).val * (x₂ i).val : ℕ) : ℂ) / ((m i : ℕ) : ℂ)) =
      2 * ↑Real.pi * Complex.I * (((y i).val * (x₁ i + x₂ i).val : ℕ) : ℂ) / ((m i : ℕ) : ℂ) +
      (((y i).val * q : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    have hnat : (y i).val * (x₁ i).val + (y i).val * (x₂ i).val =
        (y i).val * (x₁ i + x₂ i).val + ((y i).val * q) * (m i) := by
      have := congrArg ((y i).val * ·) hdiv
      linarith
    have hC : (((y i).val * (x₁ i).val : ℕ) : ℂ) + (((y i).val * (x₂ i).val : ℕ) : ℂ) =
        (((y i).val * (x₁ i + x₂ i).val : ℕ) : ℂ) + (((y i).val * q : ℕ) : ℂ) * ((m i : ℕ) : ℂ) := by
      exact_mod_cast hnat
    calc
      2 * ↑Real.pi * Complex.I * (((y i).val * (x₁ i).val : ℕ) : ℂ) / ((m i : ℕ) : ℂ) +
          2 * ↑Real.pi * Complex.I * (((y i).val * (x₂ i).val : ℕ) : ℂ) / ((m i : ℕ) : ℂ)
          = 2 * ↑Real.pi * Complex.I *
              ((((y i).val * (x₁ i).val : ℕ) : ℂ) + (((y i).val * (x₂ i).val : ℕ) : ℂ)) /
              ((m i : ℕ) : ℂ) := by ring
      _ = 2 * ↑Real.pi * Complex.I *
              ((((y i).val * (x₁ i + x₂ i).val : ℕ) : ℂ) +
                (((y i).val * q : ℕ) : ℂ) * ((m i : ℕ) : ℂ)) /
              ((m i : ℕ) : ℂ) := by rw [hC]
      _ = 2 * ↑Real.pi * Complex.I * (((y i).val * (x₁ i + x₂ i).val : ℕ) : ℂ) / ((m i : ℕ) : ℂ) +
            (((y i).val * q : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
            field_simp [hm_ne]
  rw [hdiff, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rfl

lemma cyclicChar_neg_right (y x : ∀ i : Fin b, ZMod (m i)) :
    cyclicChar y (-x) = starRingEnd ℂ (cyclicChar y x) := by
  have h1 : cyclicChar y x * cyclicChar y (-x) = 1 := by
    rw [← cyclicChar_add_right, add_neg_cancel]
    unfold cyclicChar
    refine Finset.prod_eq_one fun i _ => by simp [ZMod.val_zero]
  have h2 : cyclicChar y x * starRingEnd ℂ (cyclicChar y x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, cyclicChar_norm]
    norm_num
  have hne : cyclicChar y x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

lemma cyclicChar_sub_left (y₁ y₂ x : ∀ i : Fin b, ZMod (m i)) :
    cyclicChar y₁ x * starRingEnd ℂ (cyclicChar y₂ x) = cyclicChar (y₁ - y₂) x := by
  have hcomm : ∀ y x : ∀ i : Fin b, ZMod (m i), cyclicChar y x = cyclicChar x y := fun y x => by
    unfold cyclicChar
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_comm (y i).val (x i).val]
  rw [hcomm y₁ x, hcomm y₂ x, hcomm (y₁ - y₂) x, ← cyclicChar_neg_right, ← cyclicChar_add_right,
    sub_eq_add_neg]

/-- Orthogonality of characters on a single cyclic factor `ZMod n`. -/
lemma sum_zmod_char_eq_zero {n : ℕ} [NeZero n] {a : ZMod n} (ha : a ≠ 0) :
    ∑ x : ZMod n, Complex.exp (2 * Real.pi * Complex.I *
      ((a.val * x.val : ℕ) : ℂ) / ((n : ℕ) : ℂ)) = 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / ((n : ℕ) : ℂ))
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hn_ne : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hdiv : (a.val : ℂ) / ((n : ℕ) : ℂ) = (k : ℂ) := by
      have : (2 * ↑Real.pi * Complex.I) * ((a.val : ℂ) / ((n : ℕ) : ℂ)) =
          (2 * ↑Real.pi * Complex.I) * (k : ℂ) := by
        linear_combination hk
      exact mul_left_cancel₀ h2pi this
    have hak : (a.val : ℂ) = (k : ℂ) * ((n : ℕ) : ℂ) := (div_eq_iff hn_ne).mp hdiv
    have hakZ : (a.val : ℤ) = k * (n : ℤ) := by exact_mod_cast hak
    have hlt : a.val < n := ZMod.val_lt a
    have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha ((ZMod.val_eq_zero a).mp h0))
    have hk_pos : 0 < k := by
      by_contra hle; push Not at hle
      have : k * (n : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (Int.natCast_nonneg n)
      omega
    have hk_ge : 1 ≤ k := by omega
    have : (n : ℤ) ≤ k * (n : ℤ) := by nlinarith
    omega
  -- Sum equals `∑ j ∈ Finset.range n, ζ ^ j = (ζ^n - 1) / (ζ - 1) = 0`.
  have hpow_eq : ∀ x : ZMod n,
      Complex.exp (2 * Real.pi * Complex.I * ((a.val * x.val : ℕ) : ℂ) / ((n : ℕ) : ℂ)) =
      ζ ^ x.val := by
    intro x
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  simp_rw [hpow_eq]
  have hsum_range : ∑ x : ZMod n, ζ ^ x.val = ∑ j ∈ Finset.range n, ζ ^ j := by
    let eVal : ZMod n ≃ Fin n :=
      { toFun := fun x => ⟨x.val, ZMod.val_lt x⟩
        invFun := fun j => (j.1 : ZMod n)
        left_inv := fun x => ZMod.natCast_zmod_val x
        right_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt) }
    refine Fintype.sum_equiv eVal (fun x => ζ ^ x.val) (fun j : Fin n => ζ ^ j.1) (fun _ => rfl) |>.trans ?_
    rw [Fin.sum_univ_eq_sum_range]
  rw [hsum_range, geom_sum_eq hζ_ne]
  have hζn : ζ ^ n = 1 := by
    rw [← Complex.exp_nat_mul]
    have hn_ne : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hrew : (n : ℂ) * (2 * ↑Real.pi * Complex.I * (a.val : ℂ) / (n : ℂ)) =
        (a.val : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      field_simp [hn_ne]
    rw [hrew, Complex.exp_nat_mul_two_pi_mul_I]
  rw [hζn, sub_self, zero_div]

/-- Orthogonality of `cyclicChar`: `∑ x, cyclicChar y x = 0` for `y ≠ 0`. -/
theorem sum_cyclicChar_eq_zero {y : ∀ i : Fin b, ZMod (m i)} (hy : y ≠ 0) :
    ∑ x : ∀ i : Fin b, ZMod (m i), cyclicChar y x = 0 := by
  have hex : ∃ i : Fin b, y i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hy (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  unfold cyclicChar
  rw [← Fintype.prod_sum (fun i (xi : ZMod (m i)) =>
    Complex.exp (2 * Real.pi * Complex.I * (((y i).val * xi.val : ℕ) : ℂ) / ((m i : ℕ) : ℂ)))]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (sum_zmod_char_eq_zero hi₀)

/-- Parseval identity on `∀ i : Fin b, ZMod (m i)`:
`∑ y, ‖∑ x, f x * star (cyclicChar y x)‖^2 = |A| * ∑ x, ‖f x‖^2`. -/
theorem cyclicProd_parseval (f : (∀ i : Fin b, ZMod (m i)) → ℂ) :
    ∑ y : ∀ i : Fin b, ZMod (m i),
      ‖∑ x : ∀ i : Fin b, ZMod (m i), f x * starRingEnd ℂ (cyclicChar y x)‖ ^ 2 =
    (Fintype.card (∀ i : Fin b, ZMod (m i)) : ℝ) * ∑ x : ∀ i : Fin b, ZMod (m i), ‖f x‖ ^ 2 := by
  -- Prove the complex-valued identity first and take real parts.
  have hC :
      ∑ y : ∀ i : Fin b, ZMod (m i),
        (∑ x₁, f x₁ * starRingEnd ℂ (cyclicChar y x₁)) *
        starRingEnd ℂ (∑ x₂, f x₂ * starRingEnd ℂ (cyclicChar y x₂)) =
      (Fintype.card (∀ i : Fin b, ZMod (m i)) : ℂ) *
        ∑ x : ∀ i : Fin b, ZMod (m i), f x * starRingEnd ℂ (f x) := by
    have hexp : ∀ y : ∀ i : Fin b, ZMod (m i),
        (∑ x₁, f x₁ * starRingEnd ℂ (cyclicChar y x₁)) *
        starRingEnd ℂ (∑ x₂, f x₂ * starRingEnd ℂ (cyclicChar y x₂)) =
        ∑ x₁, ∑ x₂, (f x₁ * starRingEnd ℂ (f x₂)) * cyclicChar (x₂ - x₁) y := by
      intro y
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [map_mul, starRingEnd_self_apply]
      have hcomm : ∀ a c : ∀ i : Fin b, ZMod (m i), cyclicChar a c = cyclicChar c a := fun a c => by
        unfold cyclicChar
        refine Finset.prod_congr rfl fun i _ => by rw [mul_comm (a i).val (c i).val]
      have hchar : starRingEnd ℂ (cyclicChar y x₁) * cyclicChar y x₂ = cyclicChar (x₂ - x₁) y := by
        rw [mul_comm, hcomm y x₂, hcomm y x₁, cyclicChar_sub_left]
      linear_combination (f x₁ * starRingEnd ℂ (f x₂)) * hchar
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∑ x₁, ∑ y, ∑ x₂, (f x₁ * starRingEnd ℂ (f x₂)) * cyclicChar (x₂ - x₁) y =
        ∑ x₁, ∑ x₂, (f x₁ * starRingEnd ℂ (f x₂)) * ∑ y, cyclicChar (x₂ - x₁) y := by
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [← Finset.mul_sum]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_eq_single x₁]
    · simp only [sub_self, cyclicChar_zero_left, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one]
      ring
    · intro x₂ _ hne
      rw [sum_cyclicChar_eq_zero (sub_ne_zero.mpr hne), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ x₁) hnot
  have hre := congrArg Complex.re hC
  have hL : (∑ y, (∑ x₁, f x₁ * starRingEnd ℂ (cyclicChar y x₁)) *
      starRingEnd ℂ (∑ x₂, f x₂ * starRingEnd ℂ (cyclicChar y x₂))).re =
      ∑ y, ‖∑ x, f x * starRingEnd ℂ (cyclicChar y x)‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hR : ((Fintype.card (∀ i : Fin b, ZMod (m i)) : ℂ) *
      ∑ x, f x * starRingEnd ℂ (f x)).re =
      (Fintype.card (∀ i : Fin b, ZMod (m i)) : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
    have hsum : ∑ x, f x * starRingEnd ℂ (f x) = ((∑ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  linarith

/-- **Character-Bias to Regular-Representation Bias Transfer:**
If a nonempty list `S : Fin k → CyclicProd b m` satisfies
`‖(1/k) ∑_j cyclicChar y (toAdd (S j))‖ ≤ β` for every `y ≠ 0`, then `HasBias S β`! -/
theorem hasBias_of_cyclicChar_bound {k : ℕ} (hk : 0 < k)
    (S : Fin k → CyclicProd b m) {β : ℝ} (hβ : 0 ≤ β)
    (hchar : ∀ y : ∀ i : Fin b, ZMod (m i), y ≠ 0 →
      ‖(∑ j : Fin k, cyclicChar y (Multiplicative.toAdd (S j))) / (k : ℂ)‖ ≤ β) :
    HasBias S β := by
  rw [hasBias_iff_hasBiasC]
  refine ⟨hk, hβ, fun f hf => ?_⟩
  let A := ∀ i : Fin b, ZMod (m i)
  let fA : A → ℂ := fun x => f (Multiplicative.ofAdd x)
  let TfA : A → ℂ := fun x => cayleyAvgC S f (Multiplicative.ofAdd x)
  have hcard_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Fourier coefficient of `TfA` at `y` is `(avg χ_y(S)) * f̂(y)`!
  have hhat : ∀ y : A,
      ∑ x : A, TfA x * starRingEnd ℂ (cyclicChar y x) =
        ((∑ j : Fin k, starRingEnd ℂ (cyclicChar y (Multiplicative.toAdd (S j)))) / (k : ℂ)) *
        (∑ x : A, fA x * starRingEnd ℂ (cyclicChar y x)) := by
    intro y
    unfold TfA cayleyAvgC
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    let sj : A := Multiplicative.toAdd (S j)
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft (-sj)) _ _ fun x => ?_
    have hval : (S j)⁻¹ * Multiplicative.ofAdd x = Multiplicative.ofAdd (-sj + x) := by
      dsimp only [sj]
      rw [ofAdd_add, ofAdd_neg, ofAdd_toAdd]
    have hch : starRingEnd ℂ (cyclicChar y x) =
        starRingEnd ℂ (cyclicChar y sj) * starRingEnd ℂ (cyclicChar y (-sj + x)) := by
      have : x = sj + (-sj + x) := by abel
      conv_lhs => rw [this, cyclicChar_add_right, map_mul]
    change f ((S j)⁻¹ * Multiplicative.ofAdd x) * starRingEnd ℂ (cyclicChar y x) =
      starRingEnd ℂ (cyclicChar y sj) * (fA (-sj + x) * starRingEnd ℂ (cyclicChar y (-sj + x)))
    rw [hval, hch]
    dsimp only [fA]
    ring
  have hf0 : ∑ x : A, fA x * starRingEnd ℂ (cyclicChar 0 x) = 0 := by
    simp only [cyclicChar_zero_left, map_one, mul_one]
    exact Fintype.sum_equiv Multiplicative.ofAdd _ _ (fun _ => rfl) |>.trans hf
  have hP1 := cyclicProd_parseval TfA
  have hP2 := cyclicProd_parseval fA
  have hle : ∑ y : A, ‖∑ x : A, TfA x * starRingEnd ℂ (cyclicChar y x)‖ ^ 2 ≤
      β ^ 2 * ∑ y : A, ‖∑ x : A, fA x * starRingEnd ℂ (cyclicChar y x)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [hhat y, norm_mul, mul_pow]
    by_cases hy : y = 0
    · subst hy; rw [hf0, norm_zero, zero_pow (by norm_num), mul_zero, mul_zero]
    · have hnorm_conj :
          ‖(∑ j : Fin k, starRingEnd ℂ (cyclicChar y (Multiplicative.toAdd (S j)))) / (k : ℂ)‖ =
          ‖(∑ j : Fin k, cyclicChar y (Multiplicative.toAdd (S j))) / (k : ℂ)‖ := by
        have h1 : (∑ j : Fin k, starRingEnd ℂ (cyclicChar y (Multiplicative.toAdd (S j)))) / (k : ℂ) =
            starRingEnd ℂ ((∑ j : Fin k, cyclicChar y (Multiplicative.toAdd (S j))) / (k : ℂ)) := by
          rw [map_div₀, map_sum, map_natCast]
        rw [h1, Complex.norm_conj]
      rw [hnorm_conj]
      have hb := hchar y hy
      exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg ((∑ j : Fin k,
        cyclicChar y (Multiplicative.toAdd (S j))) / (k : ℂ))]) (sq_nonneg _)
  rw [hP1, hP2] at hle
  have hnorm1 : normSqC (cayleyAvgC S f) = ∑ x : A, ‖TfA x‖ ^ 2 :=
    (Fintype.sum_equiv Multiplicative.ofAdd _ _ (fun _ => rfl)).symm
  have hnorm2 : normSqC f = ∑ x : A, ‖fA x‖ ^ 2 :=
    (Fintype.sum_equiv Multiplicative.ofAdd _ _ (fun _ => rfl)).symm
  rw [hnorm1, hnorm2]
  nlinarith

end CyclicFourier

section AbelianConstantBias

/-- Parametric interface for a constant-bias generator on products of cyclic groups
(`synchronization.md` §1, `alternating.md` §2; compatible with `jalan-moshkovitz-abelian-bias`). -/
def AbelianBiasProvider (C_ab : ℕ) : Prop :=
  ∀ (b : ℕ) (m : Fin b → ℕ) [∀ i, NeZero (m i)],
    ∃ (k : ℕ) (S : Fin k → CyclicProd b m),
      k ≤ C_ab * (Nat.log 2 (∏ i : Fin b, m i) + 3) ∧ IsGoodList S

/-- **Unconditional Constant-Bias Theorem for Cyclic Products:**
For EVERY `b` and `m : Fin b → ℕ` (`∀ i, 0 < m i`), there exists a good list `S` in
`CyclicProd b m` of length `k = 64 * (Nat.log 2 (∏ i, m i) + 3)` (`HasBias S (1 / 2)`),
proved unconditionally by elementary finite-sum Hoeffding + explicit DFT! -/
theorem exists_good_list_cyclicProd (b : ℕ) (m : Fin b → ℕ) [∀ i, NeZero (m i)] :
    ∃ S : Fin (64 * (Nat.log 2 (∏ i : Fin b, m i) + 3)) → CyclicProd b m,
      IsGoodList S := by
  classical
  let A := ∀ i : Fin b, ZMod (m i)
  let N : ℕ := Fintype.card A
  have hN_eq : N = ∏ i : Fin b, m i := by
    simp [N, A, Fintype.card_pi, ZMod.card]
  let t : ℕ := Nat.log 2 (∏ i : Fin b, m i) + 3
  let k : ℕ := 64 * t
  have hk_pos : 0 < k := by dsimp only [k, t]; omega
  -- Helper: Hoeffding tail count for a mean-zero bounded function `u : A → [-1, 1]`.
  have hhoeff : ∀ u : A → ℝ, (∑ x : A, u x = 0) → (∀ x : A, |u x| ≤ 1) →
      ((Finset.univ.filter (fun vec : Fin k → A =>
          (k : ℝ) / 4 < ∑ j : Fin k, u (vec j))).card : ℝ) ≤
        (N : ℝ) ^ k * Real.exp (-(t : ℝ)) := by
    intro u hu_zm hu_bd
    let lam : ℝ := 1 / 8
    -- Step 1: Single-coordinate MGF bound `∑_x exp (lam * u x) ≤ N * exp (lam^2)`.
    have hmgf1 : ∑ x : A, Real.exp (lam * u x) ≤ (N : ℝ) * Real.exp (lam ^ 2) := by
      have hterm : ∀ x : A, Real.exp (lam * u x) ≤ 1 + lam * u x + lam ^ 2 := by
        intro x
        have habs : |lam * u x| ≤ 1 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < lam)]
          dsimp only [lam]
          linarith [hu_bd x]
        have h1 := exp_le_one_add_add_sq habs
        have hsq : (u x) ^ 2 ≤ 1 := by
          have := abs_le.mp (hu_bd x)
          nlinarith
        have h2 : (lam * u x) ^ 2 ≤ lam ^ 2 := by
          rw [mul_pow]; nlinarith [sq_nonneg lam]
        linarith
      calc
        ∑ x : A, Real.exp (lam * u x)
            ≤ ∑ x : A, (1 + lam * u x + lam ^ 2) := Finset.sum_le_sum fun x _ => hterm x
        _ = (N : ℝ) * (1 + lam ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.mul_sum, hu_zm, mul_zero, add_zero]
            change (N : ℝ) * 1 + (N : ℝ) * lam ^ 2 = (N : ℝ) * (1 + lam ^ 2)
            ring
        _ ≤ (N : ℝ) * Real.exp (lam ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (lam ^ 2)]) (Nat.cast_nonneg N)
    -- Step 2: Product MGF over `Fin k → A`.
    have hmgfk : ∑ vec : Fin k → A, Real.exp (lam * ∑ j : Fin k, u (vec j)) ≤
        ((N : ℝ) * Real.exp (lam ^ 2)) ^ k := by
      have hprod : ∑ vec : Fin k → A, Real.exp (lam * ∑ j : Fin k, u (vec j)) =
          ∏ _j : Fin k, ∑ x : A, Real.exp (lam * u x) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun vec _ => ?_
        rw [Finset.mul_sum, Real.exp_sum]
      rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hmgf1 k
    -- Step 3: Markov inequality on the filtered bad set.
    let bad := Finset.univ.filter (fun vec : Fin k → A => (k : ℝ) / 4 < ∑ j : Fin k, u (vec j))
    have hmarkov : (bad.card : ℝ) * Real.exp (lam * ((k : ℝ) / 4)) ≤
        ∑ vec : Fin k → A, Real.exp (lam * ∑ j : Fin k, u (vec j)) := by
      calc
        (bad.card : ℝ) * Real.exp (lam * ((k : ℝ) / 4))
            = ∑ _vec ∈ bad, Real.exp (lam * ((k : ℝ) / 4)) := by simp
        _ ≤ ∑ vec ∈ bad, Real.exp (lam * ∑ j : Fin k, u (vec j)) := by
            refine Finset.sum_le_sum fun vec hvec => ?_
            have hgt : (k : ℝ) / 4 < ∑ j : Fin k, u (vec j) := (Finset.mem_filter.mp hvec).2
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgt.le (by norm_num))
        _ ≤ ∑ vec : Fin k → A, Real.exp (lam * ∑ j : Fin k, u (vec j)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
    have hcomb : (bad.card : ℝ) * Real.exp (lam * ((k : ℝ) / 4)) ≤
        (N : ℝ) ^ k * Real.exp ((k : ℝ) * lam ^ 2) := by
      have hpow : ((N : ℝ) * Real.exp (lam ^ 2)) ^ k =
          (N : ℝ) ^ k * Real.exp ((k : ℝ) * lam ^ 2) := by
        rw [mul_pow, ← Real.exp_nat_mul]
      exact hmarkov.trans (hpow ▸ hmgfk)
    have hexp_pos : 0 < Real.exp (lam * ((k : ℝ) / 4)) := Real.exp_pos _
    have hdiv : (bad.card : ℝ) ≤
        (N : ℝ) ^ k * (Real.exp ((k : ℝ) * lam ^ 2) / Real.exp (lam * ((k : ℝ) / 4))) := by
      rw [← mul_div_assoc, le_div_iff₀ hexp_pos]
      exact hcomb
    have hexp_eq : Real.exp ((k : ℝ) * lam ^ 2) / Real.exp (lam * ((k : ℝ) / 4)) =
        Real.exp (-(t : ℝ)) := by
      rw [← Real.exp_sub]
      congr 1
      have hkR : (k : ℝ) = 64 * (t : ℝ) := by exact_mod_cast (rfl : k = 64 * t)
      dsimp only [lam]
      rw [hkR]
      ring
    rwa [hexp_eq] at hdiv
  -- Union bound over all `4 * (N - 1)` signed Re/Im parts of nontrivial characters `y ≠ 0`.
  let nonZero : Finset A := Finset.univ.erase 0
  let badAll : Finset (Fin k → A) :=
    nonZero.biUnion fun y =>
      (Finset.univ.filter (fun vec : Fin k → A =>
        (k : ℝ) / 4 < ∑ j : Fin k, (cyclicChar y (vec j)).re)) ∪
      (Finset.univ.filter (fun vec : Fin k → A =>
        (k : ℝ) / 4 < ∑ j : Fin k, -(cyclicChar y (vec j)).re)) ∪
      (Finset.univ.filter (fun vec : Fin k → A =>
        (k : ℝ) / 4 < ∑ j : Fin k, (cyclicChar y (vec j)).im)) ∪
      (Finset.univ.filter (fun vec : Fin k → A =>
        (k : ℝ) / 4 < ∑ j : Fin k, -(cyclicChar y (vec j)).im))
  have hbad_lt : (badAll.card : ℝ) < (N : ℝ) ^ k := by
    have h1 : (badAll.card : ℝ) ≤
        ∑ y ∈ nonZero, (4 * ((N : ℝ) ^ k * Real.exp (-(t : ℝ)))) := by
      have hbi : badAll.card ≤
          ∑ y ∈ nonZero,
            (((Finset.univ.filter (fun vec : Fin k → A =>
                (k : ℝ) / 4 < ∑ j : Fin k, (cyclicChar y (vec j)).re)) ∪
              (Finset.univ.filter (fun vec : Fin k → A =>
                (k : ℝ) / 4 < ∑ j : Fin k, -(cyclicChar y (vec j)).re)) ∪
              (Finset.univ.filter (fun vec : Fin k → A =>
                (k : ℝ) / 4 < ∑ j : Fin k, (cyclicChar y (vec j)).im)) ∪
              (Finset.univ.filter (fun vec : Fin k → A =>
                (k : ℝ) / 4 < ∑ j : Fin k, -(cyclicChar y (vec j)).im))).card) :=
        Finset.card_biUnion_le
      have hbiR := (Nat.cast_le (α := ℝ)).mpr hbi
      refine hbiR.trans ?_
      push_cast
      refine Finset.sum_le_sum fun y hy => ?_
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
      have hsum0 := sum_cyclicChar_eq_zero hy0
      have hre0 : ∑ x : A, (cyclicChar y x).re = 0 := by
        simpa [Complex.re_sum] using congrArg Complex.re hsum0
      have him0 : ∑ x : A, (cyclicChar y x).im = 0 := by
        simpa [Complex.im_sum] using congrArg Complex.im hsum0
      have hre_bd : ∀ x : A, |(cyclicChar y x).re| ≤ 1 := fun x =>
        (Complex.abs_re_le_norm _).trans_eq (cyclicChar_norm y x)
      have him_bd : ∀ x : A, |(cyclicChar y x).im| ≤ 1 := fun x =>
        (Complex.abs_im_le_norm _).trans_eq (cyclicChar_norm y x)
      have hc1 := hhoeff (fun x => (cyclicChar y x).re) hre0 hre_bd
      have hc2 := hhoeff (fun x => -(cyclicChar y x).re)
        (by rw [Finset.sum_neg_distrib, hre0, neg_zero])
        (fun x => by simpa [abs_neg] using hre_bd x)
      have hc3 := hhoeff (fun x => (cyclicChar y x).im) him0 him_bd
      have hc4 := hhoeff (fun x => -(cyclicChar y x).im)
        (by rw [Finset.sum_neg_distrib, him0, neg_zero])
        (fun x => by simpa [abs_neg] using him_bd x)
      have hunion4 : ∀ s₁ s₂ s₃ s₄ : Finset (Fin k → A),
          ((s₁ ∪ s₂ ∪ s₃ ∪ s₄).card : ℝ) ≤ (s₁.card : ℝ) + (s₂.card : ℝ) + (s₃.card : ℝ) + (s₄.card : ℝ) := by
        intro s₁ s₂ s₃ s₄
        have h := Finset.card_union_le (s₁ ∪ s₂ ∪ s₃) s₄
        have h' := Finset.card_union_le (s₁ ∪ s₂) s₃
        have h'' := Finset.card_union_le s₁ s₂
        have : (s₁ ∪ s₂ ∪ s₃ ∪ s₄).card ≤ s₁.card + s₂.card + s₃.card + s₄.card := by omega
        exact_mod_cast this
      exact (hunion4 _ _ _ _).trans (by linarith)
    have hcard_nz : (nonZero.card : ℝ) ≤ (N : ℝ) := by
      have : nonZero.card ≤ N := by
        simpa [N] using Finset.card_le_univ nonZero
      exact_mod_cast this
    have h4N : 4 * (N : ℝ) < Real.exp (t : ℝ) := by
      have hlt2 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
      have h4N_lt : 4 * N < 2 ^ t := by
        have ht_eq : t = Nat.log 2 N + 3 := by simp [t, hN_eq]
        rw [ht_eq, show Nat.log 2 N + 3 = (Nat.log 2 N + 1) + 2 by omega, pow_add]
        omega
      have h4NR : 4 * (N : ℝ) < (2 : ℝ) ^ t := by exact_mod_cast h4N_lt
      have he2 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have hpow_e : (2 : ℝ) ^ t < Real.exp (t : ℝ) := by
        rw [show Real.exp (t : ℝ) = (Real.exp 1) ^ t by rw [← Real.exp_nat_mul, mul_one]]
        exact pow_lt_pow_left₀ he2 (by norm_num) (by dsimp only [t]; omega)
      exact h4NR.trans hpow_e
    have h4N_exp : 4 * (N : ℝ) * Real.exp (-(t : ℝ)) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      exact h4N
    have hNk_pos : (0 : ℝ) < (N : ℝ) ^ k := by positivity
    calc
      (badAll.card : ℝ)
          ≤ (nonZero.card : ℝ) * (4 * ((N : ℝ) ^ k * Real.exp (-(t : ℝ)))) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using h1
      _ ≤ (N : ℝ) * (4 * ((N : ℝ) ^ k * Real.exp (-(t : ℝ)))) := by
            gcongr
      _ = (4 * (N : ℝ) * Real.exp (-(t : ℝ))) * (N : ℝ) ^ k := by ring
      _ < 1 * (N : ℝ) ^ k := mul_lt_mul_of_pos_right h4N_exp hNk_pos
      _ = (N : ℝ) ^ k := one_mul _
  -- Hence there exists a good tuple `vec ∉ badAll`.
  have hex_good : ∃ vec : Fin k → A, vec ∉ badAll := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin k → A)) ⊆ badAll := fun v _ => hall v
    have hle : Fintype.card (Fin k → A) ≤ badAll.card := by
      simpa using Finset.card_le_card hsub
    have hcard_fun : Fintype.card (Fin k → A) = N ^ k := by
      simp [N, Fintype.card_fin]
    rw [hcard_fun] at hle
    have hleR : (N : ℝ) ^ k ≤ (badAll.card : ℝ) := by exact_mod_cast hle
    linarith
  obtain ⟨vec, hvec⟩ := hex_good
  refine ⟨fun j => Multiplicative.ofAdd (vec j), ?_⟩
  refine hasBias_of_cyclicChar_bound hk_pos _ (by norm_num) fun y hy => ?_
  have hy_mem : y ∈ nonZero := Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩
  have hre_hi : ∑ j : Fin k, (cyclicChar y (vec j)).re ≤ (k : ℝ) / 4 := by
    by_contra hgt; push Not at hgt
    exact hvec (Finset.mem_biUnion.mpr ⟨y, hy_mem,
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ vec, hgt⟩)))⟩)
  have hre_lo : -((k : ℝ) / 4) ≤ ∑ j : Fin k, (cyclicChar y (vec j)).re := by
    by_contra hlt; push Not at hlt
    have hgt : (k : ℝ) / 4 < ∑ j : Fin k, -(cyclicChar y (vec j)).re := by
      rw [Finset.sum_neg_distrib]; linarith
    exact hvec (Finset.mem_biUnion.mpr ⟨y, hy_mem,
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ vec, hgt⟩)))⟩)
  have him_hi : ∑ j : Fin k, (cyclicChar y (vec j)).im ≤ (k : ℝ) / 4 := by
    by_contra hgt; push Not at hgt
    exact hvec (Finset.mem_biUnion.mpr ⟨y, hy_mem,
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ vec, hgt⟩))⟩)
  have him_lo : -((k : ℝ) / 4) ≤ ∑ j : Fin k, (cyclicChar y (vec j)).im := by
    by_contra hlt; push Not at hlt
    have hgt : (k : ℝ) / 4 < ∑ j : Fin k, -(cyclicChar y (vec j)).im := by
      rw [Finset.sum_neg_distrib]; linarith
    exact hvec (Finset.mem_biUnion.mpr ⟨y, hy_mem,
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ vec, hgt⟩)⟩)
  let Z : ℂ := (∑ j : Fin k, cyclicChar y (vec j)) / (k : ℂ)
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hZre : |Z.re| ≤ 1 / 4 := by
    have h1 : Z.re = (∑ j : Fin k, (cyclicChar y (vec j)).re) / (k : ℝ) := by
      simp [Z, Complex.re_sum]
    rw [h1, abs_div, abs_of_pos hk_posR, div_le_iff₀ hk_posR, abs_le]
    constructor <;> linarith
  have hZim : |Z.im| ≤ 1 / 4 := by
    have h1 : Z.im = (∑ j : Fin k, (cyclicChar y (vec j)).im) / (k : ℝ) := by
      simp [Z, Complex.im_sum]
    rw [h1, abs_div, abs_of_pos hk_posR, div_le_iff₀ hk_posR, abs_le]
    constructor <;> linarith
  have hZsq : ‖Z‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : Z.re * Z.re ≤ (1 / 4 : ℝ) ^ 2 := by
      have := abs_le.mp hZre; nlinarith
    have h2 : Z.im * Z.im ≤ (1 / 4 : ℝ) ^ 2 := by
      have := abs_le.mp hZim; nlinarith
    linarith
  change ‖Z‖ ≤ 1 / 2
  nlinarith [norm_nonneg Z]

/-- Unconditional habitation of `AbelianBiasProvider 64`. -/
theorem abelianBiasProvider_64 : AbelianBiasProvider 64 := by
  intro b m _
  obtain ⟨S, hS⟩ := exists_good_list_cyclicProd b m
  exact ⟨64 * (Nat.log 2 (∏ i : Fin b, m i) + 3), S, le_rfl, hS⟩

end AbelianConstantBias

end PermExpanders
