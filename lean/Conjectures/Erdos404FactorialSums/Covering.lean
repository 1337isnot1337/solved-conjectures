import Conjectures.Erdos404FactorialSums.RunLemma
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Erdős #404, fixed start: subset sums by finite Fourier inversion

§2 of `hankel.md`. Orthogonality of the additive characters of `ZMod q` (a finite character
sum) shows that the subset sums of `u_0, …, u_{N-1}` hit every residue once the products
`∏ |1 + e(t u_j / q)|` are small at every nonzero frequency `t`; the run lemma supplies one
factor `≤ 2 exp(-2ρ²)` in every block of `⌊L⌋ + 1` consecutive terms.
-/

namespace Erdos404FactorialSums

open Finset Complex

open scoped Real

theorem addChar_sum {q : ℕ} (ψ : AddChar (ZMod q) ℂ) (S : Finset ℕ) (x : ℕ → ZMod q) :
    ψ (∑ j ∈ S, x j) = ∏ j ∈ S, ψ (x j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- Finite Fourier inversion: if every nonzero frequency has a small product, every residue is
a subset sum. -/
theorem exists_subset_sum_of_char_bound {q : ℕ} [NeZero q] (N : ℕ) (u : ℕ → ZMod q)
    (hbd : ∀ t : ZMod q, t ≠ 0 →
      ∏ j ∈ range N, ‖1 + ZMod.stdAddChar (t * u j)‖ ≤ 2 ^ N / q)
    (b : ZMod q) : ∃ S ⊆ range N, ∑ j ∈ S, u j = b := by
  classical
  by_contra hno
  push Not at hno
  set ψ : AddChar (ZMod q) ℂ := ZMod.stdAddChar with hψ
  have hzero : ∑ S ∈ (range N).powerset, ∑ t : ZMod q, ψ (t * (∑ j ∈ S, u j - b)) = 0 := by
    refine sum_eq_zero fun S hS => ?_
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),
      ite_eq_right (sub_ne_zero.mpr (hno S (mem_powerset.mp hS)))]
    simp
  have hswap : ∑ S ∈ (range N).powerset, ∑ t : ZMod q, ψ (t * (∑ j ∈ S, u j - b)) =
      ∑ t : ZMod q, ψ (-(t * b)) * ∏ j ∈ range N, (1 + ψ (t * u j)) := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [prod_one_add, Finset.mul_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, Finset.mul_sum, addChar_sum, mul_comm]
  rw [hswap, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod q))] at hzero
  simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul] at hzero
  have h2 : ∏ j ∈ range N, (1 + 1 : ℂ) = 2 ^ N := by norm_num
  rw [h2] at hzero
  have hnorm : (2 : ℝ) ^ N ≤ ∑ t ∈ univ.erase (0 : ZMod q), ∏ j ∈ range N, ‖1 + ψ (t * u j)‖ := by
    have : (2 : ℂ) ^ N = -∑ t ∈ univ.erase (0 : ZMod q),
        ψ (-(t * b)) * ∏ j ∈ range N, (1 + ψ (t * u j)) := eq_neg_of_add_eq_zero_left hzero
    have h := congrArg norm this
    rw [norm_neg, norm_pow] at h
    simp only [Complex.norm_ofNat] at h
    rw [h]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun t _ => ?_))
    rw [norm_mul, norm_prod, hψ, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
  have hsum : ∑ t ∈ univ.erase (0 : ZMod q), ∏ j ∈ range N, ‖1 + ψ (t * u j)‖ ≤
      ((q : ℝ) - 1) * (2 ^ N / q) := by
    calc _ ≤ ∑ _t ∈ univ.erase (0 : ZMod q), (2 : ℝ) ^ N / q :=
          sum_le_sum fun t ht => hbd t (ne_of_mem_erase ht)
      _ = ((q : ℝ) - 1) * (2 ^ N / q) := by
          rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul]
          have : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
          push_cast [this]; ring
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have : ((q : ℝ) - 1) * (2 ^ N / q) < 2 ^ N := by
    rw [mul_div_assoc', div_lt_iff₀ hq0]
    have : (0 : ℝ) < 2 ^ N := by positivity
    nlinarith
  linarith

/-- `|1 + e(y/q)|² ≤ 4 - 16 (y/q)²` for `|y| ≤ q/2`. -/
theorem norm_one_add_exp_sq (q : ℝ) (hq : 0 < q) (y : ℝ) (hy : 2 * |y| ≤ q) :
    ‖1 + Complex.exp (2 * π * I * y / q)‖ ^ 2 ≤ 4 - 16 * (y / q) ^ 2 := by
  set θ : ℝ := 2 * π * y / q with hθ
  have he : 2 * π * I * y / q = (θ : ℂ) * I := by rw [hθ]; push_cast; ring
  rw [he, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.add_im,
    Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_add]
  have hcs := Real.sin_sq_add_cos_sq θ
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_sq (θ / 2)
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith
  -- Jordan's inequality
  set x : ℝ := |θ| / 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hxπ : x ≤ π / 2 := by
    rw [hx, hθ, abs_div, abs_mul, abs_mul, abs_of_pos hq, abs_of_pos Real.pi_pos]
    rw [abs_two]
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := Real.pi_pos
    nlinarith
  have hj := Real.mul_le_sin hx0 hxπ
  have hsx : Real.sin (θ / 2) ^ 2 = Real.sin x ^ 2 := by
    rw [hx]
    rcases abs_cases θ with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, neg_div, Real.sin_neg, neg_sq]
  have hsin_lb : (2 / π * x) ^ 2 ≤ Real.sin x ^ 2 := by
    have : 0 ≤ 2 / π * x := by positivity
    exact pow_le_pow_left₀ this hj 2
  have hval : (2 / π * x) ^ 2 = 4 * (y / q) ^ 2 := by
    rw [hx, hθ, div_mul_eq_mul_div, mul_div_assoc', abs_div, abs_mul, abs_mul,
      abs_of_pos hq, abs_of_pos Real.pi_pos, abs_two]
    field_simp
    rw [sq_abs]; ring
  nlinarith [hcs]

/-- Explicit covering: with `L` and `ρ` from the run lemma, `N ≥ (L + 1)(ρ⁻² log q + 1)` terms
suffice. -/
theorem cover_explicit (q d : ℕ) (hq : 2 ≤ q) (hd : 1 ≤ d) (a : ℤ) (N : ℕ) (u : ℕ → ZMod q)
    (hu : ∀ j < N, IsUnit (u j)) (hrec : ∀ j, j + 1 < N → u (j + 1) = (a + j) * u j)
    (hN : (Lc q d + 1) * (Real.log q / rho q d ^ 2 + 1) ≤ N) (b : ZMod q) :
    ∃ S ⊆ range N, ∑ j ∈ S, u j = b := by
  have : NeZero q := ⟨by omega⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have hB : 0 < Bc d := by unfold Bc; positivity
  have hρ : 0 < rho q d := by unfold rho; positivity
  have hL0 : 0 ≤ Lc q d := by
    unfold Lc
    have : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ q by omega))
    positivity
  set l : ℕ := ⌊Lc q d⌋₊ + 1 with hl
  have hl1 : 1 ≤ l := by omega
  have hlL : Lc q d < l := by rw [hl]; push_cast; exact Nat.lt_floor_add_one _
  have hlL' : (l : ℝ) ≤ Lc q d + 1 := by rw [hl]; push_cast; linarith [Nat.floor_le hL0]
  set K : ℕ := N / l with hK
  refine exists_subset_sum_of_char_bound N u (fun t ht => ?_) b
  set f : ℕ → ℝ := fun j => ‖1 + ZMod.stdAddChar (t * u j)‖ with hf
  set y : ℕ → ℤ := fun j => (t * u j).valMinAbs with hy
  have hf0 : ∀ j, 0 ≤ f j := fun j => norm_nonneg _
  have hf2 : ∀ j, f j ≤ 2 := by
    intro j
    refine (norm_add_le _ _).trans ?_
    rw [ZMod.stdAddChar_apply, Circle.norm_coe, norm_one]; norm_num
  have hfy : ∀ j, f j = ‖1 + Complex.exp (2 * π * I * (y j : ℝ) / q)‖ := by
    intro j
    simp only [hf, hy]
    conv_lhs => rw [← ZMod.coe_valMinAbs (t * u j)]
    rw [ZMod.stdAddChar_coe]; push_cast; rfl
  have hy2 : ∀ j, 2 * |(y j : ℝ)| ≤ q := by
    intro j
    have := ZMod.natAbs_valMinAbs_le (t * u j)
    have h2 : 2 * (y j).natAbs ≤ q := by simp only [hy]; omega
    have : (2 * |(y j : ℝ)|) = ((2 * (y j).natAbs : ℕ) : ℝ) := by
      push_cast; rw [Nat.cast_natAbs, Int.cast_abs]
    rw [this]; exact_mod_cast h2
  have hfar : ∀ j, rho q d * q < |(y j : ℝ)| → f j ≤ 2 * Real.exp (-2 * rho q d ^ 2) := by
    intro j hj
    have hsq := norm_one_add_exp_sq q hq0 (y j) (hy2 j)
    simp only [Complex.ofReal_natCast] at hsq
    rw [← hfy] at hsq
    have hyq : rho q d ^ 2 ≤ ((y j : ℝ) / q) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have : (rho q d * q) ^ 2 ≤ |(y j : ℝ)| ^ 2 :=
        pow_le_pow_left₀ (by positivity) hj.le 2
      rw [sq_abs] at this; nlinarith
    have hexp : 1 - 4 * rho q d ^ 2 ≤ Real.exp (-4 * rho q d ^ 2) := by
      have := Real.add_one_le_exp (-4 * rho q d ^ 2); linarith
    have : f j ^ 2 ≤ (2 * Real.exp (-2 * rho q d ^ 2)) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      push_cast
      have : (2 : ℝ) * (-2 * rho q d ^ 2) = -4 * rho q d ^ 2 := by ring
      rw [this]; nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this
  -- each block contains a far term
  have hblock : ∀ s < K, ∃ j, s * l ≤ j ∧ j < s * l + l ∧ rho q d * q < |(y j : ℝ)| := by
    intro s hs
    by_contra hno
    push Not at hno
    have hKl : K * l ≤ N := Nat.div_mul_le_self N l
    have hsl : s * l + l ≤ N := by
      have : (s + 1) * l ≤ K * l := Nat.mul_le_mul_right _ (by omega)
      rw [add_mul, one_mul] at this; omega
    have := small_run_length q d (by omega) hd (a + (s * l : ℕ)) l (fun j => y (s * l + j))
      (fun j hj => by
        simp only [hy]
        rw [Ne, ZMod.valMinAbs_eq_zero]
        intro h0
        exact ht ((IsUnit.mul_left_eq_zero (hu _ (by omega))).mp h0))
      (fun j hj => by
        rw [← ZMod.intCast_eq_intCast_iff]
        simp only [hy]
        push_cast
        rw [show s * l + (j + 1) = s * l + j + 1 by ring, hrec _ (by omega)]
        push_cast; ring)
      (fun j hj => hno _ (by omega) (by omega))
    linarith
  choose! jsel hj1 hj2 hj3 using hblock
  set J := (range K).image jsel with hJ
  have hinj : Set.InjOn jsel (range K : Set ℕ) := by
    intro s hs s' hs' he
    simp only [coe_range, Set.mem_Iio] at hs hs'
    have a1 := hj1 s hs; have a2 := hj2 s hs; have b1 := hj1 s' hs'; have b2 := hj2 s' hs'
    rw [he] at a1 a2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : (s + 1) * l ≤ s' * l := Nat.mul_le_mul_right _ h
      rw [add_mul, one_mul] at this; omega
    · have : (s' + 1) * l ≤ s * l := Nat.mul_le_mul_right _ h
      rw [add_mul, one_mul] at this; omega
  have hJcard : J.card = K := by rw [hJ, card_image_of_injOn hinj, card_range]
  have hJsub : J ⊆ range N := by
    intro j hj
    rw [hJ, mem_image] at hj
    obtain ⟨s, hs, rfl⟩ := hj
    rw [mem_range] at hs ⊢
    have hKl : K * l ≤ N := Nat.div_mul_le_self N l
    have : (s + 1) * l ≤ K * l := Nat.mul_le_mul_right _ (by omega)
    have := hj2 s hs
    rw [add_mul, one_mul] at *; omega
  -- the product bound
  have hprod : ∏ j ∈ range N, f j ≤ 2 ^ N * Real.exp (-2 * rho q d ^ 2 * K) := by
    rw [← prod_sdiff hJsub]
    have h1 : ∏ j ∈ range N \ J, f j ≤ 2 ^ (N - K) := by
      calc _ ≤ ∏ _j ∈ range N \ J, (2 : ℝ) := prod_le_prod₀ (fun j _ => hf0 j) (fun j _ => hf2 j)
        _ = 2 ^ (N - K) := by rw [prod_const, card_sdiff_of_subset hJsub, card_range, hJcard]
    have h2 : ∏ j ∈ J, f j ≤ (2 * Real.exp (-2 * rho q d ^ 2)) ^ K := by
      calc _ ≤ ∏ _j ∈ J, 2 * Real.exp (-2 * rho q d ^ 2) := by
            refine prod_le_prod₀ (fun j _ => hf0 j) (fun j hj => ?_)
            rw [hJ, mem_image] at hj
            obtain ⟨s, hs, rfl⟩ := hj
            exact hfar _ (hj3 s (mem_range.mp hs))
        _ = _ := by rw [prod_const, hJcard]
    have hKN : K ≤ N := by
      have := J.card_le_card hJsub; rw [hJcard, card_range] at this; exact this
    calc (∏ j ∈ range N \ J, f j) * ∏ j ∈ J, f j
        ≤ 2 ^ (N - K) * (2 * Real.exp (-2 * rho q d ^ 2)) ^ K :=
          mul_le_mul h1 h2 (prod_nonneg fun j _ => hf0 j) (by positivity)
      _ = 2 ^ N * Real.exp (-2 * rho q d ^ 2 * K) := by
          rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hKN]
          ring_nf
  refine hprod.trans ?_
  -- enough blocks
  have hKbig : Real.log q / rho q d ^ 2 ≤ K := by
    have hlt : (N : ℝ) < (K + 1) * l := by
      have := Nat.lt_div_mul_add (a := N) (b := l) (by omega)
      rw [← hK] at this
      have : (N : ℝ) < (K * l + l : ℕ) := by exact_mod_cast this
      push_cast at this; linarith
    have hpos : 0 ≤ Real.log q / rho q d ^ 2 := by positivity
    have : (Real.log q / rho q d ^ 2 + 1) * l ≤ (K + 1) * l := by
      have := mul_le_mul_of_nonneg_left hlL' (show 0 ≤ Real.log q / rho q d ^ 2 + 1 by positivity)
      nlinarith
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
    have := le_of_mul_le_mul_right this hl0
    linarith
  rw [mul_comm (2 ^ N : ℝ), le_div_iff₀ hq0, mul_assoc]
  have : Real.exp (-2 * rho q d ^ 2 * K) * q ≤ 1 := by
    have hk : Real.log q ≤ 2 * rho q d ^ 2 * K := by
      have h1 := (div_le_iff₀ (by positivity : (0:ℝ) < rho q d ^ 2)).mp hKbig
      have h2 : 0 ≤ rho q d ^ 2 * (K : ℝ) := by positivity
      nlinarith
    calc Real.exp (-2 * rho q d ^ 2 * K) * q
        = Real.exp (-2 * rho q d ^ 2 * K) * Real.exp (Real.log q) := by rw [Real.exp_log hq0]
      _ = Real.exp (Real.log q - 2 * rho q d ^ 2 * K) := by rw [← Real.exp_add]; ring_nf
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  nlinarith

end Erdos404FactorialSums
