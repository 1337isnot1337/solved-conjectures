import Conjectures.AbelianPlanarDifferenceSets.Cases
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Orders with all three axes cyclic at three

Counting the triples of the orientation formula: `O(X ^ (1/3) log X)` orders up to `X`.
-/

namespace AbelianPlanarDifferenceSets

open Finset
open scoped Classical

theorem sum_rpow_le (M : ℕ) :
    ∑ k ∈ range M, ((k : ℝ) + 1) ^ (-(3 / 4) : ℝ) ≤ 4 * (M : ℝ) ^ (1 / 4 : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    have hM : (0 : ℝ) ≤ M := by positivity
    set x := (M : ℝ) ^ (1 / 4 : ℝ) with hx
    set y := ((M : ℝ) + 1) ^ (1 / 4 : ℝ) with hy
    have hx0 : 0 ≤ x := by positivity
    have hy0 : 0 < y := by positivity
    have hx4 : x ^ 4 = M := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hM]; norm_num
    have hy4 : y ^ 4 = M + 1 := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hxy : x ≤ y := Real.rpow_le_rpow hM (by linarith) (by norm_num)
    have e : ((M : ℝ) + 1) ^ (-(3 / 4) : ℝ) = 1 / y ^ 3 := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.rpow_neg (by positivity)]
      norm_num
    rw [e]
    push_cast
    have h1 : 1 / y ^ 3 ≤ 4 * (y - x) := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : 1 = (y - x) * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3) := by
        linear_combination hx4 - hy4
      have h3 : y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3 ≤ 4 * y ^ 3 := by
        have a1 : y ^ 2 * x ≤ y ^ 2 * y := by gcongr
        have a2 : y * x ^ 2 ≤ y * y ^ 2 := by gcongr
        have a3 : x ^ 3 ≤ y ^ 3 := by gcongr
        nlinarith
      calc (1 : ℝ) = (y - x) * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3) := h2
        _ ≤ (y - x) * (4 * y ^ 3) := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = _ := by ring
    linarith

theorem sum_divisor_rpow (D : ℕ) :
    ∑ d ∈ Icc 1 D, (#d.divisors : ℝ) * (d : ℝ) ^ (-(3 / 4) : ℝ) ≤
      4 * (D : ℝ) ^ (1 / 4 : ℝ) * (1 + Real.log D) := by
  have h1 : ∀ d ∈ Icc 1 D, (#d.divisors : ℝ) * (d : ℝ) ^ (-(3 / 4) : ℝ) =
      ∑ j ∈ Icc 1 D, if j ∣ d then (d : ℝ) ^ (-(3 / 4) : ℝ) else 0 := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_Icc.1 hd
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 2
    apply congrArg
    ext j
    rw [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨h, h0⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hd2⟩, h⟩
    · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ j ∈ Icc 1 D, (∑ d ∈ Icc 1 D, if j ∣ d then (d : ℝ) ^ (-(3 / 4) : ℝ) else 0) ≤
      4 * (D : ℝ) ^ (1 / 4 : ℝ) * (j : ℝ)⁻¹ := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Icc.1 hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
    rw [← sum_filter]
    have h3 : (Icc 1 D).filter (fun d => j ∣ d) = (range (D / j)).image (fun k => j * (k + 1)) := by
      ext d
      rw [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨h4, h5⟩, k, rfl⟩
        have hk : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at h4; omega
        refine ⟨k - 1, mem_range.2 ?_, by rw [Nat.sub_add_cancel hk]⟩
        have : k ≤ D / j := (Nat.le_div_iff_mul_le hj1).2 (by rw [mul_comm]; exact h5)
        omega
      · rintro ⟨k, hk, rfl⟩
        have h4 := mem_range.1 hk
        refine ⟨⟨Nat.mul_pos hj1 (Nat.succ_pos _), ?_⟩, Dvd.intro _ rfl⟩
        calc j * (k + 1) ≤ j * (D / j) := Nat.mul_le_mul_left _ h4
          _ ≤ D := Nat.mul_div_le _ _
    rw [h3, sum_image (by
      intro a _ b _ hab
      have := Nat.eq_of_mul_eq_mul_left hj1 hab
      omega)]
    have h4 : ∀ k ∈ range (D / j), ((j * (k + 1) : ℕ) : ℝ) ^ (-(3 / 4) : ℝ) =
        (j : ℝ) ^ (-(3 / 4) : ℝ) * ((k : ℝ) + 1) ^ (-(3 / 4) : ℝ) := by
      intro k _
      push_cast
      rw [Real.mul_rpow hj0.le (by positivity)]
    rw [sum_congr rfl h4, ← mul_sum]
    calc _ ≤ (j : ℝ) ^ (-(3 / 4) : ℝ) * (4 * ((D / j : ℕ) : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_rpow_le _) (by positivity)
      _ ≤ (j : ℝ) ^ (-(3 / 4) : ℝ) * (4 * ((D : ℝ) / j) ^ (1 / 4 : ℝ)) := by
          gcongr
          exact Nat.cast_div_le
      _ = 4 * (D : ℝ) ^ (1 / 4 : ℝ) * (j : ℝ)⁻¹ := by
          have h5 : ((D : ℝ) / j) ^ (1 / 4 : ℝ) =
              (D : ℝ) ^ (1 / 4 : ℝ) * (j : ℝ) ^ (-(1 / 4) : ℝ) := by
            rw [Real.div_rpow (by positivity) hj0.le, Real.rpow_neg hj0.le]; rfl
          rw [h5, ← Real.rpow_neg_one (j : ℝ)]
          have : (j : ℝ) ^ (-1 : ℝ) = (j : ℝ) ^ (-(3 / 4) : ℝ) * (j : ℝ) ^ (-(1 / 4) : ℝ) := by
            rw [← Real.rpow_add hj0]; norm_num
          rw [this]; ring
  refine (sum_le_sum h2).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have := harmonic_le_one_add_log D
  rw [harmonic_eq_sum_Icc] at this
  push_cast at this
  exact this

/-- Parametrization of the oriented triples by `c` and the smaller difference. -/
theorem Oriented.param {n g a b c : ℕ} (hg : g = 1 ∨ g = 3) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : Oriented n g a b c) :
    ∃ d e : ℕ, 1 ≤ d ∧ d ≤ e ∧ ((a = c + d ∧ b = c + e) ∨ (a = c + e ∧ b = c + d)) ∧
      (d : ℤ) * e = c ^ 2 + c + 1 - g ∧ (g : ℤ) * n = (v c : ℕ) * (2 * c + d + e + 1) - g * (c + 1)
      := by
  obtain ⟨h1, h2⟩ := h
  have hg' : (g : ℤ) ≤ 3 := by rcases hg with rfl | rfl <;> norm_num
  have ha' : (2 : ℤ) ≤ a := by exact_mod_cast ha
  have hb' : (2 : ℤ) ≤ b := by exact_mod_cast hb
  have hc' : (2 : ℤ) ≤ c := by exact_mod_cast hc
  have hp : ((a : ℤ) - c) * (b - c) = c ^ 2 + c + 1 - g := by linear_combination h1
  have hac : c < a := by
    by_contra hcon
    have h3 : (a : ℤ) ≤ c := by exact_mod_cast not_lt.1 hcon
    have h4 : (b : ℤ) ≤ c := by
      by_contra h5
      push Not at h5
      nlinarith
    have : ((c : ℤ) - a) * (c - b) ≤ (c - 2) * (c - 2) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  have hbc : c < b := by
    by_contra hcon
    have h3 : (b : ℤ) ≤ c := by exact_mod_cast not_lt.1 hcon
    have h4 : (c : ℤ) < a := by exact_mod_cast hac
    nlinarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hac
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hbc
  push_cast at hp h2
  rcases le_total d e with h3 | h3
  · exact ⟨d + 1, e + 1, by omega, by omega, Or.inl ⟨by ring, by ring⟩,
      by push_cast; linear_combination hp, by push_cast; linear_combination h2⟩
  · exact ⟨e + 1, d + 1, by omega, by omega, Or.inr ⟨by ring, by ring⟩,
      by push_cast; linear_combination hp, by push_cast; linear_combination h2⟩

/-- For fixed `g` and `d`, the possible values of `c`. -/
theorem oriented_fiber {X g d : ℕ} (hg : g = 1 ∨ g = 3) (hd : 1 ≤ d) (S : Finset ℕ)
    (hS : ∀ c ∈ S, d ≤ c ∧ c ^ 4 ≤ 3 * X * d ∧ (d : ℤ) ∣ c ^ 2 + c + 1 - g) :
    (#S : ℝ) ≤ 7 * (3 * X : ℝ) ^ (1 / 4 : ℝ) * ((#d.divisors : ℝ) * (d : ℝ) ^ (-(3 / 4) : ℝ)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨c0, hc0⟩
  · rw [card_empty, Nat.cast_zero]; positivity
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set L : ℝ := ((3 * X * d : ℕ) : ℝ) ^ (1 / 4 : ℝ) with hL
  have hL0 : 0 ≤ L := by positivity
  have hcL : ∀ c ∈ S, (c : ℝ) ≤ L := by
    intro c hc
    have h1 : ((c : ℝ) ^ 4) ≤ ((3 * X * d : ℕ) : ℝ) := by exact_mod_cast (hS c hc).2.1
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    rw [hL]
    push_cast
    norm_num at h2 ⊢
    exact h2
  have hdL : (d : ℝ) ≤ L := (Nat.cast_le.2 (hS c0 hc0).1).trans (hcL c0 hc0)
  have hL1 : (1 : ℝ) ≤ L := le_trans (by exact_mod_cast hd) hdL
  set M := ⌊L⌋₊ with hM
  have hML : (M : ℝ) ≤ L := Nat.floor_le hL0
  have key : #S ≤ #d.divisors * (3 * (M + 1) / d + 1) := by
    have h1 : #S = #(S.image (fun c : ℕ => (c : ℤ))) :=
      (card_image_of_injective _ Nat.cast_injective).symm
    have h2 : ∃ α β : ℤ, (∀ x : ℤ, (x - α) * (x - β) = x ^ 2 + x + 1 - g) ∧
        ∀ e : ℕ, (e : ℤ) ∣ β - α → e ≤ 3 := by
      rcases hg with rfl | rfl
      · refine ⟨0, -1, fun x => by push_cast; ring, fun e he => ?_⟩
        have : (e : ℤ) ∣ 1 := by simpa using he
        have := Int.le_of_dvd one_pos this
        omega
      · refine ⟨1, -2, fun x => by push_cast; ring, fun e he => ?_⟩
        have : (e : ℤ) ∣ 3 := by
          have h3 := (dvd_neg.2 he)
          norm_num at h3; exact h3
        have := Int.le_of_dvd (by norm_num) this
        omega
    obtain ⟨α, β, h3, h4⟩ := h2
    rw [h1]
    refine (card_le_card ?_).trans (roots_interval hd α β 0 (M + 1) 3 fun e _ he => h4 e he)
    intro x hx
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
    refine mem_filter.2 ⟨mem_Ico.2 ⟨by positivity, ?_⟩, ?_⟩
    · have : c ≤ M := Nat.le_floor (hcL c hc)
      push_cast; omega
    · rw [h3]; exact (hS c hc).2.2
  have h5 : (#S : ℝ) ≤ #d.divisors * (7 * (L / d)) := by
    have h6 : (#S : ℝ) ≤ #d.divisors * (((3 * (M + 1) / d : ℕ) : ℝ) + 1) := by exact_mod_cast key
    refine h6.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h7 : ((3 * (M + 1) / d : ℕ) : ℝ) ≤ (3 * (M + 1) : ℕ) / (d : ℝ) := Nat.cast_div_le
    have h8 : ((3 * (M + 1) : ℕ) : ℝ) / d ≤ 6 * (L / d) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hd0]
      push_cast; linarith
    have h9 : 1 ≤ L / d := by rw [le_div_iff₀ hd0]; linarith
    linarith
  refine h5.trans (le_of_eq ?_)
  have h10 : L / d = (3 * X : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (-(3 / 4) : ℝ) := by
    rw [hL]
    push_cast
    rw [Real.mul_rpow (by positivity) hd0.le, mul_div_assoc]
    congr 1
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (d : ℝ), ← Real.rpow_add hd0]
    norm_num
  rw [h10]; ring

/-- The number of orders up to `X` satisfying the orientation formulas. -/
theorem oriented_count {X : ℕ} (hX : 1 ≤ X) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≤ X ∧ ∃ g a b c : ℕ, (g = 1 ∨ g = 3) ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      Oriented n g a b c) :
    (#S : ℝ) ≤ 56 * (3 * X : ℝ) ^ (1 / 3 : ℝ) * (1 + Real.log (3 * X)) := by
  have hex : ∀ n, ∃ g c d : ℕ, n ∈ S → (g = 1 ∨ g = 3) ∧ 1 ≤ d ∧ d ≤ c ∧ c ^ 4 ≤ 3 * X * d ∧
      ((d : ℤ) ∣ c ^ 2 + c + 1 - g) ∧
      ∃ e : ℕ, (d : ℤ) * e = c ^ 2 + c + 1 - g ∧
        (g : ℤ) * n = (v c : ℕ) * (2 * c + d + e + 1) - g * (c + 1) := by
    intro n
    by_cases hn : n ∈ S
    · obtain ⟨hnX, g, a, b, c, hg, ha, hb, hc, h⟩ := hS n hn
      obtain ⟨d, e, h1, h2, -, h3, h4⟩ := h.param hg ha hb hc
      refine ⟨g, c, d, fun _ => ⟨hg, h1, ?_, ?_, ⟨e, h3.symm⟩, e, h3, h4⟩⟩
      · by_contra hcon
        have h5 : (c : ℤ) + 1 ≤ d := by exact_mod_cast not_le.1 hcon
        have h6 : (c : ℤ) + 1 ≤ e := h5.trans (by exact_mod_cast h2)
        have h7 : ((c : ℤ) + 1) * (c + 1) ≤ d * e :=
          mul_le_mul h5 h6 (by positivity) (by positivity)
        have h8 : (1 : ℤ) ≤ g := by rcases hg with rfl | rfl <;> norm_num
        have h9 : (2 : ℤ) ≤ c := by exact_mod_cast hc
        nlinarith
      · have h8 : (g : ℤ) ≤ 3 := by rcases hg with rfl | rfl <;> norm_num
        have h8' : (0 : ℤ) ≤ g := by positivity
        have h9 : (2 : ℤ) ≤ c := by exact_mod_cast hc
        have hv : ((v c : ℕ) : ℤ) = c ^ 2 + c + 1 := by unfold v; push_cast; ring
        have hd0 : (1 : ℤ) ≤ d := by exact_mod_cast h1
        have he0 : (1 : ℤ) ≤ e := hd0.trans (by exact_mod_cast h2)
        have hnX' : (n : ℤ) ≤ X := by exact_mod_cast hnX
        rw [hv] at h4
        have h10 : (c : ℤ) ^ 2 * e ≤ 3 * X := by
          have a1 : (g : ℤ) * n ≤ 3 * X := mul_le_mul h8 hnX' (by positivity) (by norm_num)
          have a2 : (c : ℤ) ^ 2 * e ≤ (c ^ 2 + c + 1) * e :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          have a3 : (g : ℤ) * (c + 1) ≤ 3 * (c + 1) := mul_le_mul_of_nonneg_right h8 (by linarith)
          have a4 : 3 * ((c : ℤ) + 1) ≤ (c ^ 2 + c + 1) * (2 * c + d + 1) := by nlinarith
          have a5 : ((c : ℤ) ^ 2 + c + 1) * (2 * c + d + e + 1) =
            (c ^ 2 + c + 1) * (2 * c + d + 1) + (c ^ 2 + c + 1) * e := by ring
          rw [a5] at h4
          linarith
        have h11 : (c : ℤ) ^ 2 ≤ d * e := by rw [h3]; linarith
        have h12 : (c : ℤ) ^ 4 ≤ 3 * X * d := by
          calc (c : ℤ) ^ 4 = (c : ℤ) ^ 2 * (c : ℤ) ^ 2 := by ring
            _ ≤ (c : ℤ) ^ 2 * (d * e) := mul_le_mul_of_nonneg_left h11 (by positivity)
            _ = (c : ℤ) ^ 2 * e * d := by ring
            _ ≤ 3 * (X : ℤ) * d := mul_le_mul_of_nonneg_right h10 (by linarith)
        exact_mod_cast h12
    · exact ⟨0, 0, 0, fun h => absurd h hn⟩
  choose g c d hgcd using hex
  set D := ⌊(3 * X : ℝ) ^ (1 / 3 : ℝ)⌋₊ with hD
  have h3X : (1 : ℝ) ≤ 3 * X := by
    have : (1 : ℝ) ≤ X := by exact_mod_cast hX
    linarith
  have hdD : ∀ n ∈ S, d n ∈ Icc 1 D := by
    intro n hn
    obtain ⟨-, h1, h2, h3, -⟩ := hgcd n hn
    refine mem_Icc.2 ⟨h1, Nat.le_floor ?_⟩
    have h4 : d n ^ 3 ≤ 3 * X := by
      have h5 : d n ^ 4 ≤ 3 * X * d n := (Nat.pow_le_pow_left h2 4).trans h3
      apply Nat.le_of_mul_le_mul_right (c := d n) _ h1
      calc d n ^ 3 * d n = d n ^ 4 := by ring
        _ ≤ _ := h5
    have h5 : ((d n : ℝ) ^ 3) ≤ 3 * X := by exact_mod_cast h4
    have h6 := Real.rpow_le_rpow (by positivity) h5 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h6
    norm_num at h6 ⊢
    exact h6
  have hgm : ∀ n ∈ S, (g n, d n) ∈ ({1, 3} : Finset ℕ) ×ˢ Icc 1 D := by
    intro n hn
    refine mem_product.2 ⟨?_, hdD n hn⟩
    simpa using (hgcd n hn).1
  rw [card_eq_sum_card_fiberwise hgm, Nat.cast_sum]
  have hfib : ∀ q ∈ ({1, 3} : Finset ℕ) ×ˢ Icc 1 D,
      ((#(S.filter (fun n => (g n, d n) = q)) : ℕ) : ℝ) ≤ 7 * (3 * X : ℝ) ^ (1 / 4 : ℝ) *
        ((#q.2.divisors : ℝ) * (q.2 : ℝ) ^ (-(3 / 4) : ℝ)) := by
    rintro ⟨g0, d0⟩ hq
    obtain ⟨hq1, hq2⟩ := mem_product.1 hq
    have hg0 : g0 = 1 ∨ g0 = 3 := by simpa using hq1
    have h1 : #(S.filter (fun n => (g n, d n) = (g0, d0))) =
        #((S.filter (fun n => (g n, d n) = (g0, d0))).image c) := by
      refine (card_image_of_injOn ?_).symm
      intro n hn n' hn' he
      obtain ⟨hn, e1⟩ := mem_filter.1 (mem_coe.1 hn)
      obtain ⟨hn', e2⟩ := mem_filter.1 (mem_coe.1 hn')
      rw [Prod.mk.injEq] at e1 e2
      obtain ⟨-, h1, -, -, -, x, hx1, hx2⟩ := hgcd n hn
      obtain ⟨-, -, -, -, -, y, hy1, hy2⟩ := hgcd n' hn'
      have he : c n = c n' := he
      rw [← he, e2.1, e2.2] at hy1 hy2
      rw [e1.1, e1.2] at hx1 hx2
      rw [e1.2] at h1
      have hd0 : (d0 : ℤ) ≠ 0 := by exact_mod_cast (show d0 ≠ 0 by omega)
      have hxy : (x : ℤ) = y := mul_left_cancel₀ hd0 (hx1.trans hy1.symm)
      rw [← hxy, ← hx2] at hy2
      have hgz : (g0 : ℤ) ≠ 0 := by rcases hg0 with rfl | rfl <;> norm_num
      exact_mod_cast (mul_left_cancel₀ hgz hy2).symm
    rw [h1]
    apply oriented_fiber hg0 (mem_Icc.1 hq2).1
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
    obtain ⟨hn, e1⟩ := mem_filter.1 hn
    rw [Prod.mk.injEq] at e1
    obtain ⟨-, h1, h2, h3, h4, -⟩ := hgcd n hn
    rw [← e1.1, ← e1.2]
    exact ⟨h2, h3, h4⟩
  refine (sum_le_sum hfib).trans ?_
  rw [sum_product, sum_pair (by norm_num), ← mul_sum, ← two_mul]
  have h4 := sum_divisor_rpow D
  have hDle : (D : ℝ) ≤ (3 * X : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hD1 : 1 ≤ D := Nat.le_floor (by
    push_cast; exact Real.one_le_rpow h3X (by norm_num))
  have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have h5 : (D : ℝ) ^ (1 / 4 : ℝ) ≤ (3 * X : ℝ) ^ (1 / 12 : ℝ) := by
    calc _ ≤ ((3 * X : ℝ) ^ (1 / 3 : ℝ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hDle (by norm_num)
      _ = _ := by rw [← Real.rpow_mul (by positivity)]; norm_num
  have h6 : Real.log D ≤ Real.log (3 * X) := by
    apply Real.log_le_log (by linarith)
    refine hDle.trans ?_
    calc (3 * X : ℝ) ^ (1 / 3 : ℝ) ≤ (3 * X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h3X (by norm_num)
      _ = _ := Real.rpow_one _
  have h7 : 0 ≤ Real.log D := Real.log_nonneg hD1'
  have h8 : (3 * X : ℝ) ^ (1 / 4 : ℝ) * (3 * X : ℝ) ^ (1 / 12 : ℝ) = (3 * X : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  calc _ ≤ 2 * (7 * (3 * X : ℝ) ^ (1 / 4 : ℝ) *
        (4 * (3 * X : ℝ) ^ (1 / 12 : ℝ) * (1 + Real.log (3 * X)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h4.trans ?_) (by positivity))
          (by norm_num)
        gcongr
    _ = _ := by rw [← h8]; ring

end AbelianPlanarDifferenceSets
