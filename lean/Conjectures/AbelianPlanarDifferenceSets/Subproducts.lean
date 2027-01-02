import Conjectures.AbelianPlanarDifferenceSets.General
import Conjectures.AbelianPlanarDifferenceSets.CountThree
import Mathlib.Analysis.PSeries

/-!
# Counting subproducts

The sum of `K ^ (-σ)` over all possible subproducts `K`, each with its common fixed order, is
bounded for every `σ > 1/2`.
-/

namespace AbelianPlanarDifferenceSets

open Finset
open scoped Classical

theorem shifted_sum_le {σ : ℝ} (hσ : 1 / 2 < σ) : ∃ Z : ℝ, 0 ≤ Z ∧ ∀ S : Finset ℕ,
    ∑ j ∈ S, ((j : ℝ) + 1) ^ (-(2 * σ)) ≤ Z := by
  have h1 : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-(2 * σ))) := by
    have h2 := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2
      (show -(2 * σ) < -1 by linarith))
    simpa using h2
  exact ⟨∑' j : ℕ, ((j : ℝ) + 1) ^ (-(2 * σ)), tsum_nonneg fun j => by positivity,
    fun S => h1.sum_le_tsum S fun j _ => by positivity⟩

/-- Integers `m` in an interval with `v m` divisible by `b`. -/
theorem v_roots_interval {b : ℕ} (hb : 0 < b) (A : ℤ) (L : ℕ) (S : Finset ℕ)
    (hS : ∀ m ∈ S, A ≤ m ∧ (m : ℤ) < A + L ∧ b ∣ v m) : #S ≤ #b.divisors * (3 * L / b + 1) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨m0, hm0⟩
  · simp
  have hz : ∀ m ∈ S, (b : ℤ) ∣ (m : ℤ) ^ 2 + m + 1 := by
    intro m hm
    have h := Int.natCast_dvd_natCast.2 (hS m hm).2.2
    unfold v at h; push_cast at h; exact h
  rw [← card_image_of_injective S (f := fun m : ℕ => (m : ℤ)) Nat.cast_injective]
  refine (card_le_card ?_).trans (roots_interval hb (m0 : ℤ) (-1 - m0) A L 3 fun e he1 he2 => ?_)
  · intro x hx
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hx
    refine mem_filter.2 ⟨mem_Ico.2 ⟨(hS m hm).1, (hS m hm).2.1⟩, ?_⟩
    have h := dvd_sub (hz m hm) (hz m0 hm0)
    have e : (m : ℤ) ^ 2 + m + 1 - ((m0 : ℤ) ^ 2 + m0 + 1) = (m - m0) * (m - (-1 - m0)) := by ring
    rwa [e] at h
  · have h1 := (Int.natCast_dvd_natCast.2 he1).trans (hz m0 hm0)
    have h2 := dvd_sub (h1.mul_left 4) (he2.mul_right (-1 - m0 - m0))
    have e1 : 4 * ((m0 : ℤ) ^ 2 + m0 + 1) - (-1 - m0 - m0) * (-1 - m0 - m0) = 3 := by ring
    rw [e1] at h2
    exact Nat.le_of_dvd (by norm_num) (by exact_mod_cast h2)

theorem factor_sum {σ : ℝ} (hσ : 1 / 2 < σ) : ∃ A : ℝ, ∀ (d : ℕ) (W : Finset ℕ),
    (∀ h ∈ W, IsFactor d h) → ∑ h ∈ W, (h : ℝ) ^ (-σ) ≤ A := by
  obtain ⟨Z, hZ, hsum⟩ := shifted_sum_le hσ
  obtain ⟨C, hC, hdiv⟩ := divisor_bound (show 0 < σ by linarith)
  refine ⟨Z * (4 * C * (4 : ℝ) ^ σ), fun d W hW => ?_⟩
  set b := v d with hb
  have hb0 : 0 < b := v_pos d
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb0
  have hex : ∀ h, ∃ m, h ∈ W → 1 ≤ m ∧ d ^ 2 ≤ m ∧ v m = b * h := by
    intro h
    by_cases hh : h ∈ W
    · obtain ⟨-, m, hm⟩ := hW h hh
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hh⟩
  choose m hm using hex
  have hterm : ∀ h ∈ W, (h : ℝ) ^ (-σ) ≤
      (4 : ℝ) ^ σ * (b : ℝ) ^ (-σ) * (((m h / b : ℕ) : ℝ) + 1) ^ (-(2 * σ)) := by
    intro h hh
    obtain ⟨-, h2, h3⟩ := hm h hh
    have hh0 : 0 < h := lt_trans one_pos (hW h hh).1
    set j := m h / b
    have h4 : (j + 1) ^ 2 * b ≤ 4 * h := by
      apply Nat.le_of_mul_le_mul_left _ hb0
      have h5 : j * b ≤ m h := Nat.div_mul_le_self _ _
      rcases Nat.eq_zero_or_pos j with h6 | h6
      · rw [h6]
        have h7 := three_v_sq d
        have h8 := v_strictMono.monotone h2
        nlinarith
      · have h7 : (j * b) ^ 2 ≤ v (m h) := (Nat.pow_le_pow_left h5 2).trans (by unfold v; omega)
        have h8 : (j + 1) ^ 2 ≤ 4 * j ^ 2 := by nlinarith
        calc b * ((j + 1) ^ 2 * b) = (j + 1) ^ 2 * b ^ 2 := by ring
          _ ≤ 4 * j ^ 2 * b ^ 2 := Nat.mul_le_mul_right _ h8
          _ = 4 * (j * b) ^ 2 := by ring
          _ ≤ 4 * v (m h) := Nat.mul_le_mul_left _ h7
          _ = b * (4 * h) := by rw [h3]; ring
    have h5 : ((j : ℝ) + 1) ^ 2 * b ≤ 4 * h := by exact_mod_cast h4
    have h6 : (4 * (h : ℝ)) ^ (-σ) ≤ (((j : ℝ) + 1) ^ 2 * b) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h5 (by linarith)
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) hbr.le,
      ← Real.rpow_natCast ((j : ℝ) + 1) 2, ← Real.rpow_mul (by positivity)] at h6
    have h7 : (4 : ℝ) ^ σ * (4 : ℝ) ^ (-σ) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    have h8 : ((2 : ℕ) : ℝ) * -σ = -(2 * σ) := by push_cast; ring
    rw [h8] at h6
    calc (h : ℝ) ^ (-σ) = (4 : ℝ) ^ σ * ((4 : ℝ) ^ (-σ) * (h : ℝ) ^ (-σ)) := by
          rw [← mul_assoc, h7, one_mul]
      _ ≤ (4 : ℝ) ^ σ * (((j : ℝ) + 1) ^ (-(2 * σ)) * (b : ℝ) ^ (-σ)) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum, ← sum_fiberwise_of_maps_to (t := W.image (fun h => m h / b))
    (g := fun h => m h / b) fun h hh => mem_image_of_mem _ hh]
  have hfib : ∀ j ∈ W.image (fun h => m h / b),
      ∑ h ∈ W.filter (fun h => m h / b = j), (((m h / b : ℕ) : ℝ) + 1) ^ (-(2 * σ)) ≤
        4 * (C * (b : ℝ) ^ σ) * ((j : ℝ) + 1) ^ (-(2 * σ)) := by
    intro j _
    have h1 : ∀ h ∈ W.filter (fun h => m h / b = j),
        (((m h / b : ℕ) : ℝ) + 1) ^ (-(2 * σ)) = ((j : ℝ) + 1) ^ (-(2 * σ)) := fun h hh => by
      rw [(mem_filter.1 hh).2]
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h2 : #(W.filter (fun h => m h / b = j)) ≤ #b.divisors * (3 * b / b + 1) := by
      rw [← card_image_of_injOn (s := W.filter (fun h => m h / b = j)) (f := m)]
      · apply v_roots_interval hb0 ((j : ℤ) * b)
        intro x hx
        obtain ⟨h, hh, rfl⟩ := mem_image.1 hx
        obtain ⟨hh, hj⟩ := mem_filter.1 hh
        have h3 := Nat.div_mul_le_self (m h) b
        have h4 := Nat.lt_div_mul_add (a := m h) hb0
        rw [hj] at h3 h4
        exact ⟨by exact_mod_cast h3, by exact_mod_cast h4, by rw [(hm h hh).2.2]; exact ⟨h, rfl⟩⟩
      · intro h hh h' hh' he
        have h3 := (hm h (mem_filter.1 (mem_coe.1 hh)).1).2.2
        have h4 := (hm h' (mem_filter.1 (mem_coe.1 hh')).1).2.2
        rw [he, h4] at h3
        exact (Nat.eq_of_mul_eq_mul_left hb0 h3).symm
    rw [Nat.mul_div_cancel _ hb0] at h2
    have h3 : (#(W.filter (fun h => m h / b = j)) : ℝ) ≤ #b.divisors * (3 + 1) := by
      exact_mod_cast h2
    have h4 := hdiv b hb0.ne'
    linarith
  have h1 := (sum_le_sum hfib)
  rw [← mul_sum] at h1
  have h2 := hsum (W.image (fun h => m h / b))
  have h3 : (b : ℝ) ^ (-σ) * (b : ℝ) ^ σ = 1 := by
    rw [← Real.rpow_add hbr]; simp
  calc _ ≤ (4 : ℝ) ^ σ * (b : ℝ) ^ (-σ) * (4 * (C * (b : ℝ) ^ σ) * Z) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (b : ℝ) ^ (-σ) * (b : ℝ) ^ σ * (Z * (4 * C * (4 : ℝ) ^ σ)) := by ring
    _ = _ := by rw [h3, one_mul]

/-- The sum over all pairs of a common fixed order and a subproduct. -/
theorem subproduct_sum {σ : ℝ} (hσ : 1 / 2 < σ) : ∃ A : ℝ, 1 ≤ A ∧ ∀ S : Finset (ℕ × ℕ),
    (∀ q ∈ S, IsSubproduct q.1 q.2) → ∑ q ∈ S, (q.2 : ℝ) ^ (-σ) ≤ A := by
  obtain ⟨Z, hZ, hsum⟩ := shifted_sum_le hσ
  obtain ⟨A, hA⟩ := factor_sum hσ
  refine ⟨1 + (2 : ℝ) ^ σ * Z * Real.exp A, by
    have : 0 ≤ (2 : ℝ) ^ σ * Z * Real.exp A := by positivity
    linarith, fun S hS => ?_⟩
  have hex : ∀ q : ℕ × ℕ, ∃ I : Finset ℕ, q ∈ S → (∀ h ∈ I, IsFactor q.1 h) ∧
      q.2 = v q.1 * ∏ h ∈ I, h := by
    intro q
    by_cases hq : q ∈ S
    · obtain ⟨I, hI⟩ := hS q hq
      exact ⟨I, fun _ => hI⟩
    · exact ⟨∅, fun h => absurd h hq⟩
  choose I hI using hex
  rw [← sum_fiberwise_of_maps_to (t := S.image Prod.fst) (g := Prod.fst)
    fun q hq => mem_image_of_mem _ hq]
  have hfib : ∀ d ∈ S.image Prod.fst, ∑ q ∈ S.filter (fun q => q.1 = d), (q.2 : ℝ) ^ (-σ) ≤
      (2 : ℝ) ^ σ * ((d : ℝ) + 1) ^ (-(2 * σ)) * Real.exp A := by
    intro d _
    set Sd := S.filter (fun q => q.1 = d)
    have hId : ∀ q ∈ Sd, (∀ h ∈ I q, IsFactor d h) ∧ q.2 = v d * ∏ h ∈ I q, h := by
      intro q hq
      obtain ⟨hq, he⟩ := mem_filter.1 hq
      have := hI q hq
      rwa [he] at this
    set W := Sd.biUnion I
    have hW : ∀ h ∈ W, IsFactor d h := by
      intro h hh
      obtain ⟨q, hq, hh⟩ := mem_biUnion.1 hh
      exact (hId q hq).1 h hh
    have h1 : ∀ q ∈ Sd, (q.2 : ℝ) ^ (-σ) = (v d : ℝ) ^ (-σ) * ∏ h ∈ I q, (h : ℝ) ^ (-σ) := by
      intro q hq
      rw [(hId q hq).2]
      push_cast
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.finsetProd_rpow _ _ fun h _ => by positivity]
    have hinj : Set.InjOn I Sd := by
      intro q hq q' hq' he
      have h2 := (hId q (mem_coe.1 hq)).2
      have h3 := (hId q' (mem_coe.1 hq')).2
      rw [he, ← h3] at h2
      exact Prod.ext (((mem_filter.1 (mem_coe.1 hq)).2).trans
        ((mem_filter.1 (mem_coe.1 hq')).2).symm) h2
    rw [sum_congr rfl h1, ← mul_sum]
    have h2 : ∑ q ∈ Sd, ∏ h ∈ I q, (h : ℝ) ^ (-σ) ≤ Real.exp A := by
      calc ∑ q ∈ Sd, ∏ h ∈ I q, (h : ℝ) ^ (-σ) =
            ∑ J ∈ Sd.image I, ∏ h ∈ J, (h : ℝ) ^ (-σ) :=
              (sum_image (f := fun J : Finset ℕ => ∏ h ∈ J, (h : ℝ) ^ (-σ)) hinj).symm
        _ ≤ ∑ J ∈ W.powerset, ∏ h ∈ J, (h : ℝ) ^ (-σ) := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro J hJ
              obtain ⟨q, hq, rfl⟩ := mem_image.1 hJ
              exact mem_powerset.2 (subset_biUnion_of_mem I hq)
            · intro J _ _; positivity
        _ = ∏ h ∈ W, (1 + (h : ℝ) ^ (-σ)) := (prod_one_add W).symm
        _ ≤ ∏ h ∈ W, Real.exp ((h : ℝ) ^ (-σ)) := by
            apply prod_le_prod₀
            · intro h _; positivity
            · intro h _; rw [add_comm]; exact Real.add_one_le_exp _
        _ = Real.exp (∑ h ∈ W, (h : ℝ) ^ (-σ)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp A := Real.exp_le_exp.2 (hA d W hW)
    have h3 : (v d : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ σ * ((d : ℝ) + 1) ^ (-(2 * σ)) := by
      have h4 : ((d : ℝ) + 1) ^ 2 ≤ 2 * v d := by
        unfold v; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) d]
      have h5 := Real.rpow_le_rpow_of_nonpos (by positivity) h4 (show -σ ≤ 0 by linarith)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast ((d : ℝ) + 1) 2,
        ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * -σ = -(2 * σ) by push_cast; ring]
        at h5
      have h6 : (2 : ℝ) ^ σ * (2 : ℝ) ^ (-σ) = 1 := by
        rw [← Real.rpow_add (by norm_num)]; simp
      calc (v d : ℝ) ^ (-σ) = (2 : ℝ) ^ σ * ((2 : ℝ) ^ (-σ) * (v d : ℝ) ^ (-σ)) := by
            rw [← mul_assoc, h6, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
    exact mul_le_mul h3 h2 (sum_nonneg fun q _ => by positivity) (by positivity)
  refine (sum_le_sum hfib).trans ?_
  rw [← sum_mul, ← mul_sum]
  have h1 := hsum (S.image Prod.fst)
  have h2 : (2 : ℝ) ^ σ * ∑ j ∈ S.image Prod.fst, ((j : ℝ) + 1) ^ (-(2 * σ)) * Real.exp A ≤
      (2 : ℝ) ^ σ * Z * Real.exp A := by
    rw [← sum_mul, mul_assoc]
    gcongr
  rw [← sum_mul, ← mul_assoc] at h2
  linarith

theorem isSubproduct_pos {d K : ℕ} (h : IsSubproduct d K) : 0 < K := by
  obtain ⟨I, hI, rfl⟩ := h
  exact Nat.mul_pos (v_pos d) (prod_pos fun h hh => lt_trans one_pos (hI h hh).1)

/-- The number of pairs with subproduct at most `T`. -/
theorem subproduct_count {σ A : ℝ} (hσ : 1 / 2 < σ) (hA : ∀ S : Finset (ℕ × ℕ),
    (∀ q ∈ S, IsSubproduct q.1 q.2) → ∑ q ∈ S, (q.2 : ℝ) ^ (-σ) ≤ A) {T : ℝ} (hT : 0 < T)
    (S : Finset (ℕ × ℕ)) (hS : ∀ q ∈ S, IsSubproduct q.1 q.2 ∧ (q.2 : ℝ) ≤ T) :
    (#S : ℝ) ≤ A * T ^ σ := by
  have h1 : ∀ q ∈ S, (1 : ℝ) ≤ T ^ σ * (q.2 : ℝ) ^ (-σ) := by
    intro q hq
    have h2 : (0 : ℝ) < q.2 := by exact_mod_cast isSubproduct_pos (hS q hq).1
    rw [Real.rpow_neg h2.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
    exact Real.rpow_le_rpow h2.le (hS q hq).2 (by linarith)
  calc (#S : ℝ) = ∑ q ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ q ∈ S, T ^ σ * (q.2 : ℝ) ^ (-σ) := sum_le_sum h1
    _ = T ^ σ * ∑ q ∈ S, (q.2 : ℝ) ^ (-σ) := (mul_sum _ _ _).symm
    _ ≤ T ^ σ * A := mul_le_mul_of_nonneg_left (hA S fun q hq => (hS q hq).1) (by positivity)
    _ = _ := mul_comm _ _

end AbelianPlanarDifferenceSets
