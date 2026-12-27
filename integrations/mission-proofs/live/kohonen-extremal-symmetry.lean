import Mathlib
import Definitions.Def_Prove2MeRestrictedBases
import Theorems.Thm_U425_core

set_option autoImplicit false

namespace U425
/-! special values -/

/-! averages over the clipped, centred set -/

/-! the grid -/

theorem grid_cos (m : ℕ) (hm : 1000000000 ≤ m) (t : ℝ) (h3 : 3 ≤ t) (h13 : t ≤ 27/2) :
    |(806/1000 / (2*(m:ℝ)+1)) * ∑ j ∈ Finset.range (2*m+1), Real.cos (t * ((j:ℝ)/m - 1))
      - 806/1000 * Real.sin t / t| ≤ 1/10000000 := by
  have hm' : (1000000000:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have ht : 0 < t := by linarith
  set T := ∑ j ∈ Finset.range (2*m+1), Real.cos (t * ((j:ℝ)/m - 1)) with hT
  set h := t / (2*m) with hh
  have hth : 2*(m:ℝ)*h = t := by rw [hh]; field_simp
  have h0 : 0 < h := by positivity
  have h1 : h ≤ 1/100000000 := by
    rw [hh, div_le_iff₀ (by positivity)]; linarith
  have tel : T * (2 * Real.sin h) = 2 * Real.sin (t + h) := by
    have e : ∀ j ∈ Finset.range (2*m+1), Real.cos (t * ((j:ℝ)/m - 1)) * (2 * Real.sin h) =
        Real.sin (h * (2*((j+1:ℕ):ℝ) - 1) - t) - Real.sin (h * (2*(j:ℝ) - 1) - t) := by
      intro j _
      have e1 : h * (2*((j+1:ℕ):ℝ) - 1) - t = t * ((j:ℝ)/m - 1) + h := by
        rw [hh]; push_cast; field_simp; ring
      have e2 : h * (2*(j:ℝ) - 1) - t = t * ((j:ℝ)/m - 1) - h := by
        rw [hh]; field_simp; ring
      rw [e1, e2, Real.sin_add, Real.sin_sub]; ring
    rw [hT, Finset.sum_mul, Finset.sum_congr rfl e,
      Finset.sum_range_sub (fun j : ℕ => Real.sin (h * (2*(j:ℝ) - 1) - t))]
    have e1 : h * (2*((2*m+1:ℕ):ℝ) - 1) - t = t + h := by push_cast; linarith
    have e2 : h * (2*((0:ℕ):ℝ) - 1) - t = -(t + h) := by push_cast; ring
    rw [e1, e2, Real.sin_neg]; ring
  set n := 2*(m:ℝ)+1 with hn
  have hn0 : 0 < n := by positivity
  set q := T / n with hq
  have hTq : T = q * n := by rw [hq]; field_simp
  have hT1 : |T| ≤ n := by
    calc |T| ≤ ∑ j ∈ Finset.range (2*m+1), |Real.cos (t * ((j:ℝ)/m - 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (2*m+1), (1:ℝ) := Finset.sum_le_sum fun j _ => Real.abs_cos_le_one _
      _ = n := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hn]; push_cast; ring
  have hq1 : |q| ≤ 1 := by
    rw [hq, abs_div, abs_of_pos hn0]; exact (div_le_one hn0).2 hT1
  have s1 := Real.sin_le h0.le
  have s2 := Real.sin_gt_sub_cube h0
  have s3 := Real.one_sub_sq_div_two_le_cos (x := h)
  have s4 := Real.cos_le_one h
  have tel' : q * n * Real.sin h = Real.sin (t + h) := by rw [← hTq]; linarith
  have hh2 : h^2 ≤ h / 100000000 := by linarith [mul_le_mul_of_nonneg_left h1 h0.le]
  have hh3 : h^3 = h * h^2 := by ring
  have s5 : 0 < Real.sin h :=
    Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_gt_three])
  have d1 : |t - n * Real.sin h| ≤ 2*h := by
    have : t - n * Real.sin h = 2*m*(h - Real.sin h) - Real.sin h := by rw [hn, ← hth]; ring
    rw [this]
    have k1 : 0 ≤ 2*(m:ℝ)*(h - Real.sin h) := by
      have : 0 ≤ h - Real.sin h := by linarith
      positivity
    have k2 : 2*(m:ℝ)*(h - Real.sin h) ≤ 2*m*(h^3) :=
      mul_le_mul_of_nonneg_left (by linarith [pow_pos h0 3]) (by positivity)
    have k3 : 2*(m:ℝ)*(h^3) = t * h^2 := by rw [← hth]; ring
    have k4 : t * h^2 ≤ 27/2 * (h/100000000) := mul_le_mul h13 hh2 (by positivity) (by norm_num)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have d2 : |Real.sin (t + h) - Real.sin t| ≤ 2*h := by
    rw [Real.sin_add]
    have k0 : Real.sin t * Real.cos h + Real.cos t * Real.sin h - Real.sin t =
      Real.sin t * (Real.cos h - 1) + Real.cos t * Real.sin h := by ring
    rw [k0]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have k1 : |Real.cos h - 1| ≤ h := by
      refine abs_le.2 ⟨by linarith, by linarith⟩
    have k2 : |Real.sin h| ≤ h := by rw [abs_of_pos s5]; exact s1
    have k3 := mul_le_mul (Real.abs_sin_le_one t) k1 (abs_nonneg _) zero_le_one
    have k4 := mul_le_mul (Real.abs_cos_le_one t) k2 (abs_nonneg _) zero_le_one
    linarith
  have d3 : |t * q - Real.sin t| ≤ 4*h := by
    have : t * q - Real.sin t = q * (t - n * Real.sin h) + (Real.sin (t + h) - Real.sin t) := by
      rw [← tel']; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul hq1 d1 (abs_nonneg _) zero_le_one
    linarith
  have e : 806/1000 / n * T - 806/1000 * Real.sin t / t = 806/1000 * (t * q - Real.sin t) / t := by
    rw [hTq]; field_simp
  rw [e, abs_div, abs_mul, abs_of_pos ht, div_le_iff₀ ht, abs_of_pos (by norm_num : (0:ℝ) < 806/1000)]
  linarith

theorem grid_odd (m : ℕ) (hm : 0 < m) (g : ℝ → ℝ) (hg : ∀ z, g (-z) = - g z) :
    ∑ j ∈ Finset.range (2*m+1), g ((j:ℝ)/m - 1) = 0 := by
  have h := Finset.sum_range_reflect (fun j : ℕ => g ((j:ℝ)/m - 1)) (2*m+1)
  have e : ∑ j ∈ Finset.range (2*m+1), g (((2*m+1-1-j : ℕ):ℝ)/m - 1) =
      -∑ j ∈ Finset.range (2*m+1), g ((j:ℝ)/m - 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ 2*m := by have := Finset.mem_range.1 hj; omega
    rw [← hg, show 2*m+1-1-j = 2*m-j by omega, Nat.cast_sub hj']
    congr 1
    have : (m:ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  linarith

theorem fib_le {ι : Type} (s : Finset ι) (f : ι → ℕ) (J : Finset ℕ) :
    ∑ j ∈ J, (s.filter (fun p => f p = j)).card ≤ s.card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.sum_ite_eq]
  split_ifs <;> simp

theorem count (A : Finset ℕ) (m j a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) (hab : a + b = j) :
    2 ≤ ((A ×ˢ A).filter (fun p => min p.1 m + min p.2 m = j)).card
      + (A.filter (fun x => x + x = j)).card
      + (((A ×ˢ A).filter (fun p => m < p.1 ∨ m < p.2)).filter (fun p => p.1 + p.2 = j)).card := by
  set T := (A ×ˢ A).filter (fun p => p.1 + p.2 = j) with hT
  have h1 : T.card ≤ ((A ×ˢ A).filter (fun p => min p.1 m + min p.2 m = j)).card +
      (((A ×ˢ A).filter (fun p => m < p.1 ∨ m < p.2)).filter (fun p => p.1 + p.2 = j)).card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro p hp
    rw [hT, Finset.mem_filter] at hp
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    by_cases h : m < p.1 ∨ m < p.2
    · exact Or.inr ⟨⟨hp.1, h⟩, hp.2⟩
    · push Not at h
      refine Or.inl ⟨hp.1, ?_⟩
      rw [min_eq_left h.1, min_eq_left h.2]; exact hp.2
  have mem : ∀ u v : ℕ, u ∈ A → v ∈ A → u + v = j → (u, v) ∈ T := fun u v hu hv h =>
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, hv⟩, h⟩
  by_cases h : a = b
  · subst h
    have k1 : 0 < T.card := Finset.card_pos.2 ⟨_, mem a a ha ha hab⟩
    have k2 : 0 < (A.filter (fun x => x + x = j)).card :=
      Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, hab⟩⟩
    omega
  · have k1 : 1 < T.card := Finset.one_lt_card.2
      ⟨(a, b), mem a b ha hb hab, (b, a), mem b a hb ha (by omega), fun h' => h (Prod.mk.inj h').1⟩
    omega

theorem main (A : Finset ℕ) (N : ℕ) (hK : 100000 ≤ A.card)
    (hN : 403 * A.card^2 ≤ 1000 * N) (hA : Prove2MeRestrictedBases.coversThrough A N) :
    4 * A.card < 1000000 * (A.filter fun x => 500001 * N < 1000000 * x).card := by
  by_contra hcon
  push Not at hcon
  set B := A.filter fun x => 500001 * N < 1000000 * x with hB
  set K := A.card with hKdef
  set m := 500001 * N / 1000000 with hm
  have hK2 : 10000000000 ≤ K^2 := (by norm_num : 10000000000 = 100000^2).le.trans (Nat.pow_le_pow_left hK 2)
  have m1 : 1000000 * m ≤ 500001 * N := Nat.mul_div_le _ _
  have m2 : 500001 * N < 1000000 * (m + 1) := by omega
  have hNm : N ≤ 2*m := by omega
  have hm9 : 1000000000 ≤ m := by omega
  have hm0 : 0 < m := by omega
  have hmR : (0:ℝ) < m := by exact_mod_cast hm0
  have hKR : (100000:ℝ) ≤ K := by exact_mod_cast hK
  have hKp : (0:ℝ) < K := by linarith
  have hNR : 403/1000 * (K:ℝ)^2 ≤ N := by
    have : (403:ℝ) * (K:ℝ)^2 ≤ 1000 * N := by exact_mod_cast hN
    linarith
  have hNmR : (N:ℝ) ≤ 2*m := by exact_mod_cast hNm
  have hmNR : 2*(m:ℝ) - N ≤ 2/1000000 * N := by
    have : (1000000:ℝ) * m ≤ 500001 * N := by exact_mod_cast m1
    linarith
  have hBR : 1000000 * (B.card:ℝ) ≤ 4 * K := by exact_mod_cast hcon
  set δ : ℝ := 806/1000 / (2*(m:ℝ)+1) with hδ
  have hn0 : (0:ℝ) < 2*(m:ℝ)+1 := by positivity
  have hδ0 : 0 ≤ δ := by positivity
  have hδ2 : δ ≤ 2 / (K:ℝ)^2 := by
    rw [hδ, div_le_div_iff₀ hn0 (by positivity)]; linarith
  set J := Finset.range (2*m+1) with hJ
  set r : ℕ → ℕ := fun j => ((A ×ˢ A).filter (fun p => min p.1 m + min p.2 m = j)).card with hr
  set L0 := (A ×ˢ A).filter (fun p => m < p.1 ∨ m < p.2) with hL0
  have maps : ∀ p ∈ A ×ˢ A, min p.1 m + min p.2 m ∈ J := by
    intro p _
    rw [hJ, Finset.mem_range]
    have := min_le_right p.1 m
    have := min_le_right p.2 m
    omega
  have conv : ∀ g : ℝ → ℝ, ∑ i ∈ A, ∑ k ∈ A, g ((((min i m : ℕ):ℝ)/m - 1/2) + (((min k m : ℕ):ℝ)/m - 1/2)) =
      ∑ j ∈ J, (r j : ℝ) * g ((j:ℝ)/m - 1) := by
    intro g
    rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to maps]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hr]
    simp only
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := (Finset.mem_filter.1 hp).2
    congr 1
    rw [← this]
    push_cast
    ring
  have hrsum : ∑ j ∈ J, (r j : ℝ) = (K:ℝ)^2 := by
    have h := conv (fun _ => 1)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [← h, sq]
  have hJc : ∑ j ∈ J, δ = 806/1000 := by
    rw [Finset.sum_const, hJ, Finset.card_range, nsmul_eq_mul, hδ]
    push_cast
    field_simp
  -- the loss
  have hlost : (L0.card : ℝ) ≤ 2 * B.card * K := by
    have : L0 ⊆ (B ×ˢ A) ∪ (A ×ˢ B) := by
      intro p hp
      rw [hL0, Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_union, Finset.mem_product, Finset.mem_product, hB, Finset.mem_filter, Finset.mem_filter]
      rcases hp.2 with h | h
      · exact Or.inl ⟨⟨hp.1.1, by omega⟩, hp.1.2⟩
      · exact Or.inr ⟨hp.1.1, ⟨hp.1.2, by omega⟩⟩
    have h2 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    rw [Finset.card_product, Finset.card_product, ← hKdef] at h2
    have h3 : ((L0.card : ℕ):ℝ) ≤ ((B.card * K + K * B.card : ℕ):ℝ) := by exact_mod_cast h2
    push_cast at h3
    linarith
  refine core A (fun i => ((min i m : ℕ):ℝ)/m - 1/2) (by omega) ?_ J (fun j => (j:ℝ)/m - 1)
    (fun j => (r j : ℝ)/(K:ℝ)^2 - δ) ?_ δ ?_ ?_ ?_ ?_ ?_
  · intro i _
    have h1 : ((min i m : ℕ):ℝ) ≤ m := by exact_mod_cast min_le_right i m
    have h2 : (0:ℝ) ≤ ((min i m : ℕ):ℝ) := Nat.cast_nonneg _
    have h3 := (div_le_one hmR).2 h1
    have h4 := div_nonneg h2 hmR.le
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · intro j hj
    have h1 : (j:ℝ) ≤ 2*m := by
      have : j ≤ 2*m := by have := Finset.mem_range.1 hj; omega
      exact_mod_cast this
    have h3 : (j:ℝ)/m ≤ 2 := (div_le_iff₀ hmR).2 h1
    have h4 : 0 ≤ (j:ℝ)/m := by positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · intro g
    rw [conv g, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hKdef]
    ring
  · intro g hg
    exact grid_odd m hm0 g hg
  · intro t h3 h13
    exact grid_cos m hm9 t h3 h13
  · rw [Finset.sum_sub_distrib, hJc, ← Finset.sum_div, hrsum]
    have : (K:ℝ)^2 ≠ 0 := by positivity
    rw [div_self this]; norm_num
  · have pt : ∀ j ∈ J, |(r j : ℝ)/(K:ℝ)^2 - δ| - ((r j : ℝ)/(K:ℝ)^2 - δ) ≤
        2 * ((((A.filter (fun x => x + x = j)).card : ℝ) +
          ((L0.filter (fun p => p.1 + p.2 = j)).card : ℝ)) / (K:ℝ)^2 + if N < j then δ else 0) := by
      intro j _
      have p1 : 0 ≤ (r j : ℝ)/(K:ℝ)^2 := by positivity
      have p2 : 0 ≤ (((A.filter (fun x => x + x = j)).card : ℝ) +
          ((L0.filter (fun p => p.1 + p.2 = j)).card : ℝ)) / (K:ℝ)^2 := by positivity
      have p3 : (0:ℝ) ≤ if N < j then δ else 0 := by split_ifs <;> linarith
      rcases abs_cases ((r j : ℝ)/(K:ℝ)^2 - δ) with ⟨e, h'⟩ | ⟨e, h'⟩
      · rw [e]; linarith
      · rw [e]
        by_cases hj : N < j
        · rw [if_pos hj]; linarith
        · rw [if_neg hj]
          obtain ⟨a, ha, b, hb, hab⟩ := hA j (by omega)
          have c := count A m j a b ha hb hab
          have c' : (2:ℝ) ≤ (r j : ℝ) + ((A.filter (fun x => x + x = j)).card : ℝ) +
              ((L0.filter (fun p => p.1 + p.2 = j)).card : ℝ) := by exact_mod_cast c
          have c2 := div_le_div_of_nonneg_right c' (by positivity : (0:ℝ) ≤ (K:ℝ)^2)
          rw [add_assoc, add_div] at c2
          linarith
    refine (Finset.sum_le_sum pt).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
    have f1 : ∑ j ∈ J, ((A.filter (fun x => x + x = j)).card : ℝ) ≤ K := by
      exact_mod_cast fib_le A (fun x => x + x) J
    have f2 : ∑ j ∈ J, ((L0.filter (fun p => p.1 + p.2 = j)).card : ℝ) ≤ L0.card := by
      exact_mod_cast fib_le L0 (fun p => p.1 + p.2) J
    have f3 : ∑ j ∈ J, (if N < j then δ else 0) ≤ 1612/1000000000 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have c1 : (J.filter (fun j => N < j)).card ≤ 2*m - N := by
        have : J.filter (fun j => N < j) ⊆ Finset.Ioc N (2*m) := by
          intro j hj
          rw [Finset.mem_filter, hJ, Finset.mem_range] at hj
          rw [Finset.mem_Ioc]; omega
        simpa using Finset.card_le_card this
      have c2 : ((J.filter (fun j => N < j)).card : ℝ) ≤ 2*m - N := by
        have : ((J.filter (fun j => N < j)).card : ℝ) ≤ ((2*m - N : ℕ) : ℝ) := by exact_mod_cast c1
        rw [Nat.cast_sub hNm] at this
        push_cast at this
        exact this
      calc _ ≤ (2/1000000 * (2*(m:ℝ)+1)) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0
        _ = 1612/1000000000 := by rw [hδ]; field_simp; norm_num
    have f4 : (∑ j ∈ J, ((A.filter (fun x => x + x = j)).card : ℝ) +
        ∑ j ∈ J, ((L0.filter (fun p => p.1 + p.2 = j)).card : ℝ)) / (K:ℝ)^2 ≤ 18/1000000 := by
      rw [div_le_iff₀ (by positivity)]
      have g1 : (K:ℝ) ≤ 1/100000 * K^2 := by linarith [mul_le_mul_of_nonneg_left hKR hKp.le]
      have g2 : 2 * (B.card:ℝ) * K ≤ 8/1000000 * K^2 := by linarith [mul_le_mul_of_nonneg_right hBR hKp.le]
      linarith
    linarith

end U425
open Prove2MeRestrictedBases
theorem solution (A : Finset ℕ) (N : ℕ) (hK : 100000 ≤ A.card)
    (hN : 403 * A.card^2 ≤ 1000 * N) (hA : coversThrough A N) :
    4 * A.card < 1000000 * (A.filter fun x => 500001 * N < 1000000 * x).card := by
  exact U425.main A N hK hN hA

