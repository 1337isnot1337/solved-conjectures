-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeSignedBlocks.Proof_uniform_divergence.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeSignedBlocks

open Filter
open scoped Topology

open Prove2MeSignedBlocks

namespace Prove2MeSignedBlocks.Proof_uniform_divergence

theorem second_diff (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℂ) (M : ℝ)
    (hM : ∀ z, ‖z - c‖ ≤ 1 → ‖f z‖ ≤ M) (w : ℂ) (hw : ‖w‖ ≤ 1/2) :
    ‖f (c + w) + f (c - w) - 2 * f c‖ ≤ 32 * M * ‖w‖ ^ 2 := by
  have h1 : ∀ z, ‖z - c‖ ≤ 3/4 → ‖deriv f z‖ ≤ 4 * M := by
    intro z hz
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1/4) (C := M) (f := f) (by norm_num)
      hf.diffContOnCl (by
        intro y hy
        apply hM
        have : ‖y - z‖ = 1/4 := by simpa using hy
        calc ‖y - c‖ = ‖(y - z) + (z - c)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
          _ ≤ 1 := by linarith)
    linarith
  have hf' : Differentiable ℂ (deriv f) := by
    exact hf.contDiff.differentiable_deriv_two
  have h2 : ∀ z ∈ Metric.closedBall c (1/2), ‖deriv (deriv f) z‖ ≤ 16 * M := by
    intro z hz
    have hz : ‖z - c‖ ≤ 1/2 := by simpa [dist_eq_norm] using hz
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1/4) (C := 4 * M) (f := deriv f) (by norm_num)
      hf'.diffContOnCl (by
        intro y hy
        apply h1
        have : ‖y - z‖ = 1/4 := by simpa using hy
        calc ‖y - c‖ = ‖(y - z) + (z - c)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
          _ ≤ 3/4 := by linarith)
    linarith
  have hd : ∀ v : ℂ, HasDerivAt (fun v => f (c + v) + f (c - v)) (deriv f (c + v) - deriv f (c - v)) v := by
    intro v
    have a1 : HasDerivAt (fun v => f (c + v)) (deriv f (c + v)) v := by
      simpa using (hf (c+v)).hasDerivAt.comp_const_add c v
    have a2 : HasDerivAt (fun v => f (c - v)) (- deriv f (c - v)) v := by
      simpa using (hf (c-v)).hasDerivAt.comp_const_sub c v
    have := a1.add a2
    rw [← sub_eq_add_neg] at this
    exact this
  have h3 : ∀ v ∈ Metric.closedBall (0:ℂ) ‖w‖, ‖deriv f (c + v) - deriv f (c - v)‖ ≤ 32 * M * ‖w‖ := by
    intro v hv
    have hv : ‖v‖ ≤ ‖w‖ := by simpa using hv
    have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := deriv f) (s := Metric.closedBall c (1/2)) (C := 16 * M) (x := c - v) (y := c + v)
      (fun z _ => hf' z) h2 (convex_closedBall _ _) (by simp [dist_eq_norm]; linarith) (by simp; linarith)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (by simp))
    have e : ‖c + v - (c - v)‖ = 2 * ‖v‖ := by
      rw [show c + v - (c - v) = 2 * v by ring]; simp
    rw [e] at this
    nlinarith
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) (f := fun v => f (c + v) + f (c - v)) (s := Metric.closedBall 0 ‖w‖) (x := 0) (y := w)
      (fun z _ => (hd z).hasDerivWithinAt) h3 (convex_closedBall _ _) (by simp) (by simp)
  calc _ = ‖f (c + w) + f (c - w) - (f (c + 0) + f (c - 0))‖ := by congr 1; simp; ring
    _ ≤ _ := this
    _ = _ := by simp; ring

theorem recur {ι : Type} [Fintype ι] (a : ι → ℝ) (η K : ℝ) (hη : 0 < η) :
    ∃ T : ℝ, K ≤ T ∧ ∀ j, ‖Complex.exp (Complex.I * T * a j) - 1‖ ≤ η := by
  let v : ℕ → ι → ℂ := fun m j => Complex.exp ((m * a j : ℝ) * Complex.I)
  have hv : ∀ m, v m ∈ Metric.closedBall (0 : ι → ℂ) 1 := by
    intro m
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    exact (Complex.norm_exp_ofReal_mul_I _).le
  obtain ⟨l, _, φ, hφ, hl⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hv
  have hc := hl.cauchySeq
  rw [Metric.cauchySeq_iff'] at hc
  obtain ⟨m, hm⟩ := hc η hη
  obtain ⟨p, hp⟩ := exists_nat_ge K
  have hge : p + φ m ≤ φ (p + m) := hφ.add_le_nat p m
  refine ⟨(φ (p+m) : ℝ) - φ m, ?_, ?_⟩
  · have : (p : ℝ) + φ m ≤ φ (p+m) := by exact_mod_cast hge
    linarith
  · intro j
    have h1 := (hm (p+m) (by omega)).le
    rw [dist_eq_norm] at h1
    have h2 := (norm_le_pi_norm _ j).trans h1
    have e : v (φ (p+m)) j - v (φ m) j = v (φ m) j * (Complex.exp (Complex.I * ((φ (p+m) : ℝ) - φ m : ℝ) * a j) - 1) := by
      simp only [v]
      rw [mul_sub, ← Complex.exp_add]
      congr 2
      · push_cast; ring
      · ring
    simp only [Function.comp, Pi.sub_apply] at h2
    rw [e, norm_mul] at h2
    have : ‖v (φ m) j‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [this, one_mul] at h2
    exact h2

theorem rp_aux (h : ℕ) (hh : 2 ≤ h) (y : ℝ) (hy : 0 ≤ y) : (y ^ ((2:ℝ)/h)) ^ h = y ^ 2 := by
  have : (h:ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy, div_mul_cancel₀ _ this]
  norm_num

theorem recurH {ι : Type} [Fintype ι] (a cf : ι → ℝ) (η : ℝ) (hη : 0 < η) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ θ : ℝ,
      ‖(∑ j, (cf j : ℂ) * Complex.exp (Complex.I * (T + θ : ℝ) * a j)) - ∑ j, (cf j : ℂ) * Complex.exp (Complex.I * θ * a j)‖ ≤ η ∧
      ‖(∑ j, (cf j : ℂ) * Complex.exp (-(Complex.I * (T + θ : ℝ)) * a j)) - ∑ j, (cf j : ℂ) * Complex.exp (-(Complex.I * θ) * a j)‖ ≤ η := by
  set D := ∑ j, |cf j| with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨T, hT, h⟩ := recur (Sum.elim a (fun j => - a j)) (η / (D + 1)) 2 (by positivity)
  have hfin : D * (η / (D+1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨T, hT, fun θ => ⟨?_, ?_⟩⟩
  · rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans ?_ hfin)
    rw [hD, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    have h1 := h (Sum.inl j)
    simp only [Sum.elim_inl] at h1
    have e : (cf j : ℂ) * Complex.exp (Complex.I * (T + θ : ℝ) * a j) - (cf j : ℂ) * Complex.exp (Complex.I * θ * a j)
      = (cf j : ℂ) * (Complex.exp ((θ * a j : ℝ) * Complex.I) * (Complex.exp (Complex.I * T * a j) - 1)) := by
      rw [mul_sub, ← Complex.exp_add, ← mul_sub]
      congr 3
      · push_cast; ring
      · push_cast; ring_nf
    rw [e, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  · rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans ?_ hfin)
    rw [hD, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    have h1 := h (Sum.inr j)
    simp only [Sum.elim_inr] at h1
    have e : (cf j : ℂ) * Complex.exp (-(Complex.I * (T + θ : ℝ)) * a j) - (cf j : ℂ) * Complex.exp (-(Complex.I * θ) * a j)
      = (cf j : ℂ) * (Complex.exp ((-θ * a j : ℝ) * Complex.I) * (Complex.exp (Complex.I * T * (-a j : ℝ)) - 1)) := by
      rw [mul_sub, ← Complex.exp_add, ← mul_sub]
      congr 3
      · push_cast; ring
      · push_cast; ring_nf
    rw [e, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem final_contra {ι : Type} [Fintype ι] (h : ℕ) (hh : 2 ≤ h) (a cf : ι → ℝ)
    (H : ℂ → ℂ) (hH : ∀ z, H z = ∑ j, (cf j : ℂ) * Complex.exp (z * a j))
    (h0 : ∑ j, cf j = 0) (h1 : ∑ j, cf j * a j = 1)
    (Q : ℕ → ℂ → ℂ) (hQ : ∀ k, Differentiable ℂ (Q k))
    (hpos : ∀ k (t : ℝ), ∃ q : ℝ, 0 ≤ q ∧ Q k (Complex.I * t) = q)
    (C : ℝ) (hC : 1 ≤ C)
    (hub : ∀ T : ℝ, 2 ≤ T → ∀ᶠ k in atTop, ∀ z, ‖z - Complex.I * T‖ ≤ 1 → ‖Q k z‖ ^ h ≤ (C / T) ^ 2)
    (hlim : ∀ t : ℝ, 0 < t → Tendsto (fun k => ‖Q k (Complex.I * t)‖ ^ h) atTop
      (𝓝 (‖H (Complex.I * t)‖ * ‖H (-(Complex.I * t))‖ / t ^ 2))) : False := by
  have hH0 : H 0 = 0 := by
    rw [hH]; simp; exact_mod_cast h0
  have hder : HasDerivAt H 1 0 := by
    have e : H = fun z => ∑ j, (cf j : ℂ) * Complex.exp (z * a j) := funext hH
    rw [e]
    have : HasDerivAt (fun z : ℂ => ∑ j, (cf j : ℂ) * Complex.exp (z * a j)) (∑ j, (cf j : ℂ) * (Complex.exp (0 * a j) * (1 * a j))) 0 := by
      apply HasDerivAt.fun_sum
      intro j _
      exact (((hasDerivAt_id (0:ℂ)).mul_const (a j : ℂ)).cexp).const_mul _
    convert this using 1
    simp
    exact_mod_cast h1.symm
  have hnear : ∀ᶠ z in 𝓝 (0:ℂ), ‖H z - z‖ ≤ 1/2 * ‖z‖ := by
    have := hder.isLittleO.def (show (0:ℝ) < 1/2 by norm_num)
    simpa [hH0] using this
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < min (min (1/2) ρ) (1 / (512 * C)) :=
    exists_between (by positivity)
  have hδ1 : δ < 1/2 := hδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ2 : δ < ρ := hδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ3 : δ < 1 / (512 * C) := hδ.trans_le (min_le_right _ _)
  have hδ4 : δ * (512 * C) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hδ3
  have hlow : ∀ z : ℂ, ‖z‖ = δ → δ / 2 ≤ ‖H z‖ := by
    intro z hz
    have h2 := hball (y := z) (by simpa [hz] using hδ2)
    have h3 := norm_sub_norm_le z (z - H z)
    rw [sub_sub_cancel, norm_sub_rev z (H z)] at h3
    rw [hz] at h2 h3
    linarith
  set p : ℝ := 2 / h with hp
  have hh' : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one (by positivity)]; exact hh'
  have rp1 : ∀ q y : ℝ, 0 ≤ q → 0 ≤ y → y ^ 2 ≤ q ^ h → y ^ p ≤ q := by
    intro q y hq hy hle
    rw [← rp_aux h hh y hy] at hle
    exact le_of_pow_le_pow_left₀ (by omega) hq hle
  have rp2 : ∀ q y : ℝ, 0 ≤ q → 0 ≤ y → q ^ h ≤ y ^ 2 → q ≤ y ^ p := by
    intro q y hq hy hle
    rw [← rp_aux h hh y hy] at hle
    exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hle
  set η := min (δ / 4) ((δ / 32) ^ h / 2) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨T, hT, hrec⟩ := recurH a cf η hη0
  have hT0 : 0 < T := by linarith
  have hrecH : ∀ θ : ℝ, ‖H (Complex.I * (T + θ : ℝ)) - H (Complex.I * θ)‖ ≤ η ∧
      ‖H (-(Complex.I * (T + θ : ℝ))) - H (-(Complex.I * θ))‖ ≤ η := by
    intro θ; simp only [hH]; exact hrec θ
  have hside : ∀ θ : ℝ, |θ| = δ → ∀ᶠ k in atTop, (δ / (16 * T)) ^ p ≤ ‖Q k (Complex.I * (T + θ : ℝ))‖ := by
    intro θ hθ
    have hθ' := abs_le.1 hθ.le
    have ht0 : 0 < T + θ := by linarith
    have ht1 : T + θ ≤ 2 * T := by linarith
    have a1 := hlow (Complex.I * θ) (by simp [hθ])
    have a2 := hlow (-(Complex.I * θ)) (by simp [hθ])
    obtain ⟨b1, b2⟩ := hrecH θ
    have hη1 : η ≤ δ / 4 := min_le_left _ _
    have c1 : δ / 4 ≤ ‖H (Complex.I * (T + θ : ℝ))‖ := by
      have := norm_sub_norm_le (H (Complex.I * θ)) (H (Complex.I * (T + θ : ℝ)))
      rw [norm_sub_rev] at this; linarith
    have c2 : δ / 4 ≤ ‖H (-(Complex.I * (T + θ : ℝ)))‖ := by
      have := norm_sub_norm_le (H (-(Complex.I * θ))) (H (-(Complex.I * (T + θ : ℝ))))
      rw [norm_sub_rev] at this; linarith
    have hlt : (δ / (16 * T)) ^ 2 < ‖H (Complex.I * (T + θ : ℝ))‖ * ‖H (-(Complex.I * (T + θ : ℝ)))‖ / (T + θ) ^ 2 := by
      calc (δ / (16 * T)) ^ 2 < (δ / 4) * (δ / 4) / (2 * T) ^ 2 := by
            rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
            have : 0 < δ^2 * T^2 := by positivity
            nlinarith
        _ ≤ _ := by gcongr
    filter_upwards [(hlim _ ht0).eventually_const_lt hlt] with k hk
    exact rp1 _ _ (norm_nonneg _) (by positivity) hk.le
  have hmid : ∀ᶠ k in atTop, ‖Q k (Complex.I * T)‖ ≤ (2 * η / T) ^ p := by
    obtain ⟨b1, b2⟩ := hrecH 0
    simp only [add_zero, Complex.ofReal_zero, mul_zero, neg_zero, hH0, sub_zero] at b1 b2
    have hlt : ‖H (Complex.I * T)‖ * ‖H (-(Complex.I * T))‖ / T ^ 2 < (2 * η / T) ^ 2 := by
      calc _ ≤ η * η / T ^ 2 := by gcongr
        _ < _ := by
          rw [div_pow]
          apply div_lt_div_of_pos_right _ (by positivity)
          nlinarith
    filter_upwards [(hlim _ hT0).eventually_lt_const hlt] with k hk
    exact rp2 _ _ (norm_nonneg _) (by positivity) hk.le
  obtain ⟨k, k1, k2, k3, k4⟩ := ((hub T hT).and ((hside δ (abs_of_pos hδ0)).and
    ((hside (-δ) (by rw [abs_neg, abs_of_pos hδ0])).and hmid))).exists
  have key := second_diff (Q k) (hQ k) (Complex.I * T) ((C / T) ^ p)
    (fun z hz => rp2 _ _ (norm_nonneg _) (by positivity) (k1 z hz)) (Complex.I * δ)
    (by simp [abs_of_pos hδ0]; linarith)
  rw [show Complex.I * (T:ℂ) + Complex.I * δ = Complex.I * (T + δ : ℝ) by push_cast; ring,
    show Complex.I * (T:ℂ) - Complex.I * δ = Complex.I * (T + -δ : ℝ) by push_cast; ring] at key
  obtain ⟨q1, hq1, e1⟩ := hpos k (T + δ)
  obtain ⟨q2, hq2, e2⟩ := hpos k (T + -δ)
  obtain ⟨q3, hq3, e3⟩ := hpos k T
  rw [e1] at k2 key
  rw [e2] at k3 key
  rw [e3] at k4 key
  rw [Complex.norm_real, Real.norm_of_nonneg (by assumption)] at k2 k3 k4
  have hnn : ‖Complex.I * (δ:ℂ)‖ = δ := by simp [abs_of_pos hδ0]
  rw [hnn, show (q1:ℂ) + q2 - 2 * q3 = ((q1 + q2 - 2 * q3 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real] at key
  have key := (le_abs_self _).trans key
  have hTp : 0 < T ^ p := by positivity
  have e4 : (δ / (16 * T)) ^ p = (δ/16) ^ p / T ^ p := by
    rw [← Real.div_rpow (by positivity) (by positivity), div_div]
  rw [e4] at k2 k3
  rw [Real.div_rpow (by positivity) (by positivity)] at k4 key
  have u1 : δ / 16 ≤ (δ/16) ^ p := by
    have := Real.rpow_le_rpow_of_exponent_ge (x := δ/16) (by positivity) (by linarith) hp1
    simpa using this
  have u2 : C ^ p ≤ C := by
    have := Real.rpow_le_rpow_of_exponent_le hC hp1
    simpa using this
  have u3 : (2 * η) ^ p ≤ δ / 32 := by
    have h5 : 2 * η ≤ (δ/32) ^ h := by
      have : η ≤ (δ / 32) ^ h / 2 := min_le_right _ _
      linarith
    refine (Real.rpow_le_rpow (by positivity) h5 hp0.le).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hp, mul_div_cancel₀ _ (by positivity)]
    have : (δ/32) ^ (2:ℝ) = (δ/32)^2 := by norm_num
    rw [this]; nlinarith
  rw [div_le_iff₀ hTp] at k2 k3
  rw [le_div_iff₀ hTp] at k4
  have key2 : (q1 + q2 - 2 * q3) * T ^ p ≤ 32 * C ^ p * δ ^ 2 := by
    calc _ ≤ (32 * (C ^ p / T ^ p) * δ ^ 2) * T ^ p := by gcongr
      _ = _ := by field_simp
  have : 32 * C ^ p * δ ^ 2 ≤ 32 * C * δ ^ 2 := by gcongr
  nlinarith

theorem geo (N : ℝ) (hN : 0 < N) (z : ℂ) (x : ℝ) (l : ℕ) :
    (Complex.exp (z / N) - 1) * ∑ j ∈ Finset.range l, Complex.exp (z * (((x + j) / N : ℝ) : ℂ)) =
      Complex.exp (z * (((x + l) / N : ℝ) : ℂ)) - Complex.exp (z * ((x / N : ℝ) : ℂ)) := by
  have hN' : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : ∀ j : ℕ, Complex.exp (z * (((x + j) / N : ℝ) : ℂ)) = Complex.exp (z * ((x / N : ℝ) : ℂ)) * Complex.exp (z / N) ^ j := by
    intro j
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; field_simp
  rw [e l, Finset.sum_congr rfl (fun j _ => e j), ← Finset.mul_sum]
  have := geom_sum_mul (Complex.exp (z / N)) l
  linear_combination Complex.exp (z * ((x / N : ℝ) : ℂ)) * this

theorem expbd (N : ℝ) (hN : 0 < N) (z : ℂ) (hz : ‖z‖ ≤ N) :
    ‖(N:ℂ) * (Complex.exp (z / N) - 1) - z‖ ≤ ‖z‖ ^ 2 / N := by
  have hN' : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hn : ‖z / N‖ = ‖z‖ / N := by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hN.le]
  have h := Complex.norm_exp_sub_one_sub_id_le (x := z / N) (by rw [hn, div_le_one hN]; exact hz)
  have e : (N:ℂ) * (Complex.exp (z / N) - 1) - z = N * (Complex.exp (z / N) - 1 - z / N) := by
    field_simp
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hN.le]
  calc _ ≤ N * ‖z / N‖ ^ 2 := by gcongr
    _ = _ := by rw [hn]; field_simp

theorem core1 (r s : ℕ) (hh : 2 ≤ r + s) (b : ℕ) (R c : ℝ) (hR : 0 ≤ R) (hc : 0 < c)
    (P : ℕ → ℂ → ℂ) (N : ℕ → ℝ) (x : ℕ → Fin b → ℝ) (l : ℕ → Fin b → ℕ) (ε : ℕ → ℝ)
    (hP : ∀ k, Differentiable ℂ (P k))
    (hconj : ∀ k (t : ℝ), P k (-(Complex.I * t)) = (starRingEnd ℂ) (P k (Complex.I * t)))
    (hN : Tendsto N atTop atTop) (hN0 : ∀ k, 0 < N k) (hε : Tendsto ε atTop (𝓝 0))
    (hx : ∀ k i, |x k i| ≤ R * N k) (hl : ∀ k i, (l k i : ℝ) ≤ N k)
    (hmass : Tendsto (fun k => c * ∑ i, (l k i : ℝ) / N k) atTop (𝓝 1))
    (hJ : ∀ k z, |z.re| ≤ 1 → ‖P k z ^ r * P k (-z) ^ s -
      (c / N k : ℝ) * ∑ i, ∑ j ∈ Finset.range (l k i), Complex.exp (z * (((x k i + j) / N k : ℝ) : ℂ))‖ ≤ ε k)
    (α β : Fin b → ℝ) (hα : Tendsto (fun k i => x k i / N k) atTop (𝓝 α))
    (hβ : Tendsto (fun k i => (x k i + l k i) / N k) atTop (𝓝 β)) : False := by
  let Hk : ℕ → ℂ → ℂ := fun k z => c * ∑ i, (Complex.exp (z * (((x k i + l k i) / N k : ℝ) : ℂ)) - Complex.exp (z * ((x k i / N k : ℝ) : ℂ)))
  let H : ℂ → ℂ := fun z => c * ∑ i, (Complex.exp (z * β i) - Complex.exp (z * α i))
  let G : ℕ → ℂ → ℂ := fun k z => (c / N k : ℝ) * ∑ i, ∑ j ∈ Finset.range (l k i), Complex.exp (z * (((x k i + j) / N k : ℝ) : ℂ))
  let J : ℕ → ℂ → ℂ := fun k z => P k z ^ r * P k (-z) ^ s
  have hGH : ∀ k z, ((N k : ℂ) * (Complex.exp (z / N k) - 1)) * G k z = Hk k z := by
    intro k z
    have hN' : (N k:ℂ) ≠ 0 := by exact_mod_cast (hN0 k).ne'
    simp only [G, Hk]
    rw [← Finset.sum_congr rfl (fun i _ => geo (N k) (hN0 k) z (x k i) (l k i)), ← Finset.mul_sum]
    push_cast
    field_simp
  have hHlim : ∀ z, Tendsto (fun k => Hk k z) atTop (𝓝 (H z)) := by
    intro z
    apply Tendsto.const_mul
    apply tendsto_finsetSum
    intro i _
    have h1 := (tendsto_pi_nhds.1 hα) i
    have h2 := (tendsto_pi_nhds.1 hβ) i
    apply Tendsto.sub
    · exact (Complex.continuous_exp.tendsto _).comp (((Complex.continuous_ofReal.tendsto _).comp h2).const_mul z)
    · exact (Complex.continuous_exp.tendsto _).comp (((Complex.continuous_ofReal.tendsto _).comp h1).const_mul z)
  have hmul : ∀ z : ℂ, Tendsto (fun k => (N k : ℂ) * (Complex.exp (z / N k) - 1)) atTop (𝓝 z) := by
    intro z
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun k => ‖z‖ ^ 2 / N k) atTop (𝓝 0) := hN.const_div_atTop _
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [hN.eventually_ge_atTop ‖z‖] with k hk
    exact expbd _ (hN0 k) z hk
  have hJlim : ∀ z : ℂ, z ≠ 0 → |z.re| ≤ 1 → Tendsto (fun k => J k z) atTop (𝓝 (H z / z)) := by
    intro z hz hre
    have hG : Tendsto (fun k => G k z) atTop (𝓝 (H z / z)) := by
      refine ((hHlim z).div (hmul z) hz).congr' ?_
      filter_upwards [(hmul z).eventually_ne hz] with k hk
      simp only [Pi.div_apply]
      rw [← hGH k z, mul_div_cancel_left₀ _ hk]
    have hd : Tendsto (fun k => J k z - G k z) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => hJ k z hre) hε
    simpa using hd.add hG
  set C0 : ℝ := c * (b * (2 * Real.exp (R + 1))) with hC0
  have hC00 : 0 ≤ C0 := by positivity
  have hHb : ∀ k (z : ℂ), |z.re| ≤ 1 → ‖Hk k z‖ ≤ C0 := by
    intro k z hz
    have hexp : ∀ y : ℝ, |y| ≤ R + 1 → ‖Complex.exp (z * y)‖ ≤ Real.exp (R + 1) := by
      intro y hy
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.2
      have : (z * y).re = z.re * y := by simp
      rw [this]
      calc _ ≤ |z.re * y| := le_abs_self _
        _ = |z.re| * |y| := abs_mul _ _
        _ ≤ 1 * (R + 1) := by gcongr
        _ = _ := one_mul _
    simp only [Hk]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    apply mul_le_mul_of_nonneg_left _ hc.le
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ (Finset.univ : Finset (Fin b)), ‖Complex.exp (z * (((x k i + l k i) / N k : ℝ) : ℂ)) - Complex.exp (z * ((x k i / N k : ℝ) : ℂ))‖ ≤ 2 * Real.exp (R + 1) := by
      intro i _
      have h1 := abs_le.1 (hx k i)
      have h2 := hl k i
      have h3 : (0:ℝ) ≤ l k i := by positivity
      have hNk := hN0 k
      refine (norm_sub_le _ _).trans ?_
      have a1 := hexp ((x k i + l k i) / N k) (by
        rw [abs_div, abs_of_pos hNk, div_le_iff₀ hNk, abs_le]; constructor <;> nlinarith)
      have a2 := hexp (x k i / N k) (by
        rw [abs_div, abs_of_pos hNk, div_le_iff₀ hNk, abs_le]; constructor <;> nlinarith)
      linarith
    simpa using Finset.sum_le_sum this
  have hGb : ∀ k (z : ℂ), |z.re| ≤ 1 → 0 < ‖z‖ → 2 * ‖z‖ ≤ N k → ‖G k z‖ ≤ 2 * C0 / ‖z‖ := by
    intro k z hz hz0 hzN
    have h1 := expbd _ (hN0 k) z (by linarith)
    have h2 : ‖z‖ ^ 2 / N k ≤ ‖z‖ / 2 := by
      rw [div_le_div_iff₀ (hN0 k) (by norm_num)]; nlinarith
    have h3 := norm_sub_norm_le z (z - (N k : ℂ) * (Complex.exp (z / N k) - 1))
    rw [sub_sub_cancel, norm_sub_rev z] at h3
    have h4 := hHb k z hz
    rw [← hGH k z, norm_mul] at h4
    rw [le_div_iff₀ hz0]
    have h5 : ‖z‖ / 2 * ‖G k z‖ ≤ ‖(N k : ℂ) * (Complex.exp (z / N k) - 1)‖ * ‖G k z‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _); linarith
    nlinarith
  have hQJ : ∀ k z, ‖P k z * P k (-z)‖ ^ (r + s) = ‖J k z‖ * ‖J k (-z)‖ := by
    intro k z
    simp only [J, neg_neg, norm_mul, norm_pow]
    ring
  have hHsum : ∀ z, H z = ∑ j : Fin b ⊕ Fin b, ((Sum.elim (fun _ => c) (fun _ => -c) j : ℝ) : ℂ) * Complex.exp (z * (Sum.elim β α j : ℝ)) := by
    intro z
    simp only [H, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    push_cast; ring
  refine final_contra (r + s) hh (Sum.elim β α) (Sum.elim (fun _ => c) (fun _ => -c)) H hHsum ?_ ?_
    (fun k z => P k z * P k (-z)) (fun k => (hP k).mul ((hP k).comp differentiable_neg)) ?_ (1 + 4 * C0) (by linarith) ?_ ?_
  · simp [Fintype.sum_sum_type]
  · have h1 : Tendsto (fun k => c * ∑ i, (l k i : ℝ) / N k) atTop (𝓝 (c * ∑ i, (β i - α i))) := by
      apply Tendsto.const_mul
      apply tendsto_finsetSum
      intro i _
      refine (((tendsto_pi_nhds.1 hβ) i).sub ((tendsto_pi_nhds.1 hα) i)).congr fun k => ?_
      ring
    have h2 := tendsto_nhds_unique hmass h1
    rw [h2]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro k t
    refine ⟨Complex.normSq (P k (Complex.I * t)), Complex.normSq_nonneg _, ?_⟩
    rw [hconj, Complex.mul_conj]
  · intro T hT
    have hT0 : 0 < T := by linarith
    filter_upwards [hN.eventually_ge_atTop (2 * (T + 1)), hε.eventually_le_const (show 0 < 1 / T by positivity)] with k h1 h2 z hz
    have hIT : ‖Complex.I * (T:ℂ)‖ = T := by simp [abs_of_pos hT0]
    have hre : |z.re| ≤ 1 := by
      have := (Complex.abs_re_le_norm (z - Complex.I * T)).trans hz
      simpa using this
    have hz1 : ‖z‖ ≤ T + 1 := by
      have := norm_sub_norm_le z (Complex.I * T); rw [hIT] at this; linarith
    have hz2 : T / 2 ≤ ‖z‖ := by
      have := norm_sub_norm_le (Complex.I * T) z; rw [hIT, norm_sub_rev] at this; linarith
    have hJb : ∀ y : ℂ, |y.re| ≤ 1 → ‖y‖ = ‖z‖ → ‖J k y‖ ≤ (1 + 4 * C0) / T := by
      intro y hy hyz
      have g1 := hGb k y hy (by rw [hyz]; linarith) (by rw [hyz]; linarith)
      have g2 : 2 * C0 / ‖y‖ ≤ 4 * C0 / T := by
        rw [hyz, div_le_div_iff₀ (by linarith) hT0]; nlinarith
      have g3 := hJ k y hy
      have g4 := norm_sub_norm_le (J k y) (G k y)
      have g5 : ‖J k y - G k y‖ ≤ ε k := g3
      rw [add_div]; linarith
    rw [hQJ, sq]
    exact mul_le_mul (hJb z hre rfl) (hJb (-z) (by simpa using hre) (norm_neg z)) (norm_nonneg _) (by positivity)
  · intro t ht
    have hne : Complex.I * (t:ℂ) ≠ 0 := by simp [ht.ne']
    have h1 := (hJlim (Complex.I * t) hne (by simp)).norm
    have h2 := (hJlim (-(Complex.I * t)) (neg_ne_zero.2 hne) (by simp)).norm
    simp only [hQJ]
    convert h1.mul h2 using 2
    simp only [norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    field_simp

theorem core (r s : ℕ) (hh : 2 ≤ r + s) (b : ℕ) (R c : ℝ) (hR : 0 ≤ R) (hc : 0 < c)
    (P : ℕ → ℂ → ℂ) (N : ℕ → ℝ) (x : ℕ → Fin b → ℝ) (l : ℕ → Fin b → ℕ) (ε : ℕ → ℝ)
    (hP : ∀ k, Differentiable ℂ (P k))
    (hconj : ∀ k (t : ℝ), P k (-(Complex.I * t)) = (starRingEnd ℂ) (P k (Complex.I * t)))
    (hN : Tendsto N atTop atTop) (hN0 : ∀ k, 0 < N k) (hε : Tendsto ε atTop (𝓝 0))
    (hx : ∀ k i, |x k i| ≤ R * N k) (hl : ∀ k i, (l k i : ℝ) ≤ N k)
    (hmass : Tendsto (fun k => c * ∑ i, (l k i : ℝ) / N k) atTop (𝓝 1))
    (hJ : ∀ k z, |z.re| ≤ 1 → ‖P k z ^ r * P k (-z) ^ s -
      (c / N k : ℝ) * ∑ i, ∑ j ∈ Finset.range (l k i), Complex.exp (z * (((x k i + j) / N k : ℝ) : ℂ))‖ ≤ ε k) : False := by
  let v : ℕ → (Fin b → ℝ) × (Fin b → ℝ) := fun k => (fun i => x k i / N k, fun i => (x k i + l k i) / N k)
  have hv : ∀ k, v k ∈ Metric.closedBall (0 : (Fin b → ℝ) × (Fin b → ℝ)) (R + 1) := by
    intro k
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg (by positivity), pi_norm_le_iff_of_nonneg (by positivity)]
    have hNk := hN0 k
    constructor <;> intro i <;>
    · have h1 := abs_le.1 (hx k i)
      have h2 := hl k i
      have h3 : (0:ℝ) ≤ l k i := by positivity
      simp only [v]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hNk, div_le_iff₀ hNk, abs_le]
      constructor <;> nlinarith
  obtain ⟨w, _, φ, hφ, hl'⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hv
  have ht := hφ.tendsto_atTop
  exact core1 r s hh b R c hR hc (fun k => P (φ k)) (fun k => N (φ k)) (fun k => x (φ k)) (fun k => l (φ k)) (fun k => ε (φ k))
    (fun k => hP _) (fun k => hconj _) (hN.comp ht) (fun k => hN0 _) (hε.comp ht) (fun k => hx _) (fun k => hl _) (hmass.comp ht)
    (fun k => hJ _) w.1 w.2 ((continuous_fst.tendsto _).comp hl') ((continuous_snd.tendsto _).comp hl')

theorem blocks (S : Set ℤ) (hS : S.Finite) (d : ℤ) (hd : 0 < d) (B : ℕ) (hB : (starts S d).ncard ≤ B) :
    ∃ (u : Fin (B+1) → ℤ) (l : Fin (B+1) → ℕ) (idx : ℤ → Fin (B+1)) (pos : ℤ → ℕ),
      (∀ v ∈ S, v = u (idx v) + d * pos v ∧ pos v < l (idx v)) ∧
      (∀ i, ∀ k < l i, u i + d * k ∈ S ∧ idx (u i + d * k) = i ∧ pos (u i + d * k) = k) := by
  classical
  have hfin : (starts S d).Finite := hS.subset (fun x hx => hx.1)
  obtain ⟨lo, hlo⟩ := hS.bddBelow
  obtain ⟨hi, hhi⟩ := hS.bddAbove
  have ex1 : ∀ v : ℤ, ∃ k : ℕ, v - d * (k+1) ∉ S := by
    intro v
    refine ⟨(v - lo).toNat, fun h => ?_⟩
    have := hlo h
    have h2 := Int.self_le_toNat (v - lo)
    nlinarith [Int.natCast_nonneg (v - lo).toNat]
  have ex2 : ∀ v : ℤ, ∃ k : ℕ, v + d * k ∉ S := by
    intro v
    refine ⟨(hi - v).toNat + 1, fun h => ?_⟩
    have := hhi h
    have h2 := Int.self_le_toNat (hi - v)
    push_cast at this
    nlinarith [Int.natCast_nonneg (hi - v).toNat]
  obtain ⟨e, he⟩ : ∃ e : ℤ → Fin (B+1), Set.InjOn e (starts S d) := by
    have := hfin.fintype
    have hc : Fintype.card (starts S d) ≤ Fintype.card (Fin (B+1)) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; simp; omega
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
    refine ⟨fun x => if h : x ∈ starts S d then f ⟨x, h⟩ else 0, ?_⟩
    intro x hx y hy hxy
    simp only [hx, hy, dif_pos] at hxy
    simpa using f.injective hxy
  let pos : ℤ → ℕ := fun v => Nat.find (ex1 v)
  let u : Fin (B+1) → ℤ := fun i => if h : ∃ x ∈ starts S d, e x = i then h.choose else 0
  have hu : ∀ x ∈ starts S d, u (e x) = x := by
    intro x hx
    have h : ∃ y ∈ starts S d, e y = e x := ⟨x, hx, rfl⟩
    simp only [u, dif_pos h]
    exact he h.choose_spec.1 hx h.choose_spec.2
  let l : Fin (B+1) → ℕ := fun i => if h : ∃ x ∈ starts S d, e x = i then Nat.find (ex2 (u i)) else 0
  have hdown : ∀ v ∈ S, ∀ j ≤ pos v, v - d * j ∈ S := by
    intro v hv j hj
    rcases j with _ | j
    · simpa using hv
    · have := Nat.find_min (ex1 v) (m := j) (by simp only [pos] at hj; omega)
      push_cast
      exact not_not.1 this
  have hst : ∀ v ∈ S, v - d * pos v ∈ starts S d := by
    intro v hv
    refine ⟨hdown v hv _ le_rfl, ?_⟩
    have := Nat.find_spec (ex1 v)
    rwa [sub_sub, ← mul_add_one]
  refine ⟨u, l, fun v => e (v - d * pos v), pos, ?_, ?_⟩
  · intro v hv
    have h1 := hst v hv
    refine ⟨by simp only [hu _ h1]; ring, ?_⟩
    have hx : ∃ x ∈ starts S d, e x = e (v - d * pos v) := ⟨_, h1, rfl⟩
    simp only [l, dif_pos hx]
    rw [Nat.lt_find_iff]
    intro m hm
    rw [not_not, hu _ h1]
    have := hdown v hv (pos v - m) (by omega)
    rw [Nat.cast_sub hm] at this
    convert this using 1; ring
  · intro i k hk
    by_cases hx : ∃ x ∈ starts S d, e x = i
    swap
    · simp [l, hx] at hk
    obtain ⟨x, hx1, rfl⟩ := hx
    have hx : ∃ y ∈ starts S d, e y = e x := ⟨x, hx1, rfl⟩
    simp only [l, dif_pos hx] at hk
    rw [hu x hx1] at hk ⊢
    have hall : ∀ m ≤ k, x + d * m ∈ S := fun m hm => by
      have := Nat.find_min (ex2 x) (m := m) (by omega)
      exact not_not.1 this
    have hp : pos (x + d * k) = k := by
      simp only [pos]
      rw [Nat.find_eq_iff]
      constructor
      · have := hx1.2
        convert this using 2; ring
      · intro m hm
        rw [not_not]
        have := hall (k - (m+1)) (by omega)
        rw [Nat.cast_sub (by omega)] at this
        convert this using 1; push_cast; ring
    refine ⟨hall k le_rfl, ?_, hp⟩
    simp only [hp]
    congr 1; ring

theorem lin_bound {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (L : V →ₗ[ℝ] W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x0, ∃ x, L x = L x0 ∧ ‖x‖ ≤ K * ‖L x0‖ := by
  obtain ⟨g, hg⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨C, hC, hb⟩ := (LinearMap.toContinuousLinearMap g).bound
  refine ⟨C, hC.le, fun x0 => ⟨g (L.rangeRestrict x0), ?_, ?_⟩⟩
  · have := LinearMap.congr_fun hg (L.rangeRestrict x0)
    simpa using congrArg Subtype.val this
  · exact hb (L.rangeRestrict x0)

theorem compress (r s B : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : Finset ℤ) (idx : ℤ → Fin B) (pos : ℤ → ℕ)
    (u : Fin B → ℤ) (d : ℤ) (M : ℝ), 0 < d → 0 ≤ M →
    (∀ v ∈ signedSet r s A, v = u (idx v) + d * pos v ∧ (pos v : ℝ) ≤ M) →
    (∀ a ∈ A, a ∈ signedSet r s A) →
    ∃ x : Fin B → ℝ, (∀ i, |x i| ≤ K * M) ∧ ∀ (f : Fin r → ℤ) (g : Fin s → ℤ),
      (∀ i, f i ∈ A) → (∀ j, g j ∈ A) →
      (∑ i, (x (idx (f i)) + pos (f i))) - (∑ j, (x (idx (g j)) + pos (g j))) =
        x (idx ((∑ i, f i) - ∑ j, g j)) + pos ((∑ i, f i) - ∑ j, g j) := by
  classical
  let ι := (Fin r → Fin B) × (Fin s → Fin B) × Fin B
  let L : Set ι → (Fin B → ℝ) →ₗ[ℝ] (ι → ℝ) := fun E =>
    { toFun := fun x q => if q ∈ E then (∑ i, x (q.1 i)) - (∑ j, x (q.2.1 j)) - x q.2.2 else 0
      map_add' := by
        intro x y; ext q
        by_cases h : q ∈ E
        · simp [h, Finset.sum_add_distrib]; ring
        · simp [h]
      map_smul' := by
        intro x y; ext q
        by_cases h : q ∈ E
        · simp [h, ← Finset.mul_sum]; ring
        · simp [h] }
  choose K hK0 hK using fun E => lin_bound (L E)
  refine ⟨(∑ E, K E) * (r + s + 1), mul_nonneg (Finset.sum_nonneg fun E _ => hK0 E) (by positivity), ?_⟩
  intro A idx pos u d M hd hM hS hA
  let E : Set ι := {q | ∃ (f : Fin r → ℤ) (g : Fin s → ℤ), (∀ i, f i ∈ A) ∧ (∀ j, g j ∈ A) ∧
    q = (fun i => idx (f i), fun j => idx (g j), idx ((∑ i, f i) - ∑ j, g j))}
  let x0 : Fin B → ℝ := fun i => (u i : ℝ) / d
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hx0 : ∀ v ∈ signedSet r s A, x0 (idx v) = (v : ℝ) / d - pos v := by
    intro v hv
    have h := (hS v hv).1
    have h2 : (v : ℝ) = u (idx v) + d * pos v := by exact_mod_cast h
    simp only [x0]
    rw [eq_sub_iff_add_eq, eq_div_iff hd', add_mul, div_mul_cancel₀ _ hd']
    linarith
  have hmem : ∀ (f : Fin r → ℤ) (g : Fin s → ℤ), (∀ i, f i ∈ A) → (∀ j, g j ∈ A) →
      (∑ i, f i) - ∑ j, g j ∈ signedSet r s A := fun f g hf hg => ⟨f, g, hf, hg, rfl⟩
  have hval : ∀ (f : Fin r → ℤ) (g : Fin s → ℤ), (∀ i, f i ∈ A) → (∀ j, g j ∈ A) →
      (∑ i, x0 (idx (f i))) - (∑ j, x0 (idx (g j))) - x0 (idx ((∑ i, f i) - ∑ j, g j)) =
       pos ((∑ i, f i) - ∑ j, g j) - (∑ i, (pos (f i) : ℝ)) + ∑ j, (pos (g j) : ℝ) := by
    intro f g hf hg
    rw [hx0 _ (hmem f g hf hg), Finset.sum_congr rfl (fun i _ => hx0 _ (hA _ (hf i))),
      Finset.sum_congr rfl (fun i _ => hx0 _ (hA _ (hg i))), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_div, ← Finset.sum_div]
    push_cast
    ring
  have hnorm : ‖L E x0‖ ≤ (r + s + 1) * M := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro q
    by_cases hq : q ∈ E
    · have hq' := hq
      obtain ⟨f, g, hf, hg, rfl⟩ := hq'
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, if_pos hq]
      rw [hval f g hf hg, Real.norm_eq_abs, abs_le]
      have h1 := (hS _ (hmem f g hf hg)).2
      have h2 : ∑ i, (pos (f i) : ℝ) ≤ r * M := by
        have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hS _ (hA _ (hf i))).2)
        simpa using this
      have h3 : ∑ i, (pos (g i) : ℝ) ≤ s * M := by
        have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hS _ (hA _ (hg i))).2)
        simpa using this
      have h4 : 0 ≤ ∑ i, (pos (f i) : ℝ) := by positivity
      have h5 : 0 ≤ ∑ i, (pos (g i) : ℝ) := by positivity
      have h6 : 0 ≤ (r:ℝ) * M := by positivity
      have h7 : 0 ≤ (s:ℝ) * M := by positivity
      have h8 : (0:ℝ) ≤ pos ((∑ i, f i) - ∑ j, g j) := by positivity
      constructor <;> nlinarith
    · simp only [L, LinearMap.coe_mk, AddHom.coe_mk, if_neg hq]
      simp; positivity
  obtain ⟨x, hx1, hx2⟩ := hK E x0
  refine ⟨x, fun i => ?_, fun f g hf hg => ?_⟩
  · calc |x i| ≤ ‖x‖ := norm_le_pi_norm x i
      _ ≤ _ := hx2
      _ ≤ (∑ E, K E) * ((r + s + 1) * M) := by
        apply mul_le_mul _ hnorm (norm_nonneg _) (Finset.sum_nonneg fun E _ => hK0 E)
        exact Finset.single_le_sum (fun E _ => hK0 E) (Finset.mem_univ E)
      _ = _ := by ring
  · have hq : ((fun i => idx (f i), fun j => idx (g j), idx ((∑ i, f i) - ∑ j, g j)) : ι) ∈ E :=
      ⟨f, g, hf, hg, rfl⟩
    have h1 := congrFun hx1 (fun i => idx (f i), fun j => idx (g j), idx ((∑ i, f i) - ∑ j, g j))
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, if_pos hq] at h1
    rw [hval f g hf hg] at h1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith

theorem inj_count (A : Finset ℤ) (r : ℕ) :
    ((Fintype.piFinset fun _ : Fin r => A).filter Function.Injective).card = A.card.descFactorial r := by
  classical
  have h := Fintype.card_embedding_eq (α := Fin r) (β := A)
  rw [Fintype.card_coe, Fintype.card_fin] at h
  rw [← h, ← Finset.card_univ]
  symm
  apply Finset.card_bij (fun (e : Fin r ↪ A) _ => fun i => (e i : ℤ))
  · intro e _
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun i => (e i).2, fun i j hij => e.injective (Subtype.ext hij)⟩
  · intro e _ e' _ h
    ext i
    exact congrFun h i
  · intro f hf
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hf
    exact ⟨⟨fun i => ⟨f i, hf.1 i⟩, fun i j hij => hf.2 (congrArg Subtype.val hij)⟩, Finset.mem_univ _, rfl⟩

theorem tv (r s : ℕ) (A S : Finset ℤ) (hS : ∀ z, z ∈ S ↔ z ∈ signedSet r s A) (w : ℤ → ℂ) (E : ℝ)
    (hE0 : 0 ≤ E) (hE : ∀ v ∈ S, ‖w v‖ ≤ E) :
    ‖(∑ p ∈ (Fintype.piFinset fun _ : Fin r => A) ×ˢ (Fintype.piFinset fun _ : Fin s => A),
        w ((∑ i, p.1 i) - ∑ j, p.2 j)) - ((r.factorial * s.factorial : ℕ) : ℂ) * ∑ v ∈ S, w v‖ ≤
      E * ((A.card : ℝ) ^ (r + s) - ((r.factorial * s.factorial : ℕ) : ℝ) * S.card +
        2 * ((r.factorial * s.factorial : ℕ) : ℝ) *
          ((A.card : ℝ) ^ (r + s) - (A.card.descFactorial r : ℝ) * A.card.descFactorial s)) := by
  classical
  set T := (Fintype.piFinset fun _ : Fin r => A) ×ˢ (Fintype.piFinset fun _ : Fin s => A) with hT
  set c := r.factorial * s.factorial with hc
  let val : (Fin r → ℤ) × (Fin s → ℤ) → ℤ := fun p => (∑ i, p.1 i) - ∑ j, p.2 j
  let G := T.filter (fun p => Function.Injective p.1 ∧ Function.Injective p.2)
  let Bad := (T \ G).image val
  let m : ℤ → ℕ := fun v => (T.filter (fun p => val p = v)).card
  have hTmem : ∀ p, p ∈ T ↔ (∀ i, p.1 i ∈ A) ∧ (∀ j, p.2 j ∈ A) := by
    intro p; simp [hT, Fintype.mem_piFinset]
  have hmaps : ∀ p ∈ T, val p ∈ S := by
    intro p hp
    rw [hS]
    exact ⟨p.1, p.2, ((hTmem p).1 hp).1, ((hTmem p).1 hp).2, rfl⟩
  have hTc : T.card = A.card ^ (r + s) := by
    simp [hT, Finset.card_product, Fintype.card_piFinset, pow_add]
  have hGc : G.card = A.card.descFactorial r * A.card.descFactorial s := by
    rw [← inj_count, ← inj_count, ← Finset.card_product]
    congr 1
    ext p
    simp only [G, hT, Finset.mem_filter, Finset.mem_product]
    tauto
  have hsum : ∑ p ∈ T, w (val p) = ∑ v ∈ S, (m v : ℂ) * w v := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_congr rfl (g := fun _ => w v) (by
      intro p hp; rw [(Finset.mem_filter.1 hp).2])]
    simp [m]
  have hmsum : ∑ v ∈ S, m v = T.card := (Finset.card_eq_sum_card_fiberwise hmaps).symm
  have hgood : ∀ v ∈ S, v ∉ Bad → c ≤ m v := by
    intro v hv hb
    obtain ⟨f, g, hf, hg, hfg⟩ := (hS v).1 hv
    have hin : (f, g) ∈ G := by
      by_contra h
      exact hb (Finset.mem_image.2 ⟨(f, g), Finset.mem_sdiff.2 ⟨(hTmem _).2 ⟨hf, hg⟩, h⟩, hfg⟩)
    have hinj := (Finset.mem_filter.1 hin).2
    have hcard : (Finset.univ : Finset (Equiv.Perm (Fin r) × Equiv.Perm (Fin s))).card = c := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm]; simp [hc]
    rw [← hcard]
    apply Finset.card_le_card_of_injOn (fun q => (f ∘ q.1, g ∘ q.2))
    · intro q _
      apply Finset.mem_coe.2
      apply Finset.mem_filter.2
      refine ⟨(hTmem _).2 ⟨fun i => hf _, fun j => hg _⟩, ?_⟩
      simp only [val, Function.comp]
      rw [Equiv.sum_comp q.1 f, Equiv.sum_comp q.2 g]
      exact hfg
    · intro q _ q' _ h
      simp only [Prod.mk.injEq] at h
      ext i
      · exact congrArg Fin.val (hinj.1 (congrFun h.1 i))
      · exact congrArg Fin.val (hinj.2 (congrFun h.2 i))
  have hBad : (Bad.card : ℝ) ≤ (A.card : ℝ) ^ (r + s) - (A.card.descFactorial r : ℝ) * A.card.descFactorial s := by
    have h1 : Bad.card ≤ (T \ G).card := Finset.card_image_le
    have h2 : (T \ G).card + G.card = T.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    rw [hGc, hTc] at h2
    have h3 : Bad.card + A.card.descFactorial r * A.card.descFactorial s ≤ A.card ^ (r+s) := by omega
    have : (Bad.card : ℝ) + A.card.descFactorial r * A.card.descFactorial s ≤ (A.card:ℝ) ^ (r+s) := by exact_mod_cast h3
    linarith
  change ‖∑ p ∈ T, w (val p) - _‖ ≤ _
  rw [hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ v ∈ S, ‖(m v : ℂ) * w v - (c : ℂ) * w v‖ ≤
      E * (((m v : ℝ) - c) + 2 * c * (if v ∈ Bad then 1 else 0)) := by
    intro v hv
    rw [← sub_mul, norm_mul, mul_comm]
    apply mul_le_mul (hE v hv) _ (norm_nonneg _) hE0
    have : ((m v : ℂ) - c) = (((m v : ℝ) - c : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hm0 : (0:ℝ) ≤ m v := by positivity
    have hc0 : (0:ℝ) ≤ c := by positivity
    by_cases hb : v ∈ Bad
    · simp only [hb, if_true]; constructor <;> linarith
    · have : (c:ℝ) ≤ m v := by exact_mod_cast hgood v hv hb
      simp only [hb, if_false]; constructor <;> linarith
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hE0
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ v ∈ S, (m v : ℝ) = (A.card : ℝ) ^ (r+s) := by
    rw [← Nat.cast_sum, hmsum, hTc]; push_cast; rfl
  have h2 : ∑ v ∈ S, (if v ∈ Bad then (1:ℝ) else 0) ≤ Bad.card := by
    rw [Finset.sum_ite_mem]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  rw [h1]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left (h2.trans hBad) (show (0:ℝ) ≤ 2 * c by positivity)
  linarith

theorem sum_blocks {M : Type} [AddCommMonoid M] (S : Finset ℤ) (b : ℕ) (u : Fin b → ℤ) (l : Fin b → ℕ) (idx : ℤ → Fin b)
    (pos : ℤ → ℕ) (d : ℤ)
    (h1 : ∀ v ∈ S, v = u (idx v) + d * pos v ∧ pos v < l (idx v))
    (h2 : ∀ i, ∀ k < l i, u i + d * k ∈ S ∧ idx (u i + d * k) = i ∧ pos (u i + d * k) = k)
    (F : Fin b → ℕ → M) :
    ∑ v ∈ S, F (idx v) (pos v) = ∑ i, ∑ j ∈ Finset.range (l i), F i j := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun v _ => (⟨idx v, pos v⟩ : Σ _ : Fin b, ℕ)) (fun q _ => u q.1 + d * q.2) ?_ ?_ ?_ ?_ ?_
  · intro v hv; simp [(h1 v hv).2]
  · intro q hq
    simp at hq
    exact (h2 q.1 q.2 hq).1
  · intro v hv; exact (h1 v hv).1.symm
  · rintro ⟨i, k⟩ hq
    simp at hq
    have := h2 i k hq
    simp only [this.2.1, this.2.2]
  · intro v hv; rfl

theorem prod_expand (r s : ℕ) (A : Finset ℤ) (φ : ℤ → ℝ) (N : ℝ) (z : ℂ) (q : ℂ)
    (hφ : ∀ (f : Fin r → ℤ) (g : Fin s → ℤ), (∀ i, f i ∈ A) → (∀ j, g j ∈ A) →
      (∑ i, φ (f i)) - (∑ j, φ (g j)) = φ ((∑ i, f i) - ∑ j, g j)) :
    (q * ∑ a ∈ A, Complex.exp (z * ((φ a / N : ℝ) : ℂ))) ^ r * (q * ∑ a ∈ A, Complex.exp (-z * ((φ a / N : ℝ) : ℂ))) ^ s
     = q ^ (r + s) * ∑ p ∈ (Fintype.piFinset fun _ : Fin r => A) ×ˢ (Fintype.piFinset fun _ : Fin s => A),
        Complex.exp (z * ((φ ((∑ i, p.1 i) - ∑ j, p.2 j) / N : ℝ) : ℂ)) := by
  classical
  have e : ∀ (m : ℕ) (f : ℤ → ℂ), (∑ a ∈ A, f a) ^ m = ∑ p ∈ Fintype.piFinset (fun _ : Fin m => A), ∏ i, f (p i) := by
    intro m f
    rw [← Finset.prod_univ_sum]; simp
  rw [mul_pow, mul_pow, e, e, Finset.sum_product, pow_add]
  rw [mul_mul_mul_comm, Finset.sum_mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  apply Finset.sum_congr rfl
  intro g hg
  rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add, ← hφ f g (Fintype.mem_piFinset.1 hf) (Fintype.mem_piFinset.1 hg)]
  congr 1
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Finset.sum_div, ← Finset.sum_div]
  push_cast
  ring

theorem desc_lim (r : ℕ) : Tendsto (fun n : ℕ => (n.descFactorial r : ℝ) / (n:ℝ) ^ r) atTop (𝓝 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : Tendsto (fun n : ℕ => 1 - (r:ℝ) / n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (r:ℝ))
    have := h1.mul ih
    rw [sub_zero, one_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop (r+1)] with n hn
    have hn0 : (n:ℝ) ≠ 0 := by
      have : 0 < n := by omega
      positivity
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), pow_succ]
    field_simp

theorem fin_set (r s : ℕ) (A : Finset ℤ) : (signedSet r s A).Finite := by
  classical
  apply (((Fintype.piFinset fun _ : Fin r => A) ×ˢ (Fintype.piFinset fun _ : Fin s => A)).image
    (fun p => (∑ i, p.1 i) - ∑ j, p.2 j)).finite_toSet.subset
  rintro z ⟨f, g, hf, hg, rfl⟩
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(f, g), by simp [Fintype.mem_piFinset, hf, hg], rfl⟩)

theorem card_set (r s : ℕ) (A : Finset ℤ) : (signedSet r s A).ncard ≤ A.card ^ (r + s) := by
  classical
  have h : signedSet r s A ⊆ (((Fintype.piFinset fun _ : Fin r => A) ×ˢ (Fintype.piFinset fun _ : Fin s => A)).image
    (fun p => (∑ i, p.1 i) - ∑ j, p.2 j) : Finset ℤ) := by
    rintro z ⟨f, g, hf, hg, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(f, g), by simp [Fintype.mem_piFinset, hf, hg], rfl⟩)
  refine (Set.ncard_le_ncard h (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_product, Fintype.card_piFinset, pow_add]

theorem mem_self (r s : ℕ) (hr : 1 ≤ r) (A : Finset ℤ) (h0 : (0:ℤ) ∈ A) (a : ℤ) (ha : a ∈ A) : a ∈ signedSet r s A := by
  classical
  refine ⟨fun i => if i = ⟨0, hr⟩ then a else 0, fun _ => 0, ?_, fun _ => h0, by simp⟩
  intro i; dsimp only; split_ifs <;> assumption

theorem trans_set (r s : ℕ) (A : Finset ℤ) (t : ℤ) :
    signedSet r s (A.image (fun a => a - t)) = (fun z => z - (r - s) * t) '' signedSet r s A := by
  ext z
  constructor
  · rintro ⟨f, g, hf, hg, rfl⟩
    refine ⟨_, ⟨fun i => f i + t, fun i => g i + t, ?_, ?_, rfl⟩, ?_⟩
    · intro i; obtain ⟨a, ha, h⟩ := Finset.mem_image.1 (hf i); dsimp only at h ⊢; rw [← h]; simpa using ha
    · intro i; obtain ⟨a, ha, h⟩ := Finset.mem_image.1 (hg i); dsimp only at h ⊢; rw [← h]; simpa using ha
    · simp [Finset.sum_add_distrib]; ring
  · rintro ⟨_, ⟨f, g, hf, hg, rfl⟩, rfl⟩
    refine ⟨fun i => f i - t, fun i => g i - t, fun i => Finset.mem_image_of_mem _ (hf i), fun i => Finset.mem_image_of_mem _ (hg i), ?_⟩
    simp [Finset.sum_sub_distrib]; ring

theorem trans_starts (S : Set ℤ) (d t : ℤ) : starts ((fun z => z - t) '' S) d = (fun z => z - t) '' starts S d := by
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    exact ⟨x, ⟨hx, fun h' => h ⟨x - d, h', by ring⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨y, hy, h'⟩
    dsimp only at h'
    exact h (by rwa [show x - d = y by linarith])

theorem neg_set (s : ℕ) (A : Finset ℤ) : signedSet 0 s A = signedSet s 0 (A.image (fun a => -a)) := by
  ext z
  constructor
  · rintro ⟨f, g, hf, hg, rfl⟩
    exact ⟨fun i => - g i, fun i => i.elim0, fun i => Finset.mem_image_of_mem _ (hg i), fun i => i.elim0, by simp⟩
  · rintro ⟨f, g, hf, hg, rfl⟩
    refine ⟨fun i => i.elim0, fun i => - f i, fun i => i.elim0, fun i => ?_, by simp⟩
    obtain ⟨a, ha, h⟩ := Finset.mem_image.1 (hf i); dsimp only at h ⊢; rw [← h]; simpa using ha

theorem main1 (r s B : ℕ) (hh : 2 ≤ r + s) (hr : 1 ≤ r) (A : ℕ → Finset ℤ) (d : ℕ → ℤ)
    (h0 : ∀ k, (0:ℤ) ∈ A k) (hn : Tendsto (fun i => (A i).card) atTop atTop)
    (hmax : Tendsto (fun i => ((signedSet r s (A i)).ncard : ℝ) *
      r.factorial * s.factorial / ((A i).card : ℝ) ^ (r + s)) atTop (𝓝 1))
    (hd : ∀ k, 0 < d k) (hB : ∀ k, (starts (signedSet r s (A k)) (d k)).ncard ≤ B) : False := by
  classical
  choose u l idx pos hb1 hb2 using fun k => blocks (signedSet r s (A k)) (fin_set r s (A k)) (d k) (hd k) B (hB k)
  obtain ⟨K, hK0, hK⟩ := compress r s (B+1)
  let N : ℕ → ℝ := fun k => ((A k).card : ℝ) ^ (r + s)
  have hc0 : ∀ k, (0:ℝ) < (A k).card := fun k => by
    exact_mod_cast Finset.card_pos.2 ⟨0, h0 k⟩
  have hN0 : ∀ k, 0 < N k := fun k => pow_pos (hc0 k) _
  let Sf : ℕ → Finset ℤ := fun k => (fin_set r s (A k)).toFinset
  have hSf : ∀ k z, z ∈ Sf k ↔ z ∈ signedSet r s (A k) := fun k z => Set.Finite.mem_toFinset _
  have hScard : ∀ k, (signedSet r s (A k)).ncard = (Sf k).card := fun k => Set.ncard_eq_toFinset_card _ _
  have hSN : ∀ k, ((Sf k).card : ℝ) ≤ N k := fun k => by
    rw [← hScard]; simp only [N]; exact_mod_cast card_set r s (A k)
  have hsb : ∀ {M : Type} [AddCommMonoid M] (k : ℕ) (F : Fin (B+1) → ℕ → M),
      ∑ v ∈ Sf k, F (idx k v) (pos k v) = ∑ i, ∑ j ∈ Finset.range (l k i), F i j := fun k F =>
    sum_blocks (Sf k) (B+1) (u k) (l k) (idx k) (pos k) (d k) (fun v hv => hb1 k v ((hSf k v).1 hv))
      (fun i j hj => ⟨(hSf k _).2 (hb2 k i j hj).1, (hb2 k i j hj).2⟩) F
  have hlsum : ∀ k, (Sf k).card = ∑ i, l k i := fun k => by
    have := hsb k (fun _ _ => (1:ℕ))
    simpa using this
  have hl : ∀ k i, (l k i : ℝ) ≤ N k := fun k i => by
    refine le_trans ?_ (hSN k)
    rw [hlsum]
    exact_mod_cast Finset.single_le_sum (f := l k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hpos : ∀ k, ∀ v ∈ signedSet r s (A k), (pos k v : ℝ) ≤ N k := fun k v hv => by
    refine le_trans ?_ (hl k (idx k v))
    exact_mod_cast (hb1 k v hv).2.le
  choose x hx hφ using fun k => hK (A k) (idx k) (pos k) (u k) (d k) (N k) (hd k) (hN0 k).le
    (fun v hv => ⟨(hb1 k v hv).1, hpos k v hv⟩) (fun a ha => mem_self r s hr (A k) (h0 k) a ha)
  let φ : ℕ → ℤ → ℝ := fun k v => x k (idx k v) + pos k v
  let P : ℕ → ℂ → ℂ := fun k z => (((A k).card : ℂ))⁻¹ * ∑ a ∈ A k, Complex.exp (z * ((φ k a / N k : ℝ) : ℂ))
  let c : ℕ := r.factorial * s.factorial
  have hc : 0 < c := by positivity
  let ε : ℕ → ℝ := fun k => (N k)⁻¹ * (Real.exp (K + 1) * (N k - (c:ℝ) * (Sf k).card +
        2 * (c : ℝ) * (N k - ((A k).card.descFactorial r : ℝ) * (A k).card.descFactorial s)))
  have hNtop : Tendsto N atTop atTop :=
    (tendsto_pow_atTop (by omega)).comp (tendsto_natCast_atTop_atTop.comp hn)
  have hmax' : Tendsto (fun k => (c:ℝ) * (Sf k).card / N k) atTop (𝓝 1) := by
    refine hmax.congr fun k => ?_
    rw [hScard]; simp only [c, N]; push_cast; ring
  have hdesc : Tendsto (fun k => ((A k).card.descFactorial r : ℝ) * (A k).card.descFactorial s / N k) atTop (𝓝 1) := by
    have := ((desc_lim r).comp hn).mul ((desc_lim s).comp hn)
    rw [one_mul] at this
    refine this.congr fun k => ?_
    simp only [Function.comp, N]
    rw [pow_add, div_mul_div_comm]
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => Real.exp (K+1) * ((1 - (c:ℝ) * (Sf k).card / N k) + 2 * (c:ℝ) *
        (1 - ((A k).card.descFactorial r : ℝ) * (A k).card.descFactorial s / N k))) atTop
        (𝓝 (Real.exp (K+1) * ((1 - 1) + 2 * (c:ℝ) * (1 - 1)))) :=
      ((tendsto_const_nhds.sub hmax').add ((tendsto_const_nhds.sub hdesc).const_mul _)).const_mul _
    rw [show Real.exp (K+1) * ((1 - 1) + 2 * (c:ℝ) * (1 - 1)) = 0 by ring] at h1
    refine h1.congr fun k => ?_
    have := (hN0 k).ne'
    simp only [ε]
    field_simp
  refine core r s hh (B+1) K c hK0 (by exact_mod_cast hc) P N x l ε ?_ ?_ hNtop hN0 hε hx hl ?_ ?_
  · intro k
    simp only [P]
    fun_prop
  · intro k t
    simp only [P, map_mul, map_inv₀, map_sum, Complex.conj_natCast]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [← Complex.exp_conj]
    congr 1
    simp
  · refine hmax'.congr fun k => ?_
    rw [hlsum, ← Finset.sum_div]; push_cast; ring
  · intro k z hz
    have h1 := prod_expand r s (A k) (φ k) (N k) z (((A k).card : ℂ))⁻¹ (hφ k)
    have h2 := tv r s (A k) (Sf k) (hSf k) (fun v => Complex.exp (z * ((φ k v / N k : ℝ) : ℂ))) (Real.exp (K+1))
      (Real.exp_pos _).le (by
        intro v hv
        have hv := (hSf k v).1 hv
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.2
        have e : (z * ((φ k v / N k : ℝ) : ℂ)).re = z.re * (φ k v / N k) := by
          rw [Complex.re_mul_ofReal]
        have hy : |φ k v / N k| ≤ K + 1 := by
          have hNk := hN0 k
          have g1 := abs_le.1 (hx k (idx k v))
          have g2 := hpos k v hv
          have g3 : (0:ℝ) ≤ pos k v := by positivity
          rw [abs_div, abs_of_pos hNk, div_le_iff₀ hNk, abs_le]
          simp only [φ]
          constructor <;> nlinarith
        rw [e]
        calc _ ≤ |z.re * (φ k v / N k)| := le_abs_self _
          _ = |z.re| * |φ k v / N k| := abs_mul _ _
          _ ≤ 1 * (K + 1) := by gcongr
          _ = _ := one_mul _)
    have h3 := hsb k (fun i j => Complex.exp (z * (((x k i + j) / N k : ℝ) : ℂ)))
    have h4 : (((A k).card : ℂ))⁻¹ ^ (r + s) = (((N k)⁻¹ : ℝ) : ℂ) := by
      simp only [N]; push_cast; rw [inv_pow]
    simp only [P]
    rw [h1, ← h3, h4, show ((((c:ℝ) / N k : ℝ)) : ℂ) = (((N k)⁻¹ : ℝ) : ℂ) * (c:ℂ) by push_cast; ring, mul_assoc, ← mul_sub,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hN0 k).le)]
    exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (hN0 k).le)

theorem main2 (r s B : ℕ) (hh : 2 ≤ r + s) (hr : 1 ≤ r) (A : ℕ → Finset ℤ) (d : ℕ → ℤ)
    (hne : ∀ k, (A k).Nonempty) (hn : Tendsto (fun i => (A i).card) atTop atTop)
    (hmax : Tendsto (fun i => ((signedSet r s (A i)).ncard : ℝ) *
      r.factorial * s.factorial / ((A i).card : ℝ) ^ (r + s)) atTop (𝓝 1))
    (hd : ∀ k, 0 < d k) (hB : ∀ k, (starts (signedSet r s (A k)) (d k)).ncard ≤ B) : False := by
  classical
  choose t ht using hne
  have hinj : ∀ t : ℤ, Function.Injective (fun z : ℤ => z - t) := fun t => sub_left_injective
  have hcard : ∀ k, ((A k).image (fun a => a - t k)).card = (A k).card := fun k =>
    Finset.card_image_of_injective _ (hinj _)
  refine main1 r s B hh hr (fun k => (A k).image (fun a => a - t k)) d
    (fun k => Finset.mem_image.2 ⟨t k, ht k, sub_self _⟩) ?_ ?_ hd ?_
  · simpa only [hcard] using hn
  · simp only [hcard, trans_set, Set.ncard_image_of_injective _ (hinj _)]
    exact hmax
  · intro k
    simp only [trans_set]
    rw [trans_starts, Set.ncard_image_of_injective _ (hinj _)]
    exact hB k

theorem main3 (r s B : ℕ) (hh : 2 ≤ r + s) (A : ℕ → Finset ℤ) (d : ℕ → ℤ)
    (hne : ∀ k, (A k).Nonempty) (hn : Tendsto (fun i => (A i).card) atTop atTop)
    (hmax : Tendsto (fun i => ((signedSet r s (A i)).ncard : ℝ) *
      r.factorial * s.factorial / ((A i).card : ℝ) ^ (r + s)) atTop (𝓝 1))
    (hd : ∀ k, 0 < d k) (hB : ∀ k, (starts (signedSet r s (A k)) (d k)).ncard ≤ B) : False := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hcard : ∀ k, ((A k).image (fun a => -a)).card = (A k).card := fun k =>
      Finset.card_image_of_injective _ neg_injective
    refine main2 s 0 B (by omega) (by omega) (fun k => (A k).image (fun a => -a)) d
      (fun k => (hne k).image _) ?_ ?_ hd ?_
    · simpa only [hcard] using hn
    · simp only [hcard, ← neg_set]
      refine hmax.congr fun k => ?_
      simp
    · intro k
      rw [← neg_set]; exact hB k
  · exact main2 r s B hh hr A d hne hn hmax hd hB

end Prove2MeSignedBlocks.Proof_uniform_divergence

open Prove2MeSignedBlocks.Proof_uniform_divergence

theorem Prove2MeSignedBlocks.uniform_divergence (r s : ℕ) (hh : 2 ≤ r + s)
    (A : ℕ → Finset ℤ) (hn : Tendsto (fun i => (A i).card) atTop atTop)
    (hmax : Tendsto (fun i => ((signedSet r s (A i)).ncard : ℝ) *
      r.factorial * s.factorial / ((A i).card : ℝ) ^ (r + s)) atTop (𝓝 1)) :
    ∀ B : ℕ, ∀ᶠ i in atTop, ∀ d : ℤ, 0 < d → B < (starts (signedSet r s (A i)) d).ncard := by
  intro B
  by_contra hcon
  have h1 := (Filter.not_eventually.1 hcon).and_eventually (hn.eventually_ge_atTop 1)
  obtain ⟨ψ, hψ, h2⟩ := Filter.extraction_of_frequently_atTop h1
  have h3 : ∀ k, ∃ d : ℤ, 0 < d ∧ (starts (signedSet r s (A (ψ k))) d).ncard ≤ B := by
    intro k
    have := (h2 k).1
    push Not at this
    exact this
  choose d hd hB using h3
  exact main3 r s B hh (fun k => A (ψ k)) d (fun k => Finset.card_pos.1 (h2 k).2)
    (hn.comp hψ.tendsto_atTop) (hmax.comp hψ.tendsto_atTop) hd hB
