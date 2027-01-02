import Conjectures.MubayiInitialInterval.Outer
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Quantitative localization for long cycles
-/

open Finset

namespace MubayiInitialInterval

theorem size_alg {n D A h : ℝ} (hn : 1 ≤ n) (hD : 0 < D) (h1 : (A - n * h) ^ 2 ≤ n * (200 / 9 * D ^ 2))
    (h2 : (A - 1) ^ 2 ≤ 2 / 5 * D ^ 3) (h3 : (h - D) ^ 2 ≤ 2 / 5 * D ^ 3)
    (hnD : n * D ≤ 2000 / 3) : n * (n * D - 1) ^ 2 ≤ 10 ^ 9 := by
  have hn0 : 0 < n := by linarith
  have h4 : (n * D - 1) ^ 2 ≤ 3 * ((A - n * h) ^ 2 + (A - 1) ^ 2 + n ^ 2 * (h - D) ^ 2) := by
    rw [show n * D - 1 = -(A - n * h) + (A - 1) - n * (h - D) by ring,
      show n ^ 2 * (h - D) ^ 2 = (n * (h - D)) ^ 2 by ring]
    generalize A - n * h = p
    generalize A - 1 = q
    generalize n * (h - D) = r
    linarith [sq_nonneg (p + q), sq_nonneg (q + r), sq_nonneg (p - r)]
  have h5 : (A - 1) ^ 2 ≤ n ^ 2 * (2 / 5 * D ^ 3) :=
    h2.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn))
  have h6 := mul_le_mul_of_nonneg_left h3 (sq_nonneg n)
  have h7 : (n * D - 1) ^ 2 ≤ 3 * (n * (200 / 9 * D ^ 2) + 2 * (n ^ 2 * (2 / 5 * D ^ 3))) :=
    h4.trans (by linarith)
  have h8 := mul_le_mul_of_nonneg_left h7 hn0.le
  have e : n * (3 * (n * (200 / 9 * D ^ 2) + 2 * (n ^ 2 * (2 / 5 * D ^ 3))))
      = 200 / 3 * (n * D) ^ 2 + 12 / 5 * (n * D) ^ 3 := by ring
  rw [e] at h8
  have h9 : (n * D) ^ 2 ≤ (2000 / 3) ^ 2 := pow_le_pow_left₀ (by positivity) hnD 2
  have h10 : (n * D) ^ 3 ≤ (2000 / 3) ^ 3 := pow_le_pow_left₀ (by positivity) hnD 3
  norm_num at h9 h10 ⊢
  linarith

theorem five_alg {η δ : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) (h2 : η ≤ δ / 31) : (1 + η) ^ 5 ≤ 1 + δ := by
  have i : ∀ k : ℕ, η ^ (k + 1) ≤ η := fun k => pow_le_of_le_one h0.le h1 (Nat.succ_ne_zero k)
  have e : (1 + η) ^ 5 = 1 + 5 * η ^ (0 + 1) + 10 * η ^ (1 + 1) + 10 * η ^ (2 + 1)
      + 5 * η ^ (3 + 1) + η ^ (4 + 1) := by ring
  rw [e]
  linarith [i 0, i 1, i 2, i 3, i 4]

namespace Pt
variable {n : ℕ} {J : Type} [Fintype J]

/-- Explicit estimates for the component weight and the exchanged pairs. -/
theorem explicit {z : Pt n J} (hn : 0 < n) (h : z.OK) {ι : J → Fin n}
    (hι : Function.Injective ι) {R : ℝ}
    (hR : R ≤ z.v * z.U * (z.D / 3) ^ 3) (hF : 1 < z.base ι + R) :
    n * z.D ≤ 2000 / 3 ∧ (n : ℝ) * (n * z.D - 1) ^ 2 ≤ 10 ^ 9 ∧
      (z.D ≤ 1 / 4 → ∀ j, (n : ℝ) * (z.w1 + z.u j - 1) ^ 2 ≤ 10 ^ 7) := by
  obtain ⟨hD, hvU, hx, hκ, hj⟩ := above_one h hι hR hF
  obtain ⟨hA, hB⟩ := sizes h
  have hcore := h.core
  have hc := h.hc
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have k1 := hκ (z.D / 3) (by positivity) (by linarith) (by linarith)
  have k2 := hκ (1 / 4) (by norm_num) (by linarith) (by linarith)
  obtain ⟨hS, hw⟩ := weights_lower hn h.ha h.hb hc hD hcore k1
  change z.SS < _ at hS
  have hEE := EE_nonneg h
  have hS0 : 0 ≤ z.SS := by unfold SS; positivity
  have hS2 : z.SS ^ 2 ≤ 2 / 5 * z.D ^ 3 := by linarith
  have hnD : n * z.D ≤ 2000 / 3 := by
    have h1 : ∑ _i : Fin n, 9 * z.D / 2000 ≤ ∑ i, z.a i := sum_le_sum fun i _ => (hw i).1.le
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith
  set hhA := z.D + (∑ i, z.a i - 1) + (∑ i, z.b i - 1) / 2 with hhAd
  have hsq : ∑ i, (z.a i - hhA) ^ 2 ≤ 200 / 9 * z.D ^ 2 := by
    have h1 : 9 * z.D / 2000 * ∑ i, (z.a i - hhA) ^ 2 ≤ z.EE := by
      unfold EE Eng
      have h2 : 0 ≤ ∑ i, z.a i * (z.b i - (z.D + (∑ i, z.b i - 1) + (∑ i, z.a i - 1) / 2)) ^ 2 :=
        sum_nonneg fun i _ => mul_nonneg (h.ha i) (sq_nonneg _)
      have h3 : 9 * z.D / 2000 * ∑ i, (z.a i - hhA) ^ 2
          ≤ ∑ i, z.b i * (z.a (cyc i) - hhA) ^ 2 := by
        rw [← sum_cyc fun i => (z.a i - hhA) ^ 2, mul_sum]
        exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i).2.le (sq_nonneg _)
      linarith
    have h4 : 9 * z.D / 2000 * ∑ i, (z.a i - hhA) ^ 2
        ≤ 9 * z.D / 2000 * (200 / 9 * z.D ^ 2) := by
      have : 0 ≤ z.SS ^ 2 := sq_nonneg _
      nlinarith
    exact le_of_mul_le_mul_left h4 (by positivity)
  have hcs : (∑ i, z.a i - n * hhA) ^ 2 ≤ n * (200 / 9 * z.D ^ 2) := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun i => z.a i - hhA)
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hsq hn0.le)
  have hm0 : 0 ≤ n * z.D := by positivity
  refine ⟨hnD, ?_, fun hD4 j => ?_⟩
  · have hA1 : (∑ i, z.a i - 1) ^ 2 ≤ z.SS ^ 2 := by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      unfold SS; linarith [abs_nonneg (∑ i, z.b i - 1)]
    have hA2 : (hhA - z.D) ^ 2 ≤ z.SS ^ 2 := by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have e : hhA - z.D = (∑ i, z.a i - 1) + (∑ i, z.b i - 1) / 2 := by rw [hhAd]; ring
      rw [e]; unfold SS
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [abs_nonneg (∑ i, z.b i - 1)]
    exact size_alg hn1 hD hcs (hA1.trans hS2) (hA2.trans hS2) hnD
  · have hc2 : 1 / 2 ≤ z.c := by
      have a1 := (abs_le.1 (le_refl |∑ i, z.a i - 1|)).2
      have b1 := (abs_le.1 (le_refl |∑ i, z.b i - 1|)).2
      unfold SS at hS
      linarith
    have hl : (9 * z.D / 2000) ^ 2 / 2 ≤ z.hh ι j := by
      unfold hh
      have g1 := (hw (ι j)).1.le
      have g2 := (hw (cyc (ι j))).2.le
      have g3 : (9 * z.D / 2000) * (9 * z.D / 2000) ≤ z.a (ι j) * z.b (cyc (ι j)) :=
        mul_le_mul g1 g2 (by positivity) (h.ha _)
      have := mul_le_mul g3 hc2 (by norm_num) (mul_nonneg (h.ha _) (h.hb _))
      linarith
    have h1 := (mul_le_mul_of_nonneg_right hl (sq_nonneg (z.w1 + z.u j - 1))).trans (hj j).le
    have h2 : (z.w1 + z.u j - 1) ^ 2 ≤ 2 * (2000 / 9) ^ 2 / 27 * z.D := by
      have hD2 : 0 < z.D ^ 2 := by positivity
      refine le_of_mul_le_mul_left ?_ hD2
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hn0.le
    norm_num at h3 ⊢
    linarith

/-- **Localization.** For long cycles the normalized selector weights are close to one and
`v U D^3` is at most slightly larger than `1 / (4 n^3)`, uniformly in all data. -/
theorem localize [Nonempty J] {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N,
    ∀ (ι : J → Fin n), Function.Injective ι → ∀ z : Pt n J, z.OK → ∀ R : ℝ,
      R ≤ z.v * z.U * (z.D / 3) ^ 3 →
      1 + 1 / (108 * Fintype.card J * (n:ℝ) ^ 3) ≤ z.base ι + R →
      0 < z.U ∧ (∀ j, |Fintype.card J * z.u j / z.U - 1| ≤ δ) ∧
        z.v * z.U * z.D ^ 3 ≤ (1 + δ) / (4 * (n:ℝ) ^ 3) := by
  set Q : ℝ := (Fintype.card J : ℝ) with hQ
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact_mod_cast Fintype.card_pos
  set η := min 1 (δ / 31) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ δ / 31 := min_le_right _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (3 + 10 ^ 9 / η ^ 2 + 4000 / η
    + 4 * 10 ^ 7 * Q ^ 2 * (64 * Q) ^ 2 / δ ^ 2)
  have p1 : 0 < 10 ^ 9 / η ^ 2 := by positivity
  have p2 : 0 < 4000 / η := by positivity
  have p3 : 0 < 4 * 10 ^ 7 * Q ^ 2 * (64 * Q) ^ 2 / δ ^ 2 := by positivity
  refine ⟨N, by have : (3:ℝ) ≤ N := by linarith
                exact_mod_cast this, fun n hn ι hι z h R hR hF => ?_⟩
  have hnN : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hn3 : (3:ℝ) < n := by linarith
  have hn0 : (0:ℝ) < n := by linarith
  have hnpos : 0 < n := by exact_mod_cast hn0
  have hg : 0 < 1 / (108 * Q * (n:ℝ) ^ 3) := by positivity
  have hF1 : 1 < z.base ι + R := by linarith
  obtain ⟨e1, e2, e3⟩ := explicit hnpos h hι hR hF1
  obtain ⟨hD, hvU, hx, -, -⟩ := above_one h hι hR hF1
  obtain ⟨q0, q2⟩ := q_bounds h
  have hv := h.hv
  have hU := U_nonneg h
  have n1 : 10 ^ 9 / η ^ 2 ≤ n := by linarith
  have n2 : 4000 / η ≤ n := by linarith
  have n3 : 4 * 10 ^ 7 * Q ^ 2 * (64 * Q) ^ 2 / δ ^ 2 ≤ n := by linarith
  rw [div_le_iff₀ (by positivity)] at n1 n2 n3
  have hDη : z.D ≤ η / 4 := by
    have : n * z.D ≤ n * (η / 4) := by linarith
    exact le_of_mul_le_mul_left this hn0
  have hm : n * z.D ≤ 1 + η := by
    have h1 : (n * z.D - 1) ^ 2 ≤ η ^ 2 := by
      refine le_of_mul_le_mul_left ?_ hn0
      linarith
    linarith [(abs_le.1 (abs_le_of_sq_le_sq h1 hη0.le)).2]
  have hm0 : 0 < n * z.D := by positivity
  have hbase := base_le_one h hι
  have hgain : 1 / (108 * Q * (n:ℝ) ^ 3) ≤ z.v * z.U * (z.D / 3) ^ 3 := by linarith
  have hvU2 : 1 ≤ 32 * Q * (z.v * z.U) := by
    rw [div_le_iff₀ (by positivity)] at hgain
    have h1 : z.v * z.U * (z.D / 3) ^ 3 * (108 * Q * (n:ℝ) ^ 3)
        = 4 * Q * (z.v * z.U) * (n * z.D) ^ 3 := by ring
    rw [h1] at hgain
    have h2 : (n * z.D) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hm0.le (by linarith) 3
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * Q * (z.v * z.U))
    linarith
  have hv2 : z.v ≤ 2 := by linarith
  have hU2 : 1 ≤ 64 * Q * z.U := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv2 hU)
      (by positivity : 0 ≤ 32 * Q)
    linarith
  have hUp : 0 < z.U := by
    rcases hU.eq_or_lt with h0 | h0
    · rw [← h0] at hU2; norm_num at hU2
    · exact h0
  refine ⟨hUp, fun j => ?_, ?_⟩
  · have hex := e3 (by linarith)
    have hdiff : ∀ k, (n:ℝ) * (z.u j - z.u k) ^ 2 ≤ 4 * 10 ^ 7 := by
      intro k
      have h1 := hex j
      have h2 := hex k
      have h3 : (z.u j - z.u k) ^ 2
          ≤ 2 * (z.w1 + z.u j - 1) ^ 2 + 2 * (z.w1 + z.u k - 1) ^ 2 := by
        nlinarith [sq_nonneg ((z.w1 + z.u j - 1) + (z.w1 + z.u k - 1))]
      have := mul_le_mul_of_nonneg_left h3 hn0.le
      linarith
    have hs : Q * z.u j - z.U = ∑ k, (z.u j - z.u k) := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]; rfl
    have hs2 : (n:ℝ) * (Q * z.u j - z.U) ^ 2 ≤ Q ^ 2 * (4 * 10 ^ 7) := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset J)) (f := fun k => z.u j - z.u k)
      rw [card_univ, ← hs, ← hQ] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hn0.le
      have h3 : ∑ k, (n:ℝ) * (z.u j - z.u k) ^ 2 ≤ ∑ _k : J, (4 * 10 ^ 7 : ℝ) :=
        sum_le_sum fun k _ => hdiff k
      rw [← mul_sum, sum_const, card_univ, nsmul_eq_mul, ← hQ] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ Q)
      linarith
    have e : Q * z.u j / z.U - 1 = (Q * z.u j - z.U) / z.U := by field_simp
    rw [e]
    refine abs_le_of_sq_le_sq (?_ : _ ^ 2 ≤ δ ^ 2) hδ.le
    rw [div_pow, div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ hn0
    refine hs2.trans ?_
    have h1 : 1 ≤ (64 * Q * z.U) ^ 2 := one_le_pow₀ hU2
    have h2 := mul_le_mul_of_nonneg_right n3 (sq_nonneg z.U)
    calc Q ^ 2 * (4 * 10 ^ 7) ≤ Q ^ 2 * (4 * 10 ^ 7) * (64 * Q * z.U) ^ 2 :=
          le_mul_of_one_le_right (by positivity) h1
      _ = 4 * 10 ^ 7 * Q ^ 2 * (64 * Q) ^ 2 * z.U ^ 2 := by ring
      _ ≤ n * δ ^ 2 * z.U ^ 2 := h2
      _ = n * (δ ^ 2 * z.U ^ 2) := by ring
  · have hx' := (abs_lt.1 hx).2
    have hx'' := (abs_lt.1 hx).1
    have h1 : z.v * z.U ≤ (1 + η) ^ 2 / 4 := by
      refine vU_le.trans ?_
      have : (1 + z.xx) ^ 2 ≤ (1 + η) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
    have h2 : (n * z.D) ^ 3 ≤ (1 + η) ^ 3 := pow_le_pow_left₀ hm0.le hm 3
    have h3 := five_alg hη0 hη1 hη2
    rw [le_div_iff₀ (by positivity)]
    calc z.v * z.U * z.D ^ 3 * (4 * (n:ℝ) ^ 3) = 4 * (z.v * z.U) * (n * z.D) ^ 3 := by ring
      _ ≤ 4 * ((1 + η) ^ 2 / 4) * (1 + η) ^ 3 := by
          refine mul_le_mul (by linarith) h2 (by positivity) (by positivity)
      _ = (1 + η) ^ 5 := by ring
      _ ≤ _ := h3

/-! ## The test weighting -/

/-- The test weighting of the written proof. -/
noncomputable def test (n : ℕ) (J : Type) [Fintype J] : Pt n J where
  a := fun _ => 1 / n
  b := fun _ => 1 / n
  c := 1 - 1 / n
  D := 1 / n
  w0 := 1 / (2 * Fintype.card J)
  w1 := 1 - 1 / (2 * Fintype.card J)
  v := 1 / 2
  u := fun _ => 1 / (2 * Fintype.card J)

theorem test_U [Nonempty J] : (test n J).U = 1 / 2 := by
  have : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [U, test, sum_const, card_univ, nsmul_eq_mul]; field_simp

theorem test_ok [Nonempty J] (hn : 0 < n) : (test n J).OK := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hQ1 : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos
  have h1 : 1 / (n:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn1
  have h2 : 1 / (2 * (Fintype.card J : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hU := test_U (n := n) (J := J)
  have hs : ∑ _i : Fin n, 1 / (n:ℝ) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_, ?_, ?_, ?_, fun j => ?_, ?_, ?_⟩
  all_goals simp only [test]
  any_goals positivity
  any_goals linarith
  · change _ + (test n J).U = 2
    rw [hU]; ring

theorem test_base [Nonempty J] (hn : 0 < n) (ι : J → Fin n) : (test n J).base ι = 1 := by
  have hn1 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hU := test_U (n := n) (J := J)
  have hs : ∑ _i : Fin n, 1 / (n:ℝ) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have c1 : (test n J).C1 = 1 := by
    simp only [C1, test]
    rw [hs]; refine Eq.trans (sum_congr rfl fun i _ => ?_) hs; ring
  have c2 : (test n J).C2 = 1 := by
    simp only [C2, test]
    rw [hs]; refine Eq.trans (sum_congr rfl fun i _ => ?_) hs; ring
  rw [base_eq (test_ok hn)]
  have hx : (test n J).xx = 0 := by unfold xx; rw [hU]; simp only [test]; norm_num
  have hd : (test n J).Del = 0 := by unfold Del; rw [c1, c2]; ring
  rw [hx, hd]
  have : ∀ j, (test n J).hh ι j * ((test n J).w1 + (test n J).u j - 1) ^ 2 = 0 := by
    intro j
    rw [show (test n J).w1 + (test n J).u j - 1 = 0 by simp only [test]; ring]; ring
  simp [this]

end Pt

end MubayiInitialInterval
