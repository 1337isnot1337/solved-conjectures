import Conjectures.DistinctSizeFractionalFamilies.Petals
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Squared growth of petal intersections (Lemmas 2 and 3)
-/

namespace DistinctSizeFractionalFamilies

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The least index `u > p` in `I` whose petal contains `y` (`0` if there is none). -/
noncomputable def first (I : Finset ℕ) (P : ℕ → Finset α) (p : ℕ) (y : α) : ℕ :=
  sInf {u | u ∈ I ∧ p < u ∧ y ∈ P u}

omit [DecidableEq α] [Fintype α] in
theorem first_spec {I : Finset ℕ} {P : ℕ → Finset α} {p v : ℕ} {y : α} (hv : v ∈ I) (hpv : p < v)
    (hy : y ∈ P v) :
    first I P p y ∈ I ∧ p < first I P p y ∧ y ∈ P (first I P p y) ∧ first I P p y ≤ v :=
  have h : v ∈ {u | u ∈ I ∧ p < u ∧ y ∈ P u} := ⟨hv, hpv, hy⟩
  have h1 := Nat.sInf_mem ⟨v, h⟩
  ⟨h1.1, h1.2.1, h1.2.2, Nat.sInf_le h⟩

omit [Fintype α] in
/-- **Lemma 2.** If a point lies in the petals `p < v < w`, then `w - p ≥ 2 (v - p)`, and
`w - p ≥ (v - p)² / (12 M)` if at least half of the points `y` of `P p ∩ P v` have
`first y - p ≤ M`. -/
theorem growth {θ : ℝ} (hθ : 0 < θ) {I : Finset ℕ} {P : ℕ → Finset α} (S : PetalSystem θ I P)
    {p v w : ℕ} (hp : p ∈ I) (hv : v ∈ I) (hw : w ∈ I) (hpv : p < v) (hvw : v < w) {y₀ : α}
    (h1 : y₀ ∈ P p) (h2 : y₀ ∈ P v) (h3 : y₀ ∈ P w) :
    2 * ((v : ℝ) - p) ≤ (w : ℝ) - p ∧
    ∀ M : ℕ, (P p ∩ P v).card ≤ 2 * ((P p ∩ P v).filter fun y => first I P p y - p ≤ M).card →
      ((v : ℝ) - p) ^ 2 ≤ 12 * M * ((w : ℝ) - p) := by
  have hsub := S.triple p hp v hv w hw hpv hvw y₀ h1 h2 h3
  have hR : ((P p ∩ P v).card : ℝ) = θ * ((v : ℝ) - p) :=
    S.pair p hp v hv hpv ⟨y₀, mem_inter.2 ⟨h1, h2⟩⟩
  have hT : ((P v ∩ P w).card : ℝ) = θ * ((w : ℝ) - v) :=
    S.pair v hv w hw hvw ⟨y₀, mem_inter.2 ⟨h2, h3⟩⟩
  have hfpos : (0 : ℝ) < (v : ℝ) - p := sub_pos.2 (by exact_mod_cast hpv)
  have hle : (v : ℝ) - p ≤ (w : ℝ) - v := by
    have h : ((P p ∩ P v).card : ℝ) ≤ (P v ∩ P w).card := by
      exact_mod_cast card_le_card (subset_inter inter_subset_right hsub)
    rw [hR, hT] at h
    exact le_of_mul_le_mul_left h hθ
  refine ⟨by linarith, ?_⟩
  intro M hM
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rcases lt_or_ge ((v : ℝ) - p) (2 * M) with hbig | hsmall
  · nlinarith
  set f : ℝ := (v : ℝ) - p with hf
  set W := (P p ∩ P v).filter fun y => first I P p y - p ≤ M with hW
  set U := W.image (first I P p) with hU
  have hUprop : ∀ u ∈ U, u ∈ I ∧ p < u ∧ u < v ∧ ((u : ℝ) - p ≤ M) ∧
      ∃ y, y ∈ P p ∧ y ∈ P u ∧ y ∈ P v ∧ y ∈ P w := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
    obtain ⟨hyp, hyv⟩ := mem_inter.1 hy1
    obtain ⟨a, b, c, d⟩ := first_spec hv hpv hyv
    have e : ((first I P p y : ℕ) : ℝ) - p ≤ M := by
      have : first I P p y ≤ M + p := by omega
      have : ((first I P p y : ℕ) : ℝ) ≤ M + p := by exact_mod_cast this
      linarith
    refine ⟨a, b, ?_, e, y, hyp, c, hyv, hsub hy1⟩
    have : ((first I P p y : ℕ) : ℝ) < v := by linarith
    exact_mod_cast this
  -- at least `f / (2 M)` different first indices
  have hNM : f ≤ 2 * (U.card : ℝ) * M := by
    have hcov : W.card ≤ ∑ u ∈ U, (P p ∩ P u).card := by
      refine (card_le_card ?_).trans card_biUnion_le
      intro y hy
      obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
      obtain ⟨hyp, hyv⟩ := mem_inter.1 hy1
      exact mem_biUnion.2 ⟨first I P p y, mem_image_of_mem _ hy,
        mem_inter.2 ⟨hyp, (first_spec hv hpv hyv).2.2.1⟩⟩
    have hcov' : (W.card : ℝ) ≤ U.card * (θ * M) := by
      calc (W.card : ℝ) ≤ ∑ u ∈ U, ((P p ∩ P u).card : ℝ) := by exact_mod_cast hcov
        _ ≤ ∑ _u ∈ U, θ * M := by
          refine sum_le_sum fun u hu => ?_
          obtain ⟨a, b, -, d, y, e1, e2, -⟩ := hUprop u hu
          rw [S.pair p hp u a b ⟨y, mem_inter.2 ⟨e1, e2⟩⟩]
          exact mul_le_mul_of_nonneg_left d hθ.le
        _ = U.card * (θ * M) := by rw [sum_const, nsmul_eq_mul]
    have hM' : ((P p ∩ P v).card : ℝ) ≤ 2 * W.card := by exact_mod_cast hM
    rw [hR] at hM'
    have : θ * f ≤ θ * (2 * (U.card : ℝ) * M) := by linarith
    exact le_of_mul_le_mul_left this hθ
  set T := P v ∩ P w with hTdef
  have hTu : ∀ u ∈ U, T ∩ P u = P u ∩ P v := by
    intro u hu
    obtain ⟨a, -, c, -, y, -, e2, e3, e4⟩ := hUprop u hu
    have := S.triple u a v hv w hw c hvw y e2 e3 e4
    ext x
    simp only [hTdef, mem_inter]
    constructor
    · tauto
    · intro hx
      exact ⟨⟨hx.2, this (mem_inter.2 hx)⟩, hx.1⟩
  have hTuc : ∀ u ∈ U, ((T ∩ P u).card : ℝ) = θ * ((v : ℝ) - u) := by
    intro u hu
    obtain ⟨a, -, c, -, y, -, e2, e3, -⟩ := hUprop u hu
    rw [hTu u hu]
    exact S.pair u a v hv c ⟨y, mem_inter.2 ⟨e2, e3⟩⟩
  -- the multiplicity function on `T`
  set c : α → ℝ := fun x => ∑ u ∈ U, if x ∈ P u then 1 else 0 with hc
  have hsum1 : ∑ x ∈ T, c x = ∑ u ∈ U, ((T ∩ P u).card : ℝ) := by
    simp only [hc]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
  have hsum2 : ∑ x ∈ T, c x ^ 2 = ∑ u ∈ U, ∑ u' ∈ U, ((T ∩ (P u ∩ P u')).card : ℝ) := by
    simp only [hc, sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun u' _ => ?_
    have : ∀ x : α, (((if x ∈ P u then 1 else 0) * if x ∈ P u' then 1 else 0 : ℝ)) =
        if x ∈ P u ∩ P u' then 1 else 0 := by
      intro x
      by_cases a : x ∈ P u <;> by_cases b : x ∈ P u' <;> simp [a, b]
    simp_rw [this]
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
  have hlow : (U.card : ℝ) * (θ * f / 2) ≤ ∑ x ∈ T, c x := by
    rw [hsum1, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun u hu => ?_
    obtain ⟨-, -, -, d, -⟩ := hUprop u hu
    rw [hTuc u hu]
    nlinarith
  have hoff : ∀ u ∈ U, ∀ u' ∈ U, u < u' → ((T ∩ (P u ∩ P u')).card : ℝ) ≤ θ * M := by
    intro u hu u' hu' hlt
    obtain ⟨a, b, -, -, -⟩ := hUprop u hu
    obtain ⟨a', -, -, d', -⟩ := hUprop u' hu'
    have hle' : ((T ∩ (P u ∩ P u')).card : ℝ) ≤ (P u ∩ P u').card := by
      exact_mod_cast card_le_card inter_subset_right
    rcases (P u ∩ P u').eq_empty_or_nonempty with e | e
    · rw [e] at hle' ⊢
      simp only [inter_empty, card_empty, Nat.cast_zero]
      positivity
    · rw [S.pair u a u' a' hlt e] at hle'
      refine hle'.trans (mul_le_mul_of_nonneg_left ?_ hθ.le)
      have : (p : ℝ) < u := by exact_mod_cast b
      linarith
  have hup : ∑ x ∈ T, c x ^ 2 ≤ U.card * (θ * f + U.card * (θ * M)) := by
    rw [hsum2, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun u hu => ?_
    calc ∑ u' ∈ U, ((T ∩ (P u ∩ P u')).card : ℝ)
        ≤ ∑ u' ∈ U, ((if u = u' then θ * f else 0) + θ * M) := by
          refine sum_le_sum fun u' hu' => ?_
          have hMθ : 0 ≤ θ * M := by positivity
          rcases lt_trichotomy u u' with h | h | h
          · rw [ite_eq_right h.ne, zero_add]; exact hoff u hu u' hu' h
          · subst h
            rw [ite_eq_left rfl, inter_self, hTuc u hu]
            obtain ⟨-, b, -⟩ := hUprop u hu
            have : (p : ℝ) < u := by exact_mod_cast b
            have : θ * ((v : ℝ) - u) ≤ θ * f := mul_le_mul_of_nonneg_left (by linarith) hθ.le
            linarith
          · rw [ite_eq_right h.ne', zero_add, inter_comm (P u)]; exact hoff u' hu' u hu h
      _ = θ * f + U.card * (θ * M) := by
          rw [sum_add_distrib, sum_ite_eq, ite_eq_left hu, sum_const, nsmul_eq_mul]
  have hcs := sq_sum_le_card_mul_sum_sq (s := T) (f := c)
  have hNpos : (0 : ℝ) < U.card := by
    by_contra h
    have : (U.card : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [this] at hNM
    simp at hNM
    linarith
  rw [hT] at hcs
  have hg : (0 : ℝ) ≤ (w : ℝ) - v := by linarith
  have k1 : ((U.card : ℝ) * (θ * f / 2)) ^ 2 ≤
      θ * ((w : ℝ) - v) * (U.card * (θ * f + U.card * (θ * M))) :=
    (pow_le_pow_left₀ (by positivity) hlow 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hup (by positivity)))
  have k2 : θ * ((w : ℝ) - v) * (U.card * (θ * f + U.card * (θ * M))) ≤
      θ * ((w : ℝ) - v) * (U.card * (θ * (2 * (U.card : ℝ) * M) + U.card * (θ * M))) := by
    gcongr
  have k3 : (θ ^ 2 * (U.card : ℝ) ^ 2 / 4) * f ^ 2 ≤
      (θ ^ 2 * (U.card : ℝ) ^ 2 / 4) * (12 * M * ((w : ℝ) - v)) := by
    calc _ = ((U.card : ℝ) * (θ * f / 2)) ^ 2 := by ring
      _ ≤ _ := k1.trans k2
      _ = _ := by ring
  have k4 := le_of_mul_le_mul_left k3 (by positivity)
  refine k4.trans ?_
  have : (w : ℝ) - v ≤ w - p := by linarith
  gcongr

/-- The potential function of Lemma 3, with natural logarithms. -/
noncomputable def psi (z : ℝ) : ℝ := 22 * Real.log (1 + Real.log z)

theorem psi_nonneg {z : ℝ} (hz : 1 ≤ z) : 0 ≤ psi z := by
  have := Real.log_nonneg hz
  exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))

theorem psi_mono {z z' : ℝ} (hz : 1 ≤ z) (h : z ≤ z') : psi z ≤ psi z' := by
  have h0 := Real.log_nonneg hz
  have h1 := Real.log_le_log (by linarith) h
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by norm_num)

/-- **Lemma 3.** -/
theorem psi_step {z z' : ℝ} (hz : 1 ≤ z) (h2 : 2 * z ≤ z') (h12 : z ^ 2 ≤ 12 * z') :
    psi z + 2 ≤ psi z' := by
  have hz0 : 0 < z := by linarith
  have hz0' : 0 < z' := by linarith
  have l0 := Real.log_nonneg hz
  have a1 : Real.log 2 + Real.log z ≤ Real.log z' := by
    rw [← Real.log_mul (by norm_num) hz0.ne']
    exact Real.log_le_log (by positivity) h2
  have a2 : 2 * Real.log z ≤ Real.log 12 + Real.log z' := by
    rw [← Real.log_mul (by norm_num) hz0'.ne']
    have := Real.log_le_log (by positivity) h12
    rwa [Real.log_pow] at this
  have a3 : Real.log 12 ≤ 4 * Real.log 2 := by
    have := Real.log_le_log (by norm_num) (show (12 : ℝ) ≤ 2 ^ 4 by norm_num)
    rwa [Real.log_pow] at this
  have b1 := Real.log_two_gt_d9
  have b2 := Real.log_two_lt_d9
  set l := Real.log z
  set l' := Real.log z'
  have key : (11 / 10 : ℝ) * (1 + l) ≤ 1 + l' := by
    rcases le_total l 4 with c | c <;> linarith
  have c1 : Real.log (11 / 10) + Real.log (1 + l) ≤ Real.log (1 + l') := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by nlinarith) key
  have c2 : (1 : ℝ) / 11 ≤ Real.log (11 / 10) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 11 / 10 by norm_num)
    norm_num at this ⊢
    exact this
  simp only [psi]
  linarith

end DistinctSizeFractionalFamilies
