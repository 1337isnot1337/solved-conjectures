import Conjectures.L1SumsPackingConstant.Recursion
import Conjectures.L1SumsPackingConstant.HilbertStep

/-!
# The value `2 / √3` for `ℓ₁(ι) ⊕₂ H`

This module defines the good subgroups of the written proof, shows that a good subgroup can be
extended by a new generator near a given point (Lemma 5), and proves Theorem 2.
-/

open Set Cardinal

namespace L1SumsPackingConstant

universe u v

section good

variable {ι : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The properties (G1), (G2) and (G3) of a subgroup of `ℓ₁(ι) ⊕₂ H`. Lengths in the second
component are written with squares, and (G3) is stated for the three elements `0`, `x`, `y`, which
is equivalent for a subgroup. -/
structure Good (R : ℝ) (D : AddSubgroup (WithLp 2 (L1 ι × H))) : Prop where
  /-- Nonzero elements have length at least 2. -/
  four_le : ∀ x ∈ D, x ≠ 0 → 4 ≤ ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2
  /-- The first component of a nonzero element has norm at least 1. -/
  one_le : ∀ x ∈ D, x ≠ 0 → 1 ≤ ‖x.fst‖
  /-- An element with a short first component is not too steep. -/
  slope : ∀ x ∈ D, ‖x.fst‖ < R → ‖x.snd‖ ^ 2 ≤ 3 * ‖x.fst‖ ^ 2
  /-- The first components of three different elements form a triangle of perimeter at least 4. -/
  perimeter : ∀ x ∈ D, ∀ y ∈ D, x ≠ 0 → y ≠ 0 → x ≠ y →
    4 ≤ ‖x.fst‖ + ‖y.fst‖ + ‖x.fst - y.fst‖

omit [InnerProductSpace ℝ H] in
theorem good_bot {R : ℝ} : Good R (⊥ : AddSubgroup (WithLp 2 (L1 ι × H))) where
  four_le _ hx h := absurd (AddSubgroup.mem_bot.1 hx) h
  one_le _ hx h := absurd (AddSubgroup.mem_bot.1 hx) h
  slope x hx _ := by rw [AddSubgroup.mem_bot.1 hx]; simp
  perimeter _ hx _ _ h := absurd (AddSubgroup.mem_bot.1 hx) h

omit [InnerProductSpace ℝ H] in
theorem good_sSup {R : ℝ} (c : Set (AddSubgroup (WithLp 2 (L1 ι × H)))) (hc : c.Nonempty)
    (hdir : DirectedOn (· ≤ ·) c) (h : ∀ D ∈ c, Good R D) : Good R (sSup c) where
  four_le x hx := by
    obtain ⟨D, hD, hxD⟩ := (AddSubgroup.mem_sSup_of_directedOn hc hdir).1 hx
    exact (h D hD).four_le x hxD
  one_le x hx := by
    obtain ⟨D, hD, hxD⟩ := (AddSubgroup.mem_sSup_of_directedOn hc hdir).1 hx
    exact (h D hD).one_le x hxD
  slope x hx := by
    obtain ⟨D, hD, hxD⟩ := (AddSubgroup.mem_sSup_of_directedOn hc hdir).1 hx
    exact (h D hD).slope x hxD
  perimeter x hx y hy := by
    obtain ⟨D, hD, hxD⟩ := (AddSubgroup.mem_sSup_of_directedOn hc hdir).1 hx
    obtain ⟨E, hE, hyE⟩ := (AddSubgroup.mem_sSup_of_directedOn hc hdir).1 hy
    obtain ⟨F, hF, hDF, hEF⟩ := hdir D hD E hE
    exact (h F hF).perimeter x (hDF hxD) y (hEF hyE)

/-- Step 1 of Lemma 5 for a good subgroup and a point `q` that it does not cover. -/
theorem Good.exists_step {R : ℝ} (hR0 : 0 < R) (hR : R ^ 2 = 4 / 3)
    {D : AddSubgroup (WithLp 2 (L1 ι × H))} (hD : Good R D) {q : WithLp 2 (L1 ι × H)}
    (hq : ∀ d ∈ D, R ≤ ‖q - d‖) :
    ∃ (a : ℝ) (v : H), 1 ≤ a ∧ a ^ 2 + ‖v‖ ^ 2 = 4 / 3 ∧ ∀ d ∈ D,
      4 ≤ (a + ‖q.fst + d.fst‖) ^ 2 + ‖q.snd + d.snd + v‖ ^ 2 ∧
      (a + ‖q.fst + d.fst‖ < R →
        ‖q.snd + d.snd + v‖ ^ 2 ≤ 3 * (a + ‖q.fst + d.fst‖) ^ 2) := by
  have htri : ∀ d e : D, ‖(d.1 - e.1).fst‖ ≤ ‖q.fst + d.1.fst‖ + ‖q.fst + e.1.fst‖ := by
    intro d e
    rw [show (d.1 - e.1).fst = (q.fst + d.1.fst) - (q.fst + e.1.fst) by
      rw [WithLp.sub_fst]; abel]
    exact norm_sub_le _ _
  have hne : ∀ {d e : D}, d ≠ e → d.1 - e.1 ≠ 0 := fun h =>
    sub_ne_zero.2 fun h' => h (Subtype.ext h')
  obtain ⟨a, v, ha, hav, h⟩ := step_one (I := D) (fun d => ‖q.fst + d.1.fst‖)
    (fun d => q.snd + d.1.snd) hR0 hR (fun _ => norm_nonneg _) (fun d => by
      have h1 := hq (-d.1) (D.neg_mem d.2)
      have h2 : R ^ 2 ≤ ‖q - -d.1‖ ^ 2 := by gcongr
      rwa [hR, WithLp.prod_norm_sq_eq_of_L2, sub_neg_eq_add, WithLp.add_fst,
        WithLp.add_snd] at h2)
    (fun d e hde => (hD.one_le _ (D.sub_mem d.2 e.2) (hne hde)).trans (htri d e))
    (fun d e g hde hdg heg => by
      have h1 := hD.perimeter _ (D.sub_mem d.2 g.2) _ (D.sub_mem e.2 g.2) (hne hdg) (hne heg)
        (fun h => hde (Subtype.ext (sub_left_injective h)))
      rw [← WithLp.sub_fst, sub_sub_sub_cancel_right] at h1
      linarith [htri d g, htri e g, htri d e])
    (fun d e hde hlt => by
      have h1 := hD.slope _ (D.sub_mem d.2 e.2) ((htri d e).trans_lt hlt)
      rw [WithLp.sub_snd] at h1
      rw [add_sub_add_left_eq_sub]
      refine h1.trans ?_
      have := htri d e
      gcongr)
  exact ⟨a, v, ha, hav, fun d hd => h ⟨d, hd⟩⟩

/-- **Lemma 5.** A good subgroup with an unused coordinate `β` can be extended by a point at
distance `R = 2 / √3` from a point `q` that is not closer than `R` to the subgroup. -/
theorem step_good {R : ℝ} (hR0 : 0 < R) (hR : R ^ 2 = 4 / 3)
    (D : AddSubgroup (WithLp 2 (L1 ι × H))) (q : WithLp 2 (L1 ι × H)) (β : ι) (hD : Good R D)
    (hq : ∀ d ∈ D, R ≤ ‖q - d‖) (hβ : β ∉ supp q.fst) (hβD : ∀ d ∈ D, β ∉ supp d.fst) :
    ∃ P : WithLp 2 (L1 ι × H), supp P.fst ⊆ insert β (supp q.fst) ∧ ‖q - P‖ ≤ R ∧
      Good R (D ⊔ AddSubgroup.zmultiples P) := by
  classical
  simp only [notMem_supp] at hβ hβD
  have hR2 : R < 2 := by nlinarith
  obtain ⟨a, v, ha, hav, h⟩ := hD.exists_step hR0 hR hq
  let P : WithLp 2 (L1 ι × H) := WithLp.toLp 2 (q.fst + unit β a, q.snd + v)
  have hP₁ : P.fst = q.fst + unit β a := rfl
  have hP₂ : P.snd = q.snd + v := rfl
  -- the norm of the first component of a general element
  have hfst : ∀ d ∈ D, ∀ n : ℤ, ‖(d + n • P).fst‖ = |(n : ℝ)| * a + ‖n • q.fst + d.fst‖ := by
    intro d hd n
    rw [WithLp.add_fst, WithLp.smul_fst, hP₁, norm_add_zsmul (hβD d hd) hβ, abs_of_nonneg (by linarith : 0 ≤ a)]
  have habs : ∀ n : ℤ, n ≠ 0 → (1 : ℝ) ≤ |(n : ℝ)| := fun n hn => by
    exact_mod_cast Int.one_le_abs hn
  -- the properties of a single element
  have hone : ∀ d ∈ D, (4 ≤ ‖(d + (1 : ℤ) • P).fst‖ ^ 2 + ‖(d + (1 : ℤ) • P).snd‖ ^ 2) ∧
      (‖(d + (1 : ℤ) • P).fst‖ < R →
        ‖(d + (1 : ℤ) • P).snd‖ ^ 2 ≤ 3 * ‖(d + (1 : ℤ) • P).fst‖ ^ 2) := by
    intro d hd
    have h1 := h d hd
    have e : (d + (1 : ℤ) • P).snd = q.snd + d.snd + v := by
      rw [one_smul, WithLp.add_snd, hP₂]; abel
    rw [hfst d hd, e]
    simpa using h1
  have hsingle : ∀ d ∈ D, ∀ n : ℤ, d + n • P ≠ 0 →
      4 ≤ ‖(d + n • P).fst‖ ^ 2 + ‖(d + n • P).snd‖ ^ 2 ∧ 1 ≤ ‖(d + n • P).fst‖ ∧
      (‖(d + n • P).fst‖ < R → ‖(d + n • P).snd‖ ^ 2 ≤ 3 * ‖(d + n • P).fst‖ ^ 2) := by
    intro d hd n hn0
    by_cases h0 : n = 0
    · subst h0
      rw [zero_smul, add_zero] at hn0 ⊢
      exact ⟨hD.four_le d hd hn0, hD.one_le d hd hn0, hD.slope d hd⟩
    have hge : |(n : ℝ)| * a ≤ ‖(d + n • P).fst‖ := by
      rw [hfst d hd]; linarith [norm_nonneg (n • q.fst + d.fst)]
    have hn1 := mul_le_mul (habs n h0) ha zero_le_one (abs_nonneg _)
    refine ⟨?_, by linarith, ?_⟩ <;>
    · by_cases h1 : n = 1
      · subst h1
        first | exact (hone d hd).1 | exact (hone d hd).2
      by_cases h2 : n = -1
      · subst h2
        have h3 := hone (-d) (D.neg_mem hd)
        have e : -d + (1 : ℤ) • P = -(d + (-1 : ℤ) • P) := by
          rw [neg_smul, neg_add, neg_neg]
        rw [e, WithLp.neg_fst, WithLp.neg_snd, norm_neg, norm_neg] at h3
        first | exact h3.1 | exact h3.2
      have hn : (2 : ℝ) ≤ |(n : ℝ)| := by
        have : (2 : ℤ) ≤ |n| := by
          rcases abs_cases n with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        exact_mod_cast this
      have h4 : (2 : ℝ) ≤ ‖(d + n • P).fst‖ := by
        have := mul_le_mul hn ha zero_le_one (abs_nonneg _)
        linarith
      first
      | nlinarith [sq_nonneg ‖(d + n • P).snd‖]
      | exact fun h5 => absurd h5 (by linarith)
  have hmem : ∀ x ∈ D ⊔ AddSubgroup.zmultiples P, ∃ d ∈ D, ∃ n : ℤ, x = d + n • P := by
    intro x hx
    obtain ⟨d, hd, y, hy, rfl⟩ := AddSubgroup.mem_sup.1 hx
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hy
    exact ⟨d, hd, n, rfl⟩
  -- the perimeter condition if one of the two elements belongs to `D`
  have hper : ∀ d ∈ D, ∀ e ∈ D, ∀ m : ℤ, d ≠ 0 → m ≠ 0 →
      4 ≤ ‖d.fst‖ + ‖(e + m • P).fst‖ + ‖d.fst - (e + m • P).fst‖ := by
    intro d hd e he m hd0 hm
    have h1 : d.fst - (e + m • P).fst = -((e - d) + m • P).fst := by
      simp only [WithLp.add_fst, WithLp.sub_fst]; abel
    rw [h1, norm_neg, hfst e he, hfst _ (D.sub_mem he hd)]
    have h2 : ‖d.fst‖ ≤ ‖m • q.fst + e.fst‖ + ‖m • q.fst + (e - d).fst‖ := by
      rw [show d.fst = (m • q.fst + e.fst) - (m • q.fst + (e - d).fst) by
        rw [WithLp.sub_fst]; abel]
      exact norm_sub_le _ _
    have h3 := mul_le_mul (habs m hm) ha zero_le_one (abs_nonneg _)
    linarith [hD.one_le d hd hd0]
  refine ⟨P, supp_add_unit _ _ _, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · refine le_of_sq_le_sq ?_ hR0.le
    have e1 : (q - P).fst = -unit β a := by
      rw [WithLp.sub_fst, hP₁]; abel
    have e2 : (q - P).snd = -v := by
      rw [WithLp.sub_snd, hP₂]; abel
    have e3 : ‖unit β a‖ = a := by
      have := norm_unit_add (y := (0 : L1 ι)) (β := β) (by simp) a
      rwa [add_zero, norm_zero, add_zero, abs_of_nonneg (by linarith)] at this
    rw [WithLp.prod_norm_sq_eq_of_L2, e1, e2, norm_neg, norm_neg, e3, hav, hR]
  · intro x hx hx0
    obtain ⟨d, hd, n, rfl⟩ := hmem x hx
    exact (hsingle d hd n hx0).1
  · intro x hx hx0
    obtain ⟨d, hd, n, rfl⟩ := hmem x hx
    exact (hsingle d hd n hx0).2.1
  · intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · intro _; simp
    obtain ⟨d, hd, n, rfl⟩ := hmem x hx
    exact (hsingle d hd n hx0).2.2
  · intro x hx y hy hx0 hy0 hxy
    obtain ⟨d, hd, n, rfl⟩ := hmem x hx
    obtain ⟨e, he, m, rfl⟩ := hmem y hy
    by_cases hn : n = 0
    · subst hn
      rw [zero_smul, add_zero] at hx0 hxy ⊢
      by_cases hm : m = 0
      · subst hm
        rw [zero_smul, add_zero] at hy0 hxy ⊢
        exact hD.perimeter d hd e he hx0 hy0 hxy
      · exact hper d hd e he m hx0 hm
    by_cases hm : m = 0
    · subst hm
      rw [zero_smul, add_zero] at hy0 ⊢
      rw [add_comm ‖(d + n • P).fst‖, norm_sub_rev]
      exact hper e he d hd n hy0 hn
    have hna := mul_le_mul (habs n hn) ha zero_le_one (abs_nonneg _)
    have hma := mul_le_mul (habs m hm) ha zero_le_one (abs_nonneg _)
    have hsub : (d + n • P).fst - (e + m • P).fst = ((d - e) + (n - m) • P).fst := by
      rw [← WithLp.sub_fst, sub_smul]; congr 1; abel
    rw [hsub, hfst d hd, hfst e he, hfst _ (D.sub_mem hd he)]
    by_cases hnm : n = m
    · subst hnm
      have hde : d ≠ e := fun h => hxy (by rw [h])
      have h1 := hD.one_le _ (D.sub_mem hd he) (sub_ne_zero.2 hde)
      have h2 : ‖(d - e).fst‖ ≤ ‖n • q.fst + d.fst‖ + ‖n • q.fst + e.fst‖ := by
        rw [show (d - e).fst = (n • q.fst + d.fst) - (n • q.fst + e.fst) by
          rw [WithLp.sub_fst]; abel]
        exact norm_sub_le _ _
      have h3 : ‖(n - n) • q.fst + (d - e).fst‖ = ‖(d - e).fst‖ := by
        rw [sub_self, zero_smul, zero_add]
      rw [h3, sub_self, Int.cast_zero, abs_zero, zero_mul, zero_add]
      linarith
    · have h4 : (4 : ℝ) ≤ |(n : ℝ)| + |(m : ℝ)| + |((n - m : ℤ) : ℝ)| := by
        have : (4 : ℤ) ≤ |n| + |m| + |n - m| := by
          rcases abs_cases n with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases m with ⟨h', _⟩ | ⟨h', _⟩ <;>
            rcases abs_cases (n - m) with ⟨h'', _⟩ | ⟨h'', _⟩ <;> omega
        exact_mod_cast this
      have h5 : (|(n : ℝ)| + |(m : ℝ)| + |((n - m : ℤ) : ℝ)|) * 1 ≤
          (|(n : ℝ)| + |(m : ℝ)| + |((n - m : ℤ) : ℝ)|) * a := by gcongr
      linarith [norm_nonneg (n • q.fst + d.fst), norm_nonneg (m • q.fst + e.fst),
        norm_nonneg ((n - m) • q.fst + (d - e).fst)]

/-- **Theorem 2.** Let `ι` be an infinite type and `H` a nonzero real inner product space with a
dense subset of cardinality at most `#ι`. Then both constants of `ℓ₁(ι) ⊕₂ H` are equal to
`2 / √3`. The space `H` need not be complete. -/
theorem gamma_l1_hilbert [Infinite ι] [Nontrivial H]
    (hH : ∃ S : Set H, Dense S ∧ lift.{u} #S ≤ lift.{v} #ι) :
    gamma (WithLp 2 (L1 ι × H)) = ENNReal.ofReal (2 / √3) ∧
      gammaStar (WithLp 2 (L1 ι × H)) = ENNReal.ofReal (2 / √3) := by
  classical
  obtain ⟨β⟩ : Nonempty ι := inferInstance
  have hnt : Nontrivial (L1 ι) := by
    refine ⟨unit β 1, 0, fun h => ?_⟩
    have h2 := unit_apply_self β (1 : ℝ)
    rw [h] at h2
    simp at h2
  have hR0 : 0 < 2 / √3 := by positivity
  have hR : (2 / √3) ^ 2 = 4 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have low : ENNReal.ofReal (2 / √3) ≤ gamma (WithLp 2 (L1 ι × H)) := two_div_sqrt_three_le_gamma
  have up : gammaStar (WithLp 2 (L1 ι × H)) ≤ ENNReal.ofReal (2 / √3) := by
    obtain ⟨S, hS, hcard⟩ := hH
    have : Nonempty S := hS.nonempty.to_subtype
    obtain ⟨g, hg⟩ := exists_surjective_pairs (ι := ι) (T := S) hcard
    let Q : ι → WithLp 2 (L1 ι × H) := fun i => WithLp.toLp 2 (ofRat (g i).1, ((g i).2 : H))
    obtain ⟨D, hD, hDQ⟩ := exists_good_subgroup (fun x : WithLp 2 (L1 ι × H) => supp x.fst)
      supp_zero (fun x y => supp_add x.fst y.fst) (fun x => supp_neg x.fst) (Good (2 / √3))
      good_bot good_sSup (2 / √3) (step_good hR0 hR) Q (fun i => ofRat_supp _)
    refine gammaStar_le_of_dense hR0 Q (fun x ε hε => ?_) D (fun x hx hx0 => ?_) hDQ
    · obtain ⟨p, hp⟩ := dense_ofRat.exists_dist_lt x.fst (half_pos hε)
      obtain ⟨s, hs, hsx⟩ := hS.exists_dist_lt x.snd (half_pos hε)
      obtain ⟨i, hi⟩ := hg (p, ⟨s, hs⟩)
      refine ⟨i, ?_⟩
      rw [dist_eq_norm] at hp hsx
      have e : x - Q i = WithLp.toLp 2 (x.fst - ofRat p, x.snd - s) := by
        simp only [Q, hi]; rfl
      rw [e, WithLp.prod_norm_eq_of_L2]
      refine Real.sqrt_le_iff.2 ⟨hε.le, ?_⟩
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      have h1 : ‖x.fst - ofRat p‖ ^ 2 ≤ (ε / 2) ^ 2 := by gcongr
      have h2 : ‖x.snd - s‖ ^ 2 ≤ (ε / 2) ^ 2 := by gcongr
      nlinarith
    · have h4 := hD.four_le x hx hx0
      rw [← WithLp.prod_norm_sq_eq_of_L2] at h4
      exact le_of_sq_le_sq (by linarith) (norm_nonneg _)
  exact ⟨le_antisymm (gamma_le_gammaStar.trans up) low,
    le_antisymm up (low.trans gamma_le_gammaStar)⟩

end good

end L1SumsPackingConstant
