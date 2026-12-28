import Conjectures.L1SumsPackingConstant.Quadrant

/-!
# The value 1 for two copies of `ℓ₁`

This module proves Theorem 3: both constants of `AbsSum N (ℓ₁(ι)) (ℓ₁(ι))` are 1 for every
absolute norm `N` on the plane and every infinite index type `ι`. It then deduces the value 1 for
Mathlib's `ℓᵖ` sums `WithLp p (ℓ₁(ι) × ℓ₁(ι))`, `1 ≤ p ≤ ∞`.
-/

open Set Cardinal
open scoped ENNReal

namespace L1SumsPackingConstant

universe u

section two

variable {ι : Type u} (N : AbsoluteNorm)

/-- The indices used by one of the two components. -/
def suppPair (x : AbsSum N (L1 ι) (L1 ι)) : Set ι := supp x.1 ∪ supp x.2

variable {N}

theorem step_pair (D : AddSubgroup (AbsSum N (L1 ι) (L1 ι))) (q : AbsSum N (L1 ι) (L1 ι)) (β : ι)
    (hD : ∀ x ∈ D, x ≠ 0 → 2 ≤ ‖x‖) (hq : ∀ d ∈ D, 1 ≤ ‖q - d‖) (hβ : β ∉ suppPair N q)
    (hβD : ∀ d ∈ D, β ∉ suppPair N d) :
    ∃ P, suppPair N P ⊆ insert β (suppPair N q) ∧ ‖q - P‖ ≤ 1 ∧
      ∀ x ∈ D ⊔ AddSubgroup.zmultiples P, x ≠ 0 → 2 ≤ ‖x‖ := by
  classical
  simp only [suppPair, mem_union, not_or, notMem_supp] at hβ hβD
  obtain ⟨a, b, ha, hb, hab, h⟩ := N.exists_unit_vector (I := D)
    (fun d => ‖q.1 - d.1.1‖) (fun d => ‖q.2 - d.1.2‖) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) (fun d => hq d.1 d.2) (by
      intro d e hde
      have h1 : 2 ≤ ‖e.1 - d.1‖ :=
        hD _ (D.sub_mem e.2 d.2) (sub_ne_zero.2 fun h => hde (Subtype.ext h.symm))
      refine h1.trans (N.val_mono (norm_nonneg _) ?_ (norm_nonneg _) ?_)
      · change ‖e.1.1 - d.1.1‖ ≤ _
        rw [show e.1.1 - d.1.1 = (q.1 - d.1.1) - (q.1 - e.1.1) by abel]
        exact norm_sub_le _ _
      · change ‖e.1.2 - d.1.2‖ ≤ _
        rw [show e.1.2 - d.1.2 = (q.2 - d.1.2) - (q.2 - e.1.2) by abel]
        exact norm_sub_le _ _)
  let P : AbsSum N (L1 ι) (L1 ι) := ((q.1 + unit β a, q.2 + unit β b) : L1 ι × L1 ι)
  have hnorm : ∀ d ∈ D, ∀ n : ℤ, ‖d + n • P‖ =
      N.val (|(n : ℝ)| * a + ‖n • q.1 + d.1‖) (|(n : ℝ)| * b + ‖n • q.2 + d.2‖) := by
    intro d hd n
    change N.val ‖d.1 + n • (q.1 + unit β a)‖ ‖d.2 + n • (q.2 + unit β b)‖ = _
    rw [norm_add_zsmul (hβD d hd).1 hβ.1, norm_add_zsmul (hβD d hd).2 hβ.2, abs_of_nonneg ha,
      abs_of_nonneg hb]
  have hone : ∀ d ∈ D, 2 ≤ ‖d + (1 : ℤ) • P‖ := by
    intro d hd
    rw [hnorm d hd]
    have h1 := h ⟨-d, D.neg_mem hd⟩
    have e1 : q.1 - (-d).1 = (1 : ℤ) • q.1 + d.1 := by
      change q.1 - -d.1 = _
      rw [one_smul, sub_neg_eq_add]
    have e2 : q.2 - (-d).2 = (1 : ℤ) • q.2 + d.2 := by
      change q.2 - -d.2 = _
      rw [one_smul, sub_neg_eq_add]
    simp only [e1, e2] at h1
    rw [add_comm (_ * a), add_comm (_ * b)]
    simpa using h1
  refine ⟨P, ?_, ?_, ?_⟩
  · rintro i (hi | hi)
    · exact (supp_add_unit _ _ _ hi).imp id Or.inl
    · exact (supp_add_unit _ _ _ hi).imp id Or.inr
  · change N.val ‖q.1 - (q.1 + unit β a)‖ ‖q.2 - (q.2 + unit β b)‖ ≤ 1
    have e : ∀ c : ℝ, ‖unit β c‖ = |c| := fun c => by
      simpa using norm_unit_add (y := (0 : L1 ι)) (β := β) (by simp) c
    rw [sub_add_cancel_left, sub_add_cancel_left, norm_neg, norm_neg, e, e, N.val_abs, hab]
  · intro x hx hx0
    obtain ⟨d, hd, y, hy, rfl⟩ := AddSubgroup.mem_sup.1 hx
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hy
    by_cases h0 : n = 0
    · subst h0
      rw [zero_smul, add_zero] at hx0 ⊢
      exact hD d hd hx0
    by_cases h1 : n = 1
    · subst h1; exact hone d hd
    by_cases h2 : n = -1
    · subst h2
      have := hone (-d) (D.neg_mem hd)
      rw [← norm_neg] at this
      convert this using 2
      rw [neg_smul, neg_add, neg_neg]
    have hn : (2 : ℝ) ≤ |(n : ℝ)| := by
      have : (2 : ℤ) ≤ |n| := by
        rcases abs_cases n with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      exact_mod_cast this
    rw [hnorm d hd]
    calc (2 : ℝ) ≤ |(n : ℝ)| * N.val a b := by rw [hab, mul_one]; exact hn
      _ = N.val (|(n : ℝ)| * a) (|(n : ℝ)| * b) := by rw [N.val_smul, abs_abs]
      _ ≤ _ := N.val_mono (by positivity) (by linarith [norm_nonneg (n • q.1 + d.1)])
          (by positivity) (by linarith [norm_nonneg (n • q.2 + d.2)])

variable (N) in
/-- **Theorem 3.** Let `N` be a norm on `ℝ²` that depends only on the absolute values of the
coordinates and let `ι` be infinite. Both constants of `ℓ₁(ι) × ℓ₁(ι)` with the norm
`N(‖y‖, ‖z‖)` are equal to 1. -/
theorem gamma_absSum [Infinite ι] :
    gamma (AbsSum N (L1 ι) (L1 ι)) = 1 ∧ gammaStar (AbsSum N (L1 ι) (L1 ι)) = 1 := by
  classical
  obtain ⟨β⟩ : Nonempty ι := inferInstance
  have hnt : Nontrivial (AbsSum N (L1 ι) (L1 ι)) := by
    refine ⟨((unit β 1, 0) : L1 ι × L1 ι), 0, fun h => ?_⟩
    have h1 : unit β (1 : ℝ) = 0 := congrArg Prod.fst h
    have h2 := unit_apply_self β (1 : ℝ)
    rw [h1] at h2
    simp at h2
  have low : 1 ≤ gamma (AbsSum N (L1 ι) (L1 ι)) := one_le_gamma
  have up : gammaStar (AbsSum N (L1 ι) (L1 ι)) ≤ 1 := by
    obtain ⟨g, hg⟩ := exists_surjective_pairs (ι := ι) (T := ι →₀ ℚ) (by simp)
    let Q : ι → AbsSum N (L1 ι) (L1 ι) := fun i => ((ofRat (g i).1, ofRat (g i).2) : L1 ι × L1 ι)
    obtain ⟨D, hD, hDQ⟩ := exists_good_subgroup (suppPair N)
      (by change supp (0 : L1 ι) ∪ supp (0 : L1 ι) = ∅; simp [supp_zero])
      (fun x y => by
        rintro i (h | h)
        · exact (supp_add x.1 y.1 h).imp Or.inl Or.inl
        · exact (supp_add x.2 y.2 h).imp Or.inr Or.inr)
      (fun x => congrArg₂ (· ∪ ·) (supp_neg x.1) (supp_neg x.2))
      (fun D => ∀ x ∈ D, x ≠ 0 → 2 ≤ ‖x‖)
      (fun x hx h0 => absurd (AddSubgroup.mem_bot.1 hx) h0)
      (fun c hc hdir h x hx => by
        obtain ⟨D, hD, hxD⟩ := (AddSubgroup.mem_sSup_of_directedOn hc hdir).1 hx
        exact h D hD x hxD)
      1 step_pair Q (fun i => (ofRat_supp _).union (ofRat_supp _))
    refine (gammaStar_le_of_dense one_pos Q (fun x ε hε => ?_) D hD hDQ).trans_eq
      ENNReal.ofReal_one
    have hC : 0 < N.val 1 0 + N.val 0 1 :=
      add_pos_of_pos_of_nonneg (N.val_pos (Or.inl one_ne_zero)) (N.val_nonneg _ _)
    have hδ : 0 < ε / (N.val 1 0 + N.val 0 1) := by positivity
    obtain ⟨f₁, h₁⟩ := dense_ofRat.exists_dist_lt x.1 hδ
    obtain ⟨f₂, h₂⟩ := dense_ofRat.exists_dist_lt x.2 hδ
    obtain ⟨i, hi⟩ := hg (f₁, f₂)
    refine ⟨i, ?_⟩
    change N.val ‖x.1 - ofRat (g i).1‖ ‖x.2 - ofRat (g i).2‖ ≤ ε
    rw [hi]
    rw [dist_eq_norm] at h₁ h₂
    refine (N.val_le_add _ _).trans ?_
    rw [abs_norm, abs_norm]
    calc _ ≤ ε / (N.val 1 0 + N.val 0 1) * N.val 1 0 + ε / (N.val 1 0 + N.val 0 1) * N.val 0 1 :=
          add_le_add (mul_le_mul_of_nonneg_right h₁.le (N.val_nonneg _ _))
            (mul_le_mul_of_nonneg_right h₂.le (N.val_nonneg _ _))
      _ = ε := by rw [← mul_add]; exact div_mul_cancel₀ _ hC.ne'
  exact ⟨le_antisymm (gamma_le_gammaStar.trans up) low,
    le_antisymm up (low.trans gamma_le_gammaStar)⟩

end two

section congr

variable {X X' : Type*} [NormedAddCommGroup X] [NormedAddCommGroup X']

theorem TwoSeparated.image {D : Set X} (h : TwoSeparated D) (e : X ≃+ X')
    (he : ∀ x, ‖e x‖ = ‖x‖) : TwoSeparated (e '' D) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  rw [← map_sub, he]
  exact h x hx y hy fun h => hxy (congrArg e h)

theorem RDense.image {D : Set X} {r : ℝ} (h : RDense D r) (e : X ≃+ X')
    (he : ∀ x, ‖e x‖ = ‖x‖) : RDense (e '' D) r := by
  intro x
  obtain ⟨d, hd, hxd⟩ := h (e.symm x)
  refine ⟨e d, mem_image_of_mem e hd, ?_⟩
  rwa [← he, map_sub, e.apply_symm_apply] at hxd

theorem gamma_le_of_equiv (e : X ≃+ X') (he : ∀ x, ‖e x‖ = ‖x‖) : gamma X' ≤ gamma X := by
  refine sInf_le_sInf ?_
  rintro s ⟨r, hr, hs, D, h1, h2⟩
  exact ⟨r, hr, hs, e '' D, h1.image e he, h2.image e he⟩

theorem gammaStar_le_of_equiv (e : X ≃+ X') (he : ∀ x, ‖e x‖ = ‖x‖) :
    gammaStar X' ≤ gammaStar X := by
  refine sInf_le_sInf ?_
  rintro s ⟨r, hr, hs, D, h1, h2⟩
  exact ⟨r, hr, hs, D.map e.toAddMonoidHom, h1.image e he, h2.image e he⟩

end congr

section lp

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

theorem withLp_norm_eq {Y Z : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z] (y : Y)
    (z : Z) : ‖WithLp.toLp p (‖y‖, ‖z‖)‖ = ‖WithLp.toLp p (y, z)‖ := by
  rcases eq_or_ne p ∞ with rfl | h
  · simp [WithLp.prod_norm_eq_sup]
  · have hp : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' h
    simp [WithLp.prod_norm_eq_add hp]

/-- The `p`-norm on the plane as an absolute norm. -/
noncomputable def lpNorm : AbsoluteNorm where
  toSeminorm := (normSeminorm ℝ (WithLp p (ℝ × ℝ))).comp
    (WithLp.linearEquiv p ℝ (ℝ × ℝ)).symm.toLinearMap
  eq_zero' := fun x h => by
    have h1 : WithLp.toLp p x = 0 := norm_eq_zero.1 h
    simpa using h1
  abs' := fun s t => withLp_norm_eq p s t

/-- The case of the `p`-norm: both constants of `ℓ₁(ι) ⊕ₚ ℓ₁(ι)` are 1 for every
`p ∈ [1, ∞]`, so they do not depend on `p`. -/
theorem gamma_l1_lp_l1 (ι : Type u) [Infinite ι] :
    gamma (WithLp p (L1 ι × L1 ι)) = 1 ∧ gammaStar (WithLp p (L1 ι × L1 ι)) = 1 := by
  let e : AbsSum (lpNorm p) (L1 ι) (L1 ι) ≃+ WithLp p (L1 ι × L1 ι) :=
    (WithLp.linearEquiv p ℝ (L1 ι × L1 ι)).symm.toAddEquiv
  have he : ∀ x, ‖e x‖ = ‖x‖ := fun x => (withLp_norm_eq p x.1 x.2).symm
  have he' : ∀ x, ‖e.symm x‖ = ‖x‖ := fun x => by rw [← he, e.apply_symm_apply]
  obtain ⟨h1, h2⟩ := gamma_absSum (ι := ι) (lpNorm p)
  exact ⟨(le_antisymm (gamma_le_of_equiv e he) (gamma_le_of_equiv e.symm he')).trans h1,
    (le_antisymm (gammaStar_le_of_equiv e he) (gammaStar_le_of_equiv e.symm he')).trans h2⟩

end lp

end L1SumsPackingConstant
