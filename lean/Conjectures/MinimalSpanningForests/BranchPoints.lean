import Conjectures.MinimalSpanningForests.Triangle
import Conjectures.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.HarrisInequality

/-!
# A lower bound for branch points

Lemma 9 of the written proof: with probability at least `0.03 a³` all three sides of a triangle
belong to `Σ`.
-/

open MeasureTheory Set
open scoped ENNReal
open WiredMinimalSpanningForestEnds (Labels law openGraph)

namespace MinimalSpanningForests

variable {B : Type} [Group B]

/-! ## The sides of a triangle satisfy the hypotheses of Lemma 6 -/

lemma Fresh_sd3_disjoint (x : Gam B) {i j : Fin 3} (h : i ≠ j) :
    Disjoint (Fresh (sd3 x i)) (Fresh (sd3 x j)) := by
  refine disjoint_left.2 ?_
  rintro v ⟨μ, hμ, h1⟩ ⟨ν, hν, h2⟩
  rw [sd3_left] at h1 h2
  rw [h1] at h2
  change cu (x.right * (Tr i * sg) * μ) = cu (x.right * (Tr j * sg) * ν) at h2
  rw [mul_assoc x.right, mul_assoc x.right, cu_mul_left] at h2
  obtain ⟨k, hk⟩ := cu_eq.1 h2
  refine side_not_cl h.symm (.of_mem (hμ k)) ?_
  rw [← mul_assoc (Tr i * sg), ← hk, inv_mul_cancel_left]; exact hν.mem

lemma co3_notMem_Fresh (x : Gam B) (i j : Fin 3) : co3 x i ∉ Fresh (sd3 x j) := by
  have e : co3 x i = mv (sd3 x j) ((Tr j * sg)⁻¹ * Tr i) := by
    rw [sd3, mv_mv, mul_inv_cancel_left]; rfl
  rw [e, mem_Fresh_mv]
  intro h
  have h' : ∀ k : ℤ, (Tr j * sg)⁻¹ * (Tr i * gm ^ k) ∈ Bd := fun k ↦ by
    rw [← mul_assoc]; exact h k
  by_cases hs : i = j ∨ i = j + 1
  · rcases hs with rfl | rfl
    · exact absurd ((head_beyond i 0).1 (h' 0)) (lt_irrefl _)
    · exact absurd ((tail_beyond j 0).1 (h' 0)) (by norm_num)
  · have e : i = j + 2 := by
      have : ∀ i j : Fin 3, ¬ (i = j ∨ i = j + 1) → i = j + 2 := by decide
      exact this i j hs
    subst e
    exact corner_opp j 0 (.of_mem (h' 0))

/-- All edges apart from some bridges of the sheet agree. -/
lemma hg_congr_of {R : Set (Gam B)} {ω ω' : Om B} (p : ℝ) {E : Set (Gr B).edgeSet}
    (h : ∀ e ∈ Eᶜ, ω e = ω' e) (hE : ∀ e ∈ E, ∃ y, y ∉ R ∧ e = bE y) :
    hg R ω p = hg R ω' p := by
  have key : ∀ ω ω' : Om B, (∀ e ∈ Eᶜ, ω e = ω' e) → hg R ω p ≤ hg R ω' p := by
    rintro ω ω' h a b ⟨hab, hR⟩
    refine ⟨(openGraph_congr fun h' ↦ h _ fun he ↦ ?_).1 hab, hR⟩
    obtain ⟨y, hy, e⟩ := hE _ he
    have e : s(a, b) = s(y, y * brg) := congrArg Subtype.val e
    rcases hR with hR | ⟨rfl, ha, hb⟩
    · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fc_brg_ne _ (fc_eq_of_SA hR)
      · exact fc_brg_ne _ (fc_eq_of_SA hR).symm
    · rcases Sym2.eq_iff.1 e with ⟨rfl, -⟩ | ⟨h1, h2⟩
      · exact hy ha
      · rw [h2] at hb; exact hy hb
  exact le_antisymm (key ω ω' h) (key ω' ω fun e he ↦ (h e he).symm)

/-- The bridges of the three sides. -/
def E3 (x : Gam B) : Set (Gr B).edgeSet := {e | ∃ i, e = bE (sd3 x i)}

lemma good_congr_of {ω ω' : Om B} {p : ℝ} (h : hg ∅ ω p = hg ∅ ω' p) (x : Gam B) :
    good ω p x ↔ good ω' p x := by unfold good; rw [h]

lemma II_dependsOn_compl (p : ℝ) (x : Gam B) (i : Fin 3) :
    DependsOn (· ∈ II p (sd3 x i)) (E3 x)ᶜ := by
  intro ω ω' h
  have h1 := hg_congr_of (R := ∅) p h fun e ⟨j, hj⟩ ↦ ⟨_, notMem_empty _, hj⟩
  have h2 := hg_congr_of (R := RR (sd3 x i)) p h fun e ⟨j, hj⟩ ↦ ⟨sd3 x j, ?_, hj⟩
  · refine propext ?_
    change sep _ _ _ _ _ ↔ sep _ _ _ _ _
    simp only [sep, h2, good_congr_of h1]
  · change mv x (Tr j * sg) ∉ _
    rw [mem_RR_sd3]
    by_cases hij : i = j
    · rw [hij, inv_mul_cancel]; exact one_notMem_Bd
    · have := side_not_cl hij cl_one; rwa [mul_one] at this

lemma Cr_dependsOn_compl (p : ℝ) (x : Gam B) (i : Fin 3) :
    DependsOn (· ∈ Cr p (co3 x i)) (E3 x)ᶜ := by
  intro ω ω' h
  have h1 := hg_congr_of (R := ∅) p h fun e ⟨j, hj⟩ ↦ ⟨_, notMem_empty _, hj⟩
  have h2 := hg_congr_of (R := Ro x) p h fun e ⟨j, hj⟩ ↦ ⟨sd3 x j, ?_, hj⟩
  · refine propext ?_
    change (∃ _, _) ↔ (∃ _, _)
    simp only [Ro_co3, Jn, h2, good_congr_of h1]
  · exact fun h ↦ h (sd3_left x j)

lemma isUpperSet_II (p : ℝ) (x : Gam B) : IsUpperSet (II p x) := by
  intro ω ω' h hω u v hu hv gu gv hr
  have hm : ∀ R : Set (Gam B), hg R ω' p ≤ hg R ω p := fun R a b ⟨⟨h1, h2⟩, h3⟩ ↦
    ⟨⟨h1, le_trans (show (ω ⟨s(a, b), h1⟩ : ℝ) ≤ ω' ⟨s(a, b), h1⟩ from h _) h2⟩, h3⟩
  exact hω u v hu hv (gu.mono fun _ h ↦ h.mono (hm ∅)) (gv.mono fun _ h ↦ h.mono (hm ∅))
    (hr.mono (hm _))

section Fin

variable [Finite B] {p : ℝ}

omit [Finite B] in
lemma aa_le_one (p : ℝ) : aa B p ≤ 1 := prob_le_one

omit [Finite B] in
lemma aa_ne_top (p : ℝ) : aa B p ≠ ∞ := ((aa_le_one p).trans_lt ENNReal.one_lt_top).ne

/-- Harris' inequality for the three events `I`. -/
lemma harris_three (p : ℝ) (x : Gam B) :
    (aa B p).toReal ^ 3 ≤ (law (Gr B)).real (⋂ i, II p (sd3 x i)) := by
  have hm : ∀ i, MeasurableSet (II p (sd3 x i)) := fun i ↦ measurableSet_II p _
  have hr : ∀ i, (law (Gr B)).real (II p (sd3 x i)) = (aa B p).toReal := fun i ↦ by
    rw [measureReal_def, law_II]
  have h1 := AhlbergHoffman.Strict.Percolation.infinitePi_harris
    (fun _ : (Gr B).edgeSet ↦ (volume : Measure unitInterval)) (isUpperSet_II p (sd3 x 0))
    (isUpperSet_II p (sd3 x 1)) (hm 0) (hm 1)
  have h2 := AhlbergHoffman.Strict.Percolation.infinitePi_harris
    (fun _ : (Gr B).edgeSet ↦ (volume : Measure unitInterval))
    ((isUpperSet_II p (sd3 x 0)).inter (isUpperSet_II p (sd3 x 1)))
    (isUpperSet_II p (sd3 x 2)) ((hm 0).inter (hm 1)) (hm 2)
  change (law (Gr B)).real _ * (law (Gr B)).real _ ≤ (law (Gr B)).real _ at h1 h2
  rw [hr, hr] at h1
  rw [hr] at h2
  have e : ⋂ i, II p (sd3 x i) = II p (sd3 x 0) ∩ II p (sd3 x 1) ∩ II p (sd3 x 2) := by
    ext ω; simp [Fin.forall_fin_succ, and_assoc]
  rw [e]
  have h0 : 0 ≤ (aa B p).toReal := ENNReal.toReal_nonneg
  nlinarith [mul_le_mul_of_nonneg_right h1 h0]

/-- **Lemma 9.** All three sides of a triangle belong to `Σ` with probability at least
`0.03 a³`. -/
theorem law_T3_ge (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 3 / 5) (x : Gam B) :
    ENNReal.ofReal (3 / 100) * aa B p ^ 3 ≤ law (Gr B) (T3 p x) := by
  classical
  have h1' : p ≤ 1 := by linarith
  let Cu : Set (Om B) := ⋃ i, Cr p (co3 x i)
  let I3 : Set (Om B) := ⋂ i, II p (sd3 x i)
  let Cl3 : Set (Om B) := {ω | ∀ e ∈ Finset.univ.image fun i ↦ bE (sd3 x i), p < (ω e : ℝ)}
  have mC : MeasurableSet Cu := .iUnion fun i ↦ measurableSet_Cr p _
  have mI : MeasurableSet I3 := .iInter fun i ↦ measurableSet_II p _
  have mCl : MeasurableSet Cl3 := by
    have : Cl3 = ⋂ e ∈ Finset.univ.image fun i ↦ bE (sd3 x i), {ω | p < (ω e : ℝ)} := by
      ext ω; simp only [mem_iInter]; rfl
    rw [this]; exact Finset.measurableSet_biInter _ fun e _ ↦ measurableSet_closed e
  have hsub : ∀ᵐ ω ∂law (Gr B), ω ∈ Cl3 ∩ (I3 \ Cu) → ω ∈ T3 p x := by
    filter_upwards [ae_Un hM h0 h1'] with ω hU ⟨h2, h3, h4⟩
    exact mem_T3 hU (mem_iInter.1 h3) (fun i ↦ h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      fun i h ↦ h4 (mem_iUnion.2 ⟨i, h⟩)
  -- the event that a face is passed
  have hC : law (Gr B) Cu ≤ 12 * eps (Nat.card B) := by
    refine (measure_iUnion_le _).trans ?_
    refine (ENNReal.tsum_le_tsum fun i ↦ law_Cr_le hM h0 h1' (co3 x i)).trans (le_of_eq ?_)
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc]
    norm_num
  have hface : ∀ i j : Fin 3, sd3 x i ∉ Fresh (sd3 x j) ∧ sd3 x i * brg ∉ Fresh (sd3 x j) :=
    fun i j ↦ ⟨fun h ↦ co3_notMem_Fresh x _ j ((Fresh_congr (fc_sd3 x i)).1 h), by
      rw [sd3_brg]; exact co3_notMem_Fresh x i j⟩
  have hCI : law (Gr B) (Cu ∩ I3) ≤ 11 * law (Gr B) Cu ^ (1 / 2 : ℝ) * aa B p ^ 3 := by
    have := law_three_le hM h0 h1' (Finset.univ : Finset (Fin 3)) (by simp) (sd3 x)
      (fun i _ j _ h ↦ Fresh_sd3_disjoint x h) (fun i _ j _ _ ↦ hface i j) mC ?_
    · simpa only [Finset.mem_univ, iInter_true] using this
    · intro i _ ω ω' h
      refine propext (mem_iUnion.trans (Iff.trans (exists_congr fun j ↦ ?_) mem_iUnion.symm))
      refine (Cr_dependsOn p (co3 x j) fun e he ↦ h e ?_).to_iff
      rintro ⟨v, hv, μ, hμ, hv'⟩
      have h2 := he v hv
      rw [mem_Bu_co3] at h2
      refine co3_notMem_Fresh x j i ⟨μ, hμ, ?_⟩
      rw [sd3_left] at hv' ⊢
      rw [← hv', h2]; exact lab_mv _ _
  have hind : law (Gr B) (Cl3 ∩ (I3 \ Cu)) = law (Gr B) Cl3 * law (Gr B) (I3 \ Cu) := by
    refine measure_inter_of_disjoint (fun _ : (Gr B).edgeSet ↦ (volume : Measure unitInterval))
      (S := E3 x) (T := (E3 x)ᶜ) disjoint_compl_right mCl (mI.diff mC) ?_ ?_
    · intro ω ω' h
      refine propext (forall₂_congr fun e he ↦ ?_)
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
      rw [h _ ⟨i, rfl⟩]
    · intro ω ω' h
      refine propext (and_congr ?_ (not_congr ?_))
      · exact mem_iInter.trans (Iff.trans (forall_congr' fun i ↦
          (II_dependsOn_compl p x i h).to_iff) mem_iInter.symm)
      · exact mem_iUnion.trans (Iff.trans (exists_congr fun i ↦
          (Cr_dependsOn_compl p x i h).to_iff) mem_iUnion.symm)
  have hinj : Function.Injective fun i ↦ (bE (sd3 x i) : (Gr B).edgeSet) := by
    intro i j h
    have h : s(sd3 x i, sd3 x i * brg) = s(sd3 x j, sd3 x j * brg) := congrArg Subtype.val h
    have hT : Function.Injective Tr := fun a b hab ↦ by
      by_contra hne
      have := sg_mul_side hne cl_one
      rw [hab, mul_one, inv_mul_cancel, mul_one] at this
      exact sg_notMem_Bd this
    rw [sd3_brg, sd3_brg] at h
    rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, h'⟩
    · exact hT (mv_inj.1 h)
    · by_contra hne
      have h := mv_inj.1 h
      have := sg_mul_side hne cl_one
      rw [h, mul_one, inv_mul_cancel_left, sg_mul_sg] at this
      exact one_notMem_Bd this
  have hCl : law (Gr B) Cl3 = qq p ^ 3 := by
    rw [law_closed (by linarith) h1', Finset.card_image_of_injective _ hinj]; rfl
  -- real numbers
  have e1 := epsR_le hM
  have e0 := epsR_nonneg (Nat.card B)
  have hroot : 11 * law (Gr B) Cu ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (1 / 2) := by
    have h2 : law (Gr B) Cu ≤ ENNReal.ofReal (1 / 22) ^ (2 : ℝ) := by
      refine hC.trans ?_
      rw [eps, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_rpow_of_pos (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      norm_num at e1 ⊢; linarith
    have h3 := ENNReal.rpow_le_rpow h2 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h3
    refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  set a := (aa B p).toReal
  have ha : aa B p ^ 3 = ENNReal.ofReal (a ^ 3) := by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (aa_ne_top p)]
  have a0 : 0 ≤ a ^ 3 := pow_nonneg ENNReal.toReal_nonneg 3
  have r1 : (law (Gr B)).real (Cu ∩ I3) ≤ 1 / 2 * a ^ 3 := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hCI.trans ?_)
    rw [ENNReal.ofReal_mul (by norm_num), ha]
    exact mul_le_mul_left hroot _
  have r2 : a ^ 3 ≤ (law (Gr B)).real I3 := harris_three p x
  have r3 : 1 / 2 * a ^ 3 ≤ (law (Gr B)).real (I3 \ Cu) := by
    have := measureReal_inter_add_sdiff (μ := law (Gr B)) (s := I3) mC
    rw [inter_comm] at this
    linarith
  have r4 : ENNReal.ofReal (1 / 2 * a ^ 3) ≤ law (Gr B) (I3 \ Cu) :=
    ENNReal.ofReal_le_of_le_toReal r3
  refine le_trans ?_ (measure_mono_ae hsub)
  rw [hind, hCl, ha]
  refine le_trans ?_ (mul_le_mul_right r4 _)
  rw [qq, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (pow_nonneg (by linarith) 3)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (2 / 5 : ℝ) ^ 3 ≤ (1 - p) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  nlinarith

end Fin

end MinimalSpanningForests
