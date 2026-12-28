import Conjectures.ErdosPurdyIsoscelesTriangles.LocalCircle

/-!
# The loss of the axis

Pairs of points on the line through the center and perpendicular to the circles.
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma exists_unit {W : Submodule ℝ E} (hW : Module.finrank ℝ W = 1) :
    ∃ e : E, ‖e‖ = 1 ∧ e ∈ W ∧ ∀ x ∈ W, ∃ t : ℝ, t • e = x := by
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 hW
  have hv0' : (v : E) ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hn : ‖(v : E)‖ ≠ 0 := norm_ne_zero_iff.2 hv0'
  refine ⟨‖(v : E)‖⁻¹ • (v : E), ?_, W.smul_mem _ v.2, fun x hx => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · obtain ⟨t, ht⟩ := hv ⟨x, hx⟩
    refine ⟨t * ‖(v : E)‖, ?_⟩
    rw [smul_smul, mul_inv_cancel_right₀ hn]
    exact congrArg Subtype.val ht

/-- The point of the line at height `h`, in units of the radius. -/
noncomputable def lpt (e o : E) (ρ h : ℝ) : E := o + (ρ * h) • e

lemma lpt_injective {e : E} (he : ‖e‖ = 1) (o : E) {ρ : ℝ} (hρ : 0 < ρ) :
    Function.Injective (lpt e o ρ) := by
  intro a b h
  have h1 := add_left_cancel h
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  exact mul_left_cancel₀ hρ.ne' (smul_left_injective ℝ he0 h1)

lemma lpt_sub (e o : E) (ρ h : ℝ) : lpt e o ρ h - o = (ρ * h) • e := by simp [lpt]

lemma lpt_zero (e o : E) (ρ : ℝ) : lpt e o ρ 0 = o := by simp [lpt]

lemma center_mem {e : E} (he : ‖e‖ = 1) (o : E) {ρ : ℝ} (hρ : 0 < ρ) (A : Finset ℝ) :
    o ∈ A.image (lpt e o ρ) ↔ 0 ∈ A := by
  have h := (lpt_injective he o hρ).mem_finset_image (s := A) (a := 0)
  rwa [lpt_zero] at h

lemma dist_lpt {e : E} (he : ‖e‖ = 1) (o : E) (ρ h h' : ℝ) :
    dist (lpt e o ρ h) (lpt e o ρ h') ^ 2 = ρ ^ 2 * (h - h') ^ 2 := by
  rw [dist_eq_norm, lpt, lpt, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, he, mul_one,
    Real.norm_eq_abs, sq_abs]
  ring

lemma dist_lpt_circ {e : E} (he : ‖e‖ = 1) {P W : Submodule ℝ E} (heW : e ∈ W) (hPW : P ⟂ W)
    {o x : E} {ρ : ℝ} (hx : OnCirc o P ρ x) (h : ℝ) :
    dist x (lpt e o ρ h) ^ 2 = ρ ^ 2 * (1 + h ^ 2) := by
  have e1 : x - lpt e o ρ h = (x - o) - (ρ * h) • e := by rw [lpt]; abel
  rw [dist_eq_norm, e1, norm_sub_sq_real, inner_zero hPW hx.1 (W.smul_mem _ heW), hx.2, norm_smul,
    he, mul_one, Real.norm_eq_abs, sq_abs]
  ring

lemma tri_axial {e : E} (he : ‖e‖ = 1) {P W : Submodule ℝ E} (heW : e ∈ W) (hPW : P ⟂ W)
    {o x : E} {ρ : ℝ} (hρ : 0 < ρ) (hx : OnCirc o P ρ x) (b : Prop) {h h' : ℝ} (hh : h ≠ h') :
    Tri b x (lpt e o ρ h) (lpt e o ρ h') ↔ AxRel h h' := by
  have hxW : x - o ∉ W := fun h1 => hx.ne_center hρ (sub_eq_zero.1 (inner_self_eq_zero.1
    (inner_zero hPW hx.1 h1)))
  have hlW : ∀ h, lpt e o ρ h - o ∈ W := fun h => by rw [lpt_sub]; exact W.smul_mem _ heW
  have h1 : ∀ h, x ≠ lpt e o ρ h := fun h h2 => hxW (h2 ▸ hlW h)
  have h3 : lpt e o ρ h ≠ lpt e o ρ h' := (lpt_injective he o hρ).ne hh
  have hnc : ¬ Collinear ℝ (({x, lpt e o ρ h, lpt e o ρ h'} : Finset E) : Set E) := by
    intro hc
    have hset : ((({x, lpt e o ρ h, lpt e o ρ h'} : Finset E)) : Set E) =
      {x, lpt e o ρ h, lpt e o ρ h'} := by simp
    rw [hset, collinear_iff_of_mem (p₀ := lpt e o ρ h) (by simp)] at hc
    obtain ⟨d, hd⟩ := hc
    obtain ⟨r, hr⟩ := hd x (by simp)
    obtain ⟨s, hs⟩ := hd (lpt e o ρ h') (by simp)
    rw [vadd_eq_add] at hr hs
    have hs0 : s ≠ 0 := by rintro rfl; rw [zero_smul, zero_add] at hs; exact h3 hs.symm
    have hdW : d ∈ W := by
      have h4 : s • d ∈ W := by
        have : s • d = (lpt e o ρ h' - o) - (lpt e o ρ h - o) := by
          nth_rewrite 1 [hs]; abel
        rw [this]; exact W.sub_mem (hlW _) (hlW _)
      exact (W.smul_mem_iff hs0).1 h4
    apply hxW
    have : x - o = r • d + (lpt e o ρ h - o) := by nth_rewrite 1 [hr]; abel
    rw [this]; exact W.add_mem (W.smul_mem _ hdW) (hlW _)
  have hsq : ∀ {a b c d : E}, dist a b = dist c d ↔ dist a b ^ 2 = dist c d ^ 2 := fun {a b c d} =>
    (sq_eq_sq₀ dist_nonneg dist_nonneg).symm
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ.ne'
  have hfh : ∀ h h' : ℝ, h ≠ h' → (1 + h ^ 2 = (h - h') ^ 2 ↔ h = fh h') := by
    intro h h' hh
    by_cases h0 : h' = 0
    · subst h0
      constructor
      · intro h4; nlinarith
      · intro h4; exact absurd (by rw [h4]; simp [fh]) hh
    · rw [eq_comm (b := fh h'), fh_eq h0]
      constructor <;> intro h4 <;> linarith
  have hiso : HasEqualSides ({x, lpt e o ρ h, lpt e o ρ h'} : Finset E) ↔ AxRel h h' := by
    rw [hasEqualSides_iff (h1 h) (h1 h') h3, hsq, hsq, hsq, dist_comm _ x, dist_comm _ x]
    simp only [dist_lpt_circ he heW hPW hx, dist_lpt he, mul_right_inj' hρ2]
    rw [hfh h h' hh, hfh h' h hh.symm, AxRel, add_right_inj, sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro ((h4 | h4) | h4 | h4)
      · exact absurd h4 hh
      · exact ⟨hh, Or.inl h4⟩
      · exact ⟨hh, Or.inr (Or.inl h4)⟩
      · exact ⟨hh, Or.inr (Or.inr h4)⟩
    · rintro ⟨-, h4 | h4 | h4⟩
      · exact Or.inl (Or.inr h4)
      · exact Or.inr (Or.inl h4)
      · exact Or.inr (Or.inr h4)
  constructor
  · intro h4; exact hiso.1 h4.2.2.2.1
  · intro h4; exact ⟨h1 h, h1 h', h3, hiso.2 h4, Or.inr hnc⟩

/-- Exact loss of the pairs on the line. -/
lemma nc_axial {e : E} (he : ‖e‖ = 1) {W : Submodule ℝ E} (heW : e ∈ W) {o : E} {ρ : ℝ}
    (hρ : 0 < ρ) (b : Prop) {C : Finset E} (hC : ∀ x ∈ C, ∃ P, P ⟂ W ∧ OnCirc o P ρ x)
    (A : Finset ℝ) : (nc b C (A.image (lpt e o ρ)) (A.image (lpt e o ρ)) : ℤ) =
      #C * ((#A : ℤ) * (#A - 1) - axPairs A) := by
  have hinj := lpt_injective he o hρ
  have h1 : ∀ x ∈ C, (∑ y ∈ A.image (lpt e o ρ), ∑ z ∈ A.image (lpt e o ρ),
      if Nt b x y z then 1 else 0) + axPairs A = #A.offDiag := by
    intro x hx
    obtain ⟨P, hP, hxP⟩ := hC x hx
    simp only [sum_image fun a _ b _ h => hinj h]
    rw [axPairs, card_filter, sum_product, ← sum_add_distrib]
    have : #A.offDiag = ∑ h ∈ A, ∑ h' ∈ A, if h ≠ h' then 1 else 0 := by
      rw [← sum_product', ← card_filter]
      congr 1; ext t; simp [and_assoc]
    rw [this]
    refine sum_congr rfl fun h _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun h' _ => ?_
    by_cases hh : h = h'
    · subst hh
      rw [ite_eq_right fun hn => hn.2.2.1 rfl, ite_eq_right fun hn => hn.1 rfl,
        ite_eq_right fun hn => hn rfl]
    · have ht := tri_axial he heW hP hρ hxP b hh
      by_cases ha : AxRel h h'
      · rw [ite_eq_right fun hn : Nt b _ _ _ => hn.2.2.2 (ht.2 ha), ite_eq_left ha,
          ite_eq_left hh]
      · have hn : Nt b x (lpt e o ρ h) (lpt e o ρ h') := by
          have hxW : ∀ h, x ≠ lpt e o ρ h := fun h h2 => by
            have h3 : x - o ∈ W := by rw [h2, lpt_sub]; exact W.smul_mem _ heW
            exact hxP.ne_center hρ (sub_eq_zero.1 (inner_self_eq_zero.1 (inner_zero hP hxP.1 h3)))
          exact ⟨hxW _, hxW _, hinj.ne hh, fun h2 => ha (ht.1 h2)⟩
        rw [ite_eq_left hn, ite_eq_right ha, ite_eq_left hh]
  have h2 : nc b C (A.image (lpt e o ρ)) (A.image (lpt e o ρ)) + #C * axPairs A =
      #C * #A.offDiag := by
    unfold nc
    rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib, sum_congr rfl h1, sum_const, smul_eq_mul]
  rw [offDiag_card] at h2
  have h3 : #A ≤ #A * #A := Nat.le_mul_self _
  zify [h3] at h2
  linarith

lemma two_J (m : ℕ) : 2 * J m = ((2 * (m + m / 2) : ℕ) : ℤ) := by unfold J; push_cast; ring

/-- The axial lemma for points of the line. -/
theorem line_loss {W : Submodule ℝ E} (hW : Module.finrank ℝ W = 1) {o : E} {ρ : ℝ}
    (hρ : 0 < ρ) (b : Prop) {C L : Finset E} (hC : ∀ x ∈ C, ∃ P, P ⟂ W ∧ OnCirc o P ρ x)
    (hL : ∀ x ∈ L, x - o ∈ W) :
    (#C : ℤ) * (#L * (#L - 1) - 2 * J #L + if o ∈ L then 2 else 0) ≤ nc b C L L := by
  obtain ⟨e, he, heW, hspan⟩ := exists_unit hW
  have hinj := lpt_injective he o hρ
  obtain ⟨A, rfl⟩ : ∃ A : Finset ℝ, A.image (lpt e o ρ) = L := by
    refine ⟨L.preimage (lpt e o ρ) hinj.injOn, ?_⟩
    ext x
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hx
      obtain ⟨t, ht⟩ := hspan _ (hL x hx)
      have : lpt e o ρ (t / ρ) = x := by
        rw [lpt, mul_div_cancel₀ _ hρ.ne', ht]; abel
      exact ⟨t / ρ, by rwa [this], this⟩
  rw [nc_axial he heW hρ b hC, card_image_of_injective _ hinj]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h0 := center_mem he o hρ A
  have h1 := axPairs_le A
  rw [two_J]
  by_cases h : 0 ∈ A
  · rw [ite_eq_left (h0.2 h)]
    rw [card_erase_of_mem h] at h1
    have := card_pos.2 ⟨0, h⟩
    omega
  · rw [ite_eq_right (mt h0.1 h)]
    rw [erase_eq_of_notMem h] at h1
    omega

lemma not_tri_line {W : Submodule ℝ E} (hW : Module.finrank ℝ W ≤ 1) {o x y z : E}
    (hx : x - o ∈ W) (hy : y - o ∈ W) (hz : z - o ∈ W) : ¬ Tri False x y z := by
  intro h
  rcases h.2.2.2.2 with h1 | h1
  · exact h1
  · refine h1 (collinear_iff_finrank_le_one.2 ?_)
    refine (Submodule.finrank_mono (dir_le (X := {x, y, z}) (o := o) fun w hw => ?_)).trans hW
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption

/-- All triples on the line are lost when midpoint triples do not count. -/
lemma nc_line {W : Submodule ℝ E} (hW : Module.finrank ℝ W ≤ 1) {o : E} {L : Finset E}
    (hL : ∀ x ∈ L, x - o ∈ W) : (nc False L L L : ℤ) = 6 * ((#L).choose 3 : ℤ) := by
  have h1 := ordCnt_add_nc False L
  have h2 : ordCnt False L = 0 := by
    rw [ordCnt_eq_sum]
    exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => sum_eq_zero fun z hz =>
      ite_eq_right (not_tri_line hW (hL x hx) (hL y hy) (hL z hz))
  rw [h2] at h1; push_cast at h1; linarith

lemma nc_le_choose (b : Prop) (L : Finset E) : (nc b L L L : ℤ) ≤ 6 * ((#L).choose 3 : ℤ) := by
  have h1 := ordCnt_add_nc b L
  have : (0 : ℤ) ≤ ordCnt b L := Nat.cast_nonneg _
  linarith

/-- Extremal sets on the line, avoiding the center. -/
theorem exists_line_set {W : Submodule ℝ E} (hW : Module.finrank ℝ W = 1) (o : E) {ρ : ℝ}
    (hρ : 0 < ρ) {m : ℕ} (hm : 4 ≤ m) :
    ∃ L : Finset E, #L = m ∧ (∀ x ∈ L, x - o ∈ W) ∧ o ∉ L ∧
      ∀ (b : Prop) (C : Finset E), (∀ x ∈ C, ∃ P, P ⟂ W ∧ OnCirc o P ρ x) →
        (nc b C L L : ℤ) = #C * (m * (m - 1) - 2 * J m) := by
  obtain ⟨e, he, heW, _⟩ := exists_unit hW
  have hinj := lpt_injective he o hρ
  obtain ⟨A, hA, h0, hax⟩ := exists_axial hm
  refine ⟨A.image (lpt e o ρ), by rw [card_image_of_injective _ hinj, hA], fun x hx => ?_,
    fun h => h0 ?_, fun b C hC => ?_⟩
  · obtain ⟨h, _, rfl⟩ := mem_image.1 hx
    rw [lpt_sub]; exact W.smul_mem _ heW
  · exact (center_mem he o hρ A).1 h
  · rw [nc_axial he heW hρ b hC, hA, hax, two_J]

/-- For at least six points the extremal set may contain a point and the two ends of a segment
with that midpoint, which gains when midpoint triples count. -/
theorem exists_line_set_mid {W : Submodule ℝ E} (hW : Module.finrank ℝ W = 1) (o : E) {ρ : ℝ}
    (hρ : 0 < ρ) {m : ℕ} (hm : 6 ≤ m) :
    ∃ L : Finset E, #L = m ∧ (∀ x ∈ L, x - o ∈ W) ∧ o ∉ L ∧
      (nc True L L L : ℤ) < 6 * (m.choose 3 : ℤ) ∧
      ∀ (b : Prop) (C : Finset E), (∀ x ∈ C, ∃ P, P ⟂ W ∧ OnCirc o P ρ x) →
        (nc b C L L : ℤ) = #C * (m * (m - 1) - 2 * J m) := by
  obtain ⟨e, he, heW, _⟩ := exists_unit hW
  have hinj := lpt_injective he o hρ
  obtain ⟨A, hA, h0, hax, x, hx, y, hy, z, hz, hxy, hsum⟩ := exists_axial_mid hm
  have hc : #(A.image (lpt e o ρ)) = m := by rw [card_image_of_injective _ hinj, hA]
  refine ⟨A.image (lpt e o ρ), hc, fun x hx => ?_, fun h => h0 ?_, ?_, fun b C hC => ?_⟩
  · obtain ⟨h, _, rfl⟩ := mem_image.1 hx
    rw [lpt_sub]; exact W.smul_mem _ heW
  · exact (center_mem he o hρ A).1 h
  · have h1 := ordCnt_add_nc True (A.image (lpt e o ρ))
    rw [hc] at h1
    have hzx : z ≠ x := by rintro rfl; exact hxy (by linarith)
    have hzy : z ≠ y := by rintro rfl; exact hxy (by linarith)
    have h2 : 0 < ordCnt True (A.image (lpt e o ρ)) := by
      refine card_pos.2 ⟨(lpt e o ρ z, lpt e o ρ x, lpt e o ρ y), mem_filter.2
        ⟨mem_product.2 ⟨mem_image_of_mem _ hz, mem_product.2 ⟨mem_image_of_mem _ hx,
          mem_image_of_mem _ hy⟩⟩, hinj.ne hzx, hinj.ne hzy, hinj.ne hxy, ?_, Or.inl trivial⟩⟩
      refine (hasEqualSides_iff (hinj.ne hzx) (hinj.ne hzy) (hinj.ne hxy)).2 (Or.inl ?_)
      rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_lpt he, dist_lpt he]
      have : z - y = -(z - x) := by linarith
      rw [this, neg_sq]
    have h3 : (0 : ℤ) < ordCnt True (A.image (lpt e o ρ)) := by exact_mod_cast h2
    linarith
  · rw [nc_axial he heW hρ b hC, hA, hax, two_J]

end ErdosPurdyIsoscelesTriangles
