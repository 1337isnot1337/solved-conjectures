import Conjectures.AsgarliGhiocaYipTwistUpper

/-!
# Segre's lemma of tangents in affine form and interpolation

A plane set containing the points at infinity of the two axes, both of them on no trisecant, is
given by a set `S` of affine points with distinct first and distinct second coordinates. We
attach to each point `b` of `S` which is on no trisecant a polynomial whose zeros are the slopes of
the tangents at `b`. The lemma of tangents says that two of these polynomials have opposite values
at the slope of the joining line. Their squares are therefore interpolated by one plane curve in
the dual plane.
-/

namespace UnitriangularCliques

open Finset Polynomial

open scoped Polynomial.Bivariate

variable {k : Type*} [Field k]

/-- The slope of the line joining two affine points. -/
def slp (b s : k × k) : k := (b.2 - s.2) / (b.1 - s.1)

theorem slp_comm (b s : k × k) : slp b s = slp s b := by
  rw [slp, slp, ← neg_sub s.2, ← neg_sub s.1, neg_div_neg_eq]

/-- The point `b` is on no line with two further points of `S`. -/
def Simple (S : Finset (k × k)) (b : k × k) : Prop :=
  ∀ s ∈ S, ∀ s' ∈ S, s ≠ b → s' ≠ b → slp b s = slp b s' → s = s'

/-- The pencil of lines through `b` as a line in the dual plane, parametrized by the slope. -/
noncomputable def pencil (b : k × k) : k[X] := C b.2 - C b.1 * X

theorem eval_pencil (b : k × k) (x : k) : (pencil b).eval x = b.2 - b.1 * x := by simp [pencil]

theorem natDegree_pencil_le (b : k × k) : (pencil b).natDegree ≤ 1 := by
  unfold pencil; compute_degree

theorem coeff_pencil_one (b : k × k) : (pencil b).coeff 1 = -b.1 := by
  simp [pencil, coeff_C]

theorem eval_pencil_slp {b c : k × k} (h : b.1 ≠ c.1) :
    (pencil b).eval (slp b c) = (pencil c).eval (slp b c) := by
  have := sub_ne_zero.2 h
  rw [eval_pencil, eval_pencil, slp]
  field_simp
  ring

theorem pencil_sub {b c : k × k} (h : b.1 ≠ c.1) :
    pencil b - pencil c = C (c.1 - b.1) * (X - C (slp b c)) := by
  have h1 := sub_ne_zero.2 h
  have e : b.2 - c.2 = -((c.1 - b.1) * slp b c) := by
    rw [slp, ← neg_sub b.1 c.1]; field_simp
  have e2 := congrArg (C : k → k[X]) e
  simp only [pencil, map_sub, map_neg, map_mul] at e2 ⊢
  linear_combination e2

section Tangents

variable [Fintype k] [DecidableEq k]

theorem prod_erase_sub (c : k) : ∏ a ∈ univ.erase c, (c - a) = -1 := by
  have h := congrArg (Units.coeHom k) (FiniteField.prod_univ_units_id_eq_neg_one (K := k))
  rw [map_prod, Units.coeHom_apply, Units.val_neg, Units.val_one] at h
  rw [← h]
  symm
  refine prod_bij (fun u _ => c - u) (fun u _ => mem_erase.2 ⟨?_, mem_univ _⟩)
    (fun a _ b _ e => Units.ext (sub_right_injective e))
    (fun b hb => ⟨Units.mk0 (c - b) (sub_ne_zero.2 (ne_of_mem_erase hb).symm), mem_univ _, ?_⟩)
    (fun u _ => ?_)
  · rw [Ne, sub_eq_self]; exact u.ne_zero
  · exact sub_sub_cancel _ _
  · rw [sub_sub_cancel]; rfl

/-- The polynomial of the missing first coordinates. -/
noncomputable def missPoly (S : Finset (k × k)) : k[X] := ∏ z ∈ (S.image Prod.fst)ᶜ, (X - C z)

/-- The slopes of the tangents at `b`, apart from the line of slope zero. -/
def tang (S : Finset (k × k)) (b : k × k) : Finset k := (insert 0 ((S.erase b).image (slp b)))ᶜ

/-- The tangent polynomial at `b`, suitably scaled. -/
noncomputable def tangPoly (S : Finset (k × k)) (b : k × k) : k[X] :=
  C ((missPoly S).eval b.1) * ∏ τ ∈ tang S b, (X - C τ)

variable {S : Finset (k × k)} (h₁ : Set.InjOn Prod.fst (S : Set (k × k)))
  (h₂ : Set.InjOn Prod.snd (S : Set (k × k)))

include h₁ h₂ in
omit [Fintype k] [DecidableEq k] in
theorem slp_ne_zero {b s : k × k} (hb : b ∈ S) (hs : s ∈ S) (h : s ≠ b) : slp b s ≠ 0 :=
  div_ne_zero (sub_ne_zero.2 fun e => h (h₂ hs hb e.symm))
    (sub_ne_zero.2 fun e => h (h₁ hs hb e.symm))

include h₁ in
theorem missPoly_eval_mul {b : k × k} (hb : b ∈ S) :
    (missPoly S).eval b.1 * ∏ s ∈ S.erase b, (b.1 - s.1) = -1 := by
  rw [missPoly, eval_prod, ← prod_erase_sub b.1]
  have h3 : univ.erase b.1 = (S.image Prod.fst)ᶜ ∪ (S.erase b).image Prod.fst := by
    ext z
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_compl, mem_image]
    constructor
    · intro hz
      by_cases h : ∃ a ∈ S, a.1 = z
      · obtain ⟨a, ha, rfl⟩ := h
        exact Or.inr ⟨a, ⟨fun e => hz (by rw [e]), ha⟩, rfl⟩
      · exact Or.inl h
    · rintro (h | ⟨a, ⟨ha, ha'⟩, rfl⟩)
      · rintro rfl; exact h ⟨b, hb, rfl⟩
      · exact fun e => ha (h₁ ha' hb e)
  have hd : Disjoint (S.image Prod.fst)ᶜ ((S.erase b).image Prod.fst) :=
    (disjoint_compl_left (a := S.image Prod.fst)).mono_right (image_subset_image (erase_subset _ _))
  rw [h3, prod_union hd, prod_image fun x hx y hy e =>
    h₁ (mem_of_mem_erase hx) (mem_of_mem_erase hy) e]
  simp

include h₁ in
theorem missPoly_eval_ne_zero {b : k × k} (hb : b ∈ S) : (missPoly S).eval b.1 ≠ 0 := by
  intro h
  have := missPoly_eval_mul h₁ hb
  rw [h, zero_mul] at this
  exact neg_ne_zero.2 one_ne_zero this.symm

include h₁ h₂ in
theorem card_tang {b : k × k} (hb : b ∈ S) (hs : Simple S b) :
    (tang S b).card + S.card = Fintype.card k := by
  have h3 : ((S.erase b).image (slp b)).card = S.card - 1 := by
    rw [card_image_of_injOn, card_erase_of_mem hb]
    intro x hx y hy e
    exact hs x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) (ne_of_mem_erase hx)
      (ne_of_mem_erase hy) e
  have h4 : (0 : k) ∉ (S.erase b).image (slp b) := by
    rw [mem_image]
    rintro ⟨s, hs', e⟩
    exact slp_ne_zero h₁ h₂ hb (mem_of_mem_erase hs') (ne_of_mem_erase hs') e
  have h5 := card_compl_add_card (insert 0 ((S.erase b).image (slp b)))
  rw [card_insert_of_notMem h4, h3] at h5
  have h6 : 0 < S.card := card_pos.2 ⟨b, hb⟩
  rw [tang]
  omega

include h₁ h₂ in
theorem tangPoly_eval_mul {b c : k × k} (hb : b ∈ S) (hc : c ∈ S) (hbc : c ≠ b)
    (hs : Simple S b) :
    (∏ τ ∈ tang S b, (slp b c - τ)) * (slp b c * ∏ s ∈ (S.erase b).erase c,
      (slp b c - slp b s)) = -1 := by
  have hc' : c ∈ S.erase b := mem_erase.2 ⟨hbc, hc⟩
  have hinj : Set.InjOn (slp b) (S.erase b : Finset (k × k)) := fun x hx y hy e =>
    hs x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) (ne_of_mem_erase hx) (ne_of_mem_erase hy) e
  have h0 := slp_ne_zero h₁ h₂ hb hc hbc
  have h3 : univ.erase (slp b c) =
      tang S b ∪ insert 0 (((S.erase b).erase c).image (slp b)) := by
    ext z
    simp only [tang, mem_erase, mem_univ, and_true, mem_union, mem_compl, mem_insert, mem_image]
    constructor
    · intro hz
      by_cases h : z = 0 ∨ ∃ a, (a ≠ b ∧ a ∈ S) ∧ slp b a = z
      · right
        rcases h with h | ⟨a, ha, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨a, ⟨fun e => hz (by rw [e]), ha⟩, rfl⟩
      · exact Or.inl h
    · rintro (h | h | ⟨a, ⟨ha, ha'⟩, rfl⟩)
      · rintro rfl; exact h (Or.inr ⟨c, ⟨hbc, hc⟩, rfl⟩)
      · rw [h]; exact h0.symm
      · exact fun e => ha (hinj (mem_erase.2 ha') hc' e)
  have hd : Disjoint (tang S b) (insert 0 (((S.erase b).erase c).image (slp b))) :=
    (disjoint_compl_left (a := insert 0 ((S.erase b).image (slp b)))).mono_right
      (insert_subset_insert _ (image_subset_image (erase_subset _ _)))
  have h4 : (0 : k) ∉ ((S.erase b).erase c).image (slp b) := by
    rw [mem_image]
    rintro ⟨s, hs', e⟩
    have := mem_of_mem_erase hs'
    exact slp_ne_zero h₁ h₂ hb (mem_of_mem_erase this) (ne_of_mem_erase this) e
  rw [← prod_erase_sub (slp b c), h3, prod_union hd, prod_insert h4, sub_zero,
    prod_image fun x hx y hy e => hinj (mem_of_mem_erase hx) (mem_of_mem_erase hy) e]

theorem eval_tangPoly (b : k × k) (x : k) :
    (tangPoly S b).eval x = (missPoly S).eval b.1 * ∏ τ ∈ tang S b, (x - τ) := by
  simp [tangPoly, eval_prod]

include h₁ in
omit [Fintype k] [DecidableEq k] in
theorem slp_sub_mul {b c s : k × k} (hb : b ∈ S) (hc : c ∈ S) (hs : s ∈ S) (hbc : c ≠ b)
    (hsb : s ≠ b) (hsc : s ≠ c) :
    (slp b c - slp b s) * (b.1 - s.1) = (slp c b - slp c s) * (c.1 - s.1) := by
  have h3 : b.1 - c.1 ≠ 0 := sub_ne_zero.2 fun e => hbc (h₁ hc hb e.symm)
  have h4 : b.1 - s.1 ≠ 0 := sub_ne_zero.2 fun e => hsb (h₁ hs hb e.symm)
  have h5 : c.1 - s.1 ≠ 0 := sub_ne_zero.2 fun e => hsc (h₁ hs hc e.symm)
  rw [slp_comm c b, slp, slp, slp]
  field_simp
  ring

include h₁ h₂ in
/-- **The lemma of tangents.** -/
theorem tangPoly_eval_slp {b c : k × k} (hb : b ∈ S) (hc : c ∈ S) (hbc : c ≠ b)
    (hsb : Simple S b) (hsc : Simple S c) :
    (tangPoly S b).eval (slp b c) = -(tangPoly S c).eval (slp b c) := by
  have e1 := missPoly_eval_mul h₁ hb
  have e2 := missPoly_eval_mul h₁ hc
  have e3 := tangPoly_eval_mul h₁ h₂ hb hc hbc hsb
  have e4 := tangPoly_eval_mul h₁ h₂ hc hb hbc.symm hsc
  have hc' : c ∈ S.erase b := mem_erase.2 ⟨hbc, hc⟩
  have hb' : b ∈ S.erase c := mem_erase.2 ⟨hbc.symm, hb⟩
  have h0 := slp_ne_zero h₁ h₂ hb hc hbc
  have h3 : b.1 - c.1 ≠ 0 := sub_ne_zero.2 fun e => hbc (h₁ hc hb e.symm)
  rw [← mul_prod_erase _ _ hc'] at e1
  rw [← mul_prod_erase _ _ hb'] at e2
  rw [erase_right_comm] at e2 e4
  have e5 : (∏ s ∈ (S.erase b).erase c, (slp b c - slp b s)) *
      ∏ s ∈ (S.erase b).erase c, (b.1 - s.1) =
      (∏ s ∈ (S.erase b).erase c, (slp c b - slp c s)) *
      ∏ s ∈ (S.erase b).erase c, (c.1 - s.1) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun s hs => ?_
    have hs1 := mem_of_mem_erase hs
    exact slp_sub_mul h₁ hb hc (mem_of_mem_erase hs1) hbc (ne_of_mem_erase hs1)
      (ne_of_mem_erase hs)
  rw [eval_tangPoly, eval_tangPoly]
  rw [slp_comm c b] at e4 e5
  set m := slp b c
  set P := ∏ s ∈ (S.erase b).erase c, (m - slp b s)
  set P' := ∏ s ∈ (S.erase b).erase c, (m - slp c s)
  set Q := ∏ s ∈ (S.erase b).erase c, (b.1 - s.1)
  set Q' := ∏ s ∈ (S.erase b).erase c, (c.1 - s.1)
  set A := (missPoly S).eval b.1
  set A' := (missPoly S).eval c.1
  set T := ∏ τ ∈ tang S b, (m - τ)
  set T' := ∏ τ ∈ tang S c, (m - τ)
  have hP : P ≠ 0 := by
    intro h; rw [h] at e3; simp at e3
  have hQ : Q ≠ 0 := by
    intro h; rw [h] at e1; simp at e1
  have hP' : P' ≠ 0 := by
    intro h; rw [h] at e4; simp at e4
  have hQ' : Q' ≠ 0 := by
    intro h; rw [h] at e2; simp at e2
  have e6 : A * T * (m * (b.1 - c.1) * (P * Q)) = 1 := by
    linear_combination (T * m * P) * e1 - e3
  have e7 : A' * T' * (m * (b.1 - c.1) * (P * Q)) = -1 := by
    rw [e5]
    linear_combination (-(T' * m * P')) * e2 + e4
  have h7 : m * (b.1 - c.1) * (P * Q) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h0 h3) (mul_ne_zero hP hQ)
  refine mul_right_cancel₀ h7 ?_
  linear_combination e6 + e7

end Tangents

/-! ### Interpolation -/

theorem eval_eval_pencil (h : k[X][Y]) (l : k[X]) (x : k) :
    (h.map (evalRingHom x)).eval (l.eval x) = (h.eval l).eval x := by
  have e : (h.eval l).eval x = evalRingHom x (h.eval₂ (RingHom.id _) l) := rfl
  rw [e, hom_eval₂, eval_map, RingHom.comp_id, coe_evalRingHom]

theorem natDegree_eval_le {n : ℕ} {h : k[X][Y]} (hh : Bivariate.WeightedDegreeLE 1 n h)
    {l : k[X]} (hl : l.natDegree ≤ 1) : (h.eval l).natDegree ≤ n := by
  rw [eval_eq_sum, Polynomial.sum]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have h1 := hh j (mem_support_iff.1 hj)
  refine natDegree_mul_le.trans ?_
  have h2 : (l ^ j).natDegree ≤ j := natDegree_pow_le.trans (by nlinarith)
  omega

/-- Interpolation of polynomials given on the lines `pencil b`, `b ∈ B`. -/
theorem exists_interpolation [DecidableEq k] (n : ℕ) (g : k × k → k[X]) (B : Finset (k × k))
    (h₁ : Set.InjOn Prod.fst (B : Set (k × k))) (hs : ∀ b ∈ B, Simple B b)
    (hg : ∀ b ∈ B, (g b).natDegree ≤ n)
    (hc : ∀ b ∈ B, ∀ c ∈ B, c ≠ b → (g b).eval (slp b c) = (g c).eval (slp b c)) :
    ∃ h : k[X][Y], Bivariate.WeightedDegreeLE 1 n h ∧ ∀ b ∈ B, h.eval (pencil b) = g b := by
  induction B using Finset.induction_on with
  | empty => exact ⟨0, Bivariate.WeightedDegreeLE.zero, by simp⟩
  | insert b B hb ih =>
    obtain ⟨h, hh, hB⟩ := ih (h₁.mono (coe_subset.2 (subset_insert _ _)))
      (fun a ha s hs1 s' hs2 => hs a (mem_insert_of_mem ha) s (mem_insert_of_mem hs1) s'
        (mem_insert_of_mem hs2))
      (fun a ha => hg a (mem_insert_of_mem ha))
      (fun a ha c hc' => hc a (mem_insert_of_mem ha) c (mem_insert_of_mem hc'))
    have hne : ∀ c ∈ B, c ≠ b := fun c hc e => hb (e ▸ hc)
    have hfst : ∀ c ∈ B, b.1 ≠ c.1 := fun c hc' e =>
      hne c hc' (h₁ (mem_insert_of_mem hc') (mem_insert_self _ _) e.symm)
    let D := g b - h.eval (pencil b)
    have hD : D.natDegree ≤ n := (natDegree_sub_le _ _).trans
      (max_le (hg b (mem_insert_self _ _)) (natDegree_eval_le hh (natDegree_pencil_le b)))
    have hinj : Set.InjOn (slp b) (B : Set (k × k)) := fun x hx y hy e =>
      hs b (mem_insert_self _ _) x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) (hne x hx)
        (hne y hy) e
    have hdvd : ∏ c ∈ B, (X - C (slp b c)) ∣ D := by
      refine Finset.prod_dvd_of_coprime ?_ fun c hc' => ?_
      · intro x hx y hy hxy
        exact isCoprime_X_sub_C_of_isUnit_sub
          (sub_ne_zero.2 fun e => hxy (hinj hx hy e)).isUnit
      · rw [dvd_iff_isRoot, IsRoot, eval_sub, hc b (mem_insert_self _ _) c (mem_insert_of_mem hc')
          (hne c hc'), ← hB c hc', sub_eq_zero, ← eval_eval_pencil, ← eval_eval_pencil,
          eval_pencil_slp (hfst c hc')]
    obtain ⟨e, he⟩ := hdvd
    by_cases hD0 : D = 0
    · refine ⟨h, hh, fun a ha => ?_⟩
      rcases mem_insert.1 ha with rfl | ha
      · exact (sub_eq_zero.1 hD0).symm
      · exact hB a ha
    have hmon : (∏ c ∈ B, (X - C (slp b c))).Monic := monic_prod_of_monic _ _ fun c _ =>
      monic_X_sub_C _
    have he0 : e ≠ 0 := by
      rintro rfl; exact hD0 (by rw [he, mul_zero])
    have hdeg : B.card + e.natDegree ≤ n := by
      rw [he, hmon.natDegree_mul' he0, natDegree_prod_of_monic _ _ fun c _ => monic_X_sub_C _] at hD
      simpa using hD
    let w := ∏ c ∈ B, (c.1 - b.1)
    have hw : w ≠ 0 := prod_ne_zero_iff.2 fun c hc' => sub_ne_zero.2 (hfst c hc').symm
    refine ⟨h + C (C w⁻¹ * e) * ∏ c ∈ B, (Y - C (pencil c)), ?_, fun a ha => ?_⟩
    · refine hh.add (Bivariate.WeightedDegreeLE.mono ((Bivariate.WeightedDegreeLE.C
        (n := e.natDegree) (natDegree_C_mul_le _ _)).mul (n' := B.card) ?_) (by omega))
      clear hD hdeg hB hs hg hc h₁ hinj hmon ih he hb hne hfst w hw
      induction B using Finset.induction_on with
      | empty => simpa using Bivariate.WeightedDegreeLE.one
      | insert c B hc ih =>
        rw [prod_insert hc, card_insert_of_notMem hc, add_comm]
        refine Bivariate.WeightedDegreeLE.mul ?_ ih
        refine Bivariate.WeightedDegreeLE.sub ?_
          (Bivariate.WeightedDegreeLE.C (natDegree_pencil_le c))
        intro j hj
        rw [coeff_X] at hj ⊢
        split_ifs at hj ⊢ with h
        · simp [← h]
        · exact absurd rfl hj
    · rw [eval_add, eval_mul, eval_C, eval_prod]
      simp only [eval_sub, eval_X, eval_C]
      rcases mem_insert.1 ha with rfl | ha
      · have h3 : ∏ c ∈ B, (pencil a - pencil c) = C w * ∏ c ∈ B, (X - C (slp a c)) := by
          rw [map_prod, ← prod_mul_distrib]
          exact prod_congr rfl fun c hc' => pencil_sub (hfst c hc')
        have h4 : C w⁻¹ * C w = (1 : k[X]) := by rw [← C_mul, inv_mul_cancel₀ hw, C_1]
        have h5 : g a = h.eval (pencil a) + D := by simp [D]
        rw [h3, h5, he]
        linear_combination (e * ∏ c ∈ B, (X - C (slp a c))) * h4
      · rw [prod_eq_zero ha (sub_self (pencil a)), mul_zero, add_zero, hB a ha]

/-- The top homogeneous part, as a polynomial in the first coordinate of the dual point. -/
noncomputable def topPoly (n : ℕ) (h : k[X][Y]) : k[X] :=
  ∑ j ∈ range (n + 1), C ((h.coeff j).coeff (n - j)) * (-X) ^ j

theorem coeff_eval_pencil {n : ℕ} {h : k[X][Y]} (hh : Bivariate.WeightedDegreeLE 1 n h)
    (b : k × k) : (h.eval (pencil b)).coeff n = (topPoly n h).eval b.1 := by
  have hn : h.natDegree < n + 1 := by
    rcases eq_or_ne h 0 with rfl | h0
    · simp
    · have := hh h.natDegree (by simpa using h0); omega
  rw [eval_eq_sum_range' hn, finsetSum_coeff, topPoly, eval_finsetSum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [eval_mul, eval_C, eval_pow, eval_neg, eval_X]
  by_cases h0 : h.coeff j = 0
  · simp [h0]
  · have h1 := hh j h0
    have h2 : (h.coeff j).natDegree ≤ n - j := by omega
    have h3 : (pencil b ^ j).natDegree ≤ j :=
      natDegree_pow_le.trans (by have := natDegree_pencil_le b; nlinarith)
    have h4 := coeff_mul_add_eq_of_natDegree_le h2 h3
    rw [Nat.sub_add_cancel hj'] at h4
    have h5 := coeff_pow_of_natDegree_le (m := j) (natDegree_pencil_le b)
    rw [mul_one, coeff_pencil_one] at h5
    rw [h4, h5]

theorem natDegree_topPoly_le (n : ℕ) (h : k[X][Y]) : (topPoly n h).natDegree ≤ n := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
  rw [natDegree_neg, natDegree_X, mul_one]
  exact Nat.lt_succ_iff.1 (mem_range.1 hj)

theorem coeff_topPoly (n : ℕ) (h : k[X][Y]) :
    (topPoly n h).coeff n = (-1) ^ n * (h.coeff n).coeff 0 := by
  rw [topPoly, finsetSum_coeff, sum_eq_single_of_mem n (self_mem_range_succ n)]
  · rw [neg_pow, coeff_C_mul, ← C_1, ← C_neg, ← C_pow, coeff_C_mul, coeff_X_pow]
    simp [mul_comm]
  · intro j _ hj
    rw [neg_pow, coeff_C_mul, ← C_1, ← C_neg, ← C_pow, coeff_C_mul, coeff_X_pow]
    simp [hj.symm]

end UnitriangularCliques
