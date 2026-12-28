import Conjectures.ZanelloLevelInterval.Counting
import Conjectures.ZanelloLevelInterval.MonomialLevel
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Powers of linear forms and spaces of cubics

A point gives the functional that evaluates the homogeneous component of degree `j`. This is the
divided power of a linear form. Adding one of them to a member of a space of cubics raises the
dimension of the first derivatives by one.
-/

namespace ZanelloLevelInterval

open MvPolynomial Module

variable {K : Type*} [Field K] {σ : Type*}

/-- Evaluation of the component of degree `j` at the point `v`. -/
noncomputable def pt (j : ℕ) (v : σ → K) : Fun σ K :=
  (aeval v : MvPolynomial σ K →ₐ[K] K).toLinearMap ∘ₗ homogeneousComponent j

theorem pt_mem (j : ℕ) (v : σ → K) : pt j v ∈ Form σ K j := by
  classical
  intro i hi g hg
  change aeval v (homogeneousComponent j g) = 0
  rw [homogeneousComponent_of_mem hg, ite_eq_right (Ne.symm hi), map_zero]

theorem pt_apply {j : ℕ} (v : σ → K) {g : MvPolynomial σ K} (hg : g ∈ Pol σ K j) :
    pt j v g = eval v g := by
  classical
  change aeval v (homogeneousComponent j g) = _
  rw [homogeneousComponent_of_mem hg, ite_eq_left rfl, aeval_eq_eval]

theorem con_pt {m j : ℕ} (v : σ → K) {g : MvPolynomial σ K} (hg : g ∈ Pol σ K m) :
    con g (pt (m + j) v) = eval v g • pt j v := by
  rw [← sub_eq_zero]
  refine form_eq_zero (j := j) (Submodule.sub_mem _ (con_mem (pt_mem _ v) hg rfl)
    (Submodule.smul_mem _ _ (pt_mem j v))) fun u hu => ?_
  rw [LinearMap.sub_apply, con_apply, LinearMap.smul_apply, pt_apply v hu,
    pt_apply v (IsHomogeneous.mul hg hu), map_mul, smul_eq_mul, sub_self]

/-- A space of cubics without common radical, of dimension `t` and with `a` dimensions of first
derivatives. -/
structure Full (W : Submodule K (Fun σ K)) (a t : ℕ) : Prop where
  le_form : W ≤ Form σ K 3
  finrank_eq : finrank K W = t
  der_eq : finrank K (Der 1 W) = a
  radical : ∀ l ∈ Pol σ K 1, (∀ F ∈ W, con l F = 0) → l = 0

theorem der_two_eq {W : Submodule K (Fun σ K)} [Fintype σ] {a t : ℕ} (h : Full W a t) :
    finrank K (Der 2 W) = Fintype.card σ := by
  have h1 := finrank_der_add_ann h.le_form (rfl : 2 + 1 = 3)
  have h2 : Pol σ K 1 ⊓ (ann W).restrictScalars K = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun l hl => h.radical l hl.1 hl.2
  rw [h2, finrank_bot, finrank_pol, Nat.multichoose_one_right] at h1
  exact h1

/-- Cubic level vectors in terms of spaces of cubics. -/
theorem level_of_full [Fintype σ] {W : Submodule K (Fun σ K)} {a t : ℕ} (h : Full W a t)
    (ht : 0 < t) : IsLevelVector K [1, Fintype.card σ, a, t] := by
  have h0 : W ≠ ⊥ := by
    rintro rfl
    have := h.finrank_eq
    rw [finrank_bot] at this
    omega
  refine isLevelHilbert_of_isSystem (W := W) ⟨h.le_form, h0, fun m j hj => ?_, fun j hj => ?_⟩
  · change m + j = 3 at hj
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        m = 0 ∧ j = 3 ∨ m = 1 ∧ j = 2 ∨ m = 2 ∧ j = 1 ∨ m = 3 ∧ j = 0 := by omega
    · rw [der_zero]; exact h.finrank_eq
    · exact h.der_eq
    · exact der_two_eq h
    · exact finrank_der_top h.le_form h0
  · change 3 < j at hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show 4 ≤ j by omega)]
    rfl

theorem exists_full {r a t : ℕ} (h : IsLevelVector K [1, r, a, t]) :
    0 < t ∧ ∃ W : Submodule K (Fun (Fin r) K), Full W a t := by
  obtain ⟨n, W, hW⟩ := isLevelHilbert_iff.1 h
  change IsSystem W 3 _ at hW
  have hle := hW.le_form
  have h0 := hW.finrank_eq 0 3 rfl
  have h1 := hW.finrank_eq 1 2 rfl
  have h2 := hW.finrank_eq 2 1 rfl
  rw [der_zero] at h0
  change finrank K W = t at h0
  change _ = a at h1
  change _ = r at h2
  have hfin := finite_of_le_form hle
  refine ⟨?_, ?_⟩
  · rw [← h0]
    exact Nat.pos_of_ne_zero fun h => hW.ne_bot (Submodule.finrank_eq_zero.1 h)
  · have h3 := finrank_der_add_ann hle (rfl : 2 + 1 = 3)
    rw [h2, add_comm] at h3
    obtain ⟨φ, π, hr⟩ := exists_retract (W := W) inf_le_left h3 fun F hF l hl => hl.2 F hF
    have h4 : W.map (pull φ) ≤ Form (Fin r) K 3 := by
      rw [Submodule.map_le_iff_le_comap]
      exact fun F hF => pull_mem hr.linear (hle hF)
    refine ⟨W.map (pull φ), h4, hr.finrank_map.trans h0, (hr.finrank_der 1).trans h1, ?_⟩
    have h5 := finrank_der_add_ann h4 (rfl : 2 + 1 = 3)
    rw [hr.finrank_der, h2, finrank_pol, Fintype.card_fin, Nat.multichoose_one_right] at h5
    have h6 : Pol (Fin r) K 1 ⊓ (ann (W.map (pull φ))).restrictScalars K = ⊥ := by
      have : FiniteDimensional K
          ↥(Pol (Fin r) K 1 ⊓ (ann (W.map (pull φ))).restrictScalars K) :=
        Submodule.finiteDimensional_of_le inf_le_left
      exact Submodule.finrank_eq_zero.1 (by omega)
    exact fun l hl hl' => (Submodule.eq_bot_iff _).1 h6 l ⟨hl, hl'⟩

theorem level_iff_full {r a t : ℕ} : IsLevelVector K [1, r, a, t] ↔
    0 < t ∧ ∃ W : Submodule K (Fun (Fin r) K), Full W a t := by
  refine ⟨exists_full, fun ⟨ht, W, hW⟩ => ?_⟩
  have := level_of_full hW ht
  rwa [Fintype.card_fin] at this

/-- A form of positive degree killed by all linear forms is zero. -/
theorem eq_zero_of_con_linear {F : Fun σ K} {j : ℕ} (hF : F ∈ Form σ K (j + 1))
    (h : ∀ l ∈ Pol σ K 1, con l F = 0) : F = 0 :=
  form_eq_zero hF fun _ hu =>
    apply_eq_zero_of_con_X (fun i => h _ (isHomogeneous_X K i)) (Nat.succ_ne_zero j) hu

/-- The radical is determined by the first derivatives. -/
theorem radical_of_der_le {W W' : Submodule K (Fun σ K)} (hW : W ≤ Form σ K 3)
    (h : Der 1 W ≤ Der 1 W') {l : MvPolynomial σ K} (hl : l ∈ Pol σ K 1)
    (hl' : ∀ F ∈ W', con l F = 0) : ∀ F ∈ W, con l F = 0 := by
  have h1 : Der 1 W' ≤ LinearMap.ker (con l) := der_le.2 fun g _ F hF => by
    rw [LinearMap.mem_ker, con_comm, hl' F hF, map_zero]
  intro F hF
  refine eq_zero_of_con_linear (j := 1) (con_mem (hW hF) hl rfl) fun g hg => ?_
  rw [con_comm]
  exact h1 (h (con_mem_der hg hF))

theorem exists_basis_family {V : Type*} [AddCommGroup V] [Module K V] (W : Submodule K V)
    [FiniteDimensional K W] : ∃ F : Fin (finrank K W) → V, LinearIndependent K F ∧
      Submodule.span K (Set.range F) = W := by
  let b := finBasis K W
  refine ⟨fun i => (b i).1, b.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
  have : (Set.range fun i => (b i).1) = W.subtype '' Set.range b := by rw [← Set.range_comp]; rfl
  rw [this, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem exists_ker {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [FiniteDimensional K U] (Φ : U →ₗ[K] V) (A : Submodule K V) [FiniteDimensional K A]
    (hmem : ∀ g, Φ g ∈ A) (h : finrank K A < finrank K U) : ∃ g, g ≠ 0 ∧ Φ g = 0 := by
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := Φ.codRestrict A hmem) h
  obtain ⟨g, hg, hne⟩ := (Submodule.ne_bot_iff _).1 hker
  exact ⟨g, hne, congrArg Subtype.val hg⟩

variable {t : ℕ} {F : Fin t → Fun σ K}

/-- If the derivatives are fewer than expected there is a relation among them. -/
theorem exists_relation [Fintype σ] [FiniteDimensional K (Der 1 (Submodule.span K (Set.range F)))]
    (h : finrank K (Der 1 (Submodule.span K (Set.range F))) < t * Fintype.card σ) :
    ∃ (g : Fin t → MvPolynomial σ K) (j : Fin t), (∀ i, g i ∈ Pol σ K 1) ∧ g j ≠ 0 ∧
      ∑ i, con (g i) (F i) = 0 := by
  let Φ : (Fin t → Pol σ K 1) →ₗ[K] Fun σ K :=
    ∑ i, (con.flip (F i)) ∘ₗ (Pol σ K 1).subtype ∘ₗ LinearMap.proj i
  have hΦ : ∀ g, Φ g = ∑ i, con (g i).1 (F i) := fun g => by
    simp only [Φ, LinearMap.sum_apply]; rfl
  have hmem : ∀ g, Φ g ∈ Der 1 (Submodule.span K (Set.range F)) := fun g => by
    rw [hΦ]
    exact Submodule.sum_mem _ fun i _ => con_mem_der (g i).2 (Submodule.subset_span ⟨i, rfl⟩)
  have hdim : finrank K (Fin t → Pol σ K 1) = t * Fintype.card σ := by
    rw [finrank_pi_fintype]
    simp [finrank_pol, Nat.multichoose_one_right]
  obtain ⟨g, hne, hg⟩ := exists_ker Φ _ hmem (h.trans_eq hdim.symm)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  refine ⟨fun i => (g i).1, j, fun i => (g i).2, fun h => hj (Subtype.ext h), ?_⟩
  rw [← hΦ]
  exact hg

/-- Add the divided cube of a linear form to one member of a family. -/
noncomputable def bump (F : Fin t → Fun σ K) (j : Fin t) (v : σ → K) (i : Fin t) : Fun σ K :=
  F i + if i = j then pt 3 v else 0

theorem con_bump (F : Fin t → Fun σ K) (j : Fin t) (v : σ → K) (i : Fin t) {l : MvPolynomial σ K}
    (hl : l ∈ Pol σ K 1) :
    con l (bump F j v i) = con l (F i) + if i = j then eval v l • pt 2 v else 0 := by
  rw [bump, map_add]
  split_ifs
  · rw [con_pt (m := 1) (j := 2) v hl]
  · rw [map_zero]

theorem bump_mem_span (F : Fin t → Fun σ K) (j : Fin t) (v : σ → K) (i : Fin t) :
    bump F j v i ∈ Submodule.span K (Set.range (bump F j v)) := Submodule.subset_span ⟨i, rfl⟩

theorem span_bump_le (hF : ∀ i, F i ∈ Form σ K 3) (j : Fin t) (v : σ → K) :
    Submodule.span K (Set.range (bump F j v)) ≤ Form σ K 3 := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  refine Submodule.add_mem _ (hF i) ?_
  split_ifs
  · exact pt_mem 3 v
  · exact zero_mem _

variable {j : Fin t} {v : σ → K} {g : Fin t → MvPolynomial σ K}

theorem pt_mem_der_bump (hg : ∀ i, g i ∈ Pol σ K 1) (h0 : ∑ i, con (g i) (F i) = 0)
    (hv : eval v (g j) ≠ 0) : pt 2 v ∈ Der 1 (Submodule.span K (Set.range (bump F j v))) := by
  have h3 : ∑ i, con (g i) (bump F j v i) = eval v (g j) • pt 2 v := by
    rw [Finset.sum_congr rfl fun i _ => con_bump F j v i (hg i), Finset.sum_add_distrib, h0,
      zero_add, Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j)]
  have h4 : eval v (g j) • pt 2 v ∈ Der 1 (Submodule.span K (Set.range (bump F j v))) := by
    rw [← h3]
    exact Submodule.sum_mem _ fun i _ => con_mem_der (hg i) (bump_mem_span F j v i)
  exact (Submodule.smul_mem_iff _ hv).1 h4

theorem der_le_der_bump
    (hpt : pt 2 v ∈ Der 1 (Submodule.span K (Set.range (bump F j v)))) :
    Der 1 (Submodule.span K (Set.range F)) ≤
      Der 1 (Submodule.span K (Set.range (bump F j v))) := by
  refine der_le.2 fun l hl G hG => ?_
  induction hG using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨i, rfl⟩ := hG
    have h3 : con l (F i) = con l (bump F j v i) - if i = j then eval v l • pt 2 v else 0 := by
      rw [con_bump F j v i hl, add_sub_cancel_right]
    rw [h3]
    refine Submodule.sub_mem _ (con_mem_der hl (bump_mem_span F j v i)) ?_
    split_ifs
    · exact Submodule.smul_mem _ _ hpt
    · exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h3 h4 => rw [map_add]; exact add_mem h3 h4
  | smul c _ _ h3 => rw [map_smul]; exact Submodule.smul_mem _ c h3

theorem der_bump (hpt : pt 2 v ∈ Der 1 (Submodule.span K (Set.range (bump F j v)))) :
    Der 1 (Submodule.span K (Set.range (bump F j v))) =
      Der 1 (Submodule.span K (Set.range F)) ⊔ K ∙ pt 2 v := by
  apply le_antisymm
  · intro G hG
    obtain ⟨u, hu, rfl⟩ := exists_sum_of_mem_der hG
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [con_bump F j v i (hu i)]
    refine Submodule.add_mem _
      (Submodule.mem_sup_left (con_mem_der (hu i) (Submodule.subset_span ⟨i, rfl⟩))) ?_
    split_ifs
    · exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    · exact zero_mem _
  · exact sup_le (der_le_der_bump hpt) ((Submodule.span_singleton_le_iff_mem _ _).2 hpt)

theorem bump_linearIndependent (hF : LinearIndependent K F) (hg : g j ∈ Pol σ K 1)
    (hv : eval v (g j) ≠ 0) (hpt : pt 2 v ∉ Der 1 (Submodule.span K (Set.range F))) :
    LinearIndependent K (bump F j v) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h3 : ∑ i, c i • F i = -(c j • pt 3 v) := by
    rw [eq_neg_iff_add_eq_zero, ← hc]
    simp only [bump, smul_add, Finset.sum_add_distrib, smul_ite, smul_zero]
    rw [Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j)]
  have h4 : c j = 0 := by
    by_contra hcj
    have h5 : c j • pt 3 v ∈ Submodule.span K (Set.range F) := by
      rw [← neg_mem_iff, ← h3]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have h6 := con_mem_der hg ((Submodule.smul_mem_iff _ hcj).1 h5)
    rw [con_pt (m := 1) (j := 2) v hg] at h6
    exact hpt ((Submodule.smul_mem_iff _ hv).1 h6)
  rw [h4, zero_smul, neg_zero] at h3
  exact Fintype.linearIndependent_iff.1 hF c h3

theorem finrank_sup_singleton {V : Type*} [AddCommGroup V] [Module K V] {A : Submodule K V}
    [FiniteDimensional K A] {x : V} (hx : x ∉ A) : finrank K ↥(A ⊔ K ∙ x) = finrank K A + 1 := by
  have h3 : x ≠ 0 := fun h0 => hx (h0 ▸ zero_mem _)
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq A (K ∙ x)
  have h5 : A ⊓ K ∙ x = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro G ⟨hG, hG'⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hG'
    by_contra hc
    exact hx ((Submodule.smul_mem_iff _ (left_ne_zero_of_smul hc)).1 hG)
  rw [h5, finrank_bot, finrank_span_singleton h3] at h4
  omega

/-- **Raising the middle entry.** -/
theorem Full.succ [Infinite K] [Fintype σ] {W : Submodule K (Fun σ K)} {a t : ℕ} (h : Full W a t)
    (h1 : a < t * Fintype.card σ) (h2 : a < Nat.multichoose (Fintype.card σ) 2) :
    ∃ W' : Submodule K (Fun σ K), Full W' (a + 1) t := by
  have hfin := finite_of_le_form h.le_form
  obtain ⟨hle, rfl, hder, hrad⟩ := h
  obtain ⟨F, hFli, hFsp⟩ := exists_basis_family W
  have hA := der_le_form hle (rfl : 1 + 2 = 3)
  have hfinA := finite_of_le_form hA
  have hF : ∀ i, F i ∈ Form σ K 3 := fun i => hle (hFsp ▸ Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨q, hq, hq0⟩ : ∃ q ∈ perp 2 (Der 1 W), q ≠ 0 := by
    have h3 := finrank_add_perp hA
    rw [finrank_pol, hder] at h3
    refine (Submodule.ne_bot_iff _).1 fun h0 => ?_
    rw [h0, finrank_bot] at h3
    omega
  rw [← hFsp] at hfinA
  obtain ⟨g, j, hg, hgj, h0⟩ := exists_relation (F := F) (by rw [hFsp, hder]; exact h1)
  obtain ⟨v, hv⟩ : ∃ v, eval v (g j * q) ≠ 0 := by
    by_contra! h0
    exact mul_ne_zero hgj hq0 (MvPolynomial.funext fun v => by rw [h0 v, map_zero])
  rw [map_mul] at hv
  have hv1 := left_ne_zero_of_mul hv
  have hptA : pt 2 v ∉ Der 1 (Submodule.span K (Set.range F)) := fun hmem =>
    right_ne_zero_of_mul hv (by
      rw [← pt_apply v hq.1]
      rw [hFsp] at hmem
      exact (Submodule.mem_dualCoannihilator _).1 hq.2 _ hmem)
  have hpt := pt_mem_der_bump hg h0 hv1
  refine ⟨Submodule.span K (Set.range (bump F j v)), span_bump_le hF j v, ?_, ?_, ?_⟩
  · rw [finrank_span_eq_card (bump_linearIndependent hFli (hg j) hv1 hptA), Fintype.card_fin]
  · rw [der_bump hpt, finrank_sup_singleton hptA, hFsp, hder]
  · refine fun l hl hl' => hrad l hl (radical_of_der_le hle ?_ hl hl')
    have h3 : Der 1 W = Der 1 (Submodule.span K (Set.range F)) := by rw [hFsp]
    exact h3.trans_le (der_le_der_bump hpt)

theorem Full.raise [Infinite K] [Fintype σ] {W : Submodule K (Fun σ K)} {a a' t : ℕ}
    (h : Full W a t) (haa : a ≤ a') (h1 : a' ≤ t * Fintype.card σ)
    (h2 : a' ≤ Nat.multichoose (Fintype.card σ) 2) :
    ∃ W' : Submodule K (Fun σ K), Full W' a' t := by
  induction a', haa using Nat.le_induction with
  | base => exact ⟨W, h⟩
  | succ a' _ ih =>
    obtain ⟨W', hW'⟩ := ih (by omega) (by omega)
    exact hW'.succ h1 h2

end ZanelloLevelInterval
