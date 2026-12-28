import Conjectures.ZanelloLevelInterval.Points
import Conjectures.ZanelloLevelInterval.Cubics

/-!
# Spaces of cubics of small type and spaces spanned by monomials
-/

namespace ZanelloLevelInterval

open MvPolynomial Module

variable {K : Type*} [Field K]

section Between

variable {V : Type*} [AddCommGroup V] [Module K V]

theorem exists_between {A B : Submodule K V} [FiniteDimensional K B] (hAB : A ≤ B) {n : ℕ}
    (h1 : finrank K A ≤ n) (h2 : n ≤ finrank K B) :
    ∃ C : Submodule K V, A ≤ C ∧ C ≤ B ∧ finrank K C = n := by
  induction n, h1 using Nat.le_induction with
  | base => exact ⟨A, le_rfl, hAB, rfl⟩
  | succ n _ ih =>
    obtain ⟨C, hAC, hCB, hC⟩ := ih (by omega)
    obtain ⟨x, hxB, hxC⟩ : ∃ x ∈ B, x ∉ C := by
      by_contra! h
      rw [le_antisymm hCB h] at hC
      omega
    have : FiniteDimensional K C := Submodule.finiteDimensional_of_le hCB
    refine ⟨C ⊔ K ∙ x, hAC.trans le_sup_left,
      sup_le hCB ((Submodule.span_singleton_le_iff_mem _ _).2 hxB), ?_⟩
    rw [finrank_sup_singleton hxC, hC]

theorem finrank_le_of_le_span {A : Submodule K V} (T : Finset V)
    (h : A ≤ Submodule.span K (T : Set V)) : finrank K A ≤ T.card :=
  (Submodule.finrank_mono h).trans (finrank_span_finset_le_card T)

/-- An independent subset of a spanning set extends to a finite basis inside it. -/
theorem exists_finset_basis {s S : Set V} (hs : LinearIndepOn K id s) (hsS : s ⊆ S)
    [FiniteDimensional K (Submodule.span K S)] :
    ∃ T : Finset V, s ⊆ T ∧ (T : Set V) ⊆ S ∧ Submodule.span K (T : Set V) = Submodule.span K S ∧
      LinearIndepOn K id (T : Set V) ∧ T.card = finrank K (Submodule.span K S) := by
  obtain ⟨b, hb, hsb, hspan, hli⟩ := exists_linearIndepOn_id_extension hs hsS
  have hsp : Submodule.span K b = Submodule.span K S :=
    le_antisymm (Submodule.span_mono hb) (Submodule.span_le.2 hspan)
  have hfin : Finite b := by
    have h3 : LinearIndependent K fun x : b => (⟨x.1, Submodule.subset_span (hb x.2)⟩ :
        Submodule.span K S) := LinearIndependent.of_comp (Submodule.span K S).subtype hli
    exact h3.finite_of_isNoetherian
  obtain ⟨T, rfl⟩ := (Set.toFinite b).exists_finset_coe
  exact ⟨T, hsb, hb, hsp, hli, by rw [← hsp]; exact (finrank_span_finset_eq_card hli).symm⟩

end Between

variable {σ : Type*}

/-- **Lowering the type.** A space of type larger than the dimension of the derivatives contains
spaces of every smaller type down to that dimension with the same derivatives. -/
theorem Full.between [Finite σ] {W : Submodule K (Fun σ K)} {a t t' : ℕ} (h : Full W a t)
    (h1 : a ≤ t') (h2 : t' ≤ t) : ∃ W' : Submodule K (Fun σ K), Full W' a t' := by
  classical
  have hfin := finite_of_le_form h.le_form
  have hA := der_le_form h.le_form (rfl : 1 + 2 = 3)
  have hfinA := finite_of_le_form hA
  let S : Set (Fun σ K) := {G | ∃ l ∈ Pol σ K 1, ∃ F ∈ W, con l F = G}
  have hS : Submodule.span K S = Der 1 W := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨l, hl, F, hF, rfl⟩
      exact con_mem_der hl hF
    · exact der_le.2 fun l hl F hF => Submodule.subset_span ⟨l, hl, F, hF, rfl⟩
  rw [← hS] at hfinA
  obtain ⟨T, -, hTS, hTsp, -, hcard⟩ := exists_finset_basis (linearIndepOn_empty K id)
    (Set.empty_subset S)
  rw [hS] at hTsp
  rw [hS, h.der_eq] at hcard
  choose l hl F hF hlF using fun x : T => hTS x.2
  let W₀ := Submodule.span K (Set.range F)
  have hW₀ : W₀ ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact hF x
  obtain ⟨W', h3, h4, h5⟩ := exists_between hW₀ (n := t')
    ((finrank_range_le_card F).trans
    (((Fintype.card_coe T).trans hcard).trans_le h1)) (h.finrank_eq ▸ h2)
  have h6 : Der 1 W ≤ Der 1 W' := by
    rw [← hTsp, Submodule.span_le]
    intro x hx
    have h7 := con_mem_der (hl ⟨x, hx⟩) (h3 (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩))
    rwa [hlF ⟨x, hx⟩] at h7
  refine ⟨W', h4.trans h.le_form, h5, ?_, fun l hl hl' =>
    h.radical l hl (radical_of_der_le h.le_form h6 hl hl')⟩
  rw [← h.der_eq, le_antisymm h6 (der_mono 1 h4)]

variable {n : ℕ}

/-- Derivatives of monomials. -/
theorem con_lc_mem [Fintype σ] {Q : Set (σ →₀ ℕ)} {m : σ →₀ ℕ}
    (h : ∀ i, m i ≠ 0 → m - Finsupp.single i 1 ∈ Q) {l : MvPolynomial σ K} (hl : l ∈ Pol σ K 1) :
    con l (lc K m) ∈ Submodule.span K (lc K '' Q) := by
  have : Pol σ K 1 ≤ (Submodule.span K (lc K '' Q)).comap (con.flip (lc K m)) := by
    rw [Pol, homogeneousSubmodule_one_eq_span_X, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change con (monomial (Finsupp.single i 1) 1) (lc K m) ∈ Submodule.span K (lc K '' Q)
    by_cases hi : m i = 0
    · rw [con_monomial_lc_of_not_le]
      · exact zero_mem _
      · rw [Finsupp.single_le_iff]; omega
    · have h1 := con_monomial_lc_add (K := K) (m - Finsupp.single i 1) (Finsupp.single i 1)
      rw [tsub_add_cancel_of_le (single_le hi)] at h1
      rw [h1]
      exact Submodule.subset_span ⟨_, h i hi, rfl⟩
  exact this hl

theorem linear_eq_zero [Fintype σ] {l : MvPolynomial σ K} (hl : l ∈ Pol σ K 1)
    (h : ∀ x, l.coeff (Finsupp.single x 1) = 0) : l = 0 := by
  ext d
  change l.coeff d = 0
  by_cases hd : d.degree = 1
  · obtain ⟨x, hx⟩ := exists_ne_zero_of_degree (m := d) (by omega)
    rw [eq_single_of_degree hd hx, h x]
  · exact IsHomogeneous.coeff_eq_zero hl hd

theorem finrank_span_lc_finset [Finite σ] (T : Finset (σ →₀ ℕ)) :
    finrank K (Submodule.span K (lc K '' (T : Set (σ →₀ ℕ)))) = T.card :=
  finrank_span_lc T id Function.injective_id

/-- A space spanned by cubic monomials that include all multiples of the square of a variable. -/
theorem full_of_monomials [Fintype σ] [LinearOrder σ] {Q T : Finset (σ →₀ ℕ)}
    (hT : ∀ m ∈ T, m.degree = 3)
    (hQ : ∀ m ∈ T, ∀ i, m i ≠ 0 → m - Finsupp.single i 1 ∈ Q) (y : σ)
    (hy : ∀ x, Finsupp.single y 2 + Finsupp.single x 1 ∈ T) :
    ∃ a ≤ Q.card, ∃ W : Submodule K (Fun σ K), Full W a T.card := by
  classical
  let W := Submodule.span K (lc K '' (T : Set (σ →₀ ℕ)))
  refine ⟨_, ?_, W, ⟨?_, finrank_span_lc_finset T, rfl, ?_⟩⟩
  · rw [← finrank_span_lc_finset (K := K) Q]
    have : FiniteDimensional K (Submodule.span K (lc K '' (Q : Set (σ →₀ ℕ)))) :=
      FiniteDimensional.span_of_finite K (Q.finite_toSet.image _)
    refine Submodule.finrank_mono (der_le.2 fun l hl F hF => ?_)
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨m, hm, rfl⟩ := hF
      exact con_lc_mem (hQ m hm) hl
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | smul c _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ c h1
  · rw [Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    exact lc_mem_form (hT m hm)
  · intro l hl h
    refine linear_eq_zero hl fun x => ?_
    have h1 := LinearMap.congr_fun (h _ (Submodule.subset_span ⟨_, hy x, rfl⟩))
      (monomial (Finsupp.single y 2) 1)
    rw [con_apply, lc_apply, add_comm, coeff_mul_monomial, mul_one] at h1
    exact h1

/-- The coordinate points. -/
def pnt [DecidableEq σ] (i : σ) : σ → K := Pi.single i 1

theorem eval_pnt [Fintype σ] [DecidableEq σ] {l : MvPolynomial σ K} (hl : l ∈ Pol σ K 1) (i : σ) :
    eval (pnt i) l = l.coeff (Finsupp.single i 1) := by
  classical
  have : Pol σ K 1 ≤ LinearMap.ker ((aeval (pnt i : σ → K)).toLinearMap -
      lcoeff K (Finsupp.single i 1)) := by
    rw [Pol, homogeneousSubmodule_one_eq_span_X, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    change aeval (pnt i) (X j) = (X j : MvPolynomial σ K).coeff (Finsupp.single i 1)
    rw [aeval_X, coeff_X]
    by_cases hij : j = i
    · subst hij; simp [pnt]
    · rw [ite_eq_right fun h => hij (Finsupp.single_left_injective one_ne_zero h), pnt,
        Pi.single_eq_of_ne hij]
  have h1 := this hl
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h1
  exact h1

theorem pt_pnt_X_pow [Fintype σ] [DecidableEq σ] {j : ℕ} (hj : j ≠ 0) (i i' : σ) :
    pt j (pnt i) (X i' ^ j : MvPolynomial σ K) = if i = i' then 1 else 0 := by
  rw [pt_apply _ (isHomogeneous_X_pow i' j), map_pow, eval_X, pnt, Pi.single_apply]
  by_cases h : i = i'
  · rw [ite_eq_left h, ite_eq_left h.symm, one_pow]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), zero_pow hj]

/-- Sums of cubes of coordinates grouped by a surjection. -/
theorem full_grouped [Fintype σ] [DecidableEq σ] {t : ℕ} (c : σ → Fin t)
    (hc : Function.Surjective c) :
    ∃ a ≤ Fintype.card σ, ∃ W : Submodule K (Fun σ K), Full W a t := by
  classical
  let F : Fin t → Fun σ K := fun i => ∑ j, if c j = i then pt 3 (pnt j) else 0
  have hFv : ∀ i j, F i (X j ^ 3) = if c j = i then 1 else 0 := by
    intro i j
    rw [LinearMap.sum_apply, Finset.sum_eq_single j]
    · split_ifs
      · rw [pt_pnt_X_pow (by omega), ite_eq_left rfl]
      · rfl
    · intro j' _ hj'
      split_ifs
      · rw [pt_pnt_X_pow (by omega), ite_eq_right hj']
      · rfl
    · exact fun h => absurd (Finset.mem_univ j) h
  have hF : ∀ i, F i ∈ Form σ K 3 := fun i => Submodule.sum_mem _ fun j _ => by
    split_ifs
    · exact pt_mem _ _
    · exact zero_mem _
  have hcon : ∀ i, ∀ l ∈ Pol σ K 1, con l (F i) =
      ∑ j, if c j = i then eval (pnt j) l • pt 2 (pnt j) else 0 := by
    intro i l hl
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact con_pt (m := 1) (j := 2) _ hl
    · rw [map_zero]
  have hli : LinearIndependent K F := by
    rw [Fintype.linearIndependent_iff]
    intro d hd i
    obtain ⟨j, rfl⟩ := hc i
    have h1 := LinearMap.congr_fun hd (X j ^ 3)
    rw [LinearMap.sum_apply, Finset.sum_eq_single (c j)] at h1
    · rw [LinearMap.smul_apply, hFv, ite_eq_left rfl, smul_eq_mul, mul_one] at h1
      exact h1
    · intro i' _ hi'
      rw [LinearMap.smul_apply, hFv, ite_eq_right (Ne.symm hi'), smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  refine ⟨_, ?_, Submodule.span K (Set.range F), ⟨?_, ?_, rfl, ?_⟩⟩
  · have : FiniteDimensional K (Submodule.span K (Set.range fun j : σ =>
        (pt 2 (pnt j) : Fun σ K))) := FiniteDimensional.span_of_finite K (Set.finite_range _)
    refine le_trans (Submodule.finrank_mono (t := Submodule.span K (Set.range fun j : σ =>
      (pt 2 (pnt j) : Fun σ K))) ?_) (finrank_range_le_card _)
    intro G hG
    obtain ⟨g, hg, rfl⟩ := exists_sum_of_mem_der hG
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hcon i _ (hg i)]
    refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · exact zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hF i
  · rw [finrank_span_eq_card hli, Fintype.card_fin]
  · intro l hl h
    refine linear_eq_zero hl fun x => ?_
    have h1 := LinearMap.congr_fun (h _ (Submodule.subset_span ⟨c x, rfl⟩)) (X x ^ 2)
    rw [hcon _ l hl, LinearMap.sum_apply, Finset.sum_eq_single x] at h1
    · rw [ite_eq_left rfl, LinearMap.smul_apply, pt_pnt_X_pow (by omega), ite_eq_left rfl,
        smul_eq_mul, mul_one, eval_pnt hl] at h1
      exact h1
    · intro j' _ hj'
      split_ifs
      · rw [LinearMap.smul_apply, pt_pnt_X_pow (by omega), ite_eq_right hj', smul_zero]
      · rfl
    · exact fun h => absurd (Finset.mem_univ _) h

theorem finrank_span_pt [Infinite K] [Fintype σ] (j : ℕ) :
    finrank K (Submodule.span K (Set.range (pt j : (σ → K) → Fun σ K))) =
      Nat.multichoose (Fintype.card σ) j := by
  have hle : Submodule.span K (Set.range (pt j : (σ → K) → Fun σ K)) ≤ Form σ K j := by
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    exact pt_mem j v
  have h := finrank_add_perp hle
  have h1 : perp j (Submodule.span K (Set.range (pt j : (σ → K) → Fun σ K))) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro g hg
    refine MvPolynomial.funext fun v => ?_
    rw [map_zero, ← pt_apply v hg.1]
    exact (Submodule.mem_dualCoannihilator _).1 hg.2 _ (Submodule.subset_span ⟨v, rfl⟩)
  rwa [h1, finrank_bot, add_zero, finrank_pol] at h

/-- At least as many cubes as variables, including those of all coordinates. -/
theorem full_cubes [Infinite K] [Fintype σ] [DecidableEq σ] {t : ℕ} (h1 : Fintype.card σ ≤ t)
    (h2 : t ≤ Nat.multichoose (Fintype.card σ) 3) :
    ∃ a ≤ t, ∃ W : Submodule K (Fun σ K), Full W a t := by
  classical
  let e : σ → Fun σ K := fun i => pt 3 (pnt i)
  have heli : LinearIndependent K e := by
    rw [Fintype.linearIndependent_iff]
    intro d hd i
    have h1 := LinearMap.congr_fun hd (X i ^ 3)
    rw [LinearMap.sum_apply, Finset.sum_eq_single i] at h1
    · rw [LinearMap.smul_apply, pt_pnt_X_pow (by omega), ite_eq_left rfl, smul_eq_mul,
        mul_one] at h1
      exact h1
    · intro i' _ hi'
      rw [LinearMap.smul_apply, pt_pnt_X_pow (by omega), ite_eq_right hi', smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hsub : Set.range e ⊆ Set.range (pt 3 : (σ → K) → Fun σ K) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  have hle : Submodule.span K (Set.range (pt 3 : (σ → K) → Fun σ K)) ≤ Form σ K 3 := by
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    exact pt_mem 3 v
  have hfinS := finite_of_le_form hle
  obtain ⟨b, heb, hb, -, hbli, hcard⟩ := exists_finset_basis heli.linearIndepOn_id hsub
  rw [finrank_span_pt] at hcard
  have he : Finset.univ.image e ⊆ b := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact heb ⟨i, rfl⟩
  obtain ⟨T, h3, h4, h5⟩ := Finset.exists_subsuperset_card_eq he
    (n := t) (Finset.card_image_le.trans h1) (hcard ▸ h2)
  have hT : ∀ x ∈ T, ∃ v : σ → K, pt 3 v = x := fun x hx => hb (h4 hx)
  have hTli : LinearIndependent K ((↑) : T → Fun σ K) :=
    hbli.mono fun x hx => h4 hx
  choose! v hv using hT
  refine ⟨_, ?_, Submodule.span K (T : Set (Fun σ K)), ⟨?_, ?_, rfl, ?_⟩⟩
  · refine (finrank_le_of_le_span (T.image fun x => pt 2 (v x))
      (der_le.2 fun l hl F hF => ?_)).trans
      (Finset.card_image_le.trans h5.le)
    induction hF using Submodule.span_induction with
    | mem F hF =>
      rw [← hv F hF, con_pt (m := 1) (j := 2) _ hl]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2
        (Finset.mem_image_of_mem (fun x => pt 2 (v x)) hF)))
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | smul c _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ c h1
  · rw [Submodule.span_le]
    intro x hx
    rw [← hv x hx]
    exact pt_mem 3 _
  · rw [finrank_span_finset_eq_card hTli, h5]
  · intro l hl h
    refine linear_eq_zero hl fun x => ?_
    have h6 : e x ∈ Submodule.span K (T : Set (Fun σ K)) :=
      Submodule.subset_span (h3 (Finset.mem_image_of_mem e (Finset.mem_univ x)))
    have h7 := LinearMap.congr_fun (h _ h6) (X x ^ 2)
    rw [con_pt (m := 1) (j := 2) _ hl, LinearMap.smul_apply, pt_pnt_X_pow (by omega),
      ite_eq_left rfl, smul_eq_mul, mul_one, eval_pnt hl] at h7
    exact h7

/-- All types up to the dimension of the derivatives. -/
theorem exists_full_of_le [Infinite K] {r a t : ℕ} (ht : 0 < t) (hta : t ≤ a) (hra : r ≤ a)
    (h1 : a ≤ t * r) (h2 : a ≤ Nat.multichoose r 2) :
    ∃ W : Submodule K (Fun (Fin r) K), Full W a t := by
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · omega
    · exact h
  obtain ⟨a', ha', W, hW⟩ : ∃ a' ≤ a, ∃ W : Submodule K (Fun (Fin r) K), Full W a' t := by
    rcases Nat.lt_or_ge t r with h | h
    · obtain ⟨a', h3, W, hW⟩ := full_grouped (K := K) (σ := Fin r) (t := t)
        (fun i => ⟨min i.1 (t - 1), by omega⟩) fun i =>
          ⟨⟨i.1, by omega⟩, Fin.ext (by change min i.1 (t - 1) = i.1; omega)⟩
      rw [Fintype.card_fin] at h3
      exact ⟨a', h3.trans hra, W, hW⟩
    · have h3 : Nat.multichoose r 2 ≤ Nat.multichoose r 3 := multichoose_le_succ hr 2
      obtain ⟨a', h3, W, hW⟩ := full_cubes (K := K) (σ := Fin r) (t := t)
        (by rwa [Fintype.card_fin]) (by rw [Fintype.card_fin]; omega)
      exact ⟨a', h3.trans hta, W, hW⟩
  exact hW.raise ha' (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])

end ZanelloLevelInterval
