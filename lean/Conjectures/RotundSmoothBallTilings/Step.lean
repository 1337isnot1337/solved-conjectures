import Conjectures.RotundSmoothBallTilings.Stage

/-!
# The induction step

Given a `Stage n`, the new active indices are the indices `j` of level `n` whose point `pt j` lies
in the space of level `n` and is not covered by a ball with an active centre. `Stage.lemma3` is
Lemma 3 of the written proof, `Stage.lemma4` is Lemma 4, and `Stage.exists_next` is the step. The
arguments use only the properties of a stage. They are carried out for the norm of an arbitrary
stage and then applied to `Stage.euclid`, whose norm is the norm `√q` of the written proof.
-/

open Set

namespace RotundSmoothBallTilings

universe u

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open V

namespace Stage

variable {n : ℕ} (S : Stage Y n)

/-- The new indices: one of level `n` for each point of level `n` that is not yet covered. -/
def IsNew (j : Idx Y) : Prop :=
  j.1 = n ∧ P n (pt j) = pt j ∧ ∀ i ∈ S.J, 1 < S.N (pt j - ctr i)

/-- The pairs of centres that need a penalty. The second index is new. -/
def IsPair (p : Idx Y × Idx Y) : Prop :=
  (p.1 ∈ S.J ∨ S.IsNew p.1) ∧ S.IsNew p.2 ∧ p.1 ≠ p.2

lemma P_ctr {i : Idx Y} (hi : i ∈ S.J) : P n (ctr i) = ctr i := by
  rw [ctr, map_add, P_mono (S.lvl i hi).le (S.pt_lvl i hi), P_e (S.lvl i hi)]

lemma pt_own {i : Idx Y} (hi : i ∈ S.J ∨ S.IsNew i) : P i.1 (pt i) = pt i := by
  rcases hi with hi | hi
  · exact S.pt_lvl i hi
  · rw [hi.1]; exact hi.2.1

lemma P_pt {i : Idx Y} (hi : i ∈ S.J ∨ S.IsNew i) : P n (pt i) = pt i := by
  rcases hi with hi | hi
  · exact P_mono (S.lvl i hi).le (S.pt_lvl i hi)
  · exact hi.2.1

lemma lvl_le {i : Idx Y} (hi : i ∈ S.J ∨ S.IsNew i) : i.1 ≤ n := by
  rcases hi with hi | hi
  · exact (S.lvl i hi).le
  · exact hi.1.le

/-- The two indices of a pair carry different points. -/
lemma pt_ne {i j : Idx Y} (h : S.IsPair (i, j)) : pt i ≠ pt j := by
  obtain ⟨hi, hj, hij⟩ := h
  intro hpt
  rcases hi with hi | hi
  · have := hj.2.2 i hi
    rw [← hpt, ctr, sub_add_cancel_left, map_neg_eq_map, S.unit] at this
    exact lt_irrefl _ this
  · exact hij (Prod.ext (hi.1.trans hj.1.symm) (label.injective hpt))

/-- The auxiliary functional `g` for pairs of type B. -/
lemma exists_g {i j : Idx Y} (h : S.IsPair (i, j)) (hB : coord i (pt j) = 0) :
    ∃ g : V Y →ₗ[ℝ] ℝ, 0 < g (pt i - pt j) ∧ g (e i) = 0 ∧ g (e j) = 0 ∧
      (∀ z, g z ^ 2 + coord i z ^ 2 + coord j z ^ 2 ≤ S.N z ^ 2) ∧
      ∀ z, g (P (n + 1) z) = g z := by
  classical
  have hne := S.pt_ne h
  obtain ⟨hi, hj, hij⟩ := h
  have hle : ∀ z, base z ^ 2 ≤ S.N z ^ 2 := fun z ↦
    pow_le_pow_left₀ (apply_nonneg _ _) (S.base_le z) 2
  by_cases hk : ∃ k, coord k (pt i - pt j) ≠ 0
  · obtain ⟨k, hk⟩ := hk
    have hPn : P n (pt i - pt j) = pt i - pt j := by
      rw [map_sub, S.P_pt hi, S.P_pt (.inr hj)]
    have hkn : k.1 < n := by
      by_contra hkn
      exact hk (P_eq_iff.1 hPn k (not_lt.1 hkn))
    have hkj : k ≠ j := by rintro rfl; exact hkn.ne hj.1
    have hki : k ≠ i := by
      rintro rfl
      exact hk (by rw [map_sub, hB, P_eq_iff.1 (S.pt_own hi) k le_rfl, sub_zero])
    have hsum : ∀ z : V Y, coord k z ^ 2 + coord i z ^ 2 + coord j z ^ 2 ≤ S.N z ^ 2 := by
      intro z
      have h1 := sum_coord_le z {k, i, j}
      rw [Finset.sum_insert (by simp [hki, hkj]), Finset.sum_pair hij] at h1
      linarith [hle z, sq_nonneg ‖body z‖]
    have hP : ∀ z : V Y, coord k (P (n + 1) z) = coord k z := fun z ↦ by
      rw [coord_P, ite_eq_left (by omega)]
    rcases lt_or_gt_of_ne hk with hk | hk
    · exact ⟨-coord k, by simpa using hk, by simp [coord_e_ne hki], by simp [coord_e_ne hkj],
        fun z ↦ by simpa using hsum z, fun z ↦ by simp [hP]⟩
    · exact ⟨coord k, hk, coord_e_ne hki, coord_e_ne hkj, hsum, hP⟩
  · have hb : body (pt i - pt j) ≠ 0 := by
      intro hb
      refine hne (sub_eq_zero.1 (ext' (by simpa using hb) fun k ↦ ?_))
      rw [map_zero]
      by_contra hk'
      exact hk ⟨k, hk'⟩
    obtain ⟨f, hf1, hf2⟩ := exists_dual (normSeminorm ℝ Y) (body (pt i - pt j))
    refine ⟨f ∘ₗ body, ?_, by simp, by simp, fun z ↦ ?_, fun z ↦ by simp⟩
    · rw [LinearMap.comp_apply, hf1]
      exact norm_pos_iff.2 hb
    · have h1 := sum_coord_le z {i, j}
      rw [Finset.sum_pair hij] at h1
      have h2 : f (body z) ^ 2 ≤ ‖body z‖ ^ 2 := sq_le_sq' (abs_le.1 (hf2 _)).1 (abs_le.1 (hf2 _)).2
      rw [LinearMap.comp_apply]
      linarith [hle z]

lemma abs_coord_le (i : Idx Y) (z : V Y) : |coord i z| ≤ S.N z := by
  refine (abs_le_of_sq_le_sq ?_ (apply_nonneg _ _)).trans (S.base_le z)
  have := sum_coord_le z {i}
  rw [Finset.sum_singleton] at this
  linarith [sq_nonneg ‖body z‖]

/-- The separating functional of a pair, for an arbitrary stage. The pair has type A if
`coord i (pt j) ≠ 0` and type B otherwise. -/
theorem exists_functional {i j : Idx Y} (h : S.IsPair (i, j)) :
    ∃ lam : V Y →ₗ[ℝ] ℝ,
      2 < lam (ctr i - ctr j) ∧
      (∀ z, S.N z ≤ 1 → coord j z = 0 → |lam z| ≤ 1) ∧
      (coord i (pt j) = 0 → ∀ z, S.N z ≤ 1 → coord i z = 0 → |lam z| ≤ 1) ∧
      (∀ z, |lam z| ≤ 3 * S.N z) ∧
      |lam (e j)| ≤ 1 ∧
      ∀ z, lam (P (n + 1) z) = lam z := by
  have hj := h.2.1
  have hij : i ≠ j := h.2.2
  by_cases hA : coord i (pt j) = 0
  · -- type B
    obtain ⟨g, hg0, hgi, hgj, hg, hgP⟩ := S.exists_g h hA
    set m := g (pt i - pt j) with hm
    set μ := min 1 m / 2 with hμ
    have hμ0 : 0 < μ := by have := lt_min one_pos hg0; positivity
    have hμ1 : μ ≤ 1 / 2 := by have := min_le_left 1 m; linarith
    have hμm : 2 * μ ≤ m := by have := min_le_right 1 m; linarith
    have hμ2 : μ ^ 2 ≤ 1 / 4 := by nlinarith
    set δ := 2 / 3 * μ ^ 2 with hδ
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 / 6 := by linarith
    have hkey : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → |μ * a + (1 - δ) * b| ≤ 1 := by
      intro a b hab
      refine abs_le_of_sq_le_sq' ?_ zero_le_one |> abs_le.2
      have h1 : (μ * a + (1 - δ) * b) ^ 2 ≤ (μ ^ 2 + (1 - δ) ^ 2) * (a ^ 2 + b ^ 2) := by
        nlinarith [sq_nonneg (μ * b - (1 - δ) * a)]
      have h2 : μ ^ 2 + (1 - δ) ^ 2 ≤ 1 := by
        have : (1 - δ) ^ 2 = 1 - 4 / 3 * μ ^ 2 + 4 / 9 * μ ^ 2 * μ ^ 2 := by rw [hδ]; ring
        nlinarith [sq_nonneg μ]
      have h3 : 0 ≤ a ^ 2 + b ^ 2 := by positivity
      nlinarith
    have hN1 : ∀ z, S.N z ≤ 1 → S.N z ^ 2 ≤ 1 := fun z hz ↦
      pow_le_one₀ (apply_nonneg _ _) hz
    refine ⟨μ • g + (1 - δ) • (coord i - coord j), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hii : coord i (pt i) = 0 := P_eq_iff.1 (S.pt_own h.1) i le_rfl
      have hji : coord j (pt i) = 0 := P_eq_iff.1 (S.P_pt h.1) j hj.1.ge
      have hjj : coord j (pt j) = 0 := P_eq_iff.1 (S.pt_own (.inr hj)) j le_rfl
      have e1 : ctr i - ctr j = (pt i - pt j) + (e i - e j) := by simp only [ctr]; abel
      have h1 : coord i (ctr i - ctr j) = 1 := by
        rw [e1]; simp [hii, hA, coord_e_ne hij]
      have h2 : coord j (ctr i - ctr j) = -1 := by
        rw [e1]; simp [hji, hjj, coord_e_ne hij.symm]
      have h3 : g (ctr i - ctr j) = m := by
        rw [e1, map_add, map_sub g (e i), hgi, hgj, sub_zero, add_zero]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
        h1, h2, h3]
      nlinarith
    · intro z hz hzj
      have := hg z
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
      refine hkey _ _ ?_
      rw [hzj] at this ⊢
      nlinarith [hN1 z hz]
    · intro _ z hz hzi
      have := hg z
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
      refine hkey _ _ ?_
      rw [hzi] at this ⊢
      nlinarith [hN1 z hz]
    · intro z
      have h0 := apply_nonneg S.N z
      have h1 : |g z| ≤ S.N z := by
        refine abs_le_of_sq_le_sq' ?_ h0 |> abs_le.2
        nlinarith [hg z, sq_nonneg (coord i z), sq_nonneg (coord j z)]
      have h2 := S.abs_coord_le i z
      have h3 := S.abs_coord_le j z
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
      rw [abs_le] at h1 h2 h3 ⊢
      constructor <;> nlinarith
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
        hgj, coord_e_self, coord_e_ne hij]
      rw [abs_le]
      constructor <;> linarith
    · intro z
      have h1 : i.1 < n + 1 := Nat.lt_succ_of_le (S.lvl_le h.1)
      have h2 : j.1 < n + 1 := Nat.lt_succ_of_le hj.1.le
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, hgP, coord_P,
        ite_eq_left h1, ite_eq_left h2]
  · -- type A
    have hin : i.1 < n := by
      by_contra hin
      exact hA (P_eq_iff.1 hj.2.1 i (not_lt.1 hin))
    have hiJ : i ∈ S.J := h.1.resolve_right fun hi ↦ hin.ne hi.1
    set v := ctr i - pt j with hv
    have hv1 : 1 < S.N v := by
      have := hj.2.2 i hiJ
      rwa [← map_neg_eq_map, neg_sub] at this
    set s := min 1 (S.N v - 1) with hs
    have hs0 : 0 < s := lt_min one_pos (by linarith)
    have hs1 : s ≤ 1 := min_le_left _ _
    have hs2 : 1 + s ≤ S.N v := by have := min_le_right 1 (S.N v - 1); linarith
    obtain ⟨f, hf1, hf2⟩ := exists_dual S.N v
    have hfP : ∀ z, |f (P n z)| ≤ S.N z := fun z ↦ (hf2 _).trans (S.proj n le_rfl z)
    refine ⟨(1 - s / 4) • (f ∘ₗ P n - coord j), ?_, ?_, fun h0 ↦ absurd h0 hA, ?_, ?_, ?_⟩
    · have hPv : P n v = v := by rw [hv, map_sub, S.P_ctr hiJ, hj.2.1]
      have e1 : ctr i - ctr j = v - e j := by simp only [hv, ctr]; abel
      have h1 : coord j v = 0 := P_eq_iff.1 hPv j hj.1.ge
      simp only [e1, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hPv,
        P_e_zero hj.1.ge, map_zero, h1, coord_e_self, hf1, smul_eq_mul]
      nlinarith
    · intro z hz hzj
      have h1 := (hfP z).trans hz
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, hzj, sub_zero,
        smul_eq_mul]
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - s / 4)]
      nlinarith [abs_nonneg (f (P n z))]
    · intro z
      have h0 := apply_nonneg S.N z
      have h1 := hfP z
      have h2 := S.abs_coord_le j z
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, smul_eq_mul]
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - s / 4)]
      have h3 : |f (P n z) - coord j z| ≤ 2 * S.N z := (abs_sub _ _).trans (by linarith)
      nlinarith [abs_nonneg (f (P n z) - coord j z)]
    · simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        P_e_zero hj.1.ge, map_zero, coord_e_self, smul_eq_mul]
      rw [abs_le]
      constructor <;> linarith
    · intro z
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, P_P, coord_P,
        min_eq_left (Nat.le_succ n), ite_eq_left (show j.1 < n + 1 by rw [hj.1]; omega)]

/-! ### The penalties of the step -/

/-- The index set of the penalties. -/
abbrev Pair : Type u := {p : Idx Y × Idx Y // S.IsPair p}

/-- The functional of a pair. -/
noncomputable def lam (p : S.Pair) : V Y →ₗ[ℝ] ℝ :=
  (S.exists_functional (i := p.1.1) (j := p.1.2) p.2).choose

lemma lam_spec (p : S.Pair) :
    2 < S.lam p (ctr p.1.1 - ctr p.1.2) ∧
      (∀ z, S.N z ≤ 1 → coord p.1.2 z = 0 → |S.lam p z| ≤ 1) ∧
      (coord p.1.1 (pt p.1.2) = 0 → ∀ z, S.N z ≤ 1 → coord p.1.1 z = 0 → |S.lam p z| ≤ 1) ∧
      (∀ z, |S.lam p z| ≤ 3 * S.N z) ∧
      |S.lam p (e p.1.2)| ≤ 1 ∧
      ∀ z, S.lam p (P (n + 1) z) = S.lam p z :=
  (S.exists_functional (i := p.1.1) (j := p.1.2) p.2).choose_spec

/-- The weight of a pair. -/
noncomputable def wt (p : S.Pair) : ℝ := ((S.lam p (ctr p.1.1 - ctr p.1.2) / 2 - 1) ^ 2)⁻¹

lemma wt_nonneg (p : S.Pair) : 0 ≤ S.wt p := inv_nonneg.2 (sq_nonneg _)

open Classical in
/-- The finitely many pairs that can act on vectors with coordinates in `F`: the pairs of type A
whose second index is in `F` and the pairs with both indices in `F`. -/
noncomputable def activePairs (F : Finset (Idx Y)) : Finset S.Pair :=
  Finset.subtype S.IsPair ((F.biUnion fun j ↦ (tail (pt j)).support ×ˢ {j}) ∪ F ×ˢ F)

/-- The vectors whose new coordinates outside `F` vanish. -/
noncomputable def coordSpace (F : Finset (Idx Y)) : Submodule ℝ (V Y) where
  carrier := {z | ∀ i ∉ F, coord i z = 0}
  add_mem' ha hb i hi := by rw [map_add, ha i hi, hb i hi, add_zero]
  zero_mem' i _ := map_zero _
  smul_mem' r z hz i hi := by rw [map_smul, hz i hi, smul_zero]

lemma mem_coordSpace_support (z : V Y) : z ∈ coordSpace (tail z).support := fun _ hi ↦
  Finsupp.notMem_support_iff.1 hi

lemma coordSpace_mono {F G : Finset (Idx Y)} (h : F ⊆ G) : coordSpace F ≤ coordSpace G :=
  fun _ hz i hi ↦ hz i fun hF ↦ hi (h hF)

/-- Outside `activePairs F` the functionals are at most `1` on the unit ball of `coordSpace F`. -/
lemma lam_le_one {F : Finset (Idx Y)} {z : V Y} (hz : z ∈ coordSpace F) (h1 : S.N z ≤ 1)
    (p : S.Pair) (hp : p ∉ S.activePairs F) : |S.lam p z| ≤ 1 := by
  classical
  obtain ⟨-, h2, h3, -⟩ := S.lam_spec p
  simp only [activePairs, Finset.mem_subtype, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_product, Finset.mem_singleton, not_or, not_exists, not_and] at hp
  by_cases hj : p.1.2 ∈ F
  · refine h3 ?_ z h1 (hz _ fun hi ↦ hp.2 hi hj)
    by_contra hne
    exact hp.1 _ hj (Finsupp.mem_support_iff.2 hne) rfl
  · exact h2 z h1 (hz _ hj)

/-- For an arbitrary stage: on the vectors with coordinates in the finite set `F`, the set
`{Ψ ≤ 1}` is given by the finite sum over `activePairs F`. -/
theorem psi_iff {F : Finset (Idx Y)} {z : V Y} (hz : z ∈ coordSpace F) :
    (∀ A : Finset S.Pair, psi S.N S.lam S.wt A z ≤ 1) ↔
      psi S.N S.lam S.wt (S.activePairs F) z ≤ 1 := by
  obtain ⟨N', hN'⟩ := exists_renorm S.N S.lam S.wt S.wt_nonneg fun p ↦ (S.lam_spec p).2.2.2.1
  exact (hN' z).symm.trans (ball_iff_finite S.wt_nonneg hN' (S.lam_le_one hz))

/-- The induction step with the penalties added to the norm `S.N` itself. -/
theorem exists_next_aux : ∃ S' : Stage Y (n + 1),
    (∀ z, P n z = z → S'.N z = S.N z) ∧ S.J ⊆ S'.J ∧
      ∀ x, P n x = x → ∃ j ∈ S'.J, S'.N (x - ctr j) ≤ 1 := by
  obtain ⟨N', hN'⟩ := exists_renorm S.N S.lam S.wt S.wt_nonneg fun p ↦ (S.lam_spec p).2.2.2.1
  have hloc : ∀ F : Finset (Idx Y), ∀ z ∈ coordSpace F,
      (N' z ≤ 1 ↔ psi S.N S.lam S.wt (S.activePairs F) z ≤ 1) := fun F z hz ↦
    (hN' z).trans (S.psi_iff hz)
  have hle : ∀ z, S.N z ≤ N' z := fun z ↦ le_of_ball fun r _ h ↦ by
    have := (sq_le_psi S.wt_nonneg ∅ _).trans ((hN' _).1 h ∅)
    exact (sq_le_one_iff₀ (apply_nonneg _ _)).1 this
  -- if all functionals are at most `1` at `z`, then `z` stays in the unit ball
  have hball : ∀ z, S.N z ≤ 1 → (∀ p, |S.lam p z| ≤ 1) → N' z ≤ 1 := by
    intro z hz h
    refine (hN' z).2 fun A ↦ ?_
    rw [psi, Finset.sum_eq_zero fun p _ ↦ by rw [hinge_eq_zero (h p), mul_zero], add_zero]
    exact pow_le_one₀ (apply_nonneg _ _) hz
  have hext : ∀ z, P n z = z → N' z = S.N z := by
    intro z hz
    refine le_antisymm (le_of_ball fun r _ h ↦ hball _ h fun p ↦ ?_) (hle z)
    refine (S.lam_spec p).2.1 _ h ?_
    rw [map_smul, P_eq_iff.1 hz _ p.2.2.1.1.ge, smul_zero]
  have hunit : ∀ i, N' (e i) = 1 := by
    intro i
    refine le_antisymm (hball _ (S.unit i).le fun p ↦ ?_) ((S.unit i).symm.le.trans (hle _))
    by_cases hi : i = p.1.2
    · subst hi; exact (S.lam_spec p).2.2.2.2.1
    · exact (S.lam_spec p).2.1 _ (S.unit i).le (coord_e_ne (Ne.symm hi))
  have hsep : ∀ i j, S.IsPair (i, j) → 2 < N' (ctr i - ctr j) := by
    intro i j h
    let p : S.Pair := ⟨(i, j), h⟩
    have h2 : 2 < S.lam p (ctr i - ctr j) := (S.lam_spec p).1
    set w := ctr i - ctr j with hw
    by_contra hcon
    have h3 : N' ((1 / 2 : ℝ) • w) ≤ 1 := by
      rw [seminorm_smul_nonneg _ (by norm_num)]; linarith [not_lt.1 hcon]
    have h4 := (hN' _).1 h3 {p}
    have h5 : S.wt p * hinge (S.lam p ((1 / 2 : ℝ) • w)) = 1 := by
      have h6 : 0 < S.lam p w / 2 - 1 := by linarith
      have h7 : S.lam p ((1 / 2 : ℝ) • w) = S.lam p w / 2 := by
        rw [map_smul, smul_eq_mul]; ring
      rw [h7, hinge, abs_of_pos (by linarith), max_eq_left h6.le]
      exact inv_mul_cancel₀ (by positivity)
    rw [psi, Finset.sum_singleton, h5] at h4
    have h8 : S.N ((1 / 2 : ℝ) • w) = 0 := by
      have := sq_nonneg (S.N ((1 / 2 : ℝ) • w))
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have h9 : w = 0 := (smul_eq_zero.1 (S.eq_zero_of_N h8)).resolve_left (by norm_num)
    rw [h9, map_zero] at h2
    linarith
  classical
  refine ⟨{
    N := N'
    J := S.J ∪ {j | S.IsNew j}
    base_le := fun z ↦ (S.base_le z).trans (hle z)
    emb_eq := fun y ↦ by rw [hext _ (P_eq_iff.2 fun i _ ↦ coord_emb i y), S.emb_eq]
    unit := hunit
    proj := fun m hm z ↦ le_of_ball (q := N'.comp (P m)) fun r _ h ↦ ?_
    lvl := fun i hi ↦ Nat.lt_succ_of_le (S.lvl_le hi)
    pt_lvl := fun i hi ↦ S.pt_own hi
    sep := ?_
    rot := fun hY x y hx hy h ↦ ?_
    smooth := fun hY z w hz ↦ ?_ }, hext, subset_union_left, ?_⟩
  · have h1 := (hN' _).1 h
    have hNz : S.N (r • z) ≤ 1 := (hle _).trans h
    refine (hN' (P m (r • z))).2 fun A ↦ le_trans ?_ (h1 A)
    refine add_le_add (pow_le_pow_left₀ (apply_nonneg _ _) (S.proj m (by omega) _) 2)
      (Finset.sum_le_sum fun p _ ↦ le_of_eq ?_)
    rw [← (S.lam_spec p).2.2.2.2.2 (P m (r • z)), P_P, min_eq_left hm,
      (S.lam_spec p).2.2.2.2.2]
  · rintro i hi k hk hik
    rcases hk with hk | hk
    · rcases hi with hi | hi
      · rw [hext _ (by rw [map_sub, S.P_ctr hi, S.P_ctr hk])]
        exact S.sep i hi k hk hik
      · rw [← map_neg_eq_map, neg_sub]
        exact hsep k i ⟨.inl hk, hi, hik.symm⟩
    · exact hsep i k ⟨hi, hk, hik⟩
  · have hx' := coordSpace_mono (Finset.subset_union_left (s₂ := (tail y).support))
      (mem_coordSpace_support x)
    have hy' := coordSpace_mono (Finset.subset_union_right (s₁ := (tail x).support))
      (mem_coordSpace_support y)
    exact rot_local S.wt_nonneg (S.rot hY) (fun _ ↦ S.eq_zero_of_N) (hloc _) hx' hy' hx hy h
  · have hz' := coordSpace_mono (Finset.subset_union_left (s₂ := (tail w).support))
      (mem_coordSpace_support z)
    have hw' := coordSpace_mono (Finset.subset_union_right (s₁ := (tail z).support))
      (mem_coordSpace_support w)
    exact smooth_local S.wt_nonneg (S.smooth hY) (hloc _) hz' hw' hz
  · intro x hx
    by_cases hcov : ∃ i ∈ S.J, S.N (x - ctr i) ≤ 1
    · obtain ⟨i, hi, h⟩ := hcov
      exact ⟨i, .inl hi, by rwa [hext _ (by rw [map_sub, hx, S.P_ctr hi])]⟩
    · push Not at hcov
      have hpt : pt (n, label.symm x) = x := label.apply_symm_apply x
      refine ⟨(n, label.symm x), .inr ⟨rfl, by rw [hpt, hx], by rwa [hpt]⟩, ?_⟩
      rw [ctr, hpt, sub_add_cancel_left, map_neg_eq_map, hunit]

/-! ### Lemma 3, Lemma 4 and the step for the norm `√q` -/

lemma isNew_euclid (j : Idx Y) : S.euclid.IsNew j ↔ S.IsNew j := by
  refine and_congr_right fun _ ↦ and_congr_right fun hP ↦ forall₂_congr fun i hi ↦ ?_
  change 1 < S.sqrtQ (pt j - ctr i) ↔ _
  rw [S.sqrtQ_eq (by rw [map_sub, hP, S.P_ctr hi])]

lemma isPair_euclid (p : Idx Y × Idx Y) : S.euclid.IsPair p ↔ S.IsPair p := by
  simp only [IsPair, isNew_euclid]; rfl

/-- **Lemma 3.** The separating functional of a pair `(i, j)`. The pair has type A if
`coord i (pt j) ≠ 0` and type B otherwise. -/
theorem lemma3 {i j : Idx Y} (h : S.IsPair (i, j)) :
    ∃ lam : V Y →ₗ[ℝ] ℝ,
      2 < lam (ctr i - ctr j) ∧
      (∀ z, S.q z ≤ 1 → coord j z = 0 → |lam z| ≤ 1) ∧
      (coord i (pt j) = 0 → ∀ z, S.q z ≤ 1 → coord i z = 0 → |lam z| ≤ 1) ∧
      ∀ z, |lam z| ≤ 3 * √(S.q z) := by
  have hN : ∀ z, S.q z ≤ 1 → S.euclid.N z ≤ 1 := fun z hz ↦
    (sq_le_one_iff₀ (apply_nonneg _ _)).1 ((S.sqrtQ_sq z).le.trans hz)
  obtain ⟨lam, h1, h2, h3, h4, -⟩ := S.euclid.exists_functional ((S.isPair_euclid _).2 h)
  refine ⟨lam, h1, fun z hz ↦ h2 z (hN z hz), fun hB z hz ↦ h3 hB z (hN z hz), fun z ↦ ?_⟩
  rw [← S.sqrtQ_sq, Real.sqrt_sq (apply_nonneg _ _)]
  exact h4 z

/-- **Lemma 4.** Let `Ψ` be `q` plus all penalties. On the vectors with coordinates in the finite
set `F`, the set `{Ψ ≤ 1}` is given by the finite sum over `activePairs F`. The condition `Ψ z ≤ 1`
is expressed by the finite partial sums. -/
theorem lemma4 {F : Finset (Idx Y)} {z : V Y} (hz : z ∈ coordSpace F) :
    (∀ A : Finset S.euclid.Pair,
        S.q z + ∑ p ∈ A, S.euclid.wt p * max (|S.euclid.lam p z| - 1) 0 ^ 2 ≤ 1) ↔
      S.q z + ∑ p ∈ S.euclid.activePairs F,
        S.euclid.wt p * max (|S.euclid.lam p z| - 1) 0 ^ 2 ≤ 1 := by
  have h := S.euclid.psi_iff hz
  simp only [psi, show S.euclid.N z ^ 2 = S.q z from S.sqrtQ_sq z] at h
  exact h

/-- **The induction step.** The new norm extends the old one on the space of level `n`, and every
point of that space is covered by a ball with an active centre of the next stage. -/
theorem exists_next : ∃ S' : Stage Y (n + 1),
    (∀ z, P n z = z → S'.N z = S.N z) ∧ S.J ⊆ S'.J ∧
      ∀ x, P n x = x → ∃ j ∈ S'.J, S'.N (x - ctr j) ≤ 1 := by
  obtain ⟨S', h1, h2, h3⟩ := S.euclid.exists_next_aux
  exact ⟨S', fun z hz ↦ (h1 z hz).trans (S.sqrtQ_eq hz), h2, h3⟩

end Stage

end RotundSmoothBallTilings
