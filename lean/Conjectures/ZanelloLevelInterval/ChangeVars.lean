import Conjectures.ZanelloLevelInterval.InverseSystem

/-!
# Linear changes of variables

Forms annihilated by a space of linear forms of codimension `k` are forms in `k` variables, with the
same dimensions of contractions.
-/

namespace ZanelloLevelInterval

open MvPolynomial Module

variable {K : Type*} [Field K] {σ τ : Type*}

/-- Pullback of functionals along a homomorphism of polynomial rings. -/
noncomputable def pull (φ : MvPolynomial τ K →ₐ[K] MvPolynomial σ K) : Fun σ K →ₗ[K] Fun τ K :=
  φ.toLinearMap.dualMap

@[simp] theorem pull_apply (φ : MvPolynomial τ K →ₐ[K] MvPolynomial σ K) (F : Fun σ K)
    (u : MvPolynomial τ K) : pull φ F u = F (φ u) := rfl

theorem pull_con (φ : MvPolynomial τ K →ₐ[K] MvPolynomial σ K) (F : Fun σ K)
    (g : MvPolynomial τ K) : pull φ (con (φ g) F) = con g (pull φ F) := by
  ext u; simp

theorem map_mem_pol {φ : MvPolynomial τ K →ₐ[K] MvPolynomial σ K}
    (hφ : ∀ i, φ (X i) ∈ Pol σ K 1) {j : ℕ} {g : MvPolynomial τ K} (hg : g ∈ Pol τ K j) :
    φ g ∈ Pol σ K j := by
  have := IsHomogeneous.aeval hg (fun i => φ (X i)) hφ
  rw [one_mul] at this
  rwa [aeval_unique φ]

theorem pull_mem {φ : MvPolynomial τ K →ₐ[K] MvPolynomial σ K} (hφ : ∀ i, φ (X i) ∈ Pol σ K 1)
    {j : ℕ} {F : Fun σ K} (hF : F ∈ Form σ K j) : pull φ F ∈ Form τ K j :=
  fun i hi _ hg => hF i hi _ (map_mem_pol hφ hg)

/-- `φ` includes the variables `τ` among the linear forms in `σ`, and `π` is a retraction. The
members of `W` depend only on the variables `τ`. -/
structure Retract (φ : MvPolynomial τ K →ₐ[K] MvPolynomial σ K)
    (π : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) (W : Submodule K (Fun σ K)) : Prop where
  linear : ∀ i, φ (X i) ∈ Pol σ K 1
  linear' : ∀ i, π (X i) ∈ Pol τ K 1
  left_inv : ∀ u, π (φ u) = u
  invariant : ∀ F ∈ W, ∀ u, F (φ (π u)) = F u

namespace Retract

variable {φ : MvPolynomial τ K →ₐ[K] MvPolynomial σ K}
  {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ K} {W : Submodule K (Fun σ K)}

theorem con_eq (h : Retract φ π W) {F : Fun σ K} (hF : F ∈ W) (g : MvPolynomial σ K) :
    con (φ (π g)) F = con g F := by
  ext u
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  simp only [con_apply]
  rw [← h.invariant F hF, map_mul, map_mul, h.left_inv, ← map_mul, ← map_mul, h.invariant F hF]

theorem der_map (h : Retract φ π W) (m : ℕ) : (Der m W).map (pull φ) = Der m (W.map (pull φ)) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, der_le]
    intro g hg F hF
    rw [Submodule.mem_comap, ← h.con_eq hF, pull_con]
    exact con_mem_der (map_mem_pol h.linear' hg) ⟨F, hF, rfl⟩
  · rw [der_le]
    rintro g hg _ ⟨F, hF, rfl⟩
    rw [← pull_con]
    exact ⟨_, con_mem_der (map_mem_pol h.linear hg) hF, rfl⟩

theorem der (h : Retract φ π W) (m : ℕ) : Retract φ π (Der m W) := by
  refine ⟨h.linear, h.linear', h.left_inv, fun G hG u => ?_⟩
  have : Der m W ≤ LinearMap.ker ((φ.comp π).toLinearMap.dualMap - LinearMap.id) := by
    refine der_le.2 fun g _ F hF => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    refine LinearMap.ext fun u => ?_
    change F (g * φ (π u)) = F (g * u)
    rw [← h.invariant F hF, map_mul, map_mul, h.left_inv, ← map_mul, ← map_mul, h.invariant F hF]
  have h1 := this hG
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h1
  exact LinearMap.congr_fun h1 u

theorem finrank_map (h : Retract φ π W) : finrank K (W.map (pull φ)) = finrank K W := by
  have hi : Function.Injective ((pull φ).domRestrict W) := by
    rw [injective_iff_map_eq_zero]
    intro F hF
    refine Subtype.ext (LinearMap.ext fun u => ?_)
    rw [← h.invariant F F.2]
    exact LinearMap.congr_fun hF (π u)
  rw [← LinearMap.finrank_range_of_inj hi, LinearMap.range_domRestrict]

theorem finrank_der (h : Retract φ π W) (m : ℕ) :
    finrank K (Der m (W.map (pull φ))) = finrank K (Der m W) := by
  rw [← h.der_map, (h.der m).finrank_map]

theorem isSystem (h : Retract φ π W) {e : ℕ} {f : ℕ → ℕ} (hW : IsSystem W e f) :
    IsSystem (W.map (pull φ)) e f := by
  refine ⟨?_, ?_, fun m j hj => (h.finrank_der m).trans (hW.finrank_eq m j hj), hW.eq_zero⟩
  · rw [Submodule.map_le_iff_le_comap]
    exact fun F hF => pull_mem h.linear (hW.le_form hF)
  · obtain ⟨F, hF, h0⟩ := (Submodule.ne_bot_iff _).1 hW.ne_bot
    refine (Submodule.ne_bot_iff _).2 ⟨_, ⟨F, hF, rfl⟩, fun h1 => h0 (LinearMap.ext fun u => ?_)⟩
    rw [← h.invariant F hF]
    exact LinearMap.congr_fun h1 (π u)

end Retract

/-- The variables can be indexed by any finite type. -/
theorem isLevelHilbert_of_isSystem [Finite σ] {W : Submodule K (Fun σ K)} {e : ℕ} {h : ℕ → ℕ}
    (hW : IsSystem W e h) : IsLevelHilbert K e h := by
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin σ
  refine isLevelHilbert_iff.2 ⟨n, W.map (pull (renameEquiv K f.symm).toAlgHom), ?_⟩
  refine Retract.isSystem (π := (renameEquiv K f).toAlgHom) ⟨?_, ?_, ?_, ?_⟩ hW
  · exact fun i => by simpa using isHomogeneous_X K _
  · exact fun i => by simpa using isHomogeneous_X K _
  · exact fun u => by simp [rename_rename]
  · exact fun F _ u => by simp [rename_rename]

/-- A space of forms annihilated by a space of linear forms of codimension `k` comes from forms in
`k` variables. -/
theorem exists_retract [Finite σ] {L : Submodule K (MvPolynomial σ K)} (hL : L ≤ Pol σ K 1) {k : ℕ}
    (hk : finrank K L + k = finrank K (Pol σ K 1)) {W : Submodule K (Fun σ K)}
    (hW : ∀ F ∈ W, ∀ l ∈ L, con l F = 0) :
    ∃ (φ : MvPolynomial (Fin k) K →ₐ[K] MvPolynomial σ K)
      (π : MvPolynomial σ K →ₐ[K] MvPolynomial (Fin k) K), Retract φ π W := by
  let L' : Submodule K (Pol σ K 1) := L.comap (Pol σ K 1).subtype
  have hL' : finrank K L' = finrank K L :=
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hL)
  have hq : finrank K (Pol σ K 1 ⧸ L') = k := by
    have := L'.finrank_quotient_add_finrank
    omega
  let b := finBasisOfFinrankEq K _ hq
  obtain ⟨s, hs⟩ := L'.mkQ.exists_rightInverse_of_surjective L'.range_mkQ
  have hs' : ∀ x, L'.mkQ (s x) = x := fun x => LinearMap.congr_fun hs x
  let x : σ → Pol σ K 1 := fun i => ⟨X i, isHomogeneous_X K i⟩
  let lin : (Pol σ K 1 ⧸ L') →ₗ[K] MvPolynomial (Fin k) K := b.constr K X
  let φ : MvPolynomial (Fin k) K →ₐ[K] MvPolynomial σ K := aeval fun a => (s (b a)).1
  let π : MvPolynomial σ K →ₐ[K] MvPolynomial (Fin k) K := aeval fun i => lin (L'.mkQ (x i))
  have hlin : ∀ q, lin q ∈ Pol (Fin k) K 1 := by
    intro q
    rw [b.constr_apply_fintype K]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (isHomogeneous_X K a)
  have hπ : ∀ v : Pol σ K 1, π v.1 = lin (L'.mkQ v) := by
    intro v
    have hv : v ∈ (⊤ : Submodule K (Pol σ K 1)) := trivial
    have hspan : (⊤ : Submodule K (Pol σ K 1)) = Submodule.span K (Set.range x) := by
      apply Submodule.map_injective_of_injective (Pol σ K 1).injective_subtype
      rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp]
      exact homogeneousSubmodule_one_eq_span_X
    rw [hspan] at hv
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨i, rfl⟩ := hv; exact aeval_X _ i
    | zero => simp
    | add v w _ _ hv hw => rw [Submodule.coe_add, map_add, map_add, map_add, hv, hw]
    | smul c v _ hv => rw [Submodule.coe_smul, map_smul, map_smul, map_smul, hv]
  have hφπ : ∀ v : Pol σ K 1, φ (lin (L'.mkQ v)) - v.1 ∈ L := by
    intro v
    have h1 : ∀ q, φ (lin q) = (s q).1 := by
      intro q
      have : φ.toLinearMap ∘ₗ lin = (Pol σ K 1).subtype ∘ₗ s := by
        refine b.ext fun a => ?_
        simp [lin, φ]
      exact LinearMap.congr_fun this q
    rw [h1]
    have : s (L'.mkQ v) - v ∈ L' := by
      refine (Submodule.Quotient.mk_eq_zero L').1 ?_
      change L'.mkQ (s (L'.mkQ v) - v) = 0
      rw [map_sub, hs', sub_self]
    exact this
  refine ⟨φ, π, ⟨fun a => ?_, fun i => ?_, fun u => ?_, fun F hF u => ?_⟩⟩
  · simp only [φ, aeval_X]; exact (s (b a)).2
  · simp only [π, aeval_X]; exact hlin _
  · have : π.comp φ = AlgHom.id K _ := by
      refine algHom_ext fun a => ?_
      change π (φ (X a)) = X a
      have : φ (X a) = (s (b a)).1 := aeval_X _ a
      rw [this, hπ, hs', b.constr_basis]
    exact DFunLike.congr_fun this u
  · have hle : Ideal.span (L : Set (MvPolynomial σ K)) ≤ ann (K ∙ F) := by
      refine Ideal.span_le.2 fun l hl => ?_
      intro G hG
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hG
      rw [map_smul, hW F hF l hl, smul_zero]
    have h1 : (Ideal.Quotient.mkₐ K (Ideal.span (L : Set (MvPolynomial σ K)))).comp (φ.comp π) =
        Ideal.Quotient.mkₐ K _ := by
      refine algHom_ext fun i => ?_
      refine Ideal.Quotient.eq.2 (Ideal.subset_span ?_)
      have : π (X i) = lin (L'.mkQ (x i)) := aeval_X _ i
      change φ (π (X i)) - X i ∈ L
      rw [this]
      exact hφπ (x i)
    have h2 : φ (π u) - u ∈ Ideal.span (L : Set (MvPolynomial σ K)) :=
      Ideal.Quotient.eq.1 (DFunLike.congr_fun h1 u)
    have h3 := LinearMap.congr_fun (hle h2 F (Submodule.mem_span_singleton_self F)) 1
    rw [con_apply, mul_one, map_sub] at h3
    exact sub_eq_zero.1 h3

/-- A space of forms of degree `j` annihilated by linear forms of codimension `k` has at most the
dimension of the polynomials of degree `j` in `k` variables. -/
theorem finrank_le_multichoose [Finite σ] {L : Submodule K (MvPolynomial σ K)}
    (hL : L ≤ Pol σ K 1) {k : ℕ} (hk : finrank K L + k = finrank K (Pol σ K 1))
    {W : Submodule K (Fun σ K)} (hW : ∀ F ∈ W, ∀ l ∈ L, con l F = 0) {j : ℕ}
    (hj : W ≤ Form σ K j) : finrank K W ≤ Nat.multichoose k j := by
  obtain ⟨φ, π, h⟩ := exists_retract hL hk hW
  rw [← h.finrank_map]
  have h1 := finrank_add_perp (W := W.map (pull φ)) (j := j) (by
    rw [Submodule.map_le_iff_le_comap]
    exact fun F hF => pull_mem h.linear (hj hF))
  rw [finrank_pol, Fintype.card_fin] at h1
  omega

end ZanelloLevelInterval
