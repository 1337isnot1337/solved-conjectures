import Conjectures.ZanelloLevelInterval.Construct

/-!
# Adding a variable

The cube of a new variable is added to one member of a space of cubics. This raises the number of
variables by one and the number of derivatives by at most one. The cube may also be adjoined as a
new member, without further derivatives.
-/

namespace ZanelloLevelInterval

open MvPolynomial Module

variable {K : Type*} [Field K] {n : ℕ}

/-- Setting the last variable to zero. -/
noncomputable def drop (K : Type*) [Field K] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (Fin.lastCases 0 X)

/-- The last coordinate point. -/
def lastPt (K : Type*) [Field K] (n : ℕ) : Fin (n + 1) → K := Pi.single (Fin.last n) 1

theorem drop_last : drop K n (X (Fin.last n)) = 0 := by
  rw [drop, aeval_X, Fin.lastCases_last]

theorem drop_castSucc (i : Fin n) : drop K n (X i.castSucc) = X i := by
  rw [drop, aeval_X, Fin.lastCases_castSucc]

theorem drop_linear (i : Fin (n + 1)) : drop K n (X i) ∈ Pol (Fin n) K 1 := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [drop_last]; exact zero_mem _
  · rw [drop_castSucc]; exact isHomogeneous_X K i

theorem drop_rename (g : MvPolynomial (Fin n) K) : drop K n (rename Fin.castSucc g) = g := by
  have : (drop K n).comp (rename Fin.castSucc) = AlgHom.id K _ := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, rename_X, drop_castSucc, AlgHom.id_apply]
  exact DFunLike.congr_fun this g

theorem eval_last_X : eval (lastPt K n) (X (Fin.last n)) = 1 := by
  rw [eval_X, lastPt, Pi.single_eq_same]

theorem eval_last_rename {j : ℕ} (hj : j ≠ 0) {g : MvPolynomial (Fin n) K}
    (hg : g ∈ Pol (Fin n) K j) : eval (lastPt K n) (rename Fin.castSucc g) = 0 := by
  rw [eval_rename]
  have : lastPt K n ∘ Fin.castSucc = 0 := by
    funext i
    exact Pi.single_eq_of_ne (Fin.castSucc_ne_last i) _
  rw [this]
  have h1 := constantCoeff_eq (R := K) (σ := Fin n)
  have h2 : eval (0 : Fin n → K) g = constantCoeff g := by
    rw [← eval_zero]
  rw [h2, h1]
  change g.coeff 0 = 0
  exact IsHomogeneous.coeff_eq_zero hg (by simpa using hj.symm)

theorem linear_decomp {l : MvPolynomial (Fin (n + 1)) K} (hl : l ∈ Pol (Fin (n + 1)) K 1) :
    l = rename Fin.castSucc (drop K n l) + eval (lastPt K n) l • X (Fin.last n) := by
  have h : Pol (Fin (n + 1)) K 1 ≤ LinearMap.ker (LinearMap.id -
      ((rename Fin.castSucc).toLinearMap ∘ₗ (drop K n).toLinearMap +
        (aeval (lastPt K n)).toLinearMap.smulRight (X (Fin.last n))) :
          MvPolynomial (Fin (n + 1)) K →ₗ[K] MvPolynomial (Fin (n + 1)) K) := by
    rw [Pol, homogeneousSubmodule_one_eq_span_X, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    change X i = rename Fin.castSucc (drop K n (X i)) + aeval (lastPt K n) (X i) • X (Fin.last n)
    rw [aeval_X]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [drop_last, map_zero, zero_add, lastPt, Pi.single_eq_same, one_smul]
    · rw [drop_castSucc, rename_X, lastPt, Pi.single_eq_of_ne (Fin.castSucc_ne_last i), zero_smul,
        add_zero]
  have h1 := h hl
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h1
  exact h1

/-- The map that adds multiples of the new cube. -/
noncomputable def lift (c : Fun (Fin n) K →ₗ[K] K) : Fun (Fin n) K →ₗ[K] Fun (Fin (n + 1)) K :=
  pull (drop K n) + c.smulRight (pt 3 (lastPt K n))

theorem lift_apply (c : Fun (Fin n) K →ₗ[K] K) (F : Fun (Fin n) K) :
    lift c F = pull (drop K n) F + c F • pt 3 (lastPt K n) := rfl

theorem lift_rename (c : Fun (Fin n) K →ₗ[K] K) (F : Fun (Fin n) K) {g : MvPolynomial (Fin n) K}
    (hg : g ∈ Pol (Fin n) K 3) : lift c F (rename Fin.castSucc g) = F g := by
  have h : (rename Fin.castSucc g) ∈ Pol (Fin (n + 1)) K 3 := IsHomogeneous.rename_isHomogeneous hg
  rw [lift_apply, LinearMap.add_apply, LinearMap.smul_apply, pull_apply, drop_rename,
    pt_apply _ h, eval_last_rename three_ne_zero hg, smul_zero, add_zero]

theorem con_lift (c : Fun (Fin n) K →ₗ[K] K) (F : Fun (Fin n) K)
    {l : MvPolynomial (Fin (n + 1)) K} (hl : l ∈ Pol (Fin (n + 1)) K 1) :
    con l (lift c F) = pull (drop K n) (con (drop K n l) F) +
      (c F * eval (lastPt K n) l) • pt 2 (lastPt K n) := by
  rw [lift_apply, map_add, map_smul, con_pt (m := 1) (j := 2) _ hl, pull_con, smul_smul]

theorem finrank_sup_singleton_le {V : Type*} [AddCommGroup V] [Module K V] (A : Submodule K V)
    [FiniteDimensional K A] (x : V) : finrank K ↥(A ⊔ K ∙ x) ≤ finrank K A + 1 := by
  by_cases hx : x ∈ A
  · rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hx)]
    exact Nat.le_succ _
  · exact (finrank_sup_singleton hx).le

/-- **Adding a variable.** -/
theorem Full.add_var {W : Submodule K (Fun (Fin n) K)} {a t : ℕ} (h : Full W a t) (ht : 0 < t) :
    ∃ a' ≤ a + 1, (∃ W₁ : Submodule K (Fun (Fin (n + 1)) K), Full W₁ a' t) ∧
      ∃ W₂ : Submodule K (Fun (Fin (n + 1)) K), Full W₂ a' (t + 1) := by
  have hfin := finite_of_le_form h.le_form
  have hA := der_le_form h.le_form (rfl : 1 + 2 = 3)
  have hfinA := finite_of_le_form hA
  obtain ⟨F₀, hF₀, hne⟩ : ∃ F ∈ W, F ≠ 0 := by
    refine (Submodule.ne_bot_iff _).1 fun h0 => ?_
    have := h.finrank_eq
    rw [h0, finrank_bot] at this
    omega
  obtain ⟨c, hc⟩ : ∃ c : Fun (Fin n) K →ₗ[K] K, c F₀ ≠ 0 := by
    by_contra! h0
    exact hne ((Module.forall_dual_apply_eq_zero_iff K F₀).1 h0)
  let e := lastPt K n
  let x : MvPolynomial (Fin (n + 1)) K := X (Fin.last n)
  have hx : x ∈ Pol (Fin (n + 1)) K 1 := isHomogeneous_X K _
  have hzero : ∀ F ∈ W, (∀ g ∈ Pol (Fin n) K 3, lift c F (rename Fin.castSucc g) = 0) → F = 0 :=
    fun F hF h0 => form_eq_zero (h.le_form hF) fun g hg => by rw [← lift_rename c F hg, h0 g hg]
  have hform : W.map (lift c) ≤ Form (Fin (n + 1)) K 3 := by
    rintro _ ⟨F, hF, rfl⟩
    exact Submodule.add_mem _ (pull_mem drop_linear (h.le_form hF))
      (Submodule.smul_mem _ _ (pt_mem 3 _))
  have hrank : finrank K (W.map (lift c)) = t := by
    have hi : Function.Injective ((lift c).domRestrict W) := by
      rw [injective_iff_map_eq_zero]
      intro F hF
      refine Subtype.ext (hzero F F.2 fun g _ => ?_)
      have : lift c F.1 = 0 := hF
      rw [this, LinearMap.zero_apply]
    rw [← h.finrank_eq, ← LinearMap.finrank_range_of_inj hi, LinearMap.range_domRestrict]
  have hpt : pt 2 e ∈ Der 1 (W.map (lift c)) := by
    have h1 := con_mem_der hx (Submodule.mem_map_of_mem hF₀ : lift c F₀ ∈ W.map (lift c))
    rw [con_lift c F₀ hx, drop_last, map_zero, LinearMap.zero_apply, map_zero, zero_add,
      eval_last_X, mul_one] at h1
    exact (Submodule.smul_mem_iff _ hc).1 h1
  have hder : Der 1 (W.map (lift c)) ≤ (Der 1 W).map (pull (drop K n)) ⊔ K ∙ pt 2 e := by
    refine der_le.2 fun l hl _ hG => ?_
    obtain ⟨F, hF, rfl⟩ := hG
    rw [con_lift c F hl]
    exact Submodule.add_mem_sup ⟨_, con_mem_der (map_mem_pol drop_linear hl) hF, rfl⟩
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hrad : ∀ l ∈ Pol (Fin (n + 1)) K 1, (∀ G ∈ W.map (lift c), con l G = 0) → l = 0 := by
    intro l hl h0
    have h1 : eval e l = 0 := by
      have h2 := LinearMap.congr_fun (h0 _ ⟨F₀, hF₀, rfl⟩) (x * x)
      rw [con_lift c F₀ hl, LinearMap.add_apply, pull_apply, map_mul, drop_last, zero_mul,
        map_zero, zero_add, LinearMap.smul_apply, pt_apply _ (IsHomogeneous.mul hx hx), map_mul,
        eval_last_X, mul_one, smul_eq_mul, mul_one, LinearMap.zero_apply] at h2
      exact (mul_eq_zero.1 h2).resolve_left hc
    have h2 : drop K n l = 0 := by
      refine h.radical _ (map_mem_pol drop_linear hl) fun F hF => ?_
      have h3 := h0 _ ⟨F, hF, rfl⟩
      rw [con_lift c F hl, h1, mul_zero, zero_smul, add_zero] at h3
      refine LinearMap.ext fun u => ?_
      have h4 := LinearMap.congr_fun h3 (rename Fin.castSucc u)
      rwa [pull_apply, drop_rename] at h4
    rw [linear_decomp hl, h1, h2, map_zero, zero_smul, add_zero]
  have hnot : pt 3 e ∉ W.map (lift c) := by
    rintro ⟨F, hF, hFe⟩
    have h1 : F = 0 := hzero F hF fun g hg => by
      rw [hFe, pt_apply _ (IsHomogeneous.rename_isHomogeneous hg),
        eval_last_rename three_ne_zero hg]
    rw [h1, map_zero] at hFe
    have h2 := LinearMap.congr_fun hFe (x * x * x)
    rw [LinearMap.zero_apply, pt_apply _ (IsHomogeneous.mul (IsHomogeneous.mul hx hx) hx),
      map_mul, map_mul, eval_last_X, mul_one, mul_one] at h2
    exact zero_ne_one h2
  refine ⟨finrank K (Der 1 (W.map (lift c))), ?_, ⟨_, hform, hrank, rfl, hrad⟩,
    W.map (lift c) ⊔ K ∙ pt 3 e, ?_, ?_, ?_, ?_⟩
  · refine (Submodule.finrank_mono hder).trans ((finrank_sup_singleton_le _ _).trans
      (Nat.add_le_add_right ?_ 1))
    exact (Submodule.finrank_map_le _ _).trans h.der_eq.le
  · exact sup_le hform ((Submodule.span_singleton_le_iff_mem _ _).2 (pt_mem 3 _))
  · rw [finrank_sup_singleton hnot, hrank]
  · refine congrArg (fun A : Submodule K (Fun (Fin (n + 1)) K) => finrank K A)
      (le_antisymm (der_le.2 fun l hl F hF => ?_) (der_le.2 fun l hl F hF =>
        con_mem_der hl (Submodule.mem_sup_left hF)))
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 hF
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hF₂
    rw [map_add, map_smul, con_pt (m := 1) (j := 2) _ hl]
    exact Submodule.add_mem _ (con_mem_der hl hF₁)
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hpt))
  · exact fun l hl h0 => hrad l hl fun F hF => h0 F (Submodule.mem_sup_left hF)

theorem Full.add_vars {W : Submodule K (Fun (Fin n) K)} {a t : ℕ} (h : Full W a t) (ht : 0 < t)
    (z : ℕ) : ∀ q ≤ z, ∃ a' ≤ a + z, ∃ W' : Submodule K (Fun (Fin (n + z)) K),
      Full W' a' (t + q) := by
  induction z with
  | zero => exact fun q hq => ⟨a, le_rfl, W, by rwa [Nat.le_zero.1 hq]⟩
  | succ z ih =>
    intro q hq
    rcases Nat.lt_or_ge q (z + 1) with hq | hq
    · obtain ⟨a', h1, W', hW'⟩ := ih q (by omega)
      obtain ⟨a₂, h2, ⟨W₁, hW₁⟩, -⟩ := hW'.add_var (by omega)
      exact ⟨a₂, by omega, W₁, hW₁⟩
    · obtain ⟨a', h1, W', hW'⟩ := ih z le_rfl
      obtain ⟨a₂, h2, -, W₂, hW₂⟩ := hW'.add_var (by omega)
      obtain rfl : q = z + 1 := by omega
      exact ⟨a₂, by omega, W₂, hW₂⟩

end ZanelloLevelInterval
