import Conjectures.ZanelloLevelInterval.Restrict

/-!
# Lowering the number of variables

If no hyperplane works, coordinates adapted to the generic product show that the initial monomials
of the derivatives contain all multiples of one variable. This bounds the type, and a monomial space
in one variable less reaches the same type.
-/

namespace ZanelloLevelInterval

open MvPolynomial Module

variable {K : Type*} [Field K]

section Initial

variable {σ : Type*} [Fintype σ] [LinearOrder σ]

/-- The polynomial with the values of a functional at the monomials of degree `j` as
coefficients. -/
noncomputable def poly (j : ℕ) : Fun σ K →ₗ[K] MvPolynomial σ K :=
  ∑ m ∈ monos σ j, (monomial m : K →ₗ[K] MvPolynomial σ K) ∘ₗ
    (Module.Dual.eval K (MvPolynomial σ K) (monomial m 1))

theorem coeff_poly {j : ℕ} {F : Fun σ K} (hF : F ∈ Form σ K j) (m : σ →₀ ℕ) :
    (poly j F).coeff m = F (monomial m 1) := by
  classical
  rw [poly, LinearMap.sum_apply, coeff_sum]
  simp only [LinearMap.comp_apply, Module.Dual.eval_apply, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (hF m.degree (fun h' => h (mem_monos.2 h')) _ (isHomogeneous_monomial _ rfl)).symm

/-- `m` is the lexicographically smallest monomial at which the form `F` does not vanish. -/
def IsInitF (F : Fun σ K) (m : σ →₀ ℕ) : Prop :=
  F (monomial m 1) ≠ 0 ∧ ∀ m', F (monomial m' 1) ≠ 0 → toLex m ≤ toLex m'

theorem isInit_poly {j : ℕ} {F : Fun σ K} (hF : F ∈ Form σ K j) (m : σ →₀ ℕ) :
    IsInit (poly j F) m ↔ IsInitF F m := by
  simp only [IsInit, IsInitF, coeff_poly hF]

omit [Fintype σ] in
theorem IsInitF.degree {j : ℕ} {F : Fun σ K} (hF : F ∈ Form σ K j) {m : σ →₀ ℕ}
    (h : IsInitF F m) : m.degree = j := by
  by_contra h0
  exact h.1 (hF _ h0 _ (isHomogeneous_monomial _ rfl))

open Classical in
/-- The initial monomials of the members of a space of forms of degree `j`. -/
noncomputable def inits (j : ℕ) (W : Submodule K (Fun σ K)) : Finset (σ →₀ ℕ) :=
  (monos σ j).filter fun m => ∃ F ∈ W, IsInitF F m

theorem mem_inits {j : ℕ} {W : Submodule K (Fun σ K)} (hW : W ≤ Form σ K j) {m : σ →₀ ℕ} :
    m ∈ inits j W ↔ ∃ F ∈ W, IsInitF F m := by
  classical
  rw [inits, Finset.mem_filter, and_iff_right_of_imp]
  rintro ⟨F, hF, h⟩
  exact mem_monos.2 (h.degree (hW hF))

theorem card_inits {j : ℕ} {W : Submodule K (Fun σ K)} (hW : W ≤ Form σ K j) :
    (inits j W).card = finrank K W := by
  have hfin := finite_of_le_form hW
  have hi : Function.Injective ((poly j).domRestrict W) := by
    rw [injective_iff_map_eq_zero]
    intro F hF
    refine Subtype.ext (form_ext (hW F.2) fun d _ => ?_)
    rw [← coeff_poly (hW F.2)]
    change (((poly j).domRestrict W) F).coeff d = 0
    rw [hF]
    rfl
  have h1 : finrank K (W.map (poly j)) = finrank K W := by
    rw [← LinearMap.finrank_range_of_inj hi, LinearMap.range_domRestrict]
  rw [← h1]
  apply le_antisymm
  · refine card_le_finrank_of_isInit _ fun m hm => ?_
    obtain ⟨F, hF, h⟩ := (mem_inits hW).1 hm
    exact ⟨_, ⟨F, hF, rfl⟩, (isInit_poly (hW hF) m).2 h⟩
  · refine finrank_le_of_isInit _ ?_
    rintro _ ⟨F, hF, rfl⟩ m hm
    exact (mem_inits hW).2 ⟨F, hF, (isInit_poly (hW hF) m).1 hm⟩

/-- Quadratic divisors of initial monomials of cubics are initial monomials of the derivatives. -/
theorem sub_mem_inits {W : Submodule K (Fun σ K)} (hW : W ≤ Form σ K 3) {m : σ →₀ ℕ}
    (hm : m ∈ inits 3 W) {i : σ} (hi : m i ≠ 0) : m - Finsupp.single i 1 ∈ inits 2 (Der 1 W) := by
  obtain ⟨F, hF, h1, h2⟩ := (mem_inits hW).1 hm
  refine (mem_inits (der_le_form hW (rfl : 1 + 2 = 3))).2
    ⟨_, con_mem_der (isHomogeneous_X K i) hF, ?_, fun m' hm' => ?_⟩
  · rw [con_apply, X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (single_le hi)]
    exact h1
  · rw [con_apply, X, monomial_mul_monomial, one_mul] at hm'
    have h3 := h2 _ hm'
    rw [← add_tsub_cancel_of_le (single_le hi), toLex_add, toLex_add] at h3
    exact le_of_add_le_add_left h3

open Finset in
/-- The type is bounded by the derivatives and the cubics built from the initial monomials without
the variable `y`. -/
theorem type_le {W : Submodule K (Fun σ K)} {a t : ℕ} (h : Full W a t) (y : σ)
    (hy : ∀ x, Finsupp.single y 1 + Finsupp.single x 1 ∈ inits 2 (Der 1 W)) :
    ∃ E : Finset (σ →₀ ℕ), (∀ m ∈ E, m.degree = 2) ∧ E.card + Fintype.card σ ≤ a ∧
      t ≤ a + (cubics E).card := by
  classical
  have hA := der_le_form h.le_form (rfl : 1 + 2 = 3)
  have h3 := card_inits h.le_form
  have h4 := card_inits hA
  rw [h.finrank_eq] at h3
  rw [h.der_eq] at h4
  refine ⟨(inits 2 (Der 1 W)).filter fun m => m y = 0, fun m hm => ?_, ?_, ?_⟩
  · exact mem_monos.1 (mem_filter.1 (mem_filter.1 hm).1).1
  · rw [← h4, ← card_filter_add_card_filter_not (s := inits 2 (Der 1 W)) (fun m => m y = 0)]
    refine Nat.add_le_add_left ?_ _
    rw [← card_univ]
    refine card_le_card_of_injOn (fun x => Finsupp.single y 1 + Finsupp.single x 1) ?_ ?_
    · intro x _
      refine mem_coe.2 (mem_filter.2 ⟨hy x, ?_⟩)
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · exact fun x _ x' _ h => Finsupp.single_left_injective one_ne_zero (add_left_cancel h)
  · rw [← h3, ← card_filter_add_card_filter_not (s := inits 3 W) (fun m => m y = 0), add_comm]
    refine Nat.add_le_add ?_ (card_le_card fun m hm => ?_)
    · rw [← h4]
      refine card_le_card_of_injOn (fun m => m - Finsupp.single y 1) ?_ ?_
      · intro m hm
        obtain ⟨hm, h0⟩ := mem_filter.1 hm
        exact sub_mem_inits h.le_form hm h0
      · intro m hm m' hm' h5
        rw [← tsub_add_cancel_of_le (single_le (mem_filter.1 hm).2),
          ← tsub_add_cancel_of_le (single_le (mem_filter.1 hm').2)]
        exact congrArg (· + Finsupp.single y 1) h5
    · obtain ⟨hm, h0⟩ := mem_filter.1 hm
      refine mem_filter.2 ⟨(mem_filter.1 hm).1, fun i hi => mem_filter.2
        ⟨sub_mem_inits h.le_form hm hi, ?_⟩⟩
      rw [Finsupp.tsub_apply, h0, Nat.zero_sub]

end Initial

section Coordinates

variable {N : ℕ}

theorem exists_basis_pair {v w : Fin (N + 2) → K} (h : LinearIndependent K ![v, w]) :
    ∃ b : Basis (Fin (N + 2)) K (Fin (N + 2) → K), b 0 = v ∧ b 1 = w := by
  have key : ∀ k, k ≤ N → ∃ f : Fin (k + 2) → Fin (N + 2) → K,
      LinearIndependent K f ∧ f 0 = v ∧ f 1 = w := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨![v, w], h, rfl, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨f, hf, h0, h1⟩ := ih (by omega)
      obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hf (by
        rw [finrank_fin_fun]; omega)
      refine ⟨Fin.snoc f x, hx, ?_, ?_⟩
      · rw [← h0]; exact Fin.snoc_castSucc (α := fun _ => Fin (N + 2) → K) x f 0
      · rw [← h1]; exact Fin.snoc_castSucc (α := fun _ => Fin (N + 2) → K) x f 1
  obtain ⟨f, hf, h0, h1⟩ := key N le_rfl
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hf (by simp), ?_, ?_⟩
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank, h0]
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank, h1]

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

theorem pull_pol2 {φ : MvPolynomial τ K →ₐ[K] MvPolynomial σ K} (hφ : ∀ i, φ (X i) ∈ Pol σ K 1)
    (v w : σ → K) :
    pull φ (pol2 v w) = pol2 (fun i => eval v (φ (X i))) (fun i => eval w (φ (X i))) := by
  refine quad_ext (pull_mem hφ (pol2_mem v w)) (pol2_mem _ _) fun i j => ?_
  rw [pull_apply, map_mul, pol2_mul v w (hφ i) (hφ j), pol2_X]

/-- Coordinates in which a given basis consists of the coordinate points. -/
theorem exists_coordinates [DecidableEq σ] (b : Basis σ K (σ → K)) :
    ∃ φ π : MvPolynomial σ K →ₐ[K] MvPolynomial σ K, (∀ W, Retract φ π W) ∧
      (∀ u, φ (π u) = u) ∧ ∀ u i, eval u (φ (X i)) = b.repr u i := by
  let φ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
    aeval fun i => ∑ j, b.repr (Pi.single j 1) i • X j
  let π : MvPolynomial σ K →ₐ[K] MvPolynomial σ K := aeval fun j => ∑ i, b i j • X i
  have hφX : ∀ i, φ (X i) = ∑ j, b.repr (Pi.single j 1) i • X j := fun i => aeval_X _ i
  have hπX : ∀ j, π (X j) = ∑ i, b i j • X i := fun i => aeval_X _ i
  have hev : ∀ u i, eval u (φ (X i)) = b.repr u i := by
    intro u i
    rw [hφX, map_sum]
    have h1 : b.repr u i = b.repr (∑ j, u j • Pi.single j 1) i := by
      rw [← pi_eq_sum_univ' u]
    rw [h1, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eval, eval_X, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  have hπφ : ∀ u, π (φ u) = u := by
    intro u
    have : π.comp φ = AlgHom.id K _ := by
      refine algHom_ext fun i => ?_
      change π (φ (X i)) = X i
      rw [hφX, map_sum]
      simp only [map_smul, hπX, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul]
      have h1 : ∀ l, ∑ j, b.repr (Pi.single j 1) i * b l j = if l = i then 1 else 0 := by
        intro l
        have h2 := hev (b l) i
        rw [hφX, map_sum, b.repr_self, Finsupp.single_apply] at h2
        rw [← h2]
        exact Finset.sum_congr rfl fun j _ => by rw [smul_eval, eval_X]
      simp only [h1, ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)]
    exact DFunLike.congr_fun this u
  have hφπ : ∀ u, φ (π u) = u := by
    intro u
    have : φ.comp π = AlgHom.id K _ := by
      refine algHom_ext fun j => ?_
      change φ (π (X j)) = X j
      rw [hπX, map_sum]
      simp only [map_smul, hφX, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul]
      have h1 : ∀ l, ∑ i, b i j * b.repr (Pi.single l 1) i = if l = j then 1 else 0 := by
        intro l
        have h2 := congrFun (b.sum_repr (Pi.single l (1 : K))) j
        rw [Finset.sum_apply, Pi.single_apply] at h2
        simp only [eq_comm (a := l)]
        rw [← h2]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Pi.smul_apply, smul_eq_mul, mul_comm]
      simp only [h1, ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j)]
    exact DFunLike.congr_fun this u
  refine ⟨φ, π, fun W => ⟨fun i => ?_, fun i => ?_, hπφ, fun F _ u => by rw [hφπ]⟩, hφπ, hev⟩
  · rw [hφX]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (isHomogeneous_X K j)
  · rw [hπX]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (isHomogeneous_X K j)

omit [Fintype σ] in
theorem Full.change {W : Submodule K (Fun σ K)} {a t : ℕ} (h : Full W a t)
    {φ π : MvPolynomial σ K →ₐ[K] MvPolynomial σ K} (hr : Retract φ π W)
    (hφ : ∀ u, φ (π u) = u) : Full (W.map (pull φ)) a t := by
  refine ⟨?_, hr.finrank_map.trans h.finrank_eq, (hr.finrank_der 1).trans h.der_eq, ?_⟩
  · rw [Submodule.map_le_iff_le_comap]
    exact fun F hF => pull_mem hr.linear (h.le_form hF)
  · intro l hl h0
    have h1 : φ l = 0 := by
      refine h.radical _ (map_mem_pol hr.linear hl) fun F hF => ?_
      have h2 := h0 _ ⟨F, hF, rfl⟩
      rw [← pull_con] at h2
      refine LinearMap.ext fun u => ?_
      have h3 := LinearMap.congr_fun h2 (π u)
      rwa [pull_apply, hφ] at h3
    rw [← hr.left_inv l, h1, map_zero]

end Coordinates

/-- The initial monomials forced by the generic product in adapted coordinates. -/
theorem mem_inits_of_product {N : ℕ} (h2 : (2 : K) ≠ 0) {A : Submodule K (Fun (Fin (N + 2)) K)}
    (hA : A ≤ Form (Fin (N + 2)) K 2) (h01 : pol2 (pnt 0) (pnt 1) ∈ A)
    (h : ∀ v', ∃ w', pol2 v' (pnt 1) - pol2 (pnt 0) w' ∈ A) (x : Fin (N + 2)) :
    Finsupp.single 1 1 + Finsupp.single x 1 ∈ inits 2 A := by
  have hmon : ∀ (G : Fun (Fin (N + 2)) K) (i j : Fin (N + 2)),
      G (monomial (Finsupp.single i 1 + Finsupp.single j 1) 1) = G (X i * X j) := by
    intro G i j
    rw [X, X, monomial_mul_monomial, one_mul]
  have h10 : (1 : Fin (N + 2)) ≠ 0 := one_ne_zero
  rw [mem_inits hA]
  by_cases hx : x = 0
  · subst hx
    refine ⟨_, h01, ?_, fun m' hm' => ?_⟩
    · rw [hmon, pol2_X]
      simp [pnt]
    · have hd : m'.degree = 2 := by
        by_contra h0
        exact hm' (pol2_mem _ _ _ h0 _ (isHomogeneous_monomial _ rfl))
      obtain ⟨i, hi⟩ := exists_ne_zero_of_degree (m := m') (by omega)
      obtain ⟨j, rfl⟩ := exists_eq_of_degree_two hd hi
      rw [hmon, pol2_X] at hm'
      simp only [pnt, Pi.single_apply] at hm'
      have h3 : i = 0 ∧ j = 1 ∨ j = 0 ∧ i = 1 := by
        by_contra! h3
        refine hm' ?_
        split_ifs <;> simp_all
      rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (congrArg toLex (add_comm _ _)).le
      · exact le_rfl
  · obtain ⟨w', hw'⟩ := h (pnt x)
    refine ⟨_, hw', ?_, fun m' hm' => ?_⟩
    · rw [hmon, LinearMap.sub_apply, pol2_X, pol2_X]
      by_cases hx1 : x = 1
      · subst hx1
        simp only [pnt, Pi.single_eq_same, Pi.single_eq_of_ne h10]
        simpa [one_add_one_eq_two] using h2
      · simp [pnt, hx, hx1, Ne.symm hx1]
    · have hd : m'.degree = 2 := by
        by_contra h0
        exact hm' (hA hw' _ h0 _ (isHomogeneous_monomial _ rfl))
      by_cases hm0 : m' 0 = 0
      · obtain ⟨i, hi⟩ := exists_ne_zero_of_degree (m := m') (by omega)
        obtain ⟨j, rfl⟩ := exists_eq_of_degree_two hd hi
        have hi0 : i ≠ 0 := by
          rintro rfl
          rw [Finsupp.add_apply, Finsupp.single_eq_same] at hm0
          omega
        have hj0 : j ≠ 0 := by
          rintro rfl
          rw [Finsupp.add_apply, Finsupp.single_eq_same] at hm0
          omega
        rw [hmon, LinearMap.sub_apply, pol2_X, pol2_X] at hm'
        simp only [pnt, Pi.single_apply, hi0, hj0, ite_false, zero_mul, add_zero, sub_zero] at hm'
        have h3 : i = x ∧ j = 1 ∨ j = x ∧ i = 1 := by
          by_contra! h3
          refine hm' ?_
          split_ifs <;> simp_all
        rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (congrArg toLex (add_comm _ _)).le
        · exact le_rfl
      · refine le_of_lt (Finsupp.Lex.lt_iff.2 ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), ?_⟩)
        change (Finsupp.single 1 1 + Finsupp.single x 1 : Fin (N + 2) →₀ ℕ) 0 < m' 0
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h10.symm,
          Finsupp.single_eq_of_ne (Ne.symm hx)]
        omega

/-- **The alternative for a hyperplane restriction.** -/
theorem restrict_or_bound [Infinite K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    {W : Submodule K (Fun (Fin (n + 1)) K)} {a t : ℕ} (h : Full W a t)
    (ha : a < Nat.multichoose (n + 1) 2) :
    (∃ a' ≤ a, ∃ W' : Submodule K (Fun (Fin n) K), Full W' a' t) ∨
      ∃ E : Finset (Fin (n + 1) →₀ ℕ), (∀ m ∈ E, m.degree = 2) ∧ E.card + (n + 1) ≤ a ∧
        t ≤ a + (cubics E).card := by
  classical
  refine (restrict_or_dvd h2 h).imp_right fun h3 => ?_
  have hA := der_le_form h.le_form (rfl : 1 + 2 = 3)
  obtain ⟨q, hq, hq0⟩ : ∃ q ∈ perp 2 (Der 1 W), q ≠ 0 := by
    have h4 := finrank_add_perp hA
    rw [finrank_pol, h.der_eq, Fintype.card_fin] at h4
    refine (Submodule.ne_bot_iff _).1 fun h0 => ?_
    rw [h0, finrank_bot] at h4
    omega
  obtain ⟨v, w, hli, hvw, hall⟩ := exists_generic_product h2 hq hq0 h3
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := by
    have h4 := hli.fintype_card_le_finrank
    rw [finrank_fin_fun, Fintype.card_fin] at h4
    exact ⟨n - 1, by omega⟩
  obtain ⟨b, hb0, hb1⟩ := exists_basis_pair hli
  obtain ⟨φ, π, hr, hφπ, hev⟩ := exists_coordinates b
  have h5 := h.change (hr W) hφπ
  have hder : Der 1 (W.map (pull φ)) = (Der 1 W).map (pull φ) := ((hr W).der_map 1).symm
  have hv0 : (fun i => eval v (φ (X i))) = pnt 0 := by
    funext i
    rw [hev, ← hb0, b.repr_self, Finsupp.single_apply, pnt, Pi.single_apply]
    simp only [eq_comm]
  have hw1 : (fun i => eval w (φ (X i))) = pnt 1 := by
    funext i
    rw [hev, ← hb1, b.repr_self, Finsupp.single_apply, pnt, Pi.single_apply]
    simp only [eq_comm]
  have hA' := der_le_form h5.le_form (rfl : 1 + 2 = 3)
  obtain ⟨E, h6, h7, h8⟩ := type_le h5 1 (mem_inits_of_product h2 hA' (by
      rw [hder, ← hv0, ← hw1, ← pull_pol2 (hr W).linear]
      exact ⟨_, hvw, rfl⟩) fun v' => by
    obtain ⟨w', hw'⟩ := hall (∑ i, v' i • b i)
    refine ⟨fun i => eval w' (φ (X i)), ?_⟩
    have h9 : (fun i => eval (∑ i, v' i • b i) (φ (X i))) = v' := by
      funext i
      rw [hev, b.repr_sum_self]
    have h10 : pol2 v' (pnt 1) - pol2 (pnt 0) (fun i => eval w' (φ (X i))) =
        pull φ (pol2 (∑ i, v' i • b i) w - pol2 v w') := by
      rw [map_sub, pull_pol2 (hr W).linear, pull_pol2 (hr W).linear, h9, hv0, hw1]
    rw [hder, h10]
    exact ⟨_, hw', rfl⟩)
  rw [Fintype.card_fin] at h7
  exact ⟨E, h6, h7, h8⟩

end ZanelloLevelInterval
