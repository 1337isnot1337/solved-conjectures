import Conjectures.PeriodicDecompositionAbelianGroups.Plane
import Conjectures.PeriodicDecompositionAbelianGroups.ThreeSteps
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Examples and remarks

The examples of Remark 1 and of Section 4 of the written proof, and Remark 3 on one-parameter groups.
-/

open Filter Topology Set
open scoped BoundedContinuousFunction

namespace PeriodicDecompositionAbelianGroups

section OpenCopies

variable {B D : Type*} [AddCommGroup B] [TopologicalSpace B] [AddCommGroup D] [TopologicalSpace D]
  [DiscreteTopology D]

lemma isOpenEmbedding_inl : IsOpenEmbedding (AddMonoidHom.inl B D) := by
  refine .of_continuous_injective_isOpenMap (Continuous.prodMk continuous_id continuous_const)
    (fun x y h => congrArg Prod.fst h) fun O hO => ?_
  have : AddMonoidHom.inl B D '' O = O ×ˢ {0} := by
    ext ⟨x, d⟩
    constructor
    · rintro ⟨y, hy, h⟩
      cases h; exact ⟨hy, rfl⟩
    · rintro ⟨hx, hd⟩
      exact ⟨x, hx, Prod.ext rfl (show (0 : D) = d from (show d = 0 from hd).symm)⟩
  rw [this]; exact hO.prod (isOpen_discrete _)

lemma isOpenEmbedding_padicInt (p : ℕ) [Fact p.Prime] :
    IsOpenEmbedding (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]).toAddMonoidHom := by
  refine IsOpen.isOpenEmbedding_subtypeVal ?_
  have : {x : ℚ_[p] | ‖x‖ ≤ 1} = Metric.closedBall 0 1 := by ext x; simp
  show IsOpen {x : ℚ_[p] | ‖x‖ ≤ 1}
  rw [this]; exact IsUltrametricDist.isOpen_closedBall 0 one_ne_zero

omit [DiscreteTopology D] in
/-- The range of an open embedding is an open copy. -/
lemma exists_range_copy {φ : B →+ D} (hφ : IsOpenEmbedding φ) :
    ∃ U : AddSubgroup D, IsOpen (U : Set D) ∧ Nonempty (U ≃ₜ+ B) ∧ ∀ x, x ∈ U ↔ ∃ y, φ y = x := by
  refine ⟨φ.range, hφ.isOpen_range, ⟨ContinuousAddEquiv.symm
    { AddMonoidHom.ofInjective hφ.injective with
      continuous_toFun := hφ.continuous.subtype_mk _
      continuous_invFun := ?_ }⟩, fun x => Iff.rfl⟩
  refine hφ.isEmbedding.continuous_iff.2 ?_
  have : φ ∘ (AddMonoidHom.ofInjective hφ.injective).symm = Subtype.val := by
    funext x
    exact congrArg Subtype.val ((AddMonoidHom.ofInjective hφ.injective).apply_symm_apply x)
  show Continuous (φ ∘ (AddMonoidHom.ofInjective hφ.injective).symm)
  rw [this]; exact continuous_subtype_val

end OpenCopies

section Two

variable (D : Type*) [AddCommGroup D] [TopologicalSpace D] [DiscreteTopology D]

/-- `ℝ × D` with `D` discrete has the property for two translations. -/
theorem real_prod_two : DecompositionProperty 2 (ℝ × D) :=
  theorem2.2 (Or.inr (Or.inr (Or.inl (hasOpenCopy_iff.2 ⟨_, isOpenEmbedding_inl⟩))))

/-- `𝕋 × D` with `D` discrete has the property for two translations. -/
theorem circle_prod_two : DecompositionProperty 2 (UnitAddCircle × D) :=
  theorem2.2 (Or.inr (Or.inr (Or.inr (Or.inl (hasOpenCopy_iff.2 ⟨_, isOpenEmbedding_inl⟩)))))

/-- `ℤ_p × D` with `D` discrete has the property for two translations. -/
theorem padicInt_prod_two (p : ℕ) [hp : Fact p.Prime] : DecompositionProperty 2 (ℤ_[p] × D) :=
  theorem2.2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, hasOpenCopy_iff.2 ⟨_, isOpenEmbedding_inl⟩⟩))))

/-- `ℚ_p × D` with `D` discrete has the property for two translations. -/
theorem padic_prod_two (p : ℕ) [hp : Fact p.Prime] : DecompositionProperty 2 (ℚ_[p] × D) :=
  theorem2.2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, hasOpenCopy_iff.2
    ⟨(AddMonoidHom.inl ℚ_[p] D).comp (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]).toAddMonoidHom,
      isOpenEmbedding_inl.comp (isOpenEmbedding_padicInt p)⟩⟩))))

/-- `ℝ × ℤ` has the property for two translations and not for three. -/
theorem real_int : DecompositionProperty 2 (ℝ × ℤ) ∧ ¬ DecompositionProperty 3 (ℝ × ℤ) :=
  ⟨real_prod_two ℤ, proposition14⟩

/-- `𝕋 × ℤ²` has the property for two translations and not for three. -/
theorem circle_int_int : DecompositionProperty 2 (UnitAddCircle × ℤ × ℤ) ∧
    ¬ DecompositionProperty 3 (UnitAddCircle × ℤ × ℤ) :=
  ⟨circle_prod_two (ℤ × ℤ), proposition13_circle⟩

/-- `ℤ_p × ℤ²` has the property for two translations and not for three. -/
theorem padicInt_int_int (p : ℕ) [Fact p.Prime] : DecompositionProperty 2 (ℤ_[p] × ℤ × ℤ) ∧
    ¬ DecompositionProperty 3 (ℤ_[p] × ℤ × ℤ) :=
  ⟨padicInt_prod_two (ℤ × ℤ) p, proposition13_padic p⟩

end Two

section All

/-- Compact groups have the decomposition property. -/
theorem compact_all {A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [T2Space A] [CompactSpace A] (n : ℕ) : DecompositionProperty n A :=
  decompositionProperty_of_cond (Or.inl fun _ => isClosed_closure.isCompact) n

/-- Discrete groups have the decomposition property. -/
theorem discrete_all {A : Type*} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] (n : ℕ) :
    DecompositionProperty n A :=
  decompositionProperty_of_cond (Or.inr (Or.inl ⟨⊥, isOpen_discrete _, by simp, by simp⟩)) n

/-- The real line has the decomposition property, as Laczkovich and Révész proved. -/
theorem real_all (n : ℕ) : DecompositionProperty n ℝ :=
  corollary3.2 (Or.inr ⟨ContinuousAddEquiv.refl ℝ⟩) n

/-- `(ℤ/2)^ℕ × ℤ` has the decomposition property. -/
theorem cantor_int (n : ℕ) : DecompositionProperty n ((ℕ → ZMod 2) × ℤ) := by
  refine decompositionProperty_of_cond (Or.inr (Or.inl ⟨(⊤ : AddSubgroup (ℕ → ZMod 2)).prod ⊥, ?_, ?_,
    ?_⟩)) n
  · rw [AddSubgroup.coe_prod]; exact isOpen_univ.prod (isOpen_discrete _)
  · rw [AddSubgroup.coe_prod]; exact isCompact_univ.prod (by simp)
  · rintro ⟨x, k⟩ ⟨-, hk⟩
    refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2, two_pos, Prod.ext ?_ ?_⟩
    · funext i; exact CharTwo.two_nsmul (x i)
    · show 2 • k = 0
      rw [show k = 0 from hk, smul_zero]

/-- `𝕋 × ℤ` has the decomposition property. -/
theorem circle_int (n : ℕ) : DecompositionProperty n (UnitAddCircle × ℤ) := by
  have hφ : IsOpenEmbedding (AddMonoidHom.inl UnitAddCircle ℤ) := isOpenEmbedding_inl
  obtain ⟨U, hU, ⟨e⟩, hr⟩ := exists_range_copy hφ
  refine decompositionProperty_of_cond (Or.inr (Or.inr (Or.inl ⟨U, hU, Or.inl ⟨e⟩, no_sq_iff.2 ?_⟩))) n
  rintro ⟨x, i⟩ ⟨y, j⟩
  by_cases hij : i = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, (hr _).2 ⟨x, by simp [hij]⟩⟩
  · exact ⟨j, -i, Or.inr (neg_ne_zero.2 hij), (hr _).2 ⟨j • x + -i • y, by
      ext <;> simp [mul_comm]⟩⟩

/-- `ℚ_p × ℤ` has the decomposition property. -/
theorem padic_int (p : ℕ) [hp : Fact p.Prime] (n : ℕ) : DecompositionProperty n (ℚ_[p] × ℤ) := by
  have hφ : IsOpenEmbedding ((AddMonoidHom.inl ℚ_[p] ℤ).comp
      (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]).toAddMonoidHom) :=
    isOpenEmbedding_inl.comp (isOpenEmbedding_padicInt p)
  obtain ⟨U, hU, ⟨e⟩, hr⟩ := exists_range_copy hφ
  refine decompositionProperty_of_cond
    (Or.inr (Or.inr (Or.inl ⟨U, hU, Or.inr ⟨p, hp, ⟨e⟩⟩, no_sq_iff.2 ?_⟩))) n
  have key : ∀ x : ℚ_[p], ∃ k : ℕ, ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1 := by
    intro x
    have ht : Tendsto (fun k : ℕ => (p : ℚ_[p]) ^ k * x) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).mul_const x
      rwa [zero_mul] at this
    exact ((ht.norm.eventually_lt_const (by simp : ‖(0 : ℚ_[p])‖ < 1)).exists).imp fun k hk => hk.le
  have hpk : ∀ k : ℕ, ((p : ℤ) ^ k) ≠ 0 := fun k => pow_ne_zero k (by exact_mod_cast hp.out.ne_zero)
  rintro ⟨x, i⟩ ⟨y, j⟩
  by_cases hij : i = 0
  · obtain ⟨k, hk⟩ := key x
    refine ⟨(p : ℤ) ^ k, 0, Or.inl (hpk k), (hr _).2 ⟨⟨_, hk⟩, ?_⟩⟩
    refine Prod.ext ?_ ?_
    · show (p : ℚ_[p]) ^ k * x = _
      simp
    · show (0 : ℤ) = (p : ℤ) ^ k • i + (0 : ℤ) • j
      simp [hij]
  · obtain ⟨k, hk⟩ := key (j * x + -i * y)
    refine ⟨(p : ℤ) ^ k * j, (p : ℤ) ^ k * -i, Or.inr (mul_ne_zero (hpk k) (neg_ne_zero.2 hij)),
      (hr _).2 ⟨⟨_, hk⟩, ?_⟩⟩
    refine Prod.ext ?_ ?_
    · show (p : ℚ_[p]) ^ k * (j * x + -i * y) = _
      simp; ring
    · show (0 : ℤ) = ((p : ℤ) ^ k * j) • i + ((p : ℤ) ^ k * -i) • j
      simp only [smul_eq_mul]; ring

end All

section Fail

/-- The three conditions of Theorem 2 fail if some closed subgroup is neither discrete nor open, some
element is not compact, and there is no open compact torsion subgroup. -/
lemma not_two {A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [LocallyCompactSpace A] [T2Space A] (ha : ¬ CondA A) (hb : ¬ CondB A) (hD : ¬ ClosedDich A) :
    ¬ DecompositionProperty 2 A := fun h =>
  (theorem2.1 h).elim ha fun h => h.elim hb fun h => hD h.closedDich

/-- A continuous homomorphism to `ℝ` is `0` at compact elements. -/
lemma not_condA {A : Type*} [AddCommGroup A] [TopologicalSpace A] {χ : A →+ ℝ} (hχ : Continuous χ)
    {a : A} (ha : χ a = 1) : ¬ CondA A := by
  intro h
  obtain ⟨R, hR⟩ := ((h a).image hχ).isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have h2 := hR _ ⟨n • a, subset_closure (nsmul_mem (AddSubgroup.mem_zmultiples a) n), rfl⟩
  rw [map_nsmul, ha, nsmul_eq_mul, mul_one, Real.norm_natCast] at h2
  linarith

lemma not_condA_int {X Y : Type*} [AddCommGroup X] [TopologicalSpace X] [AddCommGroup Y]
    [TopologicalSpace Y] : ¬ CondA (X × Y × ℤ) :=
  not_condA (χ := (Int.castAddHom ℝ).comp ((AddMonoidHom.snd Y ℤ).comp (AddMonoidHom.snd X (Y × ℤ))))
    ((continuous_of_discreteTopology (f := fun n : ℤ => (n : ℝ))).comp
      (continuous_snd.comp continuous_snd)) (a := (0, 0, 1)) (by simp)

/-- An open compact torsion subgroup restricts to subgroups. -/
lemma CondB.exists_mem {A X : Type*} [AddCommGroup A] [TopologicalSpace A] [AddCommGroup X]
    [TopologicalSpace X] (h : CondB A) {j : X →+ A} (hj : Continuous j) (hinj : Function.Injective j) :
    ∃ V : AddSubgroup X, IsOpen (V : Set X) ∧ ∀ x ∈ V, IsOfFinAddOrder x := by
  obtain ⟨U, hU, -, ht⟩ := h
  exact ⟨U.comap j, hU.preimage hj, fun x hx => (hinj.isOfFinAddOrder_iff (f := j)).1 (ht _ hx)⟩

lemma eq_top_of_isOpen {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ConnectedSpace X] {V : AddSubgroup X} (hV : IsOpen (V : Set X)) : V = ⊤ :=
  SetLike.coe_injective (IsClopen.eq_univ ⟨V.isClosed_of_isOpen hV, hV⟩ ⟨0, zero_mem V⟩)

lemma not_discrete {X : Type*} [AddCommGroup X] [TopologicalSpace X] [CompactSpace X] [Infinite X] :
    ¬ DiscreteTopology X := fun _ =>
  not_finite_iff_infinite.2 ‹Infinite X› finite_of_compact_of_discrete

/-- If `X` is infinite and compact and `Y` is not discrete, then `X × Y` has a closed subgroup that is
neither discrete nor open. -/
lemma not_closedDich_prod {X Y : Type*} [AddCommGroup X] [TopologicalSpace X] [CompactSpace X]
    [Infinite X] [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [T2Space Y]
    (hY : ¬ DiscreteTopology Y) : ¬ ClosedDich (X × Y) := by
  intro h
  rcases h (AddMonoidHom.snd X Y).ker (isClosed_singleton.preimage continuous_snd) with h | h
  · refine not_discrete (X := X) ?_
    let i : X → (AddMonoidHom.snd X Y).ker := fun x => ⟨(x, 0), rfl⟩
    exact DiscreteTopology.of_continuous_injective (f := i)
      ((Continuous.prodMk continuous_id continuous_const).subtype_mk _)
      fun x y hxy => congrArg Prod.fst (Subtype.mk.inj hxy)
  · refine hY (discreteTopology_of_isOpen_singleton_zero ?_)
    exact h.preimage (Continuous.prodMk (continuous_const (y := (0 : X))) continuous_id)

/-- `K × ℝ` with an infinite compact group `K` fails the property for two translations. -/
lemma compact_prod_real {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [T2Space K] [CompactSpace K] [Infinite K] : ¬ DecompositionProperty 2 (K × ℝ) := by
  refine not_two (not_condA (χ := AddMonoidHom.snd K ℝ) continuous_snd (a := (0, 1)) rfl) (fun h => ?_)
    (not_closedDich_prod fun h => not_isOpen_singleton (0 : ℝ) (isOpen_discrete _))
  obtain ⟨V, hV, ht⟩ := h.exists_mem (j := AddMonoidHom.inr K ℝ)
    (Continuous.prodMk continuous_const continuous_id) fun x y hxy => congrArg Prod.snd hxy
  obtain ⟨n, hn, h1⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (ht 1 (eq_top_of_isOpen hV ▸ trivial))
  rw [nsmul_eq_mul, mul_one] at h1
  exact hn.ne' (by exact_mod_cast h1)

/-- `ℝ × K` with an infinite compact group `K` fails the property for two translations. -/
theorem real_prod_compact {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [T2Space K] [CompactSpace K] [Infinite K] : ¬ DecompositionProperty 2 (ℝ × K) := fun h =>
  compact_prod_real (h.of_openEmbedding (j := (AddEquiv.prodComm : K × ℝ ≃+ ℝ × K).toAddMonoidHom)
    (Homeomorph.prodComm K ℝ).isOpenEmbedding)

/-- `𝕋² × ℤ` fails the property for two translations. -/
theorem circle_circle_int : ¬ DecompositionProperty 2 (UnitAddCircle × UnitAddCircle × ℤ) := by
  have hinf : Infinite UnitAddCircle := by
    obtain ⟨t, ht⟩ := exists_circle_infinite_order
    exact not_finite_iff_infinite.1 fun _ => ht (isOfFinAddOrder_of_finite t)
  refine not_two not_condA_int (fun h => ?_) (not_closedDich_prod fun h => not_discrete (X := UnitAddCircle) ?_)
  · obtain ⟨V, hV, ht⟩ := h.exists_mem (j := AddMonoidHom.inl UnitAddCircle (UnitAddCircle × ℤ))
      (Continuous.prodMk continuous_id continuous_const) fun x y hxy => congrArg Prod.fst hxy
    obtain ⟨t, ht'⟩ := exists_circle_infinite_order
    exact ht' (ht t (eq_top_of_isOpen hV ▸ trivial))
  · exact DiscreteTopology.of_continuous_injective (f := fun x : UnitAddCircle => (x, (0 : ℤ)))
      (Continuous.prodMk continuous_id continuous_const) fun x y hxy => congrArg Prod.fst hxy

/-- `ℤ_p² × ℤ` fails the property for two translations. -/
theorem padicInt_padicInt_int (p : ℕ) [hp : Fact p.Prime] :
    ¬ DecompositionProperty 2 (ℤ_[p] × ℤ_[p] × ℤ) := by
  have hinf : Infinite ℤ_[p] := Infinite.of_injective (fun n : ℕ => (n : ℤ_[p])) Nat.cast_injective
  refine not_two not_condA_int (fun h => ?_) (not_closedDich_prod fun h => not_discrete (X := ℤ_[p]) ?_)
  · obtain ⟨V, hV, ht⟩ := h.exists_mem (j := AddMonoidHom.inl ℤ_[p] (ℤ_[p] × ℤ))
      (Continuous.prodMk continuous_id continuous_const) fun x y hxy => congrArg Prod.fst hxy
    refine not_discrete (X := ℤ_[p]) (discreteTopology_of_isOpen_singleton_zero ?_)
    have : (V : Set ℤ_[p]) = {0} := by
      ext x
      refine ⟨fun hx => ?_, fun hx => by rw [show x = 0 from hx]; exact zero_mem V⟩
      obtain ⟨n, hn, h1⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (ht x hx)
      rw [nsmul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hn.ne')
    rw [← this]; exact hV
  · exact DiscreteTopology.of_continuous_injective (f := fun x : ℤ_[p] => (x, (0 : ℤ)))
      (Continuous.prodMk continuous_id continuous_const) fun x y hxy => congrArg Prod.fst hxy

end Fail

section OneParameter

/-- The translation `f ↦ f (x + t, y)` on `BC(ℝ²)`. -/
noncomputable def translation (t : ℝ) : (ℝ × ℝ →ᵇ ℝ) →ₗᵢ[ℝ] (ℝ × ℝ →ᵇ ℝ) where
  toFun f := f.compContinuous ⟨fun x => (x.1 + t, x.2), by fun_prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    refine le_antisymm (f.norm_compContinuous_le _) ?_
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x => ?_
    show ‖f x‖ ≤ ‖f.compContinuous ⟨fun x : ℝ × ℝ => (x.1 + t, x.2), by fun_prop⟩‖
    have h := (f.compContinuous ⟨fun x : ℝ × ℝ => (x.1 + t, x.2), by fun_prop⟩).norm_coe_le_norm
      (x.1 - t, x.2)
    rwa [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, sub_add_cancel] at h

lemma translation_apply (t : ℝ) (f : ℝ × ℝ →ᵇ ℝ) (x : ℝ × ℝ) :
    translation t f x = f (x.1 + t, x.2) := rfl

/-- **Remark 3.** The translations `T t` in the first variable are a group of linear isometries of
`BC(ℝ²)`, the maps `t ↦ T t f` are continuous for uniform convergence on compact sets, and the kernel
of `(T 1 - 1) (T √2 - 1)` is not the sum of the kernels of `T 1 - 1` and `T √2 - 1`. -/
theorem remark3 : (∀ f, translation 0 f = f) ∧
    (∀ s t f, translation (s + t) f = translation s (translation t f)) ∧
    (∀ f, Continuous fun t => (translation t f).toContinuousMap) ∧
    LinearMap.ker (((translation 1).toLinearMap - 1) * ((translation √2).toLinearMap - 1)) ≠
      LinearMap.ker ((translation 1).toLinearMap - 1) ⊔
        LinearMap.ker ((translation √2).toLinearMap - 1) := by
  refine ⟨fun f => ?_, fun s t f => ?_, fun f => ?_, fun heq => ?_⟩
  · ext x; simp [translation_apply]
  · ext x; simp [translation_apply, add_assoc]
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    show Continuous fun q : ℝ × ℝ × ℝ => f (q.2.1 + q.1, q.2.2)
    fun_prop
  · obtain ⟨f, hf, hab, hF⟩ := plane_no_decomposition
    have hT : ∀ (t : ℝ) (g : ℝ × ℝ →ᵇ ℝ), (((translation t).toLinearMap - 1) g : ℝ × ℝ → ℝ) =
        fwdDiff (t, 0) (g : ℝ × ℝ → ℝ) := fun t g => by
      funext x
      show g (x.1 + t, x.2) - g x = g (x + (t, 0)) - g x
      congr 2
      exact Prod.ext rfl (add_zero _).symm
    have h1 : hf.toBCF ∈ LinearMap.ker (((translation 1).toLinearMap - 1) *
        ((translation √2).toLinearMap - 1)) := by
      rw [LinearMap.mem_ker, Module.End.mul_apply]
      refine DFunLike.coe_injective ?_
      rw [hT, hT]; exact hab
    rw [heq, Submodule.mem_sup] at h1
    obtain ⟨g₁, h2, g₂, h3, h4⟩ := h1
    have hper : ∀ (t : ℝ) (g : ℝ × ℝ →ᵇ ℝ), g ∈ LinearMap.ker ((translation t).toLinearMap - 1) →
        Per ((t, 0) : ℝ × ℝ) g := fun t g hg => by
      rw [per_iff, ← hT, LinearMap.mem_ker.1 hg]; rfl
    exact hF g₁ g₂ g₁.continuous g₂.continuous (hper _ _ h2) (hper _ _ h3)
      (congrArg (fun g : ℝ × ℝ →ᵇ ℝ => (g : ℝ × ℝ → ℝ)) h4).symm

end OneParameter

end PeriodicDecompositionAbelianGroups
