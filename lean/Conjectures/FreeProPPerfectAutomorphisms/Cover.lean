import Conjectures.FreeProPPerfectAutomorphisms.Adapted
import Conjectures.FreeProPPerfectAutomorphisms.LinAlg
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Determinants on open normal subgroups from the Cayley graph

Let `V` be an open normal subgroup of a free pro-`p` group `U` with basis `x`.  The module `Ext`
of the continuous functions `φ : U → k` with `φ (v * u) = φ v + φ u` for `v ∈ V` plays the role
of the cellular cochains of degree 1 of the covering of the rose that belongs to `V`: such a `φ`
is determined by the increments `φ (w * x_i) - φ w`, which only depend on `i` and the coset of
`w`, and restriction to `V` maps `Ext` onto the homomorphisms `V → k`; the kernel consists of the
functions on `U / V` that vanish at the base point.  An automorphism of `U` that preserves `V`
acts on all three modules; `det_pull`, `det_ker_eq_one`, `det_ker_eq_sign` and `det_pull_eq` give its
determinant on `V` from the others.
-/

namespace FreeProPPerfectAutomorphisms

open Module

variable {p : ℕ} [hp : Fact p.Prime]
variable {U V : Type} [Group U] [TopologicalSpace U] [Group V] [TopologicalSpace V]

/-! ### The module of extended homomorphisms -/

variable (k : Type) [CommRing k] [TopologicalSpace k] [IsTopologicalRing k]

/-- The continuous functions `φ : U → k` with `φ (v * u) = φ v + φ u` for all `v` in `V`. -/
def Ext (j : V →ₜ* U) : Submodule k (U → k) where
  carrier := {φ | Continuous φ ∧ ∀ v u, φ (j v * u) = φ (j v) + φ u}
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, fun u v => by
    simp only [Pi.add_apply, hf.2, hg.2]; ring⟩
  zero_mem' := ⟨continuous_const, fun _ _ => by simp⟩
  smul_mem' c f hf := ⟨hf.1.const_smul c, fun u v => by
    simp only [Pi.smul_apply, hf.2, smul_eq_mul, mul_add]⟩

variable {k}

namespace Ext

variable {j : V →ₜ* U}

theorem ext {f g : Ext k j} (h : ∀ u, f.1 u = g.1 u) : f = g := Subtype.ext (funext h)

theorem map_one (φ : Ext k j) : φ.1 1 = 0 := by
  have h := φ.2.2 1 1
  rw [_root_.map_one, one_mul] at h
  exact left_eq_add.1 h

variable (k j) in
/-- Restriction to `V`. -/
def res : Ext k j →ₗ[k] CHom V k where
  toFun φ := ⟨fun v => φ.1 (j v), φ.2.1.comp j.continuous_toFun, fun v w =>
    (congrArg φ.1 (map_mul j v w)).trans (φ.2.2 _ _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (k) in
/-- The action of an automorphism that preserves `V`. -/
def pull {α : U ≃ₜ* U} {β : V ≃ₜ* V} (h : IsRestr j j α β) : Ext k j →ₗ[k] Ext k j where
  toFun φ := ⟨fun u => φ.1 (α u), φ.2.1.comp α.continuous_toFun, fun v u => by
    change φ.1 (α (j v * u)) = φ.1 (α (j v)) + φ.1 (α u)
    rw [map_mul, ← h v, φ.2.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem pull_apply {α : U ≃ₜ* U} {β : V ≃ₜ* V} (h : IsRestr j j α β) (φ : Ext k j) (u : U) :
    (pull k h φ).1 u = φ.1 (α u) := rfl

section Surjective

variable [IsTopologicalGroup U]

/-- Restriction to `V` is surjective. -/
theorem res_surjective (hj : Topology.IsOpenEmbedding j) : Function.Surjective (res k j) := by
  intro h
  -- a transversal of the right cosets of `V`
  let R := j.toMonoidHom.range
  let t : U → U := fun u => ((u⁻¹ : U) : U ⧸ R).out⁻¹
  have ht : ∀ u, u * (t u)⁻¹ ∈ R := fun u => by
    have : ((u⁻¹ : U) : U ⧸ R) = (((u⁻¹ : U) : U ⧸ R).out : U ⧸ R) := (Quotient.out_eq' _).symm
    have h1 := QuotientGroup.eq.1 this
    rw [inv_inv] at h1
    change u * (((u⁻¹ : U) : U ⧸ R).out⁻¹)⁻¹ ∈ R
    rw [inv_inv]
    exact h1
  have htv : ∀ v u, t (j v * u) = t u := fun v u => by
    have : (((j v * u)⁻¹ : U) : U ⧸ R) = ((u⁻¹ : U) : U ⧸ R) := by
      rw [QuotientGroup.eq, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
      exact ⟨v, rfl⟩
    change (((j v * u)⁻¹ : U) : U ⧸ R).out⁻¹ = _
    rw [this]
  let e := embEquiv hj
  let s : U → V := fun u => e.symm ⟨u * (t u)⁻¹, ht u⟩
  have hjs : ∀ u, j (s u) = u * (t u)⁻¹ := fun u =>
    congrArg Subtype.val (e.apply_symm_apply ⟨u * (t u)⁻¹, ht u⟩)
  have hs : ∀ v u, s (j v * u) = v * s u := fun v u => hj.injective (by
    rw [map_mul, hjs, hjs, htv, mul_assoc])
  have htc : Continuous t := by
    have hd : DiscreteTopology (U ⧸ R) := QuotientGroup.discreteTopology hj.isOpen_range
    exact (continuous_of_discreteTopology (f := fun q : U ⧸ R => q.out⁻¹)).comp
      (continuous_quot_mk.comp continuous_inv)
  have hsc : Continuous s :=
    e.symm.continuous_toFun.comp ((continuous_id.mul htc.inv).subtype_mk _)
  refine ⟨⟨fun u => h.1 (s u) - h.1 (s 1), (h.2.1.comp hsc).sub continuous_const, fun v u => ?_⟩, ?_⟩
  · have h1 : s (j v) = v * s 1 := by rw [← hs, mul_one]
    simp only [hs, h1, CHom.map_mul h]
    ring
  · refine CHom.ext fun v => ?_
    have h1 : s (j v) = v * s 1 := by rw [← hs, mul_one]
    change h.1 (s (j v)) - h.1 (s 1) = h.1 v
    rw [h1, CHom.map_mul h]; ring

end Surjective

section Incr

variable [hN : j.toMonoidHom.range.Normal] {ι : Type} (x : ι → U)

/-- The increment of `φ` along an element does not depend on the starting point in a coset. -/
theorem incr_eq (φ : Ext k j) (g : U) {w w' : U}
    (h : (w : U ⧸ j.toMonoidHom.range) = w') : φ.1 (w * g) - φ.1 w = φ.1 (w' * g) - φ.1 w' := by
  obtain ⟨v, hv⟩ : w' * w⁻¹ ∈ j.toMonoidHom.range := by
    have := hN.conj_mem _ (QuotientGroup.eq.1 h) w
    simpa [mul_assoc] using this
  have hv' : j v = w' * w⁻¹ := hv
  have h1 : w' = j v * w := by rw [hv']; group
  rw [h1, mul_assoc, φ.2.2, φ.2.2]
  ring

variable (k j) in
/-- The increments of `φ` along the edges of the Cayley graph of `U / V`. -/
noncomputable def incr : Ext k j →ₗ[k] ((U ⧸ j.toMonoidHom.range) × ι → k) where
  toFun φ q := φ.1 (q.1.out * x q.2) - φ.1 q.1.out
  map_add' φ ψ := by
    ext q
    change (φ.1 _ + ψ.1 _) - (φ.1 _ + ψ.1 _) = (φ.1 _ - φ.1 _) + (ψ.1 _ - ψ.1 _)
    ring
  map_smul' c φ := by
    ext q
    change c * φ.1 _ - c * φ.1 _ = c * (φ.1 _ - φ.1 _)
    ring

theorem incr_apply (φ : Ext k j) (w : U) (i : ι) :
    incr k j x φ ((w : U ⧸ j.toMonoidHom.range), i) = φ.1 (w * x i) - φ.1 w :=
  incr_eq φ _ (Quotient.out_eq' _)

theorem apply_mul (φ : Ext k j) (w : U) (i : ι) :
    φ.1 (w * x i) = φ.1 w + incr k j x φ ((w : U ⧸ j.toMonoidHom.range), i) := by
  rw [incr_apply]; ring

theorem apply_mul_inv (φ : Ext k j) (w : U) (i : ι) : φ.1 (w * (x i)⁻¹) =
    φ.1 w - incr k j x φ (((w * (x i)⁻¹ : U) : U ⧸ j.toMonoidHom.range), i) := by
  rw [incr_apply, inv_mul_cancel_right]; ring

/-- `φ` is determined by its increments. -/
theorem incr_injective [T2Space k] [IsTopologicalGroup U] (hx : Generates x) :
    Function.Injective (incr k j x) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  have h1 : ∀ w i, φ.1 (w * x i) = φ.1 w := fun w i => by
    rw [apply_mul, hφ]; exact add_zero _
  let T : Subgroup U :=
    { carrier := {g | ∀ w, φ.1 (w * g) = φ.1 w}
      one_mem' := fun w => by rw [mul_one]
      mul_mem' := fun {a b} ha hb w => by rw [← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha w => by
        have := ha (w * a⁻¹)
        rw [inv_mul_cancel_right] at this
        exact this.symm }
  have hT : IsClosed (T : Set U) := by
    have : (T : Set U) = ⋂ w, {g | φ.1 (w * g) = φ.1 w} := by ext g; simp [T]
    rw [this]
    exact isClosed_iInter fun w =>
      isClosed_eq (φ.2.1.comp (continuous_const.mul continuous_id)) continuous_const
  have h2 := hx T hT fun i w => h1 w i
  refine ext fun u => ?_
  have h3 : u ∈ T := h2 ▸ Subgroup.mem_top u
  have h4 := h3 1
  rw [one_mul, Ext.map_one φ] at h4
  exact h4

end Incr

/-! ### The kernel of the restriction -/

section Kernel

variable [IsTopologicalGroup U] [hN : j.toMonoidHom.range.Normal]

omit [IsTopologicalGroup U] in
theorem ker_apply_eq {φ : Ext k j} (hφ : φ ∈ LinearMap.ker (res k j)) {w w' : U}
    (h : (w : U ⧸ j.toMonoidHom.range) = w') : φ.1 w = φ.1 w' := by
  obtain ⟨v, hv⟩ : w' * w⁻¹ ∈ j.toMonoidHom.range := by
    have := hN.conj_mem _ (QuotientGroup.eq.1 h) w
    simpa [mul_assoc] using this
  have hv' : j v = w' * w⁻¹ := hv
  have h1 : w' = j v * w := by rw [hv']; group
  have h2 : φ.1 (j v) = 0 := congrFun (congrArg Subtype.val hφ) v
  rw [h1, φ.2.2, h2, zero_add]

/-- The functions on `U / V` that vanish at the base point. -/
noncomputable def kerEquiv (hj : Topology.IsOpenEmbedding j) : LinearMap.ker (res k j) ≃ₗ[k]
    ({q : U ⧸ j.toMonoidHom.range // q ≠ 1} → k) := by
  classical
  refine LinearEquiv.ofBijective
    { toFun := fun φ q => φ.1.1 q.1.out, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro φ hφ
    refine Subtype.ext (ext fun u => ?_)
    change φ.1.1 u = 0
    by_cases hu : (u : U ⧸ j.toMonoidHom.range) = 1
    · rw [ker_apply_eq φ.2 (show (u : U ⧸ j.toMonoidHom.range) = ((1 : U) : U ⧸ j.toMonoidHom.range) from hu),
        Ext.map_one]
    · rw [ker_apply_eq φ.2 (Quotient.out_eq' (u : U ⧸ j.toMonoidHom.range)).symm]
      exact congrFun hφ ⟨_, hu⟩
  · intro f
    let F : U ⧸ j.toMonoidHom.range → k := fun q => if h : q = 1 then 0 else f ⟨q, h⟩
    have hd : DiscreteTopology (U ⧸ j.toMonoidHom.range) :=
      QuotientGroup.discreteTopology hj.isOpen_range
    have h1 : ∀ v, ((j v : U) : U ⧸ j.toMonoidHom.range) = 1 := fun v =>
      (QuotientGroup.eq_one_iff _).2 ⟨v, rfl⟩
    have hF1 : F 1 = 0 := by simp [F]
    let φ : Ext k j := ⟨fun u => F u,
      (continuous_of_discreteTopology (f := F)).comp continuous_quot_mk, fun v u => by
        change F ((j v * u : U) : U ⧸ j.toMonoidHom.range) = F (j v : U) + F (u : U)
        rw [QuotientGroup.mk_mul, h1, one_mul, hF1, zero_add]⟩
    refine ⟨⟨φ, CHom.ext fun v => ?_⟩, ?_⟩
    · change F (j v) = 0
      rw [h1, hF1]
    · ext q
      change F (q.1.out : U) = f q
      rw [show ((q.1.out : U) : U ⧸ j.toMonoidHom.range) = q.1 from Quotient.out_eq' _]
      simp [F, q.2]

theorem kerEquiv_apply (hj : Topology.IsOpenEmbedding j) (φ : LinearMap.ker (res k j)) {w : U}
    (h : (w : U ⧸ j.toMonoidHom.range) ≠ 1) : kerEquiv hj φ ⟨w, h⟩ = φ.1.1 w :=
  ker_apply_eq φ.2 (Quotient.out_eq' _)

end Kernel

/-! ### The determinant formula -/

section Formula

variable [IsDomain k] [IsPrincipalIdealRing k] [T2Space k] [Coef p k]
variable [hN : j.toMonoidHom.range.Normal] {m : ℕ} {x : Fin (m + 1) → U}

omit [Coef p k] in
theorem finite_free (hx : IsFreeProP p x) (hj : Topology.IsOpenEmbedding j) :
    Module.Free k (Ext k j) ∧ Module.Finite k (Ext k j) := by
  have := hx.proP.toProfin
  have : Finite (U ⧸ j.toMonoidHom.range) :=
    Subgroup.quotient_finite_of_isOpen j.toMonoidHom.range hj.isOpen_range
  have hi := incr_injective (k := k) (j := j) x hx.generates
  exact ⟨Module.Free.of_equiv (LinearEquiv.ofInjective _ hi).symm, Module.Finite.of_injective _ hi⟩

omit [T2Space k] in
theorem free_chom {κ : Type} [Finite κ] {z : κ → V} (hz : IsFreeProP p z) :
    Module.Free k (CHom V k) ∧ Module.Finite k (CHom V k) :=
  ⟨Module.Free.of_equiv (hz.coord (k := k)).symm, Module.Finite.equiv (hz.coord (k := k)).symm⟩

omit [IsPrincipalIdealRing k] [T2Space k] in
theorem finrank_chom {κ : Type} [Fintype κ] {z : κ → V} (hz : IsFreeProP p z) :
    finrank k (CHom V k) = Fintype.card κ := by
  rw [(hz.coord (k := k)).finrank_eq, finrank_fintype_fun_eq_card]

theorem finrank_eq (hx : IsFreeProP p x) (hj : Topology.IsOpenEmbedding j) :
    finrank k (Ext k j) = finrank k ((U ⧸ j.toMonoidHom.range) × Fin (m + 1) → k) := by
  classical
  have := hx.proP.toProfin
  have hfin : Finite (U ⧸ j.toMonoidHom.range) :=
    Subgroup.quotient_finite_of_isOpen j.toMonoidHom.range hj.isOpen_range
  have := Fintype.ofFinite (U ⧸ j.toMonoidHom.range)
  obtain ⟨h1, h2⟩ := finite_free (k := k) hx hj
  obtain ⟨z, hz⟩ := exists_basis_of_isOpenEmbedding _ hx hj rfl
  have h3 := LinearMap.finrank_range_add_finrank_ker (res k j)
  rw [LinearMap.range_eq_top.2 (res_surjective hj), finrank_top, finrank_chom hz,
    (kerEquiv (k := k) hj).finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq] at h3
  rw [← h3, finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    ← Nat.card_eq_fintype_card (α := U ⧸ j.toMonoidHom.range)]
  change Nat.card (U ⧸ j.toMonoidHom.range) * m + 1 + _ = _
  have h4 : 0 < Nat.card (U ⧸ j.toMonoidHom.range) := Nat.card_pos
  rw [Nat.mul_succ]
  omega

variable {α : U ≃ₜ* U} {β : V ≃ₜ* V}

omit [IsDomain k] [IsPrincipalIdealRing k] [T2Space k] hN in
theorem ker_le_comap (h : IsRestr j j α β) :
    LinearMap.ker (res k j) ≤ (LinearMap.ker (res k j)).comap (pull k h) := by
  intro φ hφ
  refine CHom.ext fun v => ?_
  change φ.1 (α (j v)) = 0
  rw [← h]
  exact congrFun (congrArg Subtype.val hφ) (β v)

variable (k) in
/-- The action of an automorphism on the kernel of the restriction. -/
def pullKer (h : IsRestr j j α β) : LinearMap.ker (res k j) →ₗ[k] LinearMap.ker (res k j) :=
  (pull k h).restrict (ker_le_comap h)

/-- The determinant on `Ext` is the product of the determinants on the kernel of the restriction
and on `V`. -/
theorem det_pull (hx : IsFreeProP p x) (hj : Topology.IsOpenEmbedding j) (h : IsRestr j j α β) :
    LinearMap.det (pull k h) =
      LinearMap.det (M := LinearMap.ker (res k j)) (pullKer k h) * (detHom V k β : k) := by
  have := hx.proP.toProfin
  obtain ⟨h1, h2⟩ := finite_free (k := k) hx hj
  obtain ⟨z, hz⟩ := exists_basis_of_isOpenEmbedding _ hx hj rfl
  obtain ⟨h3, h4⟩ := free_chom (k := k) hz
  let e := (res k j).quotKerEquivOfSurjective (res_surjective hj)
  have := Subgroup.quotient_finite_of_isOpen j.toMonoidHom.range hj.isOpen_range
  have : Module.Free k (LinearMap.ker (res k j)) :=
    Module.Free.of_equiv (kerEquiv (k := k) hj).symm
  have : Module.Finite k (LinearMap.ker (res k j)) :=
    Module.Finite.equiv (kerEquiv (k := k) hj).symm
  have : Module.Free k (Ext k j ⧸ LinearMap.ker (res k j)) := Module.Free.of_equiv e.symm
  rw [LinearMap.det_eq_det_mul_det (LinearMap.ker (res k j)) (pull k h) (ker_le_comap h), detHom_apply,
    ← LinearMap.det_conj (Submodule.mapQ _ _ _ _) e]
  congr 2
  refine LinearMap.ext fun f => ?_
  obtain ⟨φ, rfl⟩ := res_surjective hj f
  have h5 : e.symm (res k j φ) = Submodule.Quotient.mk φ := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [h5]
  refine CHom.ext fun v => ?_
  change φ.1 (α (j v)) = φ.1 (j (β v))
  rw [h]

/-- If `α` acts trivially on `U / V`, it acts trivially on the kernel of the restriction. -/
theorem det_ker_eq_one (k : Type) [CommRing k] [TopologicalSpace k] [IsTopologicalRing k]
    (h : IsRestr j j α β)
    (ha : ∀ u, ((α u : U) : U ⧸ j.toMonoidHom.range) = u) [IsTopologicalGroup U] :
    LinearMap.det (M := LinearMap.ker (res k j)) (pullKer k h) = 1 := by
  have : pullKer k h = LinearMap.id := by
    refine LinearMap.ext fun φ => Subtype.ext (ext fun u => ?_)
    exact ker_apply_eq φ.2 (ha u)
  rw [this, LinearMap.det_id]

omit [IsDomain k] [IsPrincipalIdealRing k] [T2Space k] in
/-- In general the determinant on the kernel of the restriction is the sign of the permutation of
`U / V`. -/
theorem det_ker_eq_sign [Fintype (U ⧸ j.toMonoidHom.range)]
    [DecidableEq (U ⧸ j.toMonoidHom.range)] (hj : Topology.IsOpenEmbedding j) (h : IsRestr j j α β)
    (π : Equiv.Perm (U ⧸ j.toMonoidHom.range)) (hπ : ∀ u : U, π u = (α u : U)) [IsTopologicalGroup U] :
    LinearMap.det (M := LinearMap.ker (res k j)) (pullKer k h) =
      ((Equiv.Perm.sign π : ℤˣ) : ℤ) := by
  have h1 : π 1 = 1 := by
    rw [← QuotientGroup.mk_one, hπ, _root_.map_one]
  have h2 : ∀ q, π q ≠ 1 ↔ q ≠ 1 := fun q => by
    rw [not_iff_not]
    constructor
    · intro h; exact π.injective (h.trans h1.symm)
    · rintro rfl; exact h1
  have h3 : ∀ q, π q ≠ q → q ≠ 1 := by rintro q hq rfl; exact hq h1
  rw [← Equiv.Perm.sign_subtypePerm π h2 h3, ← det_perm,
    ← LinearMap.det_conj (M := LinearMap.ker (res k j)) (pullKer k h) (kerEquiv (k := k) hj)]
  congr 1
  refine LinearMap.ext fun f => funext fun ⟨q, hq⟩ => ?_
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨φ, rfl⟩ := (kerEquiv (k := k) hj).surjective f
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [kerEquiv_apply hj _ hq]
  have h4 : ((α w : U) : U ⧸ j.toMonoidHom.range) ≠ 1 := by rw [← hπ]; exact (h2 _).2 hq
  have h5 : (π.subtypePerm h2) ⟨(w : U ⧸ j.toMonoidHom.range), hq⟩ =
      (⟨((α w : U) : U ⧸ j.toMonoidHom.range), h4⟩ : {q : U ⧸ j.toMonoidHom.range // q ≠ 1}) :=
    Subtype.ext (hπ w)
  rw [LinearMap.funLeft_apply, h5, kerEquiv_apply hj _ h4]
  rfl

/-- The determinant on `Ext` can be computed on the functions on the edges. -/
theorem det_pull_eq (hx : IsFreeProP p x) (hj : Topology.IsOpenEmbedding j) (h : IsRestr j j α β)
    (S : ((U ⧸ j.toMonoidHom.range) × Fin (m + 1) → k) →ₗ[k]
      ((U ⧸ j.toMonoidHom.range) × Fin (m + 1) → k))
    (hS : ∀ φ, incr k j x (pull k h φ) = S (incr k j x φ)) :
    LinearMap.det (pull k h) = LinearMap.det S := by
  have := hx.proP.toProfin
  have : Finite (U ⧸ j.toMonoidHom.range) :=
    Subgroup.quotient_finite_of_isOpen j.toMonoidHom.range hj.isOpen_range
  obtain ⟨h1, h2⟩ := finite_free (k := k) hx hj
  exact det_eq_of_injective (incr k j x) (incr_injective x hx.generates) (finrank_eq hx hj) _ _
    (LinearMap.ext hS)

end Formula

end Ext

end FreeProPPerfectAutomorphisms
