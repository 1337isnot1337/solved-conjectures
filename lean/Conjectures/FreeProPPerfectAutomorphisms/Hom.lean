import Conjectures.FreeProPPerfectAutomorphisms.Padic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Continuous homomorphisms to a coefficient ring and the determinant of an automorphism

`CHom U k` is the `k`-module of continuous homomorphisms from `U` to the additive group of `k`.
For a free pro-`p` group `U` with basis `x` it is free on the coordinates of `x`.  The determinant
of an automorphism of `U` is `detHom U k`, the determinant of its action on `CHom U k`.  The file
`Abelianization` identifies it with the determinant on `U / [U, U]`.

A family of the right size that generates modulo the Frattini subgroup is a basis
(`IsFreeProP.exists_aut`).
-/

namespace FreeProPPerfectAutomorphisms

section Group

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The group of topological automorphisms, with composition as multiplication. -/
scoped instance autGroup : Group (G ≃ₜ* G) where
  mul α β := β.trans α
  one := ContinuousMulEquiv.refl G
  inv α := α.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel α := ContinuousMulEquiv.ext α.symm_apply_apply

@[simp] theorem aut_mul_apply (α β : G ≃ₜ* G) (g : G) : (α * β) g = α (β g) := rfl
@[simp] theorem aut_one_apply (g : G) : (1 : G ≃ₜ* G) g = g := rfl
@[simp] theorem aut_inv_apply (α : G ≃ₜ* G) (g : G) : α⁻¹ g = α.symm g := rfl

end Group

variable {p : ℕ} {U V W : Type} [Group U] [TopologicalSpace U] [Group V] [TopologicalSpace V]
  [Group W] [TopologicalSpace W]
variable (k : Type) [CommRing k] [TopologicalSpace k] [IsTopologicalRing k]

variable (U) in
/-- The continuous homomorphisms from `U` to the additive group of `k`. -/
def CHom : Submodule k (U → k) where
  carrier := {h | Continuous h ∧ ∀ u v, h (u * v) = h u + h v}
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, fun u v => by
    simp only [Pi.add_apply, hf.2, hg.2]; ring⟩
  zero_mem' := ⟨continuous_const, fun _ _ => by simp⟩
  smul_mem' c f hf := ⟨hf.1.const_smul c, fun u v => by
    simp only [Pi.smul_apply, hf.2, smul_eq_mul, mul_add]⟩

variable {k}

namespace CHom

theorem ext {f g : CHom U k} (h : ∀ u, f.1 u = g.1 u) : f = g := Subtype.ext (funext h)

theorem map_mul (h : CHom U k) (u v : U) : h.1 (u * v) = h.1 u + h.1 v := h.2.2 u v

/-- The corresponding continuous homomorphism to `Multiplicative k`. -/
def toHom (h : CHom U k) : U →ₜ* Multiplicative k :=
  { MonoidHom.mk' (fun u => Multiplicative.ofAdd (h.1 u)) fun u v =>
      congrArg Multiplicative.ofAdd (h.2.2 u v) with
    continuous_toFun := h.2.1 }

theorem toHom_apply (h : CHom U k) (u : U) : (CHom.toHom h) u = Multiplicative.ofAdd (h.1 u) := rfl

/-- The element of `CHom U k` given by a continuous homomorphism to `Multiplicative k`. -/
def ofHom (φ : U →ₜ* Multiplicative k) : CHom U k :=
  ⟨fun u => (φ u).toAdd, φ.continuous_toFun, fun u v => congrArg Multiplicative.toAdd (_root_.map_mul φ u v)⟩

theorem ofHom_apply (φ : U →ₜ* Multiplicative k) (u : U) : (ofHom φ).1 u = (φ u).toAdd := rfl

theorem map_one (h : CHom U k) : h.1 1 = 0 := congrArg Multiplicative.toAdd (_root_.map_one (CHom.toHom h))

theorem map_inv (h : CHom U k) (u : U) : h.1 u⁻¹ = -h.1 u :=
  congrArg Multiplicative.toAdd (_root_.map_inv (CHom.toHom h) u)

theorem map_pow (h : CHom U k) (u : U) (n : ℕ) : h.1 (u ^ n) = n * h.1 u := by
  rw [← nsmul_eq_mul]
  exact congrArg Multiplicative.toAdd (_root_.map_pow (CHom.toHom h) u n)

theorem map_conj (h : CHom U k) (u v : U) : h.1 (v * u * v⁻¹) = h.1 u := by
  rw [CHom.map_mul h, CHom.map_mul h, CHom.map_inv h]; ring

theorem map_ppow [Fact p.Prime] [Coef p k] (hU : ProP p U) (h : CHom U k) (u : U) (z : ℤ_[p]) :
    h.1 (ppow hU u z) = Coef.red z * h.1 u := by
  have h1 := FreeProPPerfectAutomorphisms.map_ppow hU (Coef.proP (p := p) (k := k)) (CHom.toHom h) u z
  rw [toHom_apply, toHom_apply, ppow_coef] at h1
  exact congrArg Multiplicative.toAdd h1

variable (k) in
/-- Restriction along a continuous homomorphism. -/
def pull (φ : U →ₜ* V) : CHom V k →ₗ[k] CHom U k where
  toFun h := ⟨fun u => h.1 (φ u), h.2.1.comp φ.continuous_toFun, fun u v =>
    (congrArg h.1 (_root_.map_mul φ u v)).trans (CHom.map_mul h _ _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem pull_apply (φ : U →ₜ* V) (h : CHom V k) (u : U) : (pull k φ h).1 u = h.1 (φ u) := rfl

theorem pull_comp (φ : U →ₜ* V) (ψ : V →ₜ* W) :
    pull k (ψ.comp φ) = pull k φ ∘ₗ pull k ψ := rfl

variable (k) in
/-- Restriction along an isomorphism. -/
def pullEquiv (e : U ≃ₜ* V) : CHom V k ≃ₗ[k] CHom U k :=
  LinearEquiv.ofLinearMap (pull k e) (pull k e.symm)
    (by ext h u; exact congrArg h.1 (e.symm_apply_apply u))
    (by ext h u; exact congrArg h.1 (e.apply_symm_apply u))

end CHom

variable (U k) in
/-- The determinant of an automorphism of `U` on `CHom U k`, as a homomorphism to `kˣ`. -/
noncomputable def detHom : (U ≃ₜ* U) →* kˣ :=
  MonoidHom.toHomUnits
    { toFun := fun α => LinearMap.det (CHom.pull k (α : U →ₜ* U))
      map_one' := LinearMap.det_id
      map_mul' := fun α β => by
        rw [show ((α * β : U ≃ₜ* U) : U →ₜ* U) = (α : U →ₜ* U).comp (β : U →ₜ* U) from rfl,
          CHom.pull_comp, LinearMap.det_comp, mul_comm] }

theorem detHom_apply (α : U ≃ₜ* U) :
    (detHom U k α : k) = LinearMap.det (CHom.pull k (α : U →ₜ* U)) := rfl

/-- The determinant does not change under transport along an isomorphism. -/
theorem detHom_conj (e : U ≃ₜ* V) {α : U ≃ₜ* U} {β : V ≃ₜ* V} (h : ∀ u, e (α u) = β (e u)) :
    detHom V k β = detHom U k α := by
  refine Units.ext ?_
  rw [detHom_apply, detHom_apply, ← LinearMap.det_conj _ (CHom.pullEquiv k e)]
  congr 1
  ext f u
  change f.1 (e.symm (β (e u))) = f.1 (α u)
  rw [← h, e.symm_apply_apply]

variable [hp : Fact p.Prime]

section Basis

variable {ι : Type} {x : ι → U}

/-- On a free pro-`p` group a homomorphism to `k` is the same as its values on a basis. -/
noncomputable def IsFreeProP.coord [Coef p k] (hx : IsFreeProP p x) : CHom U k ≃ₗ[k] (ι → k) :=
  LinearEquiv.ofBijective
    { toFun := fun h i => h.1 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } <| by
    have := (Coef.proP (p := p) (k := k)).toProfin
    refine ⟨fun f g h => ?_, fun f => ?_⟩
    · have := hx.generates.hom_ext (φ := (CHom.toHom f)) (ψ := (CHom.toHom g)) fun i =>
        congrArg Multiplicative.ofAdd (congrFun h i)
      exact CHom.ext fun u => congrArg Multiplicative.toAdd (DFunLike.congr_fun this u)
    · obtain ⟨φ, hφ, -⟩ := hx.lift _ (Coef.proP (p := p) (k := k)) fun i => Multiplicative.ofAdd (f i)
      exact ⟨CHom.ofHom φ, funext fun i => congrArg Multiplicative.toAdd (hφ i)⟩

@[simp] theorem IsFreeProP.coord_apply [Coef p k] (hx : IsFreeProP p x) (h : CHom U k) (i : ι) :
    hx.coord h i = h.1 (x i) := rfl

theorem IsFreeProP.coord_symm_apply [Coef p k] (hx : IsFreeProP p x) (f : ι → k) (i : ι) :
    (hx.coord.symm f).1 (x i) = f i := by
  rw [← hx.coord_apply, LinearEquiv.apply_symm_apply]

theorem IsFreeProP.chom_ext [Coef p k] (hx : IsFreeProP p x) {f g : CHom U k}
    (h : ∀ i, f.1 (x i) = g.1 (x i)) : f = g := hx.coord.injective (funext h)

/-- The matrix formula: `det α` is the determinant of the coordinates of the images. -/
theorem IsFreeProP.detHom_eq_matrix [Coef p k] [Fintype ι] [DecidableEq ι] (hx : IsFreeProP p x)
    (α : U ≃ₜ* U) : (detHom U k α : k) =
      Matrix.det (Matrix.of fun i j => (hx.coord.symm (Pi.single j (1 : k))).1 (α (x i))) := by
  rw [detHom_apply, ← LinearMap.det_toMatrix (Module.Basis.ofEquivFun hx.coord)]
  congr 1

omit hp in
/-- The image of a basis under an isomorphism is a basis. -/
theorem IsFreeProP.map (hx : IsFreeProP p x) (e : U ≃ₜ* V) : IsFreeProP p fun i => e (x i) := by
  refine ⟨hx.proP.congr e, fun H _ _ hH f => ?_⟩
  obtain ⟨φ, hφ, hu⟩ := hx.lift H hH f
  refine ⟨φ.comp (e.symm : V →ₜ* U), fun i => ?_, fun ψ hψ => ?_⟩
  · change φ (e.symm (e (x i))) = f i
    rw [e.symm_apply_apply, hφ]
  · have h1 := hu (ψ.comp (e : U →ₜ* V)) hψ
    ext v
    change ψ v = φ (e.symm v)
    rw [← h1]
    exact (congrArg ψ (e.apply_symm_apply v)).symm

omit hp in
theorem IsFreeProP.reindex {κ : Type} (hx : IsFreeProP p x) (e : κ ≃ ι) :
    IsFreeProP p fun i => x (e i) := by
  refine ⟨hx.proP, fun H _ _ hH f => ?_⟩
  obtain ⟨φ, hφ, hu⟩ := hx.lift H hH fun i => f (e.symm i)
  exact ⟨φ, fun i => (hφ _).trans (congrArg f (e.symm_apply_apply i)), fun ψ hψ => hu ψ fun i => by
    rw [← hψ, e.apply_symm_apply]⟩

/-- Two bases with the same index set differ by a unique automorphism. -/
theorem IsFreeProP.exists_aut_of_basis {y : ι → V} (hx : IsFreeProP p x) (hy : IsFreeProP p y) :
    ∃ e : U ≃ₜ* V, ∀ i, e (x i) = y i := by
  have := hx.proP.toProfin
  have := hy.proP.toProfin
  obtain ⟨φ, hφ, -⟩ := hx.lift V hy.proP y
  obtain ⟨ψ, hψ, -⟩ := hy.lift U hx.proP x
  have h1 : ψ.comp φ = ContinuousMonoidHom.id U := hx.generates.hom_ext fun i => by
    change ψ (φ (x i)) = x i
    rw [hφ, hψ]
  have h2 : φ.comp ψ = ContinuousMonoidHom.id V := hy.generates.hom_ext fun i => by
    change φ (ψ (y i)) = y i
    rw [hψ, hφ]
  exact ⟨{ toFun := φ, invFun := ψ, left_inv := DFunLike.congr_fun h1,
           right_inv := DFunLike.congr_fun h2, map_mul' := map_mul φ,
           continuous_toFun := φ.continuous_toFun, continuous_invFun := ψ.continuous_toFun }, hφ⟩

/-- A closed subgroup killed by no non-zero homomorphism to `ℤ/p` is the whole group. -/
theorem ProP.eq_top_of_chom (hU : ProP p U) {T : Subgroup U} (hT : IsClosed (T : Set U))
    (h : ∀ f : CHom U (ZMod p), (∀ u ∈ T, f.1 u = 0) → f = 0) : T = ⊤ := by
  by_contra hne
  obtain ⟨M, hTM, hMo, hM⟩ := hU.exists_index hT hne
  obtain ⟨χ, h1, h2⟩ := hU.exists_hom hMo hM
  have h3 := h (CHom.ofHom χ) fun u hu => congrArg Multiplicative.toAdd ((h1 u).2 (hTM hu))
  obtain ⟨g, hg⟩ := h2 (Multiplicative.ofAdd 1)
  have h4 : (CHom.ofHom χ).1 g = 0 := by rw [h3]; rfl
  rw [CHom.ofHom_apply, hg] at h4
  exact one_ne_zero h4

/-- A surjective endomorphism of a free pro-`p` group of finite rank is injective. -/
theorem IsFreeProP.injective_of_surjective [Finite ι] (hx : IsFreeProP p x) {φ : U →ₜ* U}
    (hφ : Function.Surjective φ) : Function.Injective φ := by
  have := hx.proP.toProfin
  rw [injective_iff_map_eq_one]
  intro u hu
  by_contra hne
  obtain ⟨N, hN⟩ := exists_openNormal_le (isOpen_compl_singleton (x := u)) (Ne.symm hne)
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen'
  have : DiscreteTopology (U ⧸ N.toSubgroup) :=
    inferInstanceAs (DiscreteTopology (U ⧸ N.toOpenSubgroup.toSubgroup))
  let P := U ⧸ N.toSubgroup
  have hP : ProP p P := ProP.of_finite (hx.proP.isPGroup N)
  have hev : Function.Injective fun (ψ : U →ₜ* P) (i : ι) => ψ (x i) := fun ψ ψ' h =>
    hx.generates.hom_ext (congrFun h)
  have : Finite (U →ₜ* P) := Finite.of_injective _ hev
  have hinj : Function.Injective fun ψ : U →ₜ* P => ψ.comp φ := fun ψ ψ' h => by
    ext v
    obtain ⟨v, rfl⟩ := hφ v
    exact DFunLike.congr_fun h v
  obtain ⟨ψ, hψ⟩ := Finite.surjective_of_injective hinj (mkOpen N)
  have h1 : mkOpen N u = 1 := by
    rw [← hψ]
    change ψ (φ u) = 1
    rw [hu, map_one]
  exact hN ((mkOpen_eq_one N u).1 h1) rfl

/-- A family with the index set of a basis that is not killed by a non-zero homomorphism to `ℤ/p`
is the image of the basis under an automorphism. -/
theorem IsFreeProP.exists_aut [Finite ι] (hx : IsFreeProP p x) {y : ι → U}
    (hy : ∀ f : CHom U (ZMod p), (∀ i, f.1 (y i) = 0) → f = 0) :
    ∃ α : U ≃ₜ* U, ∀ i, α (x i) = y i := by
  have := hx.proP.toProfin
  obtain ⟨φ, hφ, -⟩ := hx.lift U hx.proP y
  have hs : Function.Surjective φ := by
    refine (MonoidHom.range_eq_top (f := φ.toMonoidHom)).1 (hx.proP.eq_top_of_chom ?_ fun f hf => hy f fun i => ?_)
    · exact (isCompact_range φ.continuous_toFun).isClosed
    · exact hf _ ⟨x i, hφ i⟩
  let e : U ≃* U := MulEquiv.ofBijective φ ⟨hx.injective_of_surjective hs, hs⟩
  exact ⟨{ e with
    continuous_toFun := φ.continuous_toFun
    continuous_invFun :=
      (φ.continuous_toFun.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous }, hφ⟩

theorem IsFreeProP.of_chom [Finite ι] (hx : IsFreeProP p x) {y : ι → U}
    (hy : ∀ f : CHom U (ZMod p), (∀ i, f.1 (y i) = 0) → f = 0) : IsFreeProP p y := by
  obtain ⟨α, hα⟩ := hx.exists_aut hy
  have := hx.map α
  simpa only [hα] using this

end Basis

end FreeProPPerfectAutomorphisms
