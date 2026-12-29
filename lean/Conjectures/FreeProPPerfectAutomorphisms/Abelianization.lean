import Conjectures.FreeProPPerfectAutomorphisms.Hom
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The determinant on the abelianization

The other files define the determinant of an automorphism `α` of `U` by its action on the
continuous homomorphisms `U → k`.  Here we show that for `k = ℤ_p` this is the determinant of the
action on the abelianization `U / [U,U]`, where `[U,U]` is the closed commutator subgroup: for a free
pro-`p` group with basis `x_1, …, x_d` the abelianization is isomorphic to `ℤ_p ^ d` and the
determinant of the induced linear map of `ℤ_p ^ d` is `detHom U ℤ_[p] α`.
-/

namespace FreeProPPerfectAutomorphisms

variable {p : ℕ} [hp : Fact p.Prime]
variable {U : Type} [Group U] [TopologicalSpace U]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → U}

/-- The coordinates of an element of `U` in the abelianization. -/
noncomputable def IsFreeProP.coords (hx : IsFreeProP p x) : U →ₜ* (ι → Multiplicative ℤ_[p]) where
  toFun u i := Multiplicative.ofAdd ((hx.coord.symm (Pi.single i (1 : ℤ_[p]))).1 u)
  map_one' := funext fun _ => congrArg Multiplicative.ofAdd (CHom.map_one _)
  map_mul' u v := funext fun _ => congrArg Multiplicative.ofAdd (CHom.map_mul _ u v)
  continuous_toFun := continuous_pi fun i => (hx.coord.symm (Pi.single i (1 : ℤ_[p]))).2.1

omit [Fintype ι] in
theorem IsFreeProP.coords_basis (hx : IsFreeProP p x) (i : ι) :
    hx.coords (x i) = Pi.mulSingle i (Multiplicative.ofAdd 1) := by
  funext l
  change Multiplicative.ofAdd ((hx.coord.symm (Pi.single l (1 : ℤ_[p]))).1 (x i)) = _
  rw [hx.coord_symm_apply]
  by_cases h : l = i
  · subst h; simp
  · rw [Pi.single_eq_of_ne (Ne.symm h), Pi.mulSingle_eq_of_ne h]; rfl

theorem IsFreeProP.coords_surjective (hx : IsFreeProP p x) : Function.Surjective hx.coords := by
  refine (MonoidHom.range_eq_top (f := hx.coords.toMonoidHom)).1 (eq_top_iff.2 fun g _ => ?_)
  refine Subgroup.pi_mem_of_mulSingle_mem g fun i => ⟨ppow hx.proP (x i) (g i).toAdd, ?_⟩
  funext l
  change Multiplicative.ofAdd ((hx.coord.symm (Pi.single l (1 : ℤ_[p]))).1 _) = _
  rw [CHom.map_ppow, hx.coord_symm_apply]
  by_cases h : l = i
  · subst h
    rw [Pi.single_eq_same, mul_one, Pi.mulSingle_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne (Ne.symm h), mul_zero, Pi.mulSingle_eq_of_ne h]; rfl

/-- The kernel of the coordinates is the closed commutator subgroup. -/
theorem IsFreeProP.ker_coords (hx : IsFreeProP p x) [IsTopologicalGroup U] :
    hx.coords.toMonoidHom.ker = (commutator U).topologicalClosure := by
  have := hx.proP.toProfin
  refine le_antisymm (fun u hu => ?_) ?_
  · have hu0 : ∀ i, (hx.coord.symm (Pi.single i (1 : ℤ_[p]))).1 u = 0 := fun i =>
      congrArg Multiplicative.toAdd (congrFun hu i)
    change u ∈ closure (commutator U : Set U)
    rw [mem_closure_iff]
    intro O hO huO
    -- a finite quotient `U / N` that separates `u` from the complement of `O`
    obtain ⟨N, hN⟩ := exists_openNormal_le (G := U) (W := (fun g => u * g) ⁻¹' O)
      (hO.preimage (continuous_const.mul continuous_id)) (by simpa using huO)
    have hfin := N.toSubgroup.quotient_finite_of_isOpen N.isOpen'
    let H := U ⧸ N.toSubgroup
    let B := Abelianization H
    let _ : TopologicalSpace B := ⊥
    have hBd : DiscreteTopology B := ⟨rfl⟩
    have hfB : Finite B := Finite.of_surjective _ (QuotientGroup.mk'_surjective (commutator H))
    have hB : IsPGroup p B := (hx.proP.isPGroup N).of_surjective _
      (QuotientGroup.mk'_surjective (commutator H))
    have hBP : ProP p B := ProP.of_finite hB
    let π : U →ₜ* B :=
      { Abelianization.of.comp (QuotientGroup.mk' N.toSubgroup) with
        continuous_toFun := by
          have hd : DiscreteTopology H :=
            inferInstanceAs (DiscreteTopology (U ⧸ N.toOpenSubgroup.toSubgroup))
          exact (continuous_of_discreteTopology (f := (Abelianization.of : H →* B))).comp
            continuous_quot_mk }
    -- the same map, written in terms of the coordinates
    let ψ : U →ₜ* B :=
      { toFun := fun v => ∏ i, ppow hBP (π (x i)) ((hx.coord.symm (Pi.single i (1 : ℤ_[p]))).1 v)
        map_one' := Finset.prod_eq_one fun i _ => by rw [CHom.map_one, ppow_zero]
        map_mul' := fun v w => by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => by rw [CHom.map_mul, ppow_add]
        continuous_toFun := continuous_finsetProd _ fun i _ =>
          (ppowHom hBP (π (x i))).continuous_toFun.comp
            (hx.coord.symm (Pi.single i (1 : ℤ_[p]))).2.1 }
    have hπψ : π = ψ := hx.generates.hom_ext fun l => by
      change π (x l) = ∏ i, ppow hBP (π (x i)) ((hx.coord.symm (Pi.single i (1 : ℤ_[p]))).1 (x l))
      rw [Finset.prod_eq_single l]
      · rw [hx.coord_symm_apply, Pi.single_eq_same, ppow_one]
      · intro i _ hi
        rw [hx.coord_symm_apply, Pi.single_eq_of_ne (Ne.symm hi), ppow_zero]
      · exact fun h => absurd (Finset.mem_univ l) h
    have h1 : π u = 1 := by
      rw [hπψ]
      exact Finset.prod_eq_one fun i _ => by rw [hu0, ppow_zero]
    have h2 : (QuotientGroup.mk' N.toSubgroup u) ∈ commutator H := by
      rw [← Abelianization.ker_of H]; exact h1
    have h3 : commutator H = (commutator U).map (QuotientGroup.mk' N.toSubgroup) := by
      rw [commutator_def, commutator_def, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
    rw [h3] at h2
    obtain ⟨c, hc, hcu⟩ := h2
    refine ⟨c, ?_, hc⟩
    have h4 : u⁻¹ * c ∈ N.toSubgroup := QuotientGroup.eq.1 hcu.symm
    have h5 := hN h4
    change u * (u⁻¹ * c) ∈ O at h5
    rwa [mul_inv_cancel_left] at h5
  · refine Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker _) ?_
    exact isClosed_singleton.preimage hx.coords.continuous_toFun

/-- **The abelianization of a free pro-`p` group of rank `d` is `ℤ_p ^ d`.** -/
theorem IsFreeProP.exists_abelianization_equiv (hx : IsFreeProP p x) [IsTopologicalGroup U] :
    ∃ e : TopologicalAbelianization U ≃ₜ* (ι → Multiplicative ℤ_[p]),
      ∀ u : U, e (u : TopologicalAbelianization U) = hx.coords u := by
  have := hx.proP.toProfin
  let f : TopologicalAbelianization U →* (ι → Multiplicative ℤ_[p]) :=
    QuotientGroup.lift _ hx.coords.toMonoidHom fun u hu => by
      rw [← hx.ker_coords] at hu; exact hu
  have hf : ∀ u : U, f (u : TopologicalAbelianization U) = hx.coords u := fun _ => rfl
  have hfc : Continuous f := hx.coords.continuous_toFun.quotient_lift _
  have hfi : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro a ha
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
    rw [QuotientGroup.eq_one_iff, ← hx.ker_coords]
    exact ha
  have hfs : Function.Surjective f := fun g => by
    obtain ⟨u, hu⟩ := hx.coords_surjective g
    exact ⟨u, hu⟩
  let E := Equiv.ofBijective f ⟨hfi, hfs⟩
  have hE : Continuous E := hfc
  exact ⟨ContinuousMulEquiv.mk' (hE.homeoOfEquivCompactToT2) f.map_mul, hf⟩

/-- In the coordinates of a basis an automorphism `α` acts on `U / [U,U] ≅ ℤ_p ^ d` by a
`ℤ_p`-linear map with determinant `detHom U ℤ_[p] α`. -/
theorem IsFreeProP.exists_linearMap (hx : IsFreeProP p x) (α : U ≃ₜ* U) :
    ∃ L : (ι → ℤ_[p]) →ₗ[ℤ_[p]] (ι → ℤ_[p]),
      (∀ u, L (fun i => (hx.coords u i).toAdd) = fun i => (hx.coords (α u) i).toAdd) ∧
      LinearMap.det L = detHom U ℤ_[p] α := by
  let M : Matrix ι ι ℤ_[p] :=
    Matrix.of fun i j => (hx.coord.symm (Pi.single j (1 : ℤ_[p]))).1 (α (x i))
  refine ⟨Matrix.toLin' M.transpose, fun u => ?_, ?_⟩
  · funext j
    let g : CHom U ℤ_[p] := ∑ i, M i j • hx.coord.symm (Pi.single i (1 : ℤ_[p]))
    have hg : ∀ v, g.1 v = ∑ i, M i j * (hx.coord.symm (Pi.single i (1 : ℤ_[p]))).1 v := fun v => by
      simp [g, Finset.sum_apply]
    have h1 : CHom.pull ℤ_[p] (α : U →ₜ* U) (hx.coord.symm (Pi.single j (1 : ℤ_[p]))) = g := by
      refine hx.chom_ext fun l => ?_
      rw [hg, Finset.sum_eq_single l]
      · rw [hx.coord_symm_apply, Pi.single_eq_same, mul_one]; rfl
      · intro i _ hi
        rw [hx.coord_symm_apply, Pi.single_eq_of_ne (Ne.symm hi), mul_zero]
      · exact fun h => absurd (Finset.mem_univ l) h
    rw [Matrix.toLin'_apply]
    have h2 : (hx.coord.symm (Pi.single j (1 : ℤ_[p]))).1 (α u) = g.1 u :=
      congrFun (congrArg Subtype.val h1) u
    exact (hg u).symm.trans h2.symm
  · rw [LinearMap.det_toLin', Matrix.det_transpose, hx.detHom_eq_matrix]

/-- **The determinant on the abelianization.**  If `L` is the `ℤ_p`-linear map of `ℤ_p ^ d` that
describes the action of `α` on `U / [U,U]` in the coordinates of a basis, then
`det L = detHom U ℤ_[p] α`. -/
theorem IsFreeProP.det_eq_detHom (hx : IsFreeProP p x) (α : U ≃ₜ* U)
    (L : (ι → ℤ_[p]) →ₗ[ℤ_[p]] (ι → ℤ_[p]))
    (hL : ∀ u, L (fun i => (hx.coords u i).toAdd) = fun i => (hx.coords (α u) i).toAdd) :
    LinearMap.det L = detHom U ℤ_[p] α := by
  obtain ⟨L', hL', hd⟩ := hx.exists_linearMap α
  rw [← hd]
  congr 1
  refine LinearMap.ext fun c => ?_
  obtain ⟨u, hu⟩ := hx.coords_surjective fun i => Multiplicative.ofAdd (c i)
  have hc : c = fun i => (hx.coords u i).toAdd := by rw [hu]; rfl
  rw [hc, hL, hL']

end FreeProPPerfectAutomorphisms
