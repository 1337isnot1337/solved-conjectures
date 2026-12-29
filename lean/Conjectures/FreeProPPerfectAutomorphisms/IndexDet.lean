import Conjectures.FreeProPPerfectAutomorphisms.Schreier
import Mathlib.GroupTheory.Perm.Option
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Two determinants on a subgroup of index p

Let `x` be a basis of `U` adapted to the subgroup `V` of index `p`, and let `λ` be a unit of
`ℤ_[p]`.  We compute the determinant on `V` of the automorphisms `x_i ↦ x_i ^ λ` (it is `λ ^ p`)
and `t ↦ t ^ λ` (it is `λ` times a power of the sign of multiplication by `λ` on `ℤ/p`).
-/

namespace FreeProPPerfectAutomorphisms

variable {p : ℕ} [hp : Fact p.Prime]
variable {U V U' V' : Type} [Group U] [TopologicalSpace U] [Group V] [TopologicalSpace V]
  [Group U'] [TopologicalSpace U'] [Group V'] [TopologicalSpace V']

/-- `β` is the restriction of `e` to `V`. -/
def IsRestr (j : V →ₜ* U) (j' : V' →ₜ* U') (e : U ≃ₜ* U') (β : V ≃ₜ* V') : Prop :=
  ∀ v, j' (β v) = e (j v)

omit hp in
theorem exists_isRestr {j : V →ₜ* U} {j' : V' →ₜ* U'} (hj : Topology.IsOpenEmbedding j)
    (hj' : Topology.IsOpenEmbedding j') (e : U ≃ₜ* U')
    (h : ∀ u, e u ∈ j'.toMonoidHom.range ↔ u ∈ j.toMonoidHom.range) :
    ∃ β : V ≃ₜ* V', IsRestr j j' e β := by
  let r : j.toMonoidHom.range ≃ₜ* j'.toMonoidHom.range :=
    { toFun := fun u => ⟨e u, (h _).2 u.2⟩
      invFun := fun u => ⟨e.symm u, (h _).1 (by rw [e.apply_symm_apply]; exact u.2)⟩
      left_inv := fun u => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun u => Subtype.ext (e.apply_symm_apply _)
      map_mul' := fun u v => Subtype.ext (map_mul e _ _)
      continuous_toFun := (e.continuous_toFun.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.continuous_invFun.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨((embEquiv hj).trans r).trans (embEquiv hj').symm, fun v => ?_⟩
  rw [← embEquiv_apply hj']
  exact congrArg Subtype.val ((embEquiv hj').apply_symm_apply _)

omit hp in
theorem IsRestr.symm {j : V →ₜ* U} {j' : V' →ₜ* U'} {e : U ≃ₜ* U'} {β : V ≃ₜ* V'}
    (h : IsRestr j j' e β) : IsRestr j' j e.symm β.symm := fun v => by
  rw [ContinuousMulEquiv.eq_symm_apply, ← h, β.apply_symm_apply]

/-- An isomorphism that maps the elements `x_i` of an adapted basis into `V'` maps `V` onto
`V'`. -/
theorem exists_isRestr_of_basis {j : V →ₜ* U} {j' : V' →ₜ* U'} (hj : IsIndexP p j)
    (hj' : IsIndexP p j') {ι : Type} {x : Option ι → U} (hx : IsFreeProP p x)
    (hV : ∀ i, x (some i) ∈ j.toMonoidHom.range) (e : U ≃ₜ* U')
    (he : ∀ i, e (x (some i)) ∈ j'.toMonoidHom.range) : ∃ β : V ≃ₜ* V', IsRestr j j' e β := by
  refine exists_isRestr hj.emb hj'.emb e fun u => ?_
  obtain ⟨χ, h1, -⟩ := hj.exists_hom hx.proP
  obtain ⟨χ', h1', h2'⟩ := hj'.exists_hom (hx.proP.congr e)
  have ht : (χ (x none)).toAdd ≠ 0 := fun h => hj.notMem hx hV ((h1 _).1 h)
  have key : CHom.pull (ZMod p) (e : U →ₜ* U') (CHom.ofHom χ') =
      ((χ' (e (x none))).toAdd * (χ (x none)).toAdd⁻¹) • CHom.ofHom χ := by
    refine hx.chom_ext (Option.rec ?_ fun i => ?_)
    · change (χ' (e (x none))).toAdd =
        (χ' (e (x none))).toAdd * (χ (x none)).toAdd⁻¹ * (χ (x none)).toAdd
      rw [inv_mul_cancel_right₀ ht]
    · have h3 : χ (x (some i)) = 1 := (h1 _).2 (hV i)
      have h4 : χ' (e (x (some i))) = 1 := (h1' _).2 (he i)
      change (χ' (e (x (some i)))).toAdd = _ * (χ (x (some i))).toAdd
      rw [h3, h4, toAdd_one, mul_zero]
  have key' : ∀ u, (χ' (e u)).toAdd =
      (χ' (e (x none))).toAdd * (χ (x none)).toAdd⁻¹ * (χ u).toAdd :=
    fun u => congrFun (congrArg Subtype.val key) u
  rw [← h1, ← h1']
  have hc : (χ' (e (x none))).toAdd * (χ (x none)).toAdd⁻¹ ≠ 0 := by
    intro hc
    obtain ⟨g, hg⟩ := h2' (Multiplicative.ofAdd 1)
    obtain ⟨u, rfl⟩ := e.surjective g
    have := key' u
    rw [hg, hc, zero_mul] at this
    exact one_ne_zero this
  constructor
  · intro h
    have := key' u
    rw [h, toAdd_one] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hc
  · intro h
    have := key' u
    rw [h, toAdd_one, mul_zero] at this
    exact this

section Det

variable {k : Type} [CommRing k] [TopologicalSpace k] [IsTopologicalRing k] [Coef p k]

/-- The determinant of an automorphism that acts on a basis, modulo commutators, by a permutation
and scalars. -/
theorem IsFreeProP.detHom_monomial {κ : Type} [Fintype κ] [DecidableEq κ] {x : κ → U}
    (hx : IsFreeProP p x) (α : U ≃ₜ* U) (c : κ → k) (π : Equiv.Perm κ)
    (h : ∀ (f : CHom U k) i, f.1 (α (x i)) = c i * f.1 (x (π i))) :
    (detHom U k α : k) = (∏ i, c i) * ((Equiv.Perm.sign π : ℤˣ) : ℤ) := by
  rw [hx.detHom_eq_matrix, ← Matrix.det_permutation, ← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.of_apply, h, hx.coord_symm_apply, Matrix.diagonal_mul, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply]
  simp [Pi.single_apply, eq_comm]

omit [IsTopologicalRing k] in
theorem isUnit_red (l : ℤ_[p]ˣ) : IsUnit (Coef.red (l : ℤ_[p]) : k) := l.isUnit.map _

/-- The automorphism `x_o ↦ x_o ^ λ` that fixes the other elements of a basis. -/
theorem IsFreeProP.exists_scale {κ : Type} [Finite κ] {x : κ → U} (hx : IsFreeProP p x) (o : κ)
    (l : ℤ_[p]ˣ) :
    ∃ α : U ≃ₜ* U, α (x o) = ppow hx.proP (x o) l ∧ ∀ i, i ≠ o → α (x i) = x i := by
  classical
  have hy : ∀ f : CHom U (ZMod p),
      (∀ i, f.1 (if i = o then ppow hx.proP (x o) l else x i) = 0) → f = 0 := by
    intro f hf
    refine hx.chom_ext fun i => ?_
    by_cases hi : i = o
    · subst hi
      have := hf i
      simp only [ite_true, CHom.map_ppow] at this
      exact (isUnit_red l).mul_right_eq_zero.1 this
    · simpa [hi] using hf i
  obtain ⟨α, hα⟩ := hx.exists_aut hy
  exact ⟨α, by rw [hα]; simp, fun i hi => by rw [hα]; simp [hi]⟩

theorem IsFreeProP.detHom_scale {κ : Type} [Finite κ] {x : κ → U} (hx : IsFreeProP p x) {o : κ}
    {l : ℤ_[p]ˣ} {α : U ≃ₜ* U} (h1 : α (x o) = ppow hx.proP (x o) l)
    (h2 : ∀ i, i ≠ o → α (x i) = x i) : (detHom U k α : k) = Coef.red (l : ℤ_[p]) := by
  classical
  have := Fintype.ofFinite κ
  rw [hx.detHom_monomial α (fun i => if i = o then Coef.red (l : ℤ_[p]) else 1) 1]
  · simp
  · intro f i
    by_cases hi : i = o
    · subst hi; simp [h1, CHom.map_ppow]
    · simp [h2 i hi, hi]

variable {ι : Type} [Fintype ι] {x : Option ι → U} {z : Option (ι × ZMod p) → V}
  {j : V →ₜ* U} {α : U ≃ₜ* U} {β : V ≃ₜ* V}

/-- If `x_i ↦ x_i ^ λ` and the other basis elements are fixed, then the determinant on `V` is
`λ ^ p`. -/
theorem detHom_restr_scale_some (hx : IsFreeProP p x) (hj : IsIndexP p j)
    (hV : ∀ i, x (some i) ∈ j.toMonoidHom.range) (hβ : IsRestr j j α β)
    {o : ι} {l : ℤ_[p]ˣ} (h1 : α (x (some o)) = ppow hx.proP (x (some o)) l)
    (h2 : ∀ i, i ≠ some o → α (x i) = x i) :
    (detHom V k β : k) = Coef.red (l : ℤ_[p]) ^ p := by
  classical
  obtain ⟨z, hz⟩ := hj.exists_isSchreier hx.proP hV
  have hzf := hz.isFreeProP hx hj hV
  have h0 : α (x none) = x none := h2 none (by simp)
  rw [hzf.detHom_monomial β
    (fun q => q.elim 1 fun q => if q.1 = o then Coef.red (l : ℤ_[p]) else 1) 1]
  · simp only [Fintype.prod_option, Option.elim, one_mul, Equiv.Perm.sign_one, Units.val_one,
      Int.cast_one, mul_one, Fintype.prod_prod_type]
    rw [Finset.prod_eq_single o (fun i _ hi => by simp [hi]) (by simp)]
    simp
  · intro f q
    rcases q with _ | ⟨i, c⟩
    · have : β (z none) = z none := hj.emb.injective (by rw [hβ, hz.base, map_pow, h0])
      simp [this]
    · by_cases hi : i = o
      · subst hi
        have : β (z (some (i, c))) = ppow hzf.proP (z (some (i, c))) l := by
          refine hj.emb.injective ?_
          rw [hβ, map_ppow hzf.proP hx.proP, hz.conj, map_mul, map_mul, map_inv, map_pow, h0, h1]
          exact map_ppow hx.proP hx.proP
            ({ (MulAut.conj (x none ^ c.val)).toMonoidHom with
              continuous_toFun := by
                have := hx.proP.toProfin
                exact (continuous_const.mul continuous_id).mul continuous_const } : U →ₜ* U) _ _
        simp [this, CHom.map_ppow]
      · have : β (z (some (i, c))) = z (some (i, c)) := by
          refine hj.emb.injective ?_
          rw [hβ, hz.conj, map_mul, map_mul, map_inv, map_pow, h0, h2 _ (by simpa using hi)]
        simp [this, hi]

/-- The residue of a `p`-adic unit. -/
noncomputable def residue : ℤ_[p]ˣ →* (ZMod p)ˣ := Units.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- The sign of multiplication by a unit on `ℤ/p`. -/
def mulSign : (ZMod p)ˣ →* ℤˣ := Equiv.Perm.sign.comp
  { toFun := fun a => Units.mulLeft a
    map_one' := by ext; simp
    map_mul' := fun a b => by ext; simp [mul_assoc] }

/-- If `t ↦ t ^ λ` and the `x_i` are fixed, then the determinant on `V` is `λ * s ^ m`, where `m`
is the number of the `x_i` and `s` is the sign of multiplication by `λ` on `ℤ/p`. -/
theorem detHom_restr_scale_none (hx : IsFreeProP p x) (hj : IsIndexP p j)
    (hV : ∀ i, x (some i) ∈ j.toMonoidHom.range) (hβ : IsRestr j j α β)
    {l : ℤ_[p]ˣ} (h1 : α (x none) = ppow hx.proP (x none) l)
    (h2 : ∀ i, α (x (some i)) = x (some i)) :
    (detHom V k β : k) = Coef.red (l : ℤ_[p]) *
      ((mulSign (residue l) ^ Fintype.card ι : ℤˣ) : ℤ) := by
  classical
  obtain ⟨z, hz⟩ := hj.exists_isSchreier hx.proP hV
  have hzf := hz.isFreeProP hx hj hV
  have hU := hx.proP
  let σ : Equiv.Perm (ZMod p) := Units.mulLeft (residue l)
  rw [hzf.detHom_monomial β (fun q => q.elim (Coef.red (l : ℤ_[p])) fun _ => 1)
    (Equiv.optionCongr (Equiv.prodCongrRight fun _ : ι => σ))]
  · rw [Equiv.optionCongr_sign, Equiv.Perm.sign_prodCongrRight]
    simp only [Fintype.prod_option, Option.elim, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.card_univ]
    rfl
  · intro f q
    rcases q with _ | ⟨i, c⟩
    · have : β (z none) = ppow hzf.proP (z none) l := by
        refine hj.emb.injective ?_
        rw [hβ, map_ppow hzf.proP hU, hz.base, map_pow, h1, ← ppow_natCast hU, ← ppow_natCast hU,
          ← ppow_mul, ← ppow_mul, mul_comm]
      simp [this, CHom.map_ppow]
    · obtain ⟨m, hm⟩ : ∃ m : ℤ_[p], (l : ℤ_[p]) * ((c.val : ℕ) : ℤ_[p]) = (((σ c).val : ℕ) : ℤ_[p]) + (p : ℤ_[p]) * m := by
        have h3 : PadicInt.toZMod ((l : ℤ_[p]) * ((c.val : ℕ) : ℤ_[p]) - (((σ c).val : ℕ) : ℤ_[p])) = 0 := by
          rw [map_sub, map_mul, map_natCast, map_natCast, ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val]
          exact sub_self _
        rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
          Ideal.mem_span_singleton] at h3
        obtain ⟨m, hm⟩ := h3
        exact ⟨m, by rw [← hm]; ring⟩
      have h3 : ppow hU (x none) l ^ c.val =
          ppow hU (x none ^ p) m * x none ^ (σ c).val := by
        rw [← ppow_natCast hU, ← ppow_mul, hm, add_comm, ppow_add, ppow_mul, ppow_natCast,
          ppow_natCast]
      have : β (z (some (i, c))) = ppow hzf.proP (z none) m * z (some (i, σ c)) *
          (ppow hzf.proP (z none) m)⁻¹ := by
        refine hj.emb.injective ?_
        rw [hβ, map_mul, map_mul, map_inv, map_ppow hzf.proP hU, hz.conj, hz.conj, hz.base,
          map_mul, map_mul, map_inv, map_pow, h1, h2, h3]
        group
      rw [this, CHom.map_conj]
      simp

end Det

end FreeProPPerfectAutomorphisms
