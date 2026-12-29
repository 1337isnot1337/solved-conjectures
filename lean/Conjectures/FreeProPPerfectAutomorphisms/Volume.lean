import Conjectures.FreeProPPerfectAutomorphisms.ModP

/-!
# Volumes

Let `q : (ℤ/p)ˣ → A` be a homomorphism.  A *volume* on a free pro-`p` group `U` is a function on the
bases of `U` that is multiplied by `q (det α)` when an automorphism `α` is applied to the basis.  If
`q (-1) = 1` or if the rank of `U` is odd, then a volume on `U` determines a volume on every
subgroup of index `p`, by Lemma 1 (`exists_isStep`).  The result for a subgroup of index `p ^ 2`
does not depend on the intermediate subgroup (`diamond`).
-/

namespace FreeProPPerfectAutomorphisms

open Module

variable {p : ℕ} [hp : Fact p.Prime]
variable {U V U' V' : Type} [Group U] [TopologicalSpace U] [Group V] [TopologicalSpace V]
  [Group U'] [TopologicalSpace U'] [Group V'] [TopologicalSpace V']
variable {A : Type} [CommGroup A] {q : (ZMod p)ˣ →* A}

/-- The rank of a free pro-`p` group does not depend on the basis. -/
theorem rank_unique {n n' : ℕ} {x : Fin n → U} {y : Fin n' → U} (hx : IsFreeProP p x)
    (hy : IsFreeProP p y) : n = n' := by
  have h1 := Ext.finrank_chom (k := ZMod p) hx
  have h2 := Ext.finrank_chom (k := ZMod p) hy
  rw [Fintype.card_fin] at h1 h2
  exact h1.symm.trans h2

variable (U q) in
/-- A volume on `U`.  Only its values on bases matter. -/
structure Vol where
  /-- The value on a family of `n` elements. -/
  val : ∀ n : ℕ, (Fin n → U) → A
  val_aut : ∀ (n : ℕ) (x : Fin n → U), IsFreeProP p x → ∀ α : U ≃ₜ* U,
    val n (fun i => α (x i)) = q (detHom U (ZMod p) α) * val n x

namespace Vol

/-- Two volumes agree if they have the same values on all bases. -/
def Eqv (ω ω' : Vol U q) : Prop := ∀ n x, IsFreeProP p x → ω.val n x = ω'.val n x

theorem Eqv.symm {ω ω' : Vol U q} (h : Eqv ω ω') : Eqv ω' ω := fun n x hx => (h n x hx).symm

theorem Eqv.trans {ω ω' ω'' : Vol U q} (h : Eqv ω ω') (h' : Eqv ω' ω'') : Eqv ω ω'' :=
  fun n x hx => (h n x hx).trans (h' n x hx)

/-- Volumes that agree on one basis agree. -/
theorem eqv_of_val_eq {ω ω' : Vol U q} {n : ℕ} {x : Fin n → U} (hx : IsFreeProP p x)
    (h : ω.val n x = ω'.val n x) : Eqv ω ω' := by
  intro n' y hy
  obtain rfl := rank_unique hx hy
  obtain ⟨α, hα⟩ := hx.exists_aut_of_basis hy
  obtain rfl : (fun i => α (x i)) = y := funext hα
  rw [ω.val_aut _ _ hx, ω'.val_aut _ _ hx, h]

/-- Multiplication by a constant. -/
def smul (a : A) (ω : Vol U q) : Vol U q where
  val n x := a * ω.val n x
  val_aut n x hx α := by rw [ω.val_aut n x hx, mul_left_comm]

theorem exists_smul (ω ω' : Vol U q) {n : ℕ} {x : Fin n → U} (hx : IsFreeProP p x) :
    ∃ a, Eqv ω (smul a ω') :=
  ⟨ω.val n x / ω'.val n x, eqv_of_val_eq hx (div_mul_cancel _ _).symm⟩

theorem smul_cancel {a b : A} {ω : Vol U q} {n : ℕ} {x : Fin n → U} (hx : IsFreeProP p x)
    (h : Eqv (smul a ω) (smul b ω)) : a = b := mul_right_cancel (h n x hx)

/-- Transport along an isomorphism. -/
def push (e : U ≃ₜ* U') (ω : Vol U q) : Vol U' q where
  val n x := ω.val n fun i => e.symm (x i)
  val_aut n x hx α := by
    have h1 := ω.val_aut n (fun i => e.symm (x i)) (hx.map e.symm) ((e.trans α).trans e.symm)
    rw [← detHom_conj (α := (e.trans α).trans e.symm) (β := α) e fun u => e.apply_symm_apply _] at h1
    rw [← h1]
    congr 1
    funext i
    change _ = e.symm (α (e (e.symm (x i))))
    rw [e.apply_symm_apply]

theorem push_aut (ω : Vol U q) (α : U ≃ₜ* U) :
    Eqv (push α ω) (smul (q (detHom U (ZMod p) α))⁻¹ ω) := fun n x hx => by
  have h1 := ω.val_aut n (fun i => α.symm (x i)) (hx.map α.symm) α
  simp only [α.apply_symm_apply] at h1
  change ω.val n (fun i => α.symm (x i)) = _ * ω.val n x
  rw [h1, inv_mul_cancel_left]

open Classical in
/-- There is a volume with a given value on a given basis. -/
theorem exists_val (q : (ZMod p)ˣ →* A) {n : ℕ} {x : Fin n → U} (hx : IsFreeProP p x) (a : A) :
    ∃ ω : Vol U q, ω.val n x = a := by
  have := hx.proP.toProfin
  let P : ∀ n', (Fin n' → U) → (U ≃ₜ* U) → Prop := fun n' y α =>
    ∃ h : n' = n, ∀ i, y i = α (x (Fin.cast h i))
  have huniq : ∀ n' y α β, P n' y α → P n' y β → α = β := by
    rintro n' y α β ⟨h, h1⟩ ⟨h', h2⟩
    subst h
    have h3 := hx.generates.hom_ext (φ := (α : U →ₜ* U)) (ψ := (β : U →ₜ* U)) fun i =>
      (h1 i).symm.trans (h2 i)
    exact DFunLike.ext _ _ fun u => DFunLike.congr_fun h3 u
  let v : ∀ n', (Fin n' → U) → A := fun n' y =>
    if h : ∃ α, P n' y α then q (detHom U (ZMod p) h.choose) * a else a
  have hv : ∀ n' y α, P n' y α → v n' y = q (detHom U (ZMod p) α) * a := by
    intro n' y α h
    have h1 : ∃ α, P n' y α := ⟨α, h⟩
    change (if h : ∃ α, P n' y α then _ else _) = _
    rw [dite_eq_left h1, huniq _ _ _ _ h1.choose_spec h]
  refine ⟨⟨v, fun n' y hy α => ?_⟩, ?_⟩
  · obtain rfl := rank_unique hx hy
    obtain ⟨β, hβ⟩ := hx.exists_aut_of_basis hy
    rw [hv _ y β ⟨rfl, fun i => (hβ i).symm⟩, hv _ _ (α * β) ⟨rfl, fun i => ?_⟩, map_mul, map_mul,
      mul_assoc]
    exact congrArg α (hβ i).symm
  · exact (hv n x 1 ⟨rfl, fun _ => rfl⟩).trans (by rw [map_one, map_one, one_mul])

end Vol

/-! ### Passage to a subgroup of index `p` -/

/-- A fixed numbering of the Schreier basis. -/
noncomputable def schreierEquiv (p m : ℕ) [Fact p.Prime] :
    Fin (p * m + 1) ≃ Option (Fin m × ZMod p) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_option, Fintype.card_prod, ZMod.card, Fintype.card_fin, Fintype.card_fin,
      mul_comm])

/-- `ω'` is the volume on `V` that belongs to the volume `ω` on `U`: its value on the Schreier basis
of an adapted basis `x` is the value of `ω` on `x`. -/
def IsStep (j : V →ₜ* U) (ω : Vol U q) (ω' : Vol V q) : Prop :=
  ∀ (m : ℕ) (x : Option (Fin m) → U), IsFreeProP p x → (∀ i, x (some i) ∈ j.toMonoidHom.range) →
    ∀ z : Option (Fin m × ZMod p) → V, IsSchreier j x z →
      ω'.val (p * m + 1) (fun i => z (schreierEquiv p m i)) =
        ω.val (m + 1) (fun i => x (finSuccEquiv m i))

/-- The hypothesis under which the sign in Lemma 1 does not matter. -/
def SignOK (q : (ZMod p)ˣ →* A) (r : ℕ) : Prop := q (-1) = 1 ∨ Odd r

theorem map_signUnit_pow {m : ℕ} (hq : SignOK q (m + 1)) (s : ℤˣ) : q (signUnit s ^ m) = 1 := by
  rcases hq with h | h
  · rcases Int.units_eq_one_or s with h1 | h1
    · rw [h1, map_one, one_pow, map_one]
    · have : (signUnit (-1) : (ZMod p)ˣ) = -1 := Units.ext (by rw [signUnit_coe]; simp)
      rw [h1, this, map_pow, h, one_pow]
  · have hm : Even m := by
      rcases Nat.even_or_odd m with h1 | h1
      · exact h1
      · exact absurd h (Nat.not_odd_iff_even.2 h1.add_one)
    rw [← map_pow, Int.units_pow_eq_pow_mod_two, Nat.even_iff.1 hm, pow_zero, map_one, map_one]

theorem map_detHom_restr {m : ℕ} (hq : SignOK q (m + 1)) {x : Option (Fin m) → U}
    (hx : IsFreeProP p x) {j : V →ₜ* U} (hj : IsIndexP p j) {α : U ≃ₜ* U} {β : V ≃ₜ* V}
    (h : IsRestr j j α β) : q (detHom V (ZMod p) β) = q (detHom U (ZMod p) α) := by
  obtain ⟨s, hs⟩ := detHom_restr hx hj h
  rw [hs, map_mul, map_signUnit_pow hq, mul_one]

omit hp in
theorem IsSchreier.map [Fact p.Prime] {ι : Type} {x : Option ι → U} {z : Option (ι × ZMod p) → V}
    {j : V →ₜ* U} {j' : V' →ₜ* U'} (hz : IsSchreier j x z) {e : U ≃ₜ* U'} {β : V ≃ₜ* V'}
    (h : IsRestr j j' e β) : IsSchreier j' (fun i => e (x i)) fun i => β (z i) :=
  ⟨by rw [h, hz.base, map_pow], fun i c => by
    rw [h, hz.conj, map_mul, map_mul, map_inv, map_pow]⟩

theorem exists_isStep {m : ℕ} (hq : SignOK q (m + 1)) {x : Fin (m + 1) → U} (hx : IsFreeProP p x)
    {j : V →ₜ* U} (hj : IsIndexP p j) (ω : Vol U q) : ∃ ω' : Vol V q, IsStep j ω ω' := by
  have hU := hx.proP
  have := hU.toProfin
  obtain ⟨y, hy, hyV⟩ := exists_adapted (hx.reindex (finSuccEquiv m).symm) hj
  obtain ⟨z, hz⟩ := hj.exists_isSchreier hU hyV
  have hzf := hz.isFreeProP hy hj hyV
  obtain ⟨ω', hω'⟩ := Vol.exists_val q (hzf.reindex (schreierEquiv p m))
    (ω.val (m + 1) fun i => y (finSuccEquiv m i))
  refine ⟨ω', fun m' x' hx' hxV' z' hz' => ?_⟩
  obtain rfl : m' = m := Nat.succ_injective (rank_unique (hx'.reindex (finSuccEquiv m')) hx)
  obtain ⟨α, hα⟩ := hy.exists_aut_of_basis hx'
  obtain ⟨β, hβ⟩ := exists_isRestr_of_basis hj hj hy hyV α fun i => by rw [hα]; exact hxV' i
  obtain rfl : (fun i => α (y i)) = x' := funext hα
  have hzz : z' = fun i => β (z i) := by
    have h1 := hz.map hβ
    funext i
    refine hj.emb.injective ?_
    rcases i with _ | ⟨i, c⟩
    · rw [hz'.base, h1.base]
    · rw [hz'.conj, h1.conj]
  rw [hzz, ω'.val_aut _ _ (hzf.reindex _), hω', ω.val_aut _ _ (hy.reindex _),
    map_detHom_restr hq hy hj hβ]

theorem IsStep.unique {m : ℕ} {x : Fin (m + 1) → U} (hx : IsFreeProP p x)
    {j : V →ₜ* U} (hj : IsIndexP p j) {ω₁ ω₂ : Vol U q} {ω₁' ω₂' : Vol V q}
    (h₁ : IsStep j ω₁ ω₁') (h₂ : IsStep j ω₂ ω₂') (h : Vol.Eqv ω₁ ω₂) : Vol.Eqv ω₁' ω₂' := by
  obtain ⟨y, hy, hyV⟩ := exists_adapted (hx.reindex (finSuccEquiv m).symm) hj
  obtain ⟨z, hz⟩ := hj.exists_isSchreier hx.proP hyV
  refine Vol.eqv_of_val_eq ((hz.isFreeProP hy hj hyV).reindex (schreierEquiv p m)) ?_
  rw [h₁ m y hy hyV z hz, h₂ m y hy hyV z hz]
  exact h _ _ (hy.reindex _)

theorem IsStep.congr {j : V →ₜ* U} {ω₁ ω₂ : Vol U q} {ω' : Vol V q}
    (h₁ : IsStep j ω₁ ω') (h : Vol.Eqv ω₁ ω₂) : IsStep j ω₂ ω' := fun m x hx hV z hz =>
  (h₁ m x hx hV z hz).trans (h _ _ (hx.reindex _))

theorem IsStep.smul {j : V →ₜ* U} {ω : Vol U q} {ω' : Vol V q}
    (h : IsStep j ω ω') (a : A) : IsStep j (Vol.smul a ω) (Vol.smul a ω') := fun m x hx hV z hz =>
  congrArg (a * ·) (h m x hx hV z hz)

theorem IsStep.push {j : V →ₜ* U} {j' : V' →ₜ* U'} {e : U ≃ₜ* U'} {β : V ≃ₜ* V'}
    (hβ : IsRestr j j' e β) {ω : Vol U q} {ω' : Vol V q} (h : IsStep j ω ω') :
    IsStep j' (Vol.push e ω) (Vol.push β ω') := fun m x hx hV z hz => by
  refine h m (fun i => e.symm (x i)) (hx.map e.symm) (fun i => ?_) (fun i => β.symm (z i))
    (hz.map hβ.symm)
  obtain ⟨v, hv⟩ := hV i
  exact ⟨β.symm v, (hβ.symm v).trans (congrArg e.symm hv)⟩

/-! ### Independence of the intermediate subgroup -/

section Diamond

/-- The determinant modulo `p` of the automorphism that exchanges two basis elements, on the
intersection of two subgroups of index `p`. -/
theorem detHom_swap {m : ℕ} {x : Fin (m + 1) → U} (hx : IsFreeProP p x)
    {W : Type} [Group W] [TopologicalSpace W] {j : W →ₜ* U} (hj : Topology.IsOpenEmbedding j)
    (hN : j.toMonoidHom.range.Normal) (hidx : Odd j.toMonoidHom.range.index)
    {a b : Fin (m + 1)} (hab : a ≠ b) {σ : U ≃ₜ* U} (hσ : ∀ i, σ (x i) = x (Equiv.swap a b i))
    {γ : W ≃ₜ* W} (hγ : IsRestr j j σ γ) (hq : SignOK q (m + 1)) :
    q (detHom W (ZMod p) γ) = q (detHom U (ZMod p) σ) := by
  classical
  have hU := hx.proP
  have := hU.toProfin
  have hdU : detHom U (ZMod p) σ = -1 := by
    refine Units.ext ?_
    rw [hx.detHom_monomial σ (fun _ => 1) (Equiv.swap a b) fun f i => by rw [hσ, one_mul],
      Equiv.Perm.sign_swap hab]
    simp
  rw [hdU]
  have := (hU.of_emb hj).toProfin
  rcases hq with hq | hq
  · -- the determinant is `±1`
    have hσ2 : ∀ u, σ (σ u) = u := by
      have h1 := hx.generates.hom_ext (φ := ((σ * σ : U ≃ₜ* U) : U →ₜ* U))
        (ψ := ContinuousMonoidHom.id U) fun i => by
          change σ (σ (x i)) = x i
          rw [hσ, hσ, Equiv.swap_apply_self]
      exact fun u => DFunLike.congr_fun h1 u
    have h2 : γ * γ = 1 := DFunLike.ext _ _ fun w => hj.injective (by
      change j (γ (γ w)) = j w
      rw [hγ, hγ, hσ2])
    have h3 : detHom W (ZMod p) γ * detHom W (ZMod p) γ = 1 := by rw [← map_mul, h2, map_one]
    have h4 : (detHom W (ZMod p) γ : ZMod p) * detHom W (ZMod p) γ = 1 := congrArg Units.val h3
    rcases mul_self_eq_one_iff.1 h4 with h5 | h5
    · rw [show detHom W (ZMod p) γ = 1 from Units.ext h5, map_one, hq]
    · rw [show detHom W (ZMod p) γ = -1 from Units.ext h5]
  · congr 1
    have hfin := Subgroup.quotient_finite_of_isOpen j.toMonoidHom.range hj.isOpen_range
    have := Fintype.ofFinite (U ⧸ j.toMonoidHom.range)
    have hσN : ∀ u ∈ j.toMonoidHom.range, σ u ∈ j.toMonoidHom.range := by
      rintro _ ⟨w, rfl⟩; exact ⟨γ w, hγ w⟩
    have hσN' : ∀ u ∈ j.toMonoidHom.range, σ.symm u ∈ j.toMonoidHom.range := by
      rintro _ ⟨w, rfl⟩; exact ⟨γ.symm w, hγ.symm w⟩
    let π : Equiv.Perm (U ⧸ j.toMonoidHom.range) :=
      { toFun := QuotientGroup.map _ _ (σ : U ≃* U).toMonoidHom hσN
        invFun := QuotientGroup.map _ _ (σ.symm : U ≃* U).toMonoidHom hσN'
        left_inv := fun c => by
          obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective c
          exact congrArg _ (σ.symm_apply_apply u)
        right_inv := fun c => by
          obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective c
          exact congrArg _ (σ.apply_symm_apply u) }
    have hπ : ∀ u : U, π u = (σ u : U) := fun u => rfl
    have h1 := Ext.det_pull (k := ZMod p) hx hj hγ
    rw [Ext.det_ker_eq_sign hj hγ π hπ, Ext.det_pull_eq hx hj hγ
      (LinearMap.funLeft (ZMod p) (ZMod p) (Equiv.prodCongr π (Equiv.swap a b))) ?_, det_perm,
      show Equiv.prodCongr π (Equiv.swap a b) = (Equiv.prodCongr π 1) *
        (Equiv.prodCongr 1 (Equiv.swap a b)) from rfl, map_mul] at h1
    · have e1 : Equiv.Perm.sign (Equiv.prodCongr π (1 : Equiv.Perm (Fin (m + 1)))) =
          Equiv.Perm.sign π := by
        rw [show Equiv.prodCongr π (1 : Equiv.Perm (Fin (m + 1))) =
          Equiv.prodCongrLeft (fun _ => π) from rfl, Equiv.Perm.sign_prodCongrLeft,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.units_pow_eq_pow_mod_two,
          Nat.odd_iff.1 hq, pow_one]
      have e2 : Equiv.Perm.sign (Equiv.prodCongr (1 : Equiv.Perm (U ⧸ j.toMonoidHom.range))
          (Equiv.swap a b)) = -1 := by
        rw [show Equiv.prodCongr (1 : Equiv.Perm (U ⧸ j.toMonoidHom.range)) (Equiv.swap a b) =
          Equiv.prodCongrRight (fun _ => Equiv.swap a b) from rfl, Equiv.Perm.sign_prodCongrRight,
          Finset.prod_const, Finset.card_univ, Equiv.Perm.sign_swap hab, ← Nat.card_eq_fintype_card]
        exact hidx.neg_one_pow
      rw [e1, e2] at h1
      refine Units.ext ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h2 | h2
      · rw [h2] at h1; simpa using h1.symm
      · rw [h2] at h1
        have h3 : (1 : ZMod p) = -detHom W (ZMod p) γ := by simpa using h1
        rw [Units.val_neg, Units.val_one, h3, neg_neg]
    · intro φ
      funext c
      obtain ⟨c, i⟩ := c
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective c
      rw [Ext.incr_apply, Ext.pull_apply, Ext.pull_apply, map_mul, hσ]
      exact (Ext.incr_apply x φ (σ w) (Equiv.swap a b i)).symm

/-- **The volume on a subgroup of index `p ^ 2` does not depend on the intermediate subgroup.** -/
theorem diamond (hp2 : p ≠ 2) {m : ℕ} (hq : SignOK q (m + 1)) {x : Fin (m + 1) → U}
    (hx : IsFreeProP p x) {V₁ V₂ W : Type} [Group V₁] [TopologicalSpace V₁] [Group V₂]
    [TopologicalSpace V₂] [Group W] [TopologicalSpace W] {j₁ : V₁ →ₜ* U} {j₂ : V₂ →ₜ* U}
    {i₁ : W →ₜ* V₁} {i₂ : W →ₜ* V₂} (hj₁ : IsIndexP p j₁) (hj₂ : IsIndexP p j₂)
    (hi₁ : IsIndexP p i₁) (hi₂ : IsIndexP p i₂) (hc : ∀ w, j₁ (i₁ w) = j₂ (i₂ w))
    (hne : j₁.toMonoidHom.range ≠ j₂.toMonoidHom.range)
    (hinf : ∀ u, u ∈ j₁.toMonoidHom.range → u ∈ j₂.toMonoidHom.range →
      u ∈ (j₁.comp i₁).toMonoidHom.range)
    {ω : Vol U q} {ω₁ : Vol V₁ q} {ω₂ : Vol V₂ q} {τ₁ τ₂ : Vol W q} (h₁ : IsStep j₁ ω ω₁)
    (h₁' : IsStep i₁ ω₁ τ₁) (h₂ : IsStep j₂ ω ω₂) (h₂' : IsStep i₂ ω₂ τ₂) : Vol.Eqv τ₁ τ₂ := by
  classical
  have hU := hx.proP
  have := hU.toProfin
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := by
    rcases m with _ | n
    · exfalso
      obtain ⟨f, hf0, hf⟩ := hj₁.exists_chom hU
      obtain ⟨g, hg0, hg⟩ := hj₂.exists_chom hU
      have h0 : ∀ i : Fin (0 + 1), i = 0 := fun i => Fin.fin_one_eq_zero i
      let e : CHom U (ZMod p) := hx.coord.symm fun _ => 1
      have key : ∀ {f : CHom U (ZMod p)}, f ≠ 0 → ∀ u, f.1 u = 0 ↔ e.1 u = 0 := by
        intro f hf u
        have h3 : f.1 (x 0) ≠ 0 := fun h => hf (hx.chom_ext fun i => by
          rw [h0 i, h]; rfl)
        have h1 : f = f.1 (x 0) • e := hx.chom_ext fun i => by
          change _ = f.1 (x 0) * e.1 (x i)
          rw [hx.coord_symm_apply, h0 i, mul_one]
        have h2 : f.1 u = f.1 (x 0) * e.1 u := congrFun (congrArg Subtype.val h1) u
        rw [h2]
        simp [h3]
      exact hne (Subgroup.ext fun u => by rw [← hf, ← hg, key hf0, key hg0])
    · exact ⟨n, rfl⟩
  obtain ⟨y, hy, hy1, hy2⟩ := exists_adapted_pair
    ((hx.reindex (finSuccEquiv (n + 1)).symm).reindex (Equiv.optionCongr (finSuccEquiv n)).symm)
    hj₁ hj₂ hne
  let E : Fin (n + 1 + 1) ≃ Option (Option (Fin n)) :=
    (finSuccEquiv (n + 1)).trans (Equiv.optionCongr (finSuccEquiv n))
  obtain ⟨σ, hσ⟩ := hy.exists_aut_of_basis (hy.reindex (Equiv.swap none (some none)))
  have hσ1 : ∀ i, σ (y (some i)) ∈ j₂.toMonoidHom.range := fun i => by
    rw [hσ]
    refine hy2 _ fun h => ?_
    rw [← Equiv.swap_apply_left none (some none)] at h
    exact Option.some_ne_none _ ((Equiv.swap _ _).injective h)
  obtain ⟨β, hβ⟩ := exists_isRestr_of_basis hj₁ hj₂ hy hy1 σ hσ1
  have hσ2 : ∀ u, σ (σ u) = u := by
    have h1 := hy.generates.hom_ext (φ := ((σ * σ : U ≃ₜ* U) : U →ₜ* U))
      (ψ := ContinuousMonoidHom.id U) fun i => by
        change σ (σ (y i)) = y i
        rw [hσ, hσ, Equiv.swap_apply_self]
    exact fun u => DFunLike.congr_fun h1 u
  have hβr : ∀ u, σ u ∈ j₂.toMonoidHom.range ↔ u ∈ j₁.toMonoidHom.range := fun u => by
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨β.symm v, (hβ.symm v).trans ((congrArg σ.symm hv).trans (σ.symm_apply_apply u))⟩
    · rintro ⟨v, rfl⟩; exact ⟨β v, hβ v⟩
  have hβr' : ∀ u, σ u ∈ j₁.toMonoidHom.range ↔ u ∈ j₂.toMonoidHom.range := fun u => by
    rw [← hβr, hσ2]
  have hW : ∀ u, u ∈ (j₁.comp i₁).toMonoidHom.range ↔
      u ∈ j₁.toMonoidHom.range ∧ u ∈ j₂.toMonoidHom.range := fun u => by
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨⟨i₁ w, rfl⟩, ⟨i₂ w, (hc w).symm⟩⟩
    · rintro ⟨h1, h2⟩; exact hinf u h1 h2
  have hemb : Topology.IsOpenEmbedding (j₁.comp i₁) := hj₁.emb.comp hi₁.emb
  obtain ⟨γ, hγ⟩ := exists_isRestr hemb hemb σ fun u => by
    rw [hW, hW, hβr, hβr', and_comm]
  have hγ' : IsRestr i₁ i₂ β γ := fun w => hj₂.emb.injective (by
    rw [← hc, hβ]; exact hγ w)
  have hN₁ := hU.normal_of_index hj₁.emb.isOpen_range hj₁.index
  have hN₂ := hU.normal_of_index hj₂.emb.isOpen_range hj₂.index
  have hN : (j₁.comp i₁).toMonoidHom.range.Normal := ⟨fun u hu v => by
    rw [hW] at hu ⊢
    exact ⟨hN₁.conj_mem u hu.1 v, hN₂.conj_mem u hu.2 v⟩⟩
  have hidx : Odd (j₁.comp i₁).toMonoidHom.range.index := by
    have h1 : (j₁.comp i₁).toMonoidHom.range = i₁.toMonoidHom.range.map j₁.toMonoidHom :=
      MonoidHom.range_comp _ _
    rw [h1, Subgroup.index_map_of_injective _ hj₁.emb.injective, hi₁.index, hj₁.index]
    have := hp.1.odd_of_ne_two hp2
    exact this.mul this
  have hdet := detHom_swap (q := q) (hy.reindex E) hemb hN hidx
    (a := E.symm none) (b := E.symm (some none))
    (fun h => Option.some_ne_none _ (E.symm.injective h).symm) (σ := σ) (fun i => by
      rw [hσ]
      congr 1
      simpa using (E.injective.map_swap (E.symm none) (E.symm (some none)) i).symm) hγ hq
  let c := (q (detHom U (ZMod p) σ))⁻¹
  have e1 : Vol.Eqv (Vol.push β ω₁) (Vol.smul c ω₂) :=
    (h₁.push hβ).unique hx hj₂ (h₂.smul c) (Vol.push_aut ω σ)
  obtain ⟨z, hz⟩ := exists_basis_of_isOpenEmbedding _ hx hj₂.emb hj₂.index
  obtain ⟨z', hz'⟩ := exists_basis_of_isOpenEmbedding _ hz hi₂.emb hi₂.index
  have e2 : Vol.Eqv (Vol.push γ τ₁) (Vol.smul c τ₂) :=
    (h₁'.push hγ').unique hz hi₂ (h₂'.smul c) e1
  have e3 := (Vol.push_aut τ₁ γ).symm.trans e2
  rw [hdet] at e3
  exact fun n x hx => mul_left_cancel (e3 n x hx)

end Diamond

end FreeProPPerfectAutomorphisms
