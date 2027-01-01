import Conjectures.InnerAutomorphismsNotClosed.Amalgam
import Conjectures.InnerAutomorphismsNotClosed.LemmaSeven

/-!
# Section 6: the group `G`

`Choice p` collects the choices of Lemmas 5 and 6.  For `d : Choice p` we define

* `M1 p = J Y₀`, a subgroup of `E`, and `Ysh p = Y^♯ = θ⁻¹(D)`, a subgroup of `Y`;
* `M2 d = Y^♯ ⋊ Q`;
* `MM d`, the amalgam of `M1 p` and `M2 d` over `Y^♯ ⋊ ⟨ρ₃⟩`;
* `Csh d = C^♯ = C ∩ M₁` and `GG d`, the amalgam of two copies of `MM d` over `C^♯`, where
  `c^{(1)} = σ(c)^{(2)}`.

The homomorphisms `ee d i` and `qq d i` from `M₁` and `Q` to the two copies of `M` in `G` are indexed
by `i : Bool`; the first copy has the index `true`.
-/

namespace InnerAutomorphismsNotClosed

open Filter Topology
open FreeProPPerfectAutomorphisms FreeProPCommensuratorRank

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
/-- The choices of Lemmas 5 and 6. -/
structure Choice where
  ne_two : p ≠ 2
  /-- The element `X`. -/
  X : YY p
  /-- The open subgroup `C` of `A`. -/
  C : Subgroup (EE p)
  /-- The automorphism `σ` of `C`. -/
  σ : C ≃ₜ* C
  /-- The topological basis of `P`. -/
  δ : ℕ → PP p
  /-- The convergent basis of `Y`. -/
  b : BI → YY p
  X_mem : (X : EE p) ∈ Y0 p
  C_open : ∃ W : Set (EE p), IsOpen W ∧ (C : Set (EE p)) = (AA p : Set (EE p)) ∩ W
  x_mem_C : je p (xJ p) ∈ C
  X_mem_C : (X : EE p) ∈ C
  σ_σ : ∀ c, σ (σ c) = c
  σ_x : σ ⟨_, x_mem_C⟩ = ⟨_, X_mem_C⟩
  σ_mem : ∀ c : C, (σ c : EE p) * (c : EE p)⁻¹ ∈ A0 p
  basis_δ : IsTopBasis δ
  basis_b : IsConvBasis p b
  b_X : b (Sum.inl (0, 1)) = X
  theta_w : ∀ n s, theta p (b (Sum.inl (n, s))) = 1
  theta_a : ∀ m s, theta p (b (Sum.inr (m, s))) = δ m
  conj_b : ∀ i, conjY (je p rhoJ) (b i) = b (lmul r3 i)

/-- Lemmas 5 and 6: there are choices as above. -/
theorem nonempty_choice (h2 : p ≠ 2) : Nonempty (Choice p) := by
  obtain ⟨X, C, x', X', σ, h3, h4, h5, ⟨W, hW, hCW⟩, h7, h8, h9, hχ, hψ⟩ := lemma5 (p := p) h2
  obtain ⟨δ, hδ⟩ := exists_isTopBasis (p := p)
  obtain ⟨b, h10, h11, h12, h13, h14⟩ := lemma6 h2 h3 hχ hψ hδ
  exact ⟨{
    ne_two := h2, X := X, C := C, σ := σ, δ := δ, b := b, X_mem := h3
    C_open := ⟨W, hW, by rw [hCW, Subgroup.coe_inf]⟩
    x_mem_C := h4 ▸ x'.2
    X_mem_C := h5 ▸ X'.2
    σ_σ := h7
    σ_x := by
      have h15 : (⟨_, h4 ▸ x'.2⟩ : C) = x' := Subtype.ext h4.symm
      have h16 : (⟨_, h5 ▸ X'.2⟩ : C) = X' := Subtype.ext h5.symm
      rw [h15, h16, h8]
    σ_mem := h9
    basis_δ := hδ, basis_b := h10, b_X := h11, theta_w := h12, theta_a := h13, conj_b := h14 }⟩

/-! ### The groups `M₁` and `Y^♯` -/

variable (p) in
/-- The group `M₁ = J Y₀`. -/
noncomputable def M1 : Subgroup (EE p) := (je p).range ⊔ Y0 p

variable (p) in
/-- The group `Y^♯ = θ⁻¹(D)`, as a subgroup of `Y`. -/
noncomputable def Ysh : Subgroup (YY p) := (DD p).comap (theta p)

theorem je_mem_M1 (g : JJ p) : je p g ∈ M1 p := Subgroup.mem_sup_left ⟨g, rfl⟩
theorem Y0_le_M1 : Y0 p ≤ M1 p := le_sup_right

/-- `M₁ ∩ Y = Y^♯`. -/
theorem mem_M1_iff {y : YY p} : (y : EE p) ∈ M1 p ↔ y ∈ Ysh p := by
  constructor
  · intro h
    obtain ⟨_, ⟨g, rfl⟩, z, hz, h1⟩ := Subgroup.mem_sup_of_normal_right.1 h
    have h2 : je p g = y * z⁻¹ := by rw [← h1, mul_inv_cancel_right]
    have h3 : je p g ∈ YY p := h2 ▸ mul_mem y.2 (inv_mem (Y0_le p hz))
    refine ⟨⟨_, h3⟩, ⟨g, lemma3a.1 h3, rfl⟩, ?_⟩
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul, theta_eq_one]
    change (je p g)⁻¹ * (y : EE p) ∈ Y0 p
    rwa [← h1, inv_mul_cancel_left]
  · rintro ⟨n, ⟨g, hg, h1⟩, h2⟩
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul, theta_eq_one] at h2
    have h3 : (y : EE p) = n * ((n⁻¹ * y : YY p) : EE p) := by
      rw [← Subgroup.coe_mul, mul_inv_cancel_left]
    rw [h3]
    exact mul_mem (by rw [show (n : EE p) = je p g from h1.symm]; exact je_mem_M1 g) (Y0_le_M1 h2)

theorem A0_le_M1 : A0 p ≤ M1 p := sup_le Y0_le_M1 ((Subgroup.zpowers_le).2 (je_mem_M1 _))

/-- The inclusion of `Y^♯` in `M₁`. -/
noncomputable def yM : Ysh p →* M1 p where
  toFun y := ⟨y.1, mem_M1_iff.2 y.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The inclusion of `Y₀` in `M₁`. -/
noncomputable def y0M : Y0 p →* M1 p := Subgroup.inclusion Y0_le_M1

variable (p) in
/-- The element `ρ` of `M₁`. -/
noncomputable def rM : M1 p := ⟨_, je_mem_M1 rhoJ⟩

theorem rM_mul_self : rM p * rM p = 1 := Subtype.ext (by
  change je p rhoJ * je p rhoJ = 1
  rw [← map_mul, rhoJ_mul_self, map_one])

theorem rho_notMem (h2 : p ≠ 2) : je p rhoJ ∉ YY p := fun h => by
  have h1 : jH p rhoH ∈ cong p 1 := by
    have : al p rhoJ ∈ cong p 1 := NJ_le p (lemma3a.1 h)
    rwa [rhoJ, al_io_zero] at this
  exact rhoH_ne_one h2 (eq_one_of_jH_mem h1)

/-- The homomorphism from `{1, -1}` that is given by an involution. -/
def invHom {G : Type} [Group G] (u : G) (hu : u * u = 1) : ℤˣ →* G where
  toFun z := if z = 1 then 1 else u
  map_one' := rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp [hu]

theorem invHom_neg {G : Type} [Group G] (u : G) (hu : u * u = 1) : invHom u hu (-1) = u := rfl

/-- The homomorphism that maps one member of a convergent basis to 1 and the others to 0. -/
theorem IsConvBasis.exists_eps {ι F : Type} [DecidableEq ι] [Group F] [TopologicalSpace F] {b : ι → F}
    (hb : IsConvBasis p b) (i : ι) :
    ∃ ε : CHom F (ZMod p), ∀ j, ε.1 (b j) = if j = i then 1 else 0 := by
  obtain ⟨φ, hφ⟩ := hb.exists_hom proP_zmod
    (fun j => Multiplicative.ofAdd (if j = i then (1 : ZMod p) else 0)) (by
      refine tendsto_nhds_of_eventually_eq ?_
      refine (Set.finite_singleton i).subset fun j hj => ?_
      by_contra h
      have h1 : (if j = i then (1 : ZMod p) else 0) = 0 := ite_eq_right h
      exact hj (congrArg Multiplicative.ofAdd h1))
  exact ⟨CHom.ofHom φ, fun j => congrArg Multiplicative.toAdd (hφ j)⟩

/-! ### `Q` preserves `θ` -/

namespace Choice

variable (d : Choice p)

/-- The group `Q`. -/
noncomputable abbrev Q : Subgroup (YY p ≃ₜ* YY p) := QQ d.basis_b

/-- The element `ρ₃` of `Q`. -/
noncomputable def r : d.Q := ⟨Sf d.basis_b r3, Sf_mem d.basis_b r3⟩

theorem r_mul_self : d.r * d.r = 1 := Subtype.ext (by
  change Sf d.basis_b r3 * Sf d.basis_b r3 = 1
  rw [← Sf_mul, show r3 * r3 = 1 by decide]; exact map_one (SS d.basis_b))

/-- By Lemma 6, `ρ₃` is the conjugation by `ρ`. -/
theorem r_apply (y : YY p) : d.r.1 y = conjY (je p rhoJ) y := by
  have h1 : ((Sf d.basis_b r3 : YY p ≃ₜ* YY p) : YY p →ₜ* YY p) = conjY (je p rhoJ) :=
    d.basis_b.hom_ext fun i => by
      refine Eq.trans ?_ (d.conj_b i).symm
      rcases i with ⟨n, s⟩ | ⟨m, s⟩
      · exact Sf_w d.basis_b r3 n s
      · exact Sf_a d.basis_b r3 m s
  exact DFunLike.congr_fun h1 y

/-- The group of automorphisms of `Y` that preserve `θ`. -/
noncomputable def autTheta : Subgroup (YY p ≃ₜ* YY p) where
  carrier := {φ | ∀ y, theta p (φ y) = theta p y}
  one_mem' := fun _ => rfl
  mul_mem' := fun {φ ψ} h1 h2 y => by rw [aut_mul_apply, h1, h2]
  inv_mem' := fun {φ} h y => by
    rw [← h (φ⁻¹ y), ← aut_mul_apply, mul_inv_cancel, aut_one_apply]

theorem mem_autTheta {φ : YY p ≃ₜ* YY p} (h : ∀ i, theta p (φ (d.b i)) = theta p (d.b i)) :
    φ ∈ autTheta (p := p) := by
  have := (lemma3b (p := p)).1.toProfin
  have h1 : thetaC.comp (φ : YY p →ₜ* YY p) = thetaC := d.basis_b.hom_ext h
  exact fun y => DFunLike.congr_fun h1 y

theorem Q_le : d.Q ≤ autTheta (p := p) := by
  have hS : ∀ t, Sf d.basis_b t ∈ autTheta (p := p) := fun t => d.mem_autTheta (by
    rintro (⟨n, s⟩ | ⟨m, s⟩)
    · rw [Sf_w, d.theta_w, d.theta_w]
    · rw [Sf_a, d.theta_a, d.theta_a])
  have hc : ∀ φ ∈ autTheta (p := p), (conjT d.basis_b φ).range ≤ autTheta (p := p) := by
    rintro φ hφ _ ⟨t, rfl⟩
    exact mul_mem (mul_mem hφ (hS t)) (inv_mem hφ)
  refine sup_le (sup_le (sup_le ?_ (hc _ ?_)) (hc _ ?_)) (hc _ ?_)
  · rintro _ ⟨t, rfl⟩; exact hS t
  · refine d.mem_autTheta ?_
    rintro (⟨n, s⟩ | ⟨m, s⟩)
    · rw [hatR, Rf_w, d.theta_w, d.theta_w]
    · rw [hatR, Rf_a]
  · refine d.mem_autTheta ?_
    rintro (⟨n, s⟩ | j)
    · by_cases h : n = (0 : TT → ℤ) s + 1
      · subst h; rw [hatL, Lf_w, map_mul, map_zpow, d.theta_w, one_zpow, one_mul]
      · rw [hatL, Lf_w_ne _ _ _ h]
    · rw [hatL, Lf_a]
  · refine d.mem_autTheta ?_
    rintro (j | ⟨m, s⟩)
    · rw [hatU, Uf_w]
    · rw [hatU, Uf_a, map_mul, map_zpow, d.theta_w, one_zpow, one_mul]

theorem theta_Q (q : d.Q) (y : YY p) : theta p (q.1 y) = theta p y := d.Q_le q.2 y

/-- The action of `Q` on `Y^♯`. -/
noncomputable def act : d.Q →* MulAut (Ysh p) where
  toFun q :=
    { toFun := fun y => ⟨q.1 y.1, by
        refine Subgroup.mem_comap.2 ?_
        rw [theta_Q]; exact y.2⟩
      invFun := fun y => ⟨(q⁻¹).1 y.1, by
        refine Subgroup.mem_comap.2 ?_
        rw [theta_Q]; exact y.2⟩
      left_inv := fun y => Subtype.ext (by
        change (q⁻¹).1 (q.1 y.1) = y.1
        rw [← aut_mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]; rfl)
      right_inv := fun y => Subtype.ext (by
        change q.1 ((q⁻¹).1 y.1) = y.1
        rw [← aut_mul_apply, ← Subgroup.coe_mul, mul_inv_cancel]; rfl)
      map_mul' := fun a b => Subtype.ext (map_mul q.1 a.1 b.1) }
  map_one' := rfl
  map_mul' _ _ := rfl

/-! ### The group `M` -/

/-- The group `M₂ = Y^♯ ⋊ Q`. -/
abbrev M2 : Type := Ysh p ⋊[d.act] d.Q

/-- The common subgroup `Y^♯ ⋊ ⟨ρ₃⟩`. -/
abbrev B : Type := Ysh p ⋊[d.act.comp (invHom d.r d.r_mul_self)] ℤˣ

theorem rM_conj (y : Ysh p) : yM (d.act d.r y) = rM p * yM y * (rM p)⁻¹ := Subtype.ext (by
  change ((d.r.1 y.1 : YY p) : EE p) = _
  rw [r_apply]; rfl)

/-- The embedding of the common subgroup in `M₁`. -/
noncomputable def toM1 : d.B →* M1 p := SemidirectProduct.lift yM (invHom (rM p) rM_mul_self) (by
  intro z
  rcases Int.units_eq_one_or z with rfl | rfl
  · refine MonoidHom.ext fun y => ?_
    change yM (d.act (invHom d.r d.r_mul_self 1) y) = invHom (rM p) rM_mul_self 1 * yM y *
      (invHom (rM p) rM_mul_self 1)⁻¹
    rw [map_one, map_one, map_one, one_mul, inv_one, mul_one]; rfl
  · exact MonoidHom.ext fun y => d.rM_conj y)

/-- The embedding of the common subgroup in `M₂`. -/
noncomputable def toM2 : d.B →* d.M2 :=
  SemidirectProduct.map (MonoidHom.id _) (invHom d.r d.r_mul_self) fun _ => rfl

theorem toM1_injective : Function.Injective d.toM1 := by
  rw [injective_iff_map_eq_one]
  rintro ⟨y, z⟩ h
  have h1 : yM y * invHom (rM p) rM_mul_self z = 1 := h
  rcases Int.units_eq_one_or z with rfl | rfl
  · rw [map_one, mul_one] at h1
    have h2 : y = 1 := Subtype.ext (Subtype.ext (congrArg (fun m : M1 p => (m : EE p)) h1))
    rw [h2]; rfl
  · exfalso
    rw [invHom_neg, mul_eq_one_iff_inv_eq] at h1
    refine rho_notMem d.ne_two ?_
    rw [← show ((yM y)⁻¹ : M1 p).1 = je p rhoJ from congrArg (fun m : M1 p => (m : EE p)) h1]
    exact inv_mem y.1.2

theorem toM2_injective : Function.Injective d.toM2 := by
  rw [injective_iff_map_eq_one]
  rintro ⟨y, z⟩ h
  have h1 : y = 1 := congrArg SemidirectProduct.left h
  have h2 : invHom d.r d.r_mul_self z = 1 := congrArg SemidirectProduct.right h
  rcases Int.units_eq_one_or z with rfl | rfl
  · rw [h1]; rfl
  · exfalso
    rw [invHom_neg] at h2
    have h3 : Sf d.basis_b r3 = 1 := congrArg Subtype.val h2
    have h4 := Sf_w d.basis_b r3 0 1
    rw [h3] at h4
    have h5 : d.b (Sum.inl (0, 1)) = d.b (Sum.inl (0, r3 * 1)) := h4
    obtain ⟨ε, hε⟩ := d.basis_b.exists_eps (Sum.inl (0, 1))
    have h6 := hε (Sum.inl (0, r3 * 1))
    rw [← h5, hε, ite_eq_left rfl, ite_eq_right (by decide)] at h6
    exact one_ne_zero h6

/-- The group `M`, the amalgam of `M₁` and `M₂`. -/
abbrev MM : Type := Amalg d.toM1 d.toM2

/-- The embedding of `M₁` in `M`. -/
noncomputable def eM : M1 p →* d.MM := Amalg.inl _ _
/-- The embedding of `Q` in `M`. -/
noncomputable def qM : d.Q →* d.MM := (Amalg.inr _ _).comp SemidirectProduct.inr

theorem eM_injective : Function.Injective d.eM := Amalg.inl_injective d.toM1_injective d.toM2_injective

theorem eM_yM (y : Ysh p) : d.eM (yM y) = Amalg.inr d.toM1 d.toM2 (SemidirectProduct.inl y) := by
  have h := Amalg.inl_eq_inr d.toM1 d.toM2 (SemidirectProduct.inl y)
  have h1 : d.toM1 (SemidirectProduct.inl y) = yM y := SemidirectProduct.lift_inl _ _ _ _
  have h2 : d.toM2 (SemidirectProduct.inl y) = SemidirectProduct.inl y :=
    SemidirectProduct.map_inl _ _ _ _
  rw [h1, h2] at h
  exact h

theorem eM_rM : d.eM (rM p) = d.qM d.r := by
  have h := Amalg.inl_eq_inr d.toM1 d.toM2 (SemidirectProduct.inr (-1))
  have h1 : d.toM1 (SemidirectProduct.inr (-1)) = rM p := SemidirectProduct.lift_inr _ _ _ _
  have h2 : d.toM2 (SemidirectProduct.inr (-1)) = SemidirectProduct.inr d.r :=
    SemidirectProduct.map_inr _ _ _ _
  rw [h1, h2] at h
  exact h

theorem qM_conj (q : d.Q) (y : Ysh p) :
    d.qM q * d.eM (yM y) * (d.qM q)⁻¹ = d.eM (yM (d.act q y)) := by
  rw [eM_yM, eM_yM, SemidirectProduct.inl_aut, map_mul, map_mul, map_inv]; rfl

theorem MM_mem {H : Subgroup d.MM} (h1 : ∀ e, d.eM e ∈ H) (h2 : ∀ q, d.qM q ∈ H) (x : d.MM) :
    x ∈ H := by
  refine Amalg.mem_of _ _ h1 (fun m => ?_) x
  rw [← SemidirectProduct.inl_left_mul_inr_right m, map_mul, ← eM_yM]
  exact mul_mem (h1 _) (h2 _)

/-! ### The group `G` -/

/-- The group `C^♯ = C ∩ M₁`, as a subgroup of `C`. -/
noncomputable def Csh : Subgroup d.C := (M1 p).subgroupOf d.C

theorem σ_mem_Csh {c : d.C} (h : c ∈ d.Csh) : d.σ c ∈ d.Csh := by
  have h1 := mul_mem (A0_le_M1 (d.σ_mem c)) (Subgroup.mem_subgroupOf.1 h)
  rw [inv_mul_cancel_right] at h1
  exact Subgroup.mem_subgroupOf.2 h1

/-- The inclusion of `C^♯` in `M₁`. -/
noncomputable def cM : d.Csh →* M1 p where
  toFun c := ⟨c.1, Subgroup.mem_subgroupOf.1 c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The restriction of `σ` to `C^♯`. -/
noncomputable def σsh : d.Csh →* d.Csh where
  toFun c := ⟨d.σ c.1, d.σ_mem_Csh c.2⟩
  map_one' := Subtype.ext (map_one d.σ)
  map_mul' a b := Subtype.ext (map_mul d.σ a.1 b.1)

theorem σsh_σsh (c : d.Csh) : d.σsh (d.σsh c) = c := Subtype.ext (d.σ_σ c.1)

theorem cM_injective : Function.Injective d.cM := fun _ _ h =>
  Subtype.ext (Subtype.ext (congrArg (fun m : M1 p => (m : EE p)) h))

/-- The group `G`: the amalgam of two copies of `M`, where `c^{(1)} = σ(c)^{(2)}` for `c ∈ C^♯`. -/
def GG : Type := Amalg (d.eM.comp d.cM) ((d.eM.comp d.cM).comp d.σsh)

noncomputable instance : Group d.GG := inferInstanceAs (Group (Amalg _ _))

/-- The two embeddings `g ↦ g^{(1)}` and `g ↦ g^{(2)}` of `M` in `G`. -/
noncomputable def cp : Bool → (d.MM →* d.GG)
  | true => Amalg.inl _ _
  | false => Amalg.inr _ _

theorem cp_injective (i : Bool) : Function.Injective (d.cp i) := by
  have h1 : Function.Injective (d.eM.comp d.cM) := d.eM_injective.comp d.cM_injective
  have h2 : Function.Injective ((d.eM.comp d.cM).comp d.σsh) :=
    h1.comp (Function.LeftInverse.injective d.σsh_σsh)
  cases i
  · exact Amalg.inr_injective h1 h2
  · exact Amalg.inl_injective h1 h2

/-- The embedding of `M₁` in the `i`-th copy of `M`. -/
noncomputable def ee (i : Bool) : M1 p →* d.GG := (d.cp i).comp d.eM
/-- The embedding of `Q` in the `i`-th copy of `M`. -/
noncomputable def qq (i : Bool) : d.Q →* d.GG := (d.cp i).comp d.qM

theorem ee_injective (i : Bool) : Function.Injective (d.ee i) := (d.cp_injective i).comp d.eM_injective

theorem ee_rM (i : Bool) : d.ee i (rM p) = d.qq i d.r := congrArg (d.cp i) d.eM_rM

theorem qq_conj (i : Bool) (q : d.Q) (y : Ysh p) :
    d.qq i q * d.ee i (yM y) * (d.qq i q)⁻¹ = d.ee i (yM (d.act q y)) := by
  have h := congrArg (d.cp i) (d.qM_conj q y)
  rwa [map_mul, map_mul, map_inv] at h

/-- The defining relation of `G`, in both directions. -/
theorem ee_cM (i : Bool) (c : d.Csh) : d.ee i (d.cM c) = d.ee (!i) (d.cM (d.σsh c)) := by
  have h : ∀ c, d.ee true (d.cM c) = d.ee false (d.cM (d.σsh c)) := fun c =>
    Amalg.inl_eq_inr (d.eM.comp d.cM) ((d.eM.comp d.cM).comp d.σsh) c
  cases i
  · rw [Bool.not_false, h, σsh_σsh]
  · exact h c

theorem GG_mem {H : Subgroup d.GG} (h1 : ∀ i e, d.ee i e ∈ H) (h2 : ∀ i q, d.qq i q ∈ H)
    (x : d.GG) : x ∈ H :=
  Amalg.mem_of _ _ (fun m => d.MM_mem (H := H.comap (d.cp true)) (h1 true) (h2 true) m)
    (fun m => d.MM_mem (H := H.comap (d.cp false)) (h1 false) (h2 false) m) x

/-- The element `x` of `M₁`. -/
noncomputable def x1 : M1 p := ⟨_, je_mem_M1 (xJ p)⟩
/-- The element `X` of `M₁`. -/
noncomputable def X1 : M1 p := ⟨_, Y0_le_M1 d.X_mem⟩

/-- **(6.1)**: `X^{(1)} = x^{(2)}` and `X^{(2)} = x^{(1)}`. -/
theorem ee_X (i : Bool) : d.ee i d.X1 = d.ee (!i) x1 := by
  have hx : (⟨_, d.x_mem_C⟩ : d.C) ∈ d.Csh := Subgroup.mem_subgroupOf.2 (je_mem_M1 (xJ p))
  have h := d.ee_cM (!i) ⟨_, hx⟩
  rw [Bool.not_not] at h
  have h1 : d.cM (d.σsh ⟨_, hx⟩) = d.X1 := Subtype.ext (congrArg (fun c : d.C => (c : EE p)) d.σ_x)
  rw [h1] at h
  exact h.symm

/-- **(6.1)**: there is an automorphism of `G` that interchanges the two copies of `M`. -/
theorem exists_swap : ∃ s : d.GG ≃* d.GG, ∀ i m, s (d.cp i m) = d.cp (!i) m := by
  obtain ⟨k, hk1, hk2⟩ := Amalg.exists_lift (d.eM.comp d.cM) ((d.eM.comp d.cM).comp d.σsh)
    (d.cp false) (d.cp true) fun c => d.ee_cM false c
  have h1 : ∀ i m, k (d.cp i m) = d.cp (!i) m := by
    rintro (_ | _) m
    · exact hk2 m
    · exact hk1 m
  have h2 : ∀ x : d.GG, k (k x) = x := fun x => by
    refine d.GG_mem (H := MonoidHom.eqLocus (k.comp k) (MonoidHom.id d.GG)) ?_ ?_ x
    · intro i e
      change k (k (d.cp i _)) = d.cp i _
      rw [h1, h1, Bool.not_not]
    · intro i q
      change k (k (d.cp i _)) = d.cp i _
      rw [h1, h1, Bool.not_not]
  exact ⟨{ k with invFun := k, left_inv := h2, right_inv := h2 }, h1⟩

end Choice

end InnerAutomorphismsNotClosed
