import Conjectures.InnerAutomorphismsNotClosed.Coordinates
import Conjectures.InnerAutomorphismsNotClosed.LemmaFive
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Perm.Sign

/-!
# Lemma 6: a basis of `Y` that is permuted by `ρ`

A topological basis of the elementary abelian pro-`p` group `P = Y / Y₀` is described by its dual
space: `IsTopBasis δ` says that `δ` converges to 1 and that the values at `δ` are a system of
coordinates on the space of continuous homomorphisms `P → ℤ/p`.

The index set of the basis of `Y` is `ℤ × T ⊕ ℕ × T` with `T = Sym(3)`.  The index `m ≥ 1` of the
elements `a_{m,s}` of the written proof is shifted to `m ≥ 0`.
-/

namespace InnerAutomorphismsNotClosed

open Filter Topology
open FreeProPPerfectAutomorphisms FreeProPCommensuratorRank

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### `Y` is a free pro-`p` group -/

variable (p) in
/-- `F̄` is a free pro-`p` group of finite rank. -/
theorem exists_basis_Fbar : ∃ (m : ℕ) (z : Fin (m + 1) → clJ (FJ p)), IsFreeProP p z := by
  let A : JIdx p := JIdx.cong 1 le_rfl
  refine exists_basis_closure isFreeGroup_FJ A A.le A.pow fun h => ?_
  obtain ⟨B, hB⟩ := exists_JIdx (p := p)
  have h1 : xJ p ^ p ∈ FJ p := NJ_le p (N0J_le p xJ_pow_mem)
  rw [h, Subgroup.mem_bot] at h1
  exact hB (h1 ▸ one_mem _)

/-- Closed subgroups of `F̄` are pro-`p` groups with the lifting property. -/
theorem proP_liftP {C : Subgroup (EE p)} (hC : IsClosed (C : Set (EE p))) (hCF : C ≤ clJ (FJ p)) :
    ProP p C ∧ LiftP p C := by
  obtain ⟨m, z, hz⟩ := exists_basis_Fbar p
  let C0 : Subgroup (clJ (FJ p)) := C.subgroupOf (clJ (FJ p))
  have hC0 : IsClosed (C0 : Set (clJ (FJ p))) := hC.preimage continuous_subtype_val
  have e := mapEquiv (clJ (FJ p)).subtype IsEmbedding.subtypeVal C0
  have h1 : C0.map (clJ (FJ p)).subtype = C := Subgroup.map_subgroupOf_eq_of_le hCF
  rw [h1] at e
  exact ⟨(proP_of_isClosed hz.proP hC0).congr e, (liftP_subgroup hz C0).congr e⟩

instance firstCountable_subgroup (C : Subgroup (EE p)) : FirstCountableTopology C :=
  IsInducing.subtypeVal.firstCountableTopology

/-- `Y` and `Y₀` have convergent bases. -/
theorem exists_convBasis_of_le {C : Subgroup (EE p)} (hC : IsClosed (C : Set (EE p)))
    (hCF : C ≤ clJ (FJ p)) : ∃ (ι : Type) (_ : Countable ι) (b : ι → C), IsConvBasis p b := by
  obtain ⟨hCp, hCL⟩ := proP_liftP hC hCF
  have := hCp.toProfin
  have := countable_cHom (p := p) (F := C)
  have : Countable (Module.Basis.ofVectorSpaceIndex (ZMod p) (CHom C (ZMod p))) := Subtype.countable
  obtain ⟨b, hb, -⟩ := exists_convBasis_of_equiv hCp hCL
    (Module.Basis.ofVectorSpace (ZMod p) (CHom C (ZMod p))).repr (Set.finite_empty) (fun _ => 1)
    (fun _ h => h.elim)
  exact ⟨_, this, b, hb⟩

theorem proP_YY : ProP p (YY p) := (proP_liftP (isClosed_YY p) (clJ_mono (NJ_le p))).1
theorem liftP_YY : LiftP p (YY p) := (proP_liftP (isClosed_YY p) (clJ_mono (NJ_le p))).2

instance : Profin (YY p) := Profin.of_isClosed (isClosed_YY p)
instance : Countable (CHom (YY p) (ZMod p)) := countable_cHom

/-! ### The dual space of `P` -/

theorem eq_zero_of_dual {k V : Type} [Field k] [AddCommGroup V] [Module k V] {v : V}
    (h : ∀ φ : V →+ k, φ v = 0) : v = 0 :=
  (Module.forall_dual_apply_eq_zero_iff k v).1 fun φ => h φ.toAddMonoidHom

theorem eq_one_of_hom {Q : Type} [CommGroup Q] (he : ∀ a : Q, a ^ p = 1) {a : Q}
    (h : ∀ φ : Q →* Multiplicative (ZMod p), φ a = 1) : a = 1 := by
  let _ : Module (ZMod p) (Additive Q) := AddCommGroup.zmodModule he
  exact eq_zero_of_dual (k := ZMod p) (v := Additive.ofMul a) fun φ =>
    h (AddMonoidHom.toMultiplicativeRight φ)

/-- Homomorphisms to `ℤ/p` separate the elements of an elementary abelian pro-`p` group. -/
theorem eq_one_of_chom {G : Type} [Group G] [TopologicalSpace G] (hG : ProP p G)
    (hc : ∀ a b : G, a * b = b * a) (he : ∀ a : G, a ^ p = 1) {a : G}
    (h : ∀ χ : CHom G (ZMod p), χ.1 a = 0) : a = 1 := by
  have := hG.toProfin
  by_contra ha
  obtain ⟨N, hN⟩ := exists_openNormal_le (isOpen_compl_singleton (x := a)) (Ne.symm ha)
  let Q := G ⧸ N.toSubgroup
  let _ : CommGroup Q := { (inferInstance : Group Q) with
    mul_comm := by
      rintro ⟨x⟩ ⟨y⟩
      exact congrArg (QuotientGroup.mk (s := N.toSubgroup)) (hc x y) }
  have h1 : (a : Q) = 1 := by
    refine eq_one_of_hom (p := p) (fun x => ?_) fun φ => ?_
    · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
      exact congrArg (QuotientGroup.mk (s := N.toSubgroup)) (he y)
    · have : DiscreteTopology Q :=
        inferInstanceAs (DiscreteTopology (G ⧸ N.toOpenSubgroup.toSubgroup))
      have hcont : Continuous fun u : G => φ (u : Q) :=
        (continuous_of_discreteTopology (f := φ)).comp continuous_quot_mk
      let f : G →ₜ* Multiplicative (ZMod p) :=
        ⟨φ.comp (QuotientGroup.mk' N.toSubgroup), hcont⟩
      exact congrArg Multiplicative.ofAdd (h (CHom.ofHom f))
  exact hN ((QuotientGroup.eq_one_iff a).1 h1) rfl

/-- A topological basis of `P`. -/
structure IsTopBasis (δ : ℕ → PP p) : Prop where
  tendsto : Tendsto δ cofinite (𝓝 1)
  coords : Coords fun m => evalAt (p := p) (δ m)

/-- The homomorphism `θ` as a continuous homomorphism. -/
noncomputable def thetaC : YY p →ₜ* PP p := ⟨theta p, continuous_theta⟩

variable (p) in
/-- The dual space of `P`, as a space of homomorphisms on `Y`. -/
noncomputable def Pstar : Submodule (ZMod p) (CHom (YY p) (ZMod p)) where
  carrier := {χ | ∀ y : YY p, (y : EE p) ∈ Y0 p → χ.1 y = 0}
  add_mem' := fun {χ ψ} h1 h2 y hy => by
    change χ.1 y + ψ.1 y = 0
    rw [h1 y hy, h2 y hy, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c χ h y hy => by
    change c * χ.1 y = 0
    rw [h y hy, mul_zero]

theorem exists_pull {χ : CHom (YY p) (ZMod p)} (h : χ ∈ Pstar p) :
    ∃ ψ : CHom (PP p) (ZMod p), ∀ y, ψ.1 (theta p y) = χ.1 y := by
  let f : PP p →* Multiplicative (ZMod p) := QuotientGroup.lift _ (CHom.toHom χ).toMonoidHom
    fun y hy => congrArg Multiplicative.ofAdd (h y (Subgroup.mem_subgroupOf.1 hy))
  exact ⟨CHom.ofHom ⟨f, (CHom.toHom χ).continuous_toFun.quotient_lift _⟩, fun y => rfl⟩

theorem pull_mem (ψ : CHom (PP p) (ZMod p)) : CHom.pull (ZMod p) thetaC ψ ∈ Pstar p := fun y hy => by
  rw [CHom.pull_apply, show thetaC y = 1 from theta_eq_one.2 hy, CHom.map_one]

theorem infinite_dual : Infinite (CHom (PP p) (ZMod p)) := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  obtain ⟨h1, h2, h3⟩ := lemma3b (p := p)
  have h4 : Function.Injective fun (a : PP p) (χ : CHom (PP p) (ZMod p)) => χ.1 a := fun a b hab => by
    rw [← inv_mul_eq_one]
    refine eq_one_of_chom h1 h2 h3 fun χ => ?_
    rw [CHom.map_mul, CHom.map_inv, show χ.1 a = χ.1 b from congrFun hab χ, neg_add_cancel]
  have h5 : Finite (PP p) := Finite.of_injective _ h4
  exact not_finite_iff_infinite.2 (lemma3b_infinite (p := p)) inferInstance

instance (C : Subgroup (EE p)) : SecondCountableTopology C :=
  IsInducing.subtypeVal.secondCountableTopology

instance : SecondCountableTopology (PP p) := inferInstance

/-- `P` has a topological basis. -/
theorem exists_isTopBasis : ∃ δ : ℕ → PP p, IsTopBasis δ := by
  have h1 := (lemma3b (p := p)).1
  have := h1.toProfin
  have := infinite_dual (p := p)
  have : Countable (CHom (PP p) (ZMod p)) := countable_cHom
  obtain ⟨ev, hev⟩ := exists_coords (k := ZMod p) (V := CHom (PP p) (ZMod p)) (ι := ℕ)
  obtain ⟨δ, h2, h3⟩ := exists_family h1 ev hev.fin
  have h4 : (fun m => evalAt (p := p) (δ m)) = ev := funext fun m => LinearMap.ext fun χ => h3 m χ
  exact ⟨δ, h2, h4 ▸ hev⟩

/-! ### The index set -/

/-- The group `T = Sym(3)`. -/
abbrev TT : Type := Equiv.Perm (Fin 3)

/-- The involution `ρ₃`. -/
def r3 : TT := Equiv.swap 0 1
/-- The involution `ρ₁`. -/
def r1 : TT := Equiv.swap 1 2
/-- The involution `ρ₂`. -/
def r2 : TT := Equiv.swap 0 2

theorem r3_mul_self (s : TT) : r3 * (r3 * s) = s := by revert s; decide

/-- The orbits of the left multiplication by `ρ₃`. -/
def enc (s : TT) : Fin 3 × ℤˣ := (s⁻¹ 2, Equiv.Perm.sign s)

theorem enc_bijective : Function.Bijective enc := by decide
theorem enc_one : enc 1 = (2, 1) := by decide
theorem enc_r3 (s : TT) : enc (r3 * s) = ((enc s).1, -(enc s).2) := by revert s; decide

/-- The index set of the basis of `Y`. -/
abbrev BI : Type := ℤ × TT ⊕ ℕ × TT

/-- The left multiplication by `s'` on the index set. -/
def lmul (s' : TT) : BI ≃ BI :=
  ((Equiv.refl ℤ).prodCongr (Equiv.mulLeft s')).sumCongr ((Equiv.refl ℕ).prodCongr (Equiv.mulLeft s'))

/-- The index that corresponds to a member of the basis in the two eigenspaces. -/
def toCoord : BI → ((ℤ ⊕ ℕ) × Fin 3) × ℤˣ
  | Sum.inl (n, s) => ((Sum.inl n, (enc s).1), (enc s).2)
  | Sum.inr (m, s) => ((Sum.inr m, (enc s).1), (enc s).2)

theorem toCoord_bijective : Function.Bijective toCoord := by
  constructor
  · rintro (⟨n, s⟩ | ⟨n, s⟩) (⟨m, t⟩ | ⟨m, t⟩) h <;>
      simp only [toCoord, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and] at h
    · rw [h.1.1, enc_bijective.1 (Prod.ext h.1.2 h.2)]
    · rw [h.1.1, enc_bijective.1 (Prod.ext h.1.2 h.2)]
  · rintro ⟨⟨n | m, i⟩, b⟩
    · obtain ⟨s, hs⟩ := enc_bijective.2 (i, b)
      exact ⟨Sum.inl (n, s), by simp [toCoord, hs]⟩
    · obtain ⟨s, hs⟩ := enc_bijective.2 (i, b)
      exact ⟨Sum.inr (m, s), by simp [toCoord, hs]⟩

theorem toCoord_r3 (i : BI) : toCoord (lmul r3 i) = ((toCoord i).1, -(toCoord i).2) := by
  rcases i with ⟨n, s⟩ | ⟨n, s⟩ <;> simp [toCoord, lmul, enc_r3]

theorem lmul_r3_r3 (i : BI) : lmul r3 (lmul r3 i) = i := by
  rcases i with ⟨n, s⟩ | ⟨n, s⟩ <;> simp [lmul, r3_mul_self]

/-! ### The dual space of `Y` -/

variable (p) in
/-- The action of `ρ` on the dual space. -/
noncomputable def rhoT : CHom (YY p) (ZMod p) →ₗ[ZMod p] CHom (YY p) (ZMod p) :=
  CHom.pull (ZMod p) (conjY (je p rhoJ))

theorem rhoT_apply (χ : CHom (YY p) (ZMod p)) (y : YY p) :
    (rhoT p χ).1 y = χ.1 (conjY (je p rhoJ) y) := rfl

theorem rhoT_rhoT (χ : CHom (YY p) (ZMod p)) : rhoT p (rhoT p χ) = χ := CHom.ext fun y => by
  rw [rhoT_apply, rhoT_apply, conjY_rho_rho]

theorem rhoT_of_mem {χ : CHom (YY p) (ZMod p)} (h : χ ∈ Pstar p) : rhoT p χ = χ := CHom.ext fun z => by
  have h1 := h ⟨_, Y0_le p (comm_mem_Y0 (je p rhoJ) z.2)⟩ (comm_mem_Y0 (je p rhoJ) z.2)
  have h2 : (⟨_, Y0_le p (comm_mem_Y0 (je p rhoJ) z.2)⟩ : YY p) = conjY (je p rhoJ) z * z⁻¹ := rfl
  rw [h2, CHom.map_mul, CHom.map_inv, add_neg_eq_zero] at h1
  exact h1

/-- Coordinates on the dual space of `Y` that are permuted by `ρ`. -/
theorem exists_coords_Y (h2 : p ≠ 2) {X : YY p} (hX : (X : EE p) ∈ Y0 p)
    (hχ : ∃ χ : CHom (YY p) (ZMod p), (∀ z, χ.1 (conjY (je p rhoJ) z) = χ.1 z) ∧ χ.1 X ≠ 0)
    (hψ : ∃ ψ : CHom (YY p) (ZMod p), (∀ z, ψ.1 (conjY (je p rhoJ) z) = -ψ.1 z) ∧ ψ.1 X ≠ 0)
    {δ : ℕ → PP p} (hδ : IsTopBasis δ) :
    ∃ ev : BI → CHom (YY p) (ZMod p) →ₗ[ZMod p] ZMod p, Coords ev ∧
      (∀ i χ, ev (lmul r3 i) χ = ev i (rhoT p χ)) ∧ ev (Sum.inl (0, 1)) = evalAt X ∧
      (∀ n s, ∀ χ ∈ Pstar p, ev (Sum.inl (n, s)) χ = 0) ∧
      ∀ m s (ψ : CHom (PP p) (ZMod p)), ev (Sum.inr (m, s)) (CHom.pull (ZMod p) thetaC ψ) = ψ.1 (δ m) := by
  have h20 : (2 : ZMod p) ≠ 0 := by
    have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.1.two_le h2.symm⟩
    exact fun h => ZMod.neg_one_ne_one (n := p) (by linear_combination -h)
  choose d hd using fun m => QuotientGroup.mk'_surjective _ (δ m)
  have hd' : ∀ m (χ : CHom (YY p) (ZMod p)) (ψ : CHom (PP p) (ZMod p)),
      (∀ y, ψ.1 (theta p y) = χ.1 y) → χ.1 (d m) = ψ.1 (δ m) := fun m χ ψ h => by
    rw [← hd]; exact (h _).symm
  obtain ⟨χ, hχ1, hχ2⟩ := hχ
  obtain ⟨ψ, hψ1, hψ2⟩ := hψ
  obtain ⟨ev, h9, h10, h11, h12, h13⟩ := exists_coords_involution' h20 (rhoT p) rhoT_rhoT (Pstar p)
    (fun _ h => rhoT_of_mem h) (fun m => evalAt (d m))
    (fun χ h => by
      obtain ⟨ψ, hψ⟩ := exists_pull h
      refine (hδ.coords.fin ψ).subset fun m hm => ?_
      have h3 : χ.1 (d m) ≠ 0 := hm
      rwa [hd' m χ ψ hψ] at h3)
    (fun χ h h' => by
      obtain ⟨ψ, hψ⟩ := exists_pull h
      have h3 : ψ = 0 := hδ.coords.inj ψ fun m => by
        rw [evalAt_apply, ← hd' m χ ψ hψ]; exact h' m
      refine CHom.ext fun y => ?_
      rw [← hψ, h3]; rfl)
    (fun c hc => by
      obtain ⟨ψ, hψ⟩ := hδ.coords.surj c hc
      exact ⟨_, pull_mem ψ, fun m => (hd' m (CHom.pull (ZMod p) thetaC ψ) ψ fun _ => rfl).trans (hψ m)⟩)
    (evalAt X) (fun χ h => h X hX) ⟨χ, CHom.ext hχ1, hχ2⟩ ⟨ψ, CHom.ext hψ1, hψ2⟩
    (fun M => by
      obtain ⟨χ, y, hy, h3, h4⟩ := lemma4_dual (p := p) h2 (one_mul (1 : ZMod p)) M
      refine ⟨χ, fun i => CHom.ext fun z => by rw [rhoT_apply, h3, one_mul], fun i j h => ?_⟩
      have h6 : (χ i).1 (y j) - (χ j).1 (y j) = 0 := h (y j) (hy j)
      by_contra hij
      rw [h4, h4, ite_eq_right hij, ite_eq_left rfl, zero_sub, neg_eq_zero] at h6
      exact one_ne_zero h6)
    (fun M => by
      obtain ⟨χ, y, -, h3, h4⟩ := lemma4_dual (p := p) h2 (by ring : (-1 : ZMod p) * -1 = 1) M
      refine ⟨χ, fun i => CHom.ext fun z => by rw [rhoT_apply, h3, neg_one_mul]; rfl,
        fun i j h5 => ?_⟩
      by_contra hij
      have h6 := h4 i j
      rw [ite_eq_right hij, h5, h4, ite_eq_left rfl] at h6
      exact one_ne_zero h6)
  refine ⟨fun i => ev (toCoord i), ⟨fun v => (h9.fin v).preimage toCoord_bijective.1.injOn,
    fun v hv => h9.inj v fun i => ?_, fun c hc => ?_⟩, fun i ω => ?_, ?_,
    fun n s ω hω => h12 ω hω _ _ _, fun m s ω => ?_⟩
  · obtain ⟨j, rfl⟩ := toCoord_bijective.2 i; exact hv j
  · let q := Equiv.ofBijective _ toCoord_bijective
    obtain ⟨v, hv⟩ := h9.surj (c ∘ q.symm) (hc.preimage q.symm.injective.injOn)
    exact ⟨v, fun i => (hv _).trans (congrArg c (q.symm_apply_apply i))⟩
  · change ev (toCoord (lmul r3 i)) ω = _
    rw [toCoord_r3, h10]
  · change ev (toCoord (Sum.inl (0, 1))) = _
    rw [show toCoord (Sum.inl (0, 1)) = ((Sum.inl 0, 2), 1) by simp [toCoord, enc_one], h11]
  · exact (h13 _ (pull_mem ω) _ _ _).trans (hd' m (CHom.pull (ZMod p) thetaC ω) ω fun _ => rfl)

/-- **Lemma 6.** -/
theorem lemma6 (h2 : p ≠ 2) {X : YY p} (hX : (X : EE p) ∈ Y0 p)
    (hχ : ∃ χ : CHom (YY p) (ZMod p), (∀ z, χ.1 (conjY (je p rhoJ) z) = χ.1 z) ∧ χ.1 X ≠ 0)
    (hψ : ∃ ψ : CHom (YY p) (ZMod p), (∀ z, ψ.1 (conjY (je p rhoJ) z) = -ψ.1 z) ∧ ψ.1 X ≠ 0)
    {δ : ℕ → PP p} (hδ : IsTopBasis δ) :
    ∃ b : BI → YY p, IsConvBasis p b ∧ b (Sum.inl (0, 1)) = X ∧
      (∀ n s, theta p (b (Sum.inl (n, s))) = 1) ∧ (∀ m s, theta p (b (Sum.inr (m, s))) = δ m) ∧
      ∀ i, conjY (je p rhoJ) (b i) = b (lmul r3 i) := by
  classical
  obtain ⟨ev, hev, h3, h4, h5, h6⟩ := exists_coords_Y h2 hX hχ hψ hδ
  obtain ⟨b0, h7, h8⟩ := exists_family (proP_YY (p := p)) ev hev.fin
  let b1 : BI → YY p := fun i => if i = Sum.inl (0, 1) then X else b0 i
  have hb1 : ∀ i χ, χ.1 (b1 i) = ev i χ := fun i χ => by
    by_cases h : i = Sum.inl (0, 1)
    · simp only [b1, h, ite_true]; rw [h4]; rfl
    · simp only [b1, h, ite_false]; exact h8 i χ
  have hb1t : Tendsto b1 cofinite (𝓝 1) := h7.congr' (by
    refine (Set.finite_singleton (Sum.inl (0, 1) : BI)).subset fun i hi => ?_
    by_contra h
    exact hi (show b0 i = b1 i by simp only [b1, show i ≠ Sum.inl (0, 1) from h, ite_false]))
  let b : BI → YY p := fun i => if (toCoord i).2 = 1 then b1 i else conjY (je p rhoJ) (b1 (lmul r3 i))
  have hval : ∀ i χ, χ.1 (b i) = ev i χ := fun i χ => by
    by_cases h : (toCoord i).2 = 1
    · simp only [b, h, ite_true]; exact hb1 i χ
    · simp only [b, h, ite_false]
      rw [← rhoT_apply, hb1, h3, rhoT_rhoT]
  have hbt : Tendsto b cofinite (𝓝 1) := by
    have h9 : Tendsto (fun i => conjY (je p rhoJ) (b1 (lmul r3 i))) cofinite (𝓝 1) := by
      have h10 := (conjY (je p rhoJ)).continuous_toFun.tendsto 1
      rw [show (conjY (je p rhoJ)).toFun 1 = 1 from map_one (conjY (je p rhoJ))] at h10
      exact h10.comp (hb1t.comp (lmul r3).injective.tendsto_cofinite)
    exact Tendsto.if' hb1t h9
  have hbasis : IsConvBasis p b := isConvBasis_of_dual proP_YY liftP_YY hbt
    (fun χ h => hev.inj χ fun i => by rw [← hval]; exact h i) fun c hc => by
      obtain ⟨χ, hχ⟩ := hev.surj c hc
      exact ⟨χ, fun i => (hval i χ).trans (hχ i)⟩
  obtain ⟨hP1, hP2, hP3⟩ := lemma3b (p := p)
  refine ⟨b, hbasis, ?_, fun n s => ?_, fun m s => ?_, fun i => ?_⟩
  · have h10 : (toCoord (Sum.inl (0, 1))).2 = 1 := by simp [toCoord, enc_one]
    simp only [b, h10, ite_true, b1]
  · refine eq_one_of_chom hP1 hP2 hP3 fun ψ => ?_
    exact (hval _ (CHom.pull (ZMod p) thetaC ψ)).trans (h5 n s _ (pull_mem ψ))
  · rw [← mul_inv_eq_one]
    refine eq_one_of_chom hP1 hP2 hP3 fun ψ => ?_
    rw [CHom.map_mul, CHom.map_inv, ← h6 m s ψ, ← hval]
    exact add_neg_cancel _
  · by_cases h : (toCoord i).2 = 1
    · have h10 : (toCoord (lmul r3 i)).2 ≠ 1 := by
        rw [toCoord_r3, h]; exact (by decide : (-1 : ℤˣ) ≠ 1)
      simp only [b, h, ite_true, h10, ite_false, lmul_r3_r3]
    · have h10 : (toCoord (lmul r3 i)).2 = 1 := by
        rw [toCoord_r3]
        rcases Int.units_eq_one_or (toCoord i).2 with h11 | h11
        · exact absurd h11 h
        · rw [h11, neg_neg]
      simp only [b, h, ite_false, h10, ite_true, conjY_rho_rho]

end InnerAutomorphismsNotClosed
