import Conjectures.FreeProPCommensuratorRank.FreeFactor

/-!
# Free pro-`p` groups of countable rank

`IsConvBasis p x` says that the family `x` is a convergent basis of a pro-`p` group.  This file
proves the facts (F1) and (F3) of the written proof in the cases that are used there, for closed
subgroups of free pro-`p` groups of finite rank.

* `LiftP p F`: every continuous homomorphism from `F` to a quotient of a finite `p`-group lifts.
* `liftP_subgroup`: the subgroups of free pro-`p` groups of finite rank have this property.
* `isConvBasis_of_dual`: in a group with this property a family that converges to 1 and is a
  topological basis modulo the Frattini subgroup is a convergent basis.
* `exists_convBasis`: closed subgroups of free pro-`p` groups of finite rank have a convergent basis.
* `exists_family`: families in `F` with prescribed images modulo the Frattini subgroup.

The quotient of `F` by its Frattini subgroup appears through its dual space, the space
`CHom F (ZMod p)` of continuous homomorphisms to `ℤ/p`.
-/

namespace InnerAutomorphismsNotClosed

open Filter Topology
open FreeProPPerfectAutomorphisms FreeProPCommensuratorRank

/-- `x` is a convergent basis of the pro-`p` group `F`: the family `x` converges to 1, and every map
from the index set to a pro-`p` group whose values converge to 1 extends uniquely to a continuous
homomorphism. -/
structure IsConvBasis (p : ℕ) {ι F : Type} [Group F] [TopologicalSpace F] (x : ι → F) : Prop where
  proP : ProP p F
  tendsto : Tendsto x cofinite (𝓝 1)
  lift : ∀ (H : Type) [Group H] [TopologicalSpace H], ProP p H → ∀ f : ι → H,
    Tendsto f cofinite (𝓝 1) → ∃! φ : F →ₜ* H, ∀ i, φ (x i) = f i

/-- Continuous homomorphisms to quotients of finite `p`-groups can be lifted. -/
def LiftP (p : ℕ) (F : Type) [Group F] [TopologicalSpace F] : Prop :=
  ∀ (P Q : Type) [Group P] [Finite P] [TopologicalSpace P] [DiscreteTopology P] [Group Q]
    [TopologicalSpace Q] [DiscreteTopology Q], IsPGroup p P → ∀ π : P →* Q, Function.Surjective π →
    ∀ f : F →ₜ* Q, ∃ g : F →ₜ* P, ∀ u, π (g u) = f u

variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F]

omit hp in
theorem liftP_of_isFreeProP {ι : Type} {x : ι → F} (hx : IsFreeProP p x) : LiftP p F := by
  intro P Q _ _ _ _ _ _ _ hP π hπ f
  choose s hs using hπ
  have hQ : Finite Q := Finite.of_surjective π fun q => ⟨s q, hs q⟩
  have hQp : IsPGroup p Q := hP.of_surjective π fun q => ⟨s q, hs q⟩
  obtain ⟨g, hg, -⟩ := hx.lift P (ProP.of_finite hP) fun i => s (f (x i))
  refine ⟨g, fun u => ?_⟩
  have h1 : (⟨π, continuous_of_discreteTopology⟩ : P →ₜ* Q).comp g = f :=
    (hx.lift Q (ProP.of_finite hQp) fun i => f (x i)).unique
      (fun i => by
        change π (g (x i)) = _
        rw [hg, hs]) fun _ => rfl
  exact DFunLike.congr_fun h1 u

/-- All subgroups of a free pro-`p` group of finite rank have the lifting property, for the induced
topology. -/
theorem liftP_subgroup {m : ℕ} {x : Fin (m + 1) → F} (hx : IsFreeProP p x) (C : Subgroup F) :
    LiftP p C := by
  have := hx.proP.toProfin
  intro P Q _ _ _ _ _ _ _ hP π hπ f
  have h1 : IsOpen {u : C | f u = 1} := (isOpen_discrete ({1} : Set Q)).preimage f.continuous_toFun
  obtain ⟨O, hO, hOC⟩ := isOpen_induced_iff.1 h1
  have h1O : (1 : F) ∈ O := by
    have : (1 : C) ∈ {u : C | f u = 1} := map_one f
    rw [← hOC] at this; exact this
  obtain ⟨N, hN⟩ := exists_openNormal_le hO h1O
  have hfN : ∀ u : C, (u : F) ∈ N.toSubgroup → f u = 1 := fun u hu => by
    have : u ∈ Subtype.val ⁻¹' O := hN hu
    rw [hOC] at this; exact this
  let q : C →* F ⧸ N.toSubgroup := (QuotientGroup.mk' N.toSubgroup).comp C.subtype
  let g : q.range →* Q :=
    q.rangeRestrict.liftOfSurjective q.rangeRestrict_surjective ⟨f.toMonoidHom, by
      intro u hu
      rw [MonoidHom.ker_rangeRestrict, MonoidHom.mem_ker] at hu
      exact hfN u ((QuotientGroup.eq_one_iff _).1 hu)⟩
  have hg : ∀ u : C, g (q.rangeRestrict u) = f u := fun u =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  let U : Subgroup F := C ⊔ N.toSubgroup
  have hle : U ≤ q.range.comap (QuotientGroup.mk' N.toSubgroup) := by
    refine sup_le (fun u hu => ⟨⟨u, hu⟩, rfl⟩) fun u hu => ?_
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff u).2 hu]
    exact q.range.one_mem
  let r : U →* q.range :=
    ((QuotientGroup.mk' N.toSubgroup).comp U.subtype).codRestrict q.range fun u => hle u.2
  have hc : Continuous (g.comp r) := by
    refine continuous_of_ker_open (Subgroup.isOpen_mono
      (H₁ := N.toSubgroup.comap U.subtype) (fun u hu => ?_)
      (N.isOpen'.preimage continuous_subtype_val))
    have h1 : r u = 1 := Subtype.ext ((QuotientGroup.eq_one_iff (u : F)).2 hu)
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, h1, map_one]
  have hU : IsOpen (U : Set F) := Subgroup.isOpen_mono (H₁ := N.toSubgroup) le_sup_right N.isOpen'
  obtain ⟨_, -, ⟨z, hz⟩, -⟩ := card_basis_of_isOpen hx hU
  obtain ⟨G, hG⟩ := liftP_of_isFreeProP hz P Q hP π hπ ⟨g.comp r, hc⟩
  have hCU : C ≤ U := le_sup_left
  refine ⟨G.comp ⟨Subgroup.inclusion hCU, continuous_inclusion hCU⟩, fun u => ?_⟩
  exact (hG _).trans (hg u)

/-- A family on which all nonzero homomorphisms to `ℤ/p` do not vanish generates the group. -/
theorem generates_of_dual (hF : ProP p F) {ι : Type} {b : ι → F}
    (hinj : ∀ χ : CHom F (ZMod p), (∀ i, χ.1 (b i) = 0) → χ = 0) : Generates b := fun _ hT hbT =>
  hF.eq_top_of_chom hT fun χ hχ => hinj χ fun i => hχ _ (hbT i)

section FinitePart

variable {ι : Type} {b : ι → F}

theorem exists_hom_finite (hL : LiftP p F)
    (hsurj : ∀ c : ι → ZMod p, {i | c i ≠ 0}.Finite → ∃ χ : CHom F (ZMod p), ∀ i, χ.1 (b i) = c i)
    (hb : Tendsto b cofinite (𝓝 1)) (n : ℕ) : ∀ (P : Type) [Group P] [Finite P] [TopologicalSpace P]
    [DiscreteTopology P], Nat.card P = n → IsPGroup p P → ∀ f : ι → P, {i | f i ≠ 1}.Finite →
      ∃ φ : F →ₜ* P, ∀ i, φ (b i) = f i := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P _ _ _ _ hn hP f hf
  rcases subsingleton_or_nontrivial P with hs | hs
  · exact ⟨1, fun i => Subsingleton.elim _ _⟩
  have hcen := hP.center_nontrivial
  obtain ⟨z, hz⟩ : ∃ z : Subgroup.center P, orderOf z = p :=
    exists_prime_orderOf_dvd_card' p (((hP.to_subgroup _).card_eq_or_dvd).resolve_left Finite.one_lt_card.ne')
  have hz' : orderOf (z : P) = p := by rw [Subgroup.orderOf_coe, hz]
  let A : Subgroup P := Subgroup.zpowers (z : P)
  have hAc : ∀ a ∈ A, ∀ g, g * a = a * g := by
    rintro a ⟨k, rfl⟩ g
    exact Subgroup.mem_center_iff.1 (zpow_mem z.2 k) g
  have hAn : A.Normal := ⟨fun a ha g => by rw [hAc a ha, mul_inv_cancel_right]; exact ha⟩
  let _ : TopologicalSpace (P ⧸ A) := ⊥
  have : DiscreteTopology (P ⧸ A) := ⟨rfl⟩
  have hcard : Nat.card (P ⧸ A) < n := by
    have h1 := A.card_eq_card_quotient_mul_card_subgroup
    have h2 : Nat.card A = p := (Nat.card_zpowers _).trans hz'
    rw [hn, h2] at h1
    rw [h1]
    exact lt_mul_of_one_lt_right Nat.card_pos hp.1.one_lt
  obtain ⟨ψ, hψ⟩ := ih _ hcard (P ⧸ A) rfl (hP.to_quotient A) (fun i => (f i : P ⧸ A))
    (hf.subset fun i hi h => hi (by
      have : f i = 1 := h
      rw [this]; rfl))
  obtain ⟨ψ', hψ'⟩ := hL P (P ⧸ A) hP (QuotientGroup.mk' A) (QuotientGroup.mk'_surjective A) ψ
  -- the coordinate on `A`
  let κ : Multiplicative (ZMod p) →* P :=
    AddMonoidHom.toMultiplicativeLeft (ZMod.lift p ⟨(zmultiplesHom (Additive P)) (Additive.ofMul (z : P)), by
      have : (z : P) ^ p = 1 := by rw [← hz']; exact pow_orderOf_eq_one _
      change ((p : ℕ) : ℤ) • Additive.ofMul (z : P) = 0
      rw [natCast_zsmul]; exact this⟩)
  have hκ : ∀ k : ℤ, κ (Multiplicative.ofAdd (k : ZMod p)) = (z : P) ^ k := fun k => by
    change Additive.toMul (ZMod.lift p _ (k : ZMod p)) = _
    rw [ZMod.lift_coe]; rfl
  have hκA : ∀ a, κ a ∈ A := fun a => by
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective a.toAdd
    have : κ a = (z : P) ^ k := by rw [← hκ, hk]; rfl
    rw [this]; exact ⟨k, rfl⟩
  have hmem : ∀ i, (ψ' (b i))⁻¹ * f i ∈ A := fun i =>
    QuotientGroup.eq.1 ((hψ' (b i)).trans (hψ i))
  have hex : ∀ i, ∃ c : ZMod p, κ (Multiplicative.ofAdd c) = (ψ' (b i))⁻¹ * f i ∧
      (f i = 1 → ψ' (b i) = 1 → c = 0) := by
    intro i
    by_cases h : f i = 1 ∧ ψ' (b i) = 1
    · refine ⟨0, ?_, fun _ _ => rfl⟩
      rw [h.1, h.2, inv_one, mul_one]; exact map_one κ
    · obtain ⟨k, hk⟩ := hmem i
      exact ⟨k, (hκ k).trans hk, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose c hc hc0 using hex
  have hfin : {i | ψ' (b i) ≠ 1}.Finite := by
    have h1 : ψ'.toMonoidHom.ker.carrier ∈ 𝓝 (1 : F) :=
      ((isOpen_discrete ({1} : Set P)).preimage ψ'.continuous_toFun).mem_nhds (map_one ψ')
    exact hb.eventually h1
  obtain ⟨χ, hχ⟩ := hsurj c ((hf.union hfin).subset fun i hi => by
    by_contra h
    rw [Set.mem_union, not_or] at h
    exact hi (hc0 i (not_not.1 h.1) (not_not.1 h.2)))
  refine ⟨{ MonoidHom.mk' (fun u => ψ' u * κ (CHom.toHom χ u)) fun u v => ?_ with
    continuous_toFun := ?_ }, fun i => ?_⟩
  · rw [map_mul, map_mul, map_mul, mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc, hAc _ (hκA _) (ψ' v), mul_assoc]
  · exact (ψ'.continuous_toFun).mul
      ((continuous_of_discreteTopology (f := κ)).comp (CHom.toHom χ).continuous_toFun)
  · change ψ' (b i) * κ (Multiplicative.ofAdd (χ.1 (b i))) = f i
    rw [hχ, hc, mul_inv_cancel_left]

end FinitePart

/-- **(F3)** A family in `F` that converges to 1 and is a topological basis modulo the Frattini
subgroup is a convergent basis.  The condition modulo the Frattini subgroup is stated for the dual
space: the homomorphisms `F → ℤ/p` are determined by their values on the family, and all families of
values with finite support occur. -/
theorem isConvBasis_of_dual (hF : ProP p F) (hL : LiftP p F) {ι : Type} {b : ι → F}
    (hb : Tendsto b cofinite (𝓝 1))
    (hinj : ∀ χ : CHom F (ZMod p), (∀ i, χ.1 (b i) = 0) → χ = 0)
    (hsurj : ∀ c : ι → ZMod p, {i | c i ≠ 0}.Finite → ∃ χ : CHom F (ZMod p), ∀ i, χ.1 (b i) = c i) :
    IsConvBasis p b := by
  have hx := generates_of_dual hF hinj
  refine ⟨hF, hb, fun H _ _ hH f hf => ?_⟩
  have := hF.toProfin
  have := hH.toProfin
  let R : Subgroup (F × H) := (Subgroup.closure (Set.range fun i => (b i, f i))).topologicalClosure
  have hRc : IsClosed (R : Set (F × H)) := Subgroup.isClosed_topologicalClosure _
  have hxR : ∀ i, (b i, f i) ∈ R := fun i =>
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)
  have hRmin : ∀ T : Subgroup (F × H), IsClosed (T : Set (F × H)) → (∀ i, (b i, f i) ∈ T) →
      R ≤ T := by
    intro T hT hT'
    refine Subgroup.topologicalClosure_minimal _ ?_ hT
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hT' i
  have hcR : CompactSpace R := isCompact_iff_compactSpace.1 hRc.isCompact
  let q : R →* F := (MonoidHom.fst F H).comp R.subtype
  have hq : Continuous q := continuous_fst.comp continuous_subtype_val
  have hsurj' : Function.Surjective q := by
    rw [← MonoidHom.range_eq_top]
    refine hx _ ?_ fun i => ⟨⟨_, hxR i⟩, rfl⟩
    rw [MonoidHom.coe_range]
    exact (isCompact_range hq).isClosed
  have hinj' : Function.Injective q := by
    rw [injective_iff_map_eq_one]
    rintro ⟨⟨g, y⟩, hy⟩ (rfl : g = 1)
    by_contra hne
    have hy1 : y ≠ 1 := fun h => hne (by subst h; rfl)
    obtain ⟨N, hN⟩ := exists_openNormal_le (isOpen_compl_singleton (x := y)) hy1.symm
    have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen'
    have : DiscreteTopology (H ⧸ N.toSubgroup) :=
      inferInstanceAs (DiscreteTopology (H ⧸ N.toOpenSubgroup.toSubgroup))
    have hfin : {i | mkOpen N (f i) ≠ 1}.Finite := by
      have h1 : ∀ᶠ i in cofinite, f i ∈ N.toSubgroup := hf.eventually
        (N.isOpen'.mem_nhds N.toSubgroup.one_mem)
      exact h1.mono fun i hi => (mkOpen_eq_one N _).2 hi
    obtain ⟨φ, hφ⟩ := exists_hom_finite hL hsurj hb _ (H ⧸ N.toSubgroup) rfl (hH.isPGroup N)
      (fun i => mkOpen N (f i)) hfin
    have h1 := hRmin ((φ.comp (ContinuousMonoidHom.fst F H)).toMonoidHom.eqLocus
      ((mkOpen N).comp (ContinuousMonoidHom.snd F H)).toMonoidHom)
      (isClosed_eq (φ.comp (ContinuousMonoidHom.fst F H)).continuous_toFun
        ((mkOpen N).comp (ContinuousMonoidHom.snd F H)).continuous_toFun) hφ hy
    have h2 : φ 1 = mkOpen N y := h1
    rw [map_one] at h2
    exact hN ((mkOpen_eq_one N y).1 h2.symm) rfl
  let e : R ≃* F := MulEquiv.ofBijective q ⟨hinj', hsurj'⟩
  have he : Continuous e.symm :=
    (hq.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous
  have hei : ∀ i, e.symm (b i) = ⟨_, hxR i⟩ := fun i => by rw [MulEquiv.symm_apply_eq]; rfl
  let φ : F →ₜ* H :=
    { ((MonoidHom.snd F H).comp R.subtype).comp e.symm.toMonoidHom with
      continuous_toFun := (continuous_snd.comp continuous_subtype_val).comp he }
  have hφ : ∀ i, φ (b i) = f i := fun i => by
    change ((e.symm (b i)).1).2 = f i
    rw [hei]
  exact ⟨φ, hφ, fun ψ hψ => hx.hom_ext fun i => (hψ i).trans (hφ i).symm⟩

/-! ### Families with prescribed images modulo the Frattini subgroup -/

/-- An element with prescribed values of all homomorphisms to `ℤ/p`, in an open normal subgroup. -/
theorem exists_mem_of_dual (hF : ProP p F) (N : Subgroup F) (hN : IsClosed (N : Set F))
    (l : CHom F (ZMod p) →ₗ[ZMod p] ZMod p)
    (hl : ∀ χ : CHom F (ZMod p), (∀ u ∈ N, χ.1 u = 0) → l χ = 0) :
    ∃ u ∈ N, ∀ χ : CHom F (ZMod p), χ.1 u = l χ := by
  classical
  have := hF.toProfin
  let K : CHom F (ZMod p) → Set F := fun χ => {u | χ.1 u = l χ}
  have hK : ∀ χ, IsClosed (K χ) := fun χ => isClosed_eq χ.2.1 continuous_const
  have h1 : ((N : Set F) ∩ ⋂ χ, K χ).Nonempty := by
    refine hN.isCompact.inter_iInter_nonempty K hK fun T => ?_
    let S : Submodule (ZMod p) (T → ZMod p) :=
      { carrier := {v | ∃ u ∈ N, ∀ χ : T, χ.1.1 u = v χ}
        add_mem' := by
          rintro v w ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
          exact ⟨a * b, mul_mem ha hb, fun χ => by rw [CHom.map_mul, ha', hb']; rfl⟩
        zero_mem' := ⟨1, one_mem _, fun χ => CHom.map_one _⟩
        smul_mem' := by
          rintro c v ⟨a, ha, ha'⟩
          refine ⟨a ^ c.val, pow_mem ha _, fun χ => ?_⟩
          rw [CHom.map_pow, ha', ZMod.natCast_zmod_val]; rfl }
    have h2 : (fun χ : T => l χ.1) ∈ S := by
      by_contra hnot
      obtain ⟨f, hf, hfS⟩ := Submodule.exists_le_ker_of_notMem hnot
      let ω : CHom F (ZMod p) := ∑ χ : T, f (Pi.single χ 1) • χ.1
      have hrep : ∀ v : T → ZMod p, f v = ∑ χ : T, f (Pi.single χ 1) * v χ := fun v => by
        conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
        refine Finset.sum_congr rfl fun χ _ => ?_
        have : Pi.single χ (v χ) = v χ • (Pi.single χ (1 : ZMod p) : T → ZMod p) := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [this, map_smul, smul_eq_mul, mul_comm]
      have hω : ∀ u, ω.1 u = f fun χ : T => χ.1.1 u := fun u => by
        rw [hrep]
        change ((∑ χ : T, f (Pi.single χ 1) • χ.1 : CHom F (ZMod p)) : F → ZMod p) u = _
        rw [Submodule.coe_sum, Finset.sum_apply]
        rfl
      have h3 := hl ω fun u hu => by
        rw [hω]; exact hfS ⟨u, hu, fun _ => rfl⟩
      rw [map_sum] at h3
      refine hf ((hrep _).trans (Eq.trans (Finset.sum_congr rfl fun χ _ => ?_) h3))
      rw [map_smul, smul_eq_mul]
    obtain ⟨u, hu, hu'⟩ := h2
    exact ⟨u, hu, Set.mem_iInter₂.2 fun χ hχ => hu' ⟨χ, hχ⟩⟩
  obtain ⟨u, hu, hu'⟩ := h1
  exact ⟨u, hu, fun χ => Set.mem_iInter.1 hu' χ⟩

theorem finite_ann [Profin F] (N : OpenNormalSubgroup F) :
    {χ : CHom F (ZMod p) | ∀ u ∈ N.toSubgroup, χ.1 u = 0}.Finite := by
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen'
  refine Set.Finite.of_finite_image (f := fun χ (q : F ⧸ N.toSubgroup) => χ.1 q.out)
    (Set.toFinite _) fun χ hχ ψ hψ h => CHom.ext fun u => ?_
  have h1 : ∀ ω : CHom F (ZMod p), (∀ u ∈ N.toSubgroup, ω.1 u = 0) →
      ω.1 u = ω.1 (u : F ⧸ N.toSubgroup).out := fun ω hω => by
    have h2 := hω _ (QuotientGroup.eq.1 (QuotientGroup.out_eq' (u : F ⧸ N.toSubgroup)))
    rw [CHom.map_mul, CHom.map_inv] at h2
    exact (neg_add_eq_zero.1 h2).symm
  rw [h1 χ hχ, h1 ψ hψ]
  exact congrFun h _

/-- **Lifting families.** Let `l i` be functionals on the dual space such that every homomorphism is
in the kernel of almost all `l i`.  Then there is a family in `F` that converges to 1 and on which the
homomorphisms take the values `l i χ`. -/
theorem exists_family (hF : ProP p F) [FirstCountableTopology F] {ι : Type} [Countable ι]
    (l : ι → CHom F (ZMod p) →ₗ[ZMod p] ZMod p) (hl : ∀ χ, {i | l i χ ≠ 0}.Finite) :
    ∃ b : ι → F, Tendsto b cofinite (𝓝 1) ∧ ∀ i χ, χ.1 (b i) = l i χ := by
  classical
  have := hF.toProfin
  obtain ⟨enc, henc⟩ := exists_injective_nat ι
  obtain ⟨V, hV⟩ := (𝓝 (1 : F)).exists_antitone_basis
  have hN : ∀ k, ∃ N : OpenNormalSubgroup F, (N : Set F) ⊆ V k := fun k => by
    obtain ⟨N, hN⟩ := exists_openNormal_le isOpen_interior (mem_interior_iff_mem_nhds.2 (hV.mem k))
    exact ⟨N, hN.trans interior_subset⟩
  choose N hN using hN
  let M : ℕ → Subgroup F := fun k => ⨅ j : Fin k, (N j).toSubgroup
  have hMo : ∀ k, IsOpen (M k : Set F) := fun k => by
    simp only [M, Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun j => (N j).isOpen'
  let Good : ι → ℕ → Prop := fun i k => ∀ χ : CHom F (ZMod p), (∀ u ∈ M k, χ.1 u = 0) → l i χ = 0
  have h0 : ∀ i, Good i 0 := fun i χ hχ => by
    have : χ = 0 := CHom.ext fun u => hχ u (by simp [M])
    rw [this, map_zero]
  let κ : ι → ℕ := fun i => Nat.findGreatest (Good i) (enc i)
  have hκ : ∀ i, Good i (κ i) := fun i => Nat.findGreatest_spec (Nat.zero_le _) (h0 i)
  choose b hb hb' using fun i => exists_mem_of_dual hF (M (κ i))
    ((M (κ i)).isClosed_of_isOpen (hMo _)) (l i) (hκ i)
  refine ⟨b, hV.tendsto_right_iff.2 fun k _ => ?_, hb'⟩
  have hann : {χ : CHom F (ZMod p) | ∀ u ∈ M (k + 1), χ.1 u = 0}.Finite := by
    obtain ⟨N', hN'⟩ := exists_openNormal_le (hMo (k + 1)) (one_mem _)
    exact (finite_ann N').subset fun χ hχ u hu => hχ u (hN' hu)
  have h1 : (⋃ χ ∈ {χ : CHom F (ZMod p) | ∀ u ∈ M (k + 1), χ.1 u = 0}, {i | l i χ ≠ 0}).Finite :=
    hann.biUnion fun χ _ => hl χ
  have h2 : {i | enc i < k + 1}.Finite := (Set.finite_lt_nat (k + 1)).preimage henc.injOn
  refine (h1.union h2).subset fun i hi => ?_
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  have h3 : Good i (k + 1) := fun χ hχ => by
    by_contra h
    exact hnot.1 (Set.mem_biUnion (x := χ) hχ h)
  have h4 : k + 1 ≤ κ i := Nat.le_findGreatest (not_lt.1 hnot.2) h3
  have h5 : b i ∈ (N k).toSubgroup := Subgroup.mem_iInf.1 (hb i) ⟨k, h4⟩
  exact hi (hN k h5)

/-- There are only countably many homomorphisms to `ℤ/p`. -/
theorem countable_cHom [Profin F] [FirstCountableTopology F] : Countable (CHom F (ZMod p)) := by
  obtain ⟨V, hV⟩ := (𝓝 (1 : F)).exists_antitone_basis
  have hN : ∀ k, ∃ N : OpenNormalSubgroup F, (N : Set F) ⊆ V k := fun k => by
    obtain ⟨N, hN⟩ := exists_openNormal_le isOpen_interior (mem_interior_iff_mem_nhds.2 (hV.mem k))
    exact ⟨N, hN.trans interior_subset⟩
  choose N hN using hN
  refine Set.countable_univ_iff.1 ((Set.countable_iUnion fun k =>
    (finite_ann (p := p) (N k)).countable).mono fun χ _ => ?_)
  have h1 : {u | χ.1 u = 0} ∈ 𝓝 (1 : F) :=
    ((isOpen_discrete ({0} : Set (ZMod p))).preimage χ.2.1).mem_nhds (CHom.map_one χ)
  obtain ⟨k, -, hk⟩ := hV.toHasBasis.mem_iff.1 h1
  exact Set.mem_iUnion.2 ⟨k, fun u hu => hk (hN k hu)⟩

/-- **(F3)**: coordinates on the dual space give a convergent basis, with prescribed elements for
finitely many indices. -/
theorem exists_convBasis_of_equiv (hF : ProP p F) (hL : LiftP p F) [FirstCountableTopology F]
    {ι : Type} [Countable ι] (e : CHom F (ZMod p) ≃ₗ[ZMod p] (ι →₀ ZMod p)) {s : Set ι}
    (hs : s.Finite) (g : ι → F) (hg : ∀ i ∈ s, ∀ χ : CHom F (ZMod p), χ.1 (g i) = e χ i) :
    ∃ b : ι → F, IsConvBasis p b ∧ (∀ i χ, χ.1 (b i) = e χ i) ∧ ∀ i ∈ s, b i = g i := by
  classical
  obtain ⟨b, hb, hb'⟩ := exists_family hF (fun i => (Finsupp.lapply i).comp e.toLinearMap)
    fun χ => (e χ).support.finite_toSet.subset fun i hi => Finsupp.mem_support_iff.2 hi
  let b' : ι → F := fun i => if i ∈ s then g i else b i
  have h1 : ∀ i χ, χ.1 (b' i) = e χ i := fun i χ => by
    by_cases h : i ∈ s
    · simp only [b', h, ite_true]; exact hg i h χ
    · simp only [b', h, ite_false]; exact hb' i χ
  have h2 : b =ᶠ[cofinite] b' := by
    refine hs.subset fun i hi => ?_
    by_contra h
    exact hi (show b i = b' i by simp only [b', h, ite_false])
  refine ⟨b', isConvBasis_of_dual hF hL (hb.congr' h2) (fun χ hχ => ?_) fun c hc => ?_, h1,
    fun i hi => by simp only [b', hi, ite_true]⟩
  · refine e.injective (Finsupp.ext fun i => ?_)
    rw [← h1, hχ, map_zero]; rfl
  · refine ⟨e.symm (Finsupp.ofSupportFinite c hc), fun i => ?_⟩
    rw [h1, e.apply_symm_apply]; rfl

/-- **(F1)** Closed subgroups of free pro-`p` groups of finite rank are free pro-`p` groups: they
have a countable convergent basis. -/
theorem exists_convBasis [FirstCountableTopology F] {m : ℕ} {x : Fin (m + 1) → F}
    (hx : IsFreeProP p x) {C : Subgroup F} (hC : IsClosed (C : Set F)) :
    ∃ (ι : Type) (_ : Countable ι) (b : ι → C), IsConvBasis p b := by
  have hCp := proP_of_isClosed hx.proP hC
  have := hCp.toProfin
  have : FirstCountableTopology C := IsInducing.subtypeVal.firstCountableTopology
  have := countable_cHom (p := p) (F := C)
  let B := Module.Basis.ofVectorSpace (ZMod p) (CHom C (ZMod p))
  have : Countable (Module.Basis.ofVectorSpaceIndex (ZMod p) (CHom C (ZMod p))) :=
    Subtype.countable
  obtain ⟨b, hb, -⟩ := exists_convBasis_of_equiv hCp (liftP_subgroup hx C) B.repr
    (Set.finite_empty) (fun _ => 1) (fun _ h => h.elim)
  exact ⟨_, this, b, hb⟩

end InnerAutomorphismsNotClosed
