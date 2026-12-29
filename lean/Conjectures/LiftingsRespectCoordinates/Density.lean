import Conjectures.LiftingsRespectCoordinates.Compat
import Conjectures.LiftingsRespectCoordinates.Coupling
import Conjectures.LiftingsRespectCoordinates.Reduction

/-!
# A lower density with property (∗) for every product

This is Section 3 of the written proof, with the coupling of `Coupling` in place of Maharam's
theorem. A point `x` belongs to `productDensity μ E` if the random coins of `x` almost surely belong
to the compatible lower density of a set that represents `E`.
-/

open MeasureTheory Set Filter Function
open scoped Topology ENNReal

namespace LiftingsRespectCoordinates

universe u v

variable {ι : Type u} {X : ι → Type v} [∀ i, MeasurableSpace (X i)]

/-- The index set of the single coins, with a well-ordering. -/
def Slot (X : ι → Type v) [∀ i, MeasurableSpace (X i)] : Type (max u v) := CoinIdx X × ℕ

noncomputable instance : LinearOrder (Slot X) := IsWellOrder.linearOrder WellOrderingRel

instance : WellFoundedLT (Slot X) :=
  ⟨(inferInstance : IsWellOrder (Slot X) WellOrderingRel).wf.apply⟩

/-- All coins as one family. -/
def flat (c : CoinIdx X → ℕ → Fin 2) (l : Slot X) : Fin 2 := c l.1 l.2

/-- The inverse of `flat`. -/
def unflat (g : Slot X → Fin 2) (j : CoinIdx X) (n : ℕ) : Fin 2 := g (j, n)

lemma measurePreserving_flat : MeasurePreserving (flat (X := X))
    (Measure.infinitePi fun _ : CoinIdx X => coins) (Measure.infinitePi fun _ : Slot X => coin) :=
  ⟨measurable_pi_iff.2 fun l => (measurable_pi_apply l.2).comp (measurable_pi_apply l.1),
    Measure.infinitePi_map_curry_symm (ι := CoinIdx X) (κ := ℕ) fun _ _ => coin⟩

lemma measurePreserving_unflat : MeasurePreserving (unflat (X := X))
    (Measure.infinitePi fun _ : Slot X => coin) (Measure.infinitePi fun _ : CoinIdx X => coins) :=
  ⟨measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun n => measurable_pi_apply (j, n),
    Measure.infinitePi_map_curry (ι := CoinIdx X) (κ := ℕ) fun _ _ => coin⟩

lemma coin_ne_zero (a : Fin 2) : coin {a} ≠ 0 := by rw [coin_singleton]; simp

/-- The compatible lower density for the coins. -/
noncomputable def coinDensity (R : Set (CoinIdx X → ℕ → Fin 2)) : Set (CoinIdx X → ℕ → Fin 2) :=
  flat ⁻¹' compatDensity (fun _ : Slot X => coin) (unflat ⁻¹' R)

lemma isLowerDensity_coinDensity : IsLowerDensity (Measure.infinitePi fun _ : CoinIdx X => coins)
    (coinDensity (X := X)) := by
  have h := isLowerDensity_compatDensity (fun _ : Slot X => coin) fun _ => coin_ne_zero
  have hu := (measurePreserving_unflat (X := X)).quasiMeasurePreserving
  refine ⟨?_, ?_, fun E F hE hF => ?_, fun E F hE hF hEF => ?_, fun E hE => ?_⟩
  · rw [coinDensity, preimage_empty, h.empty, preimage_empty]
  · rw [coinDensity, preimage_univ, h.univ, preimage_univ]
  · rw [coinDensity, preimage_inter, h.inter _ _ (hE.preimage hu) (hF.preimage hu), preimage_inter]
    rfl
  · rw [coinDensity, h.congr _ _ (hE.preimage hu) (hF.preimage hu) (hu.preimage_ae_eq hEF)]
    rfl
  · exact (measurePreserving_flat (X := X)).quasiMeasurePreserving.preimage_ae_eq
      (h.ae_eq _ (hE.preimage hu))

variable (μ : ∀ i, Measure (X i))

/-- A set that represents `E`. -/
noncomputable def representative (E : Set (∀ i, X i)) : Set (CoinIdx X → ℕ → Fin 2) :=
  open Classical in if h : ∃ R, Represents μ R E then h.choose else ∅

lemma representative_spec {E : Set (∀ i, X i)} (h : ∃ R, Represents μ R E) :
    Represents μ (representative μ E) E := by
  rw [representative, dite_eq_left h]
  exact h.choose_spec

/-- The lower density `φ` of the written proof. -/
noncomputable def productDensity (E : Set (∀ i, X i)) : Set (∀ i, X i) :=
  {x | ∀ᵐ c ∂kap μ x, c ∈ coinDensity (representative μ E)}

variable [∀ i, IsProbabilityMeasure (μ i)]

lemma productDensity_eq {R : Set (CoinIdx X → ℕ → Fin 2)} {E : Set (∀ i, X i)}
    (h : Represents μ R E) : productDensity μ E = {x | ∀ᵐ c ∂kap μ x, c ∈ coinDensity R} := by
  have h' := representative_spec μ ⟨R, h⟩
  rw [productDensity, isLowerDensity_coinDensity.congr _ _ h'.1.nullMeasurableSet
    h.1.nullMeasurableSet (h'.ae_eq μ h)]

theorem isLowerDensity_productDensity :
    IsLowerDensity (Measure.infinitePi μ) (productDensity μ) := by
  have hc := isLowerDensity_coinDensity (X := X)
  refine ⟨?_, ?_, fun E F hE hF => ?_, fun E F hE hF hEF => ?_, fun E hE => ?_⟩
  · have h : Represents μ ∅ (∅ : Set (∀ i, X i)) := ⟨.empty, by simp⟩
    rw [productDensity_eq μ h, hc.empty]
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have hx' : ∀ᵐ c ∂kap μ x, c ∈ (∅ : Set (CoinIdx X → ℕ → Fin 2)) := hx
    obtain ⟨c, hc⟩ := hx'.exists
    exact hc
  · have h : Represents μ univ (univ : Set (∀ i, X i)) := ⟨.univ, by simp⟩
    rw [productDensity_eq μ h, hc.univ]
    simp
  · obtain ⟨R, hR⟩ := exists_representative μ hE
    obtain ⟨R', hR'⟩ := exists_representative μ hF
    rw [productDensity_eq μ hR, productDensity_eq μ hR', productDensity_eq μ (hR.inter μ hR'),
      hc.inter _ _ hR.1.nullMeasurableSet hR'.1.nullMeasurableSet]
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, eventually_and]
  · obtain ⟨R, hR⟩ := exists_representative μ hE
    rw [productDensity_eq μ hR, productDensity_eq μ (hR.congr μ hEF)]
  · obtain ⟨R, hR⟩ := exists_representative μ hE
    rw [productDensity_eq μ hR]
    have h1 := ae_ae_kap μ (hc.ae_eq R hR.1.nullMeasurableSet).mem_iff
    refine Filter.Eventually.set_eq ?_
    filter_upwards [h1, hR.2] with x hx hx'
    constructor
    · intro h
      have h' : ∀ᵐ c ∂kap μ x, c ∈ coinDensity R := h
      obtain ⟨c, h2, h3, h4⟩ := (h'.and (hx.and hx')).exists
      exact h4.1 (h3.1 h2)
    · intro h
      filter_upwards [hx, hx'] with c h3 h4
      exact h3.2 (h4.2 h)

section Star

variable (F : Finset (∀ i, X i))

/-- The factors of the larger product `X_F`. -/
abbrev CopySpace (p : Σ i, copies F i) : Type v := X p.1

/-- The map `P_x`: it selects the coins of the copies that belong to `x`. -/
def selectCoins (x : F) (c : CoinIdx (CopySpace F) → ℕ → Fin 2) : CoinIdx X → ℕ → Fin 2 :=
  fun j => c ⟨selectIndex F x j.1, j.2⟩

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma selectCoins_index_injective (x : F) : Injective
    (fun j : CoinIdx X => (⟨selectIndex F x j.1, j.2⟩ : CoinIdx (CopySpace F))) := by
  rintro ⟨i, e⟩ ⟨i', e'⟩ h
  have h1 : i = i' := congrArg (fun p : CoinIdx (CopySpace F) => p.1.1) h
  subst h1
  exact congrArg _ (eq_of_heq (Sigma.mk.inj_iff.1 h).2)

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- For given values of the copies, the selected coins have the conditional law that belongs to the
selected point. -/
lemma map_selectCoins_kap (x : F) (u : ∀ p, CopySpace F p) :
    MeasurePreserving (selectCoins F x) (kap (fun p : Σ i, copies F i => μ p.1) u)
      (kap μ (select F x u)) :=
  ⟨measurable_pi_iff.2 fun _ => measurable_pi_apply _,
    Measure.map_infinitePi_infinitePi_of_inj
      (P := fun j : CoinIdx (CopySpace F) => cell (μ j.1.1) j.2 (u j.1))
      (selectCoins_index_injective F x)⟩

lemma measurePreserving_selectCoins (x : F) : MeasurePreserving (selectCoins F x)
    (Measure.infinitePi fun _ : CoinIdx (CopySpace F) => coins)
    (Measure.infinitePi fun _ : CoinIdx X => coins) :=
  ⟨measurable_pi_iff.2 fun _ => measurable_pi_apply _,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : CoinIdx (CopySpace F) => coins)
      (selectCoins_index_injective F x)⟩

/-- The coins of the larger product as a product of the finite sets `{0,1}^{F_i}` over the index set
of the coins of `X`. -/
def regroup (c : CoinIdx (CopySpace F) → ℕ → Fin 2) (l : Slot X) (p : copies F l.1.1) : Fin 2 :=
  c ⟨⟨l.1.1, p⟩, l.1.2⟩ l.2

/-- The law of the coins of one slot for all copies. -/
noncomputable abbrev copyCoin (l : Slot X) : Measure (copies F l.1.1 → Fin 2) :=
  Measure.infinitePi fun _ => coin

lemma measurePreserving_regroup : MeasurePreserving (regroup F)
    (Measure.infinitePi fun _ : CoinIdx (CopySpace F) => coins)
    (Measure.infinitePi (copyCoin F)) := by
  let f : (Σ l : Slot X, copies F l.1.1) → Slot (CopySpace F) :=
    fun q => (⟨⟨q.1.1.1, q.2⟩, q.1.1.2⟩, q.1.2)
  have hf : Injective f := by
    rintro ⟨⟨⟨i, e⟩, n⟩, p⟩ ⟨⟨⟨i', e'⟩, n'⟩, p'⟩ h
    have h1 : i = i' := congrArg (fun q : Slot (CopySpace F) => q.1.1.1) h
    subst h1
    have h2 : n = n' := congrArg (fun q : Slot (CopySpace F) => q.2) h
    subst h2
    have h3 : (⟨⟨i, p⟩, e⟩ : CoinIdx (CopySpace F)) = ⟨⟨i, p'⟩, e'⟩ :=
      congrArg (fun q : Slot (CopySpace F) => q.1) h
    have h4 : p = p' := eq_of_heq (Sigma.mk.inj_iff.1 (Sigma.mk.inj_iff.1 h3).1).2
    subst h4
    have h5 : e = e' := eq_of_heq (Sigma.mk.inj_iff.1 h3).2
    subst h5
    rfl
  have h1 : MeasurePreserving (fun (g : Slot (CopySpace F) → Fin 2) q => g (f q))
      (Measure.infinitePi fun _ => coin) (Measure.infinitePi fun _ => coin) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : Slot (CopySpace F) => coin) hf⟩
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCurry fun (l : Slot X) (_ : copies F l.1.1) => Fin 2)
      (Measure.infinitePi fun _ => coin) (Measure.infinitePi (copyCoin F)) :=
    ⟨MeasurableEquiv.measurable _,
      Measure.infinitePi_map_piCurry fun (l : Slot X) (_ : copies F l.1.1) => coin⟩
  exact h2.comp (h1.comp measurePreserving_flat)

/-- Step 2 of the written proof: if some point lies in all the densities, then the intersection is
not a null set. This is where the exact compatibility of the densities is used. -/
lemma coin_inter_pos {R : F → Set (CoinIdx X → ℕ → Fin 2)} (hR : ∀ x, MeasurableSet (R x))
    {h : CoinIdx (CopySpace F) → ℕ → Fin 2}
    (hh : ∀ x : F, selectCoins F x h ∈ coinDensity (R x)) :
    Measure.infinitePi (fun _ : CoinIdx (CopySpace F) => coins)
      (⋂ x : F, selectCoins F x ⁻¹' R x) ≠ 0 := by
  have hfin : ∀ l : Slot X, Finite (copies F l.1.1) := fun l => inferInstance
  have hpos' : ∀ (l : Slot X) (a : copies F l.1.1 → Fin 2), copyCoin F l {a} ≠ 0 := by
    intro l a
    have := Fintype.ofFinite (copies F l.1.1)
    rw [copyCoin, Measure.infinitePi_singleton_of_fintype]
    exact Finset.prod_ne_zero_iff.2 fun p _ => coin_ne_zero _
  let π : ∀ (_ : F) (l : Slot X), (copies F l.1.1 → Fin 2) → Fin 2 :=
    fun x l a => a (selectIndex F x l.1.1).2
  have hπ : ∀ x l, MeasurePreserving (π x l) (copyCoin F l) coin := fun x l =>
    measurePreserving_eval_infinitePi (fun _ : copies F l.1.1 => coin) _
  have hu := fun x => measurePreserving_unflat.measurable (hR x)
  have hd := isLowerDensity_compatDensity (copyCoin F) hpos'
  have h1 : ∀ x, regroup F h ∈
      compatDensity (copyCoin F) (coordMap (π x) ⁻¹' (unflat ⁻¹' R x)) := by
    intro x
    rw [compatDensity_coordMap (fun _ : Slot X => coin) (copyCoin F) (fun _ => coin_ne_zero) hpos'
      (hπ x) (hu x).nullMeasurableSet]
    exact hh x
  have hm : ∀ x, MeasurableSet (coordMap (π x) ⁻¹' (unflat ⁻¹' R x)) := fun x =>
    (measurePreserving_coordMap _ _ (hπ x)).measurable (hu x)
  have h2 : ∀ s : Finset F, regroup F h ∈
      compatDensity (copyCoin F) (⋂ x ∈ s, coordMap (π x) ⁻¹' (unflat ⁻¹' R x)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hd.univ]
    | insert a s _ ih =>
      rw [Finset.set_biInter_insert, hd.inter _ _ (hm a).nullMeasurableSet
        (Finset.measurableSet_biInter s fun x _ => hm x).nullMeasurableSet]
      exact ⟨h1 a, ih⟩
  have h3 := h2 Finset.univ
  simp only [Finset.mem_univ, iInter_true] at h3
  intro h0
  have h4 := (measurePreserving_regroup F).measure_preimage
    (MeasurableSet.iInter hm).nullMeasurableSet
  have h5 : regroup F ⁻¹' (⋂ x, coordMap (π x) ⁻¹' (unflat ⁻¹' R x)) =
      ⋂ x : F, selectCoins F x ⁻¹' R x := by
    rw [preimage_iInter]
    rfl
  rw [h5, h0] at h4
  rw [hd.eq_empty h4.symm] at h3
  exact h3

/-- The lower density has property (∗). -/
theorem propertyStar_productDensity : PropertyStar μ (productDensity μ) := by
  intro F _ E hE hx
  let μF : ∀ p : Σ i, copies F i, Measure (CopySpace F p) := fun p => μ p.1
  have hrep := fun x => representative_spec μ (exists_representative μ (hE x))
  -- Step 1: the coins of the diagonal point give a point in all the densities.
  obtain ⟨h, hh⟩ : ∃ h : CoinIdx (CopySpace F) → ℕ → Fin 2,
      ∀ x : F, selectCoins F x h ∈ coinDensity (representative μ (E x)) := by
    have : ∀ᵐ c ∂kap μF (fun p => p.2.1), ∀ x : F,
        selectCoins F x c ∈ coinDensity (representative μ (E x)) :=
      ae_all_iff.2 fun x =>
        (map_selectCoins_kap μ F x fun p => p.2.1).quasiMeasurePreserving.ae (hx x)
    exact this.exists
  -- Step 2
  have hpos := coin_inter_pos F (fun x => (hrep x).1) hh
  -- Step 3
  rw [pos_iff_ne_zero]
  intro h0
  apply hpos
  rw [← lintegral_kap μF (.iInter fun x =>
    (measurePreserving_selectCoins F x).measurable (hrep x).1)]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  have h1 : ∀ᵐ u ∂Measure.infinitePi μF, ∀ x : F, ∀ᵐ c ∂kap μ (select F x u),
      c ∈ representative μ (E x) ↔ select F x u ∈ E x :=
    ae_all_iff.2 fun x =>
      (measurePreserving_select μ F x).quasiMeasurePreserving.ae (hrep x).2
  have h2 : ∀ᵐ u ∂Measure.infinitePi μF, u ∉ ⋂ x : F, select F x ⁻¹' E x :=
    measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [h1, h2] with u hu hu'
  simp only [mem_iInter, mem_preimage, not_forall] at hu'
  obtain ⟨x, hxu⟩ := hu'
  have h3 := (map_selectCoins_kap μ F x u).quasiMeasurePreserving.ae (hu x)
  change kap μF u _ = 0
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h3] with c hc hc'
  exact hxu (hc.1 (mem_iInter.1 hc' x))

end Star

/-- **Theorem** (sets modulo null sets). For every family of probability spaces the product measure
has a lifting that respects coordinates. -/
theorem exists_isLifting_respectsCoordinates :
    ∃ θ : Set (∀ i, X i) → Set (∀ i, X i), IsLifting (Measure.infinitePi μ) θ ∧
      RespectsCoordinates (Measure.infinitePi μ) θ := by
  obtain ⟨θ, h1, h2, -⟩ := exists_lifting_of_propertyStar μ (isLowerDensity_productDensity μ)
    (propertyStar_productDensity μ)
  exact ⟨θ, h1, h2⟩

end LiftingsRespectCoordinates
