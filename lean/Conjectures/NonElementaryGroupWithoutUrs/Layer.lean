import Conjectures.NonElementaryGroupWithoutUrs.Conjugates
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Conjectures.SimpleElementaryGroupsRank.Limit

/-!
# Proposition 3, Steps 5 and 6

Let `X` be a closed subgroup of `H'` that contains many conjugates of elements of two compact sets.  We show
that every element of `H` is the label at `i = (μ, 0)` of an element of `X ∩ L_i`.
-/

namespace NonElementaryGroupWithoutUrs

open Topology Set Filter SimpleElementaryGroupsRank
open AmenableNonElementaryGroup hiding map_mul
open SimpleElementaryGroupsRank.NN
open scoped commutatorElement

universe u

/-- The structure (6) of the groups `H_n` for `n ≥ 2`: a group `Q_A` that normalises `U` and intersects it
trivially, and a group `M ≥ U` with `H = M Q_A` that lies in every nontrivial closed normal subgroup.  The
group `Q_A` is nontrivial and perfect, and it has no proper subgroup of finite index. -/
structure Layer {H : Type u} [Group H] [TopologicalSpace H] (D : Base H) (M QA : Subgroup H) : Prop where
  noFin : NoFin QA
  perfect : Group.IsPerfect QA
  nontrivial : Nontrivial QA
  conj_mem : ∀ q ∈ QA, ∀ u ∈ D.U, q * u * q⁻¹ ∈ D.U
  eq_one : ∀ q ∈ QA, q ∈ D.U → q = 1
  le : D.U ≤ M
  sup : M ⊔ QA = ⊤
  le_normal : ∀ R : Subgroup H, R.Normal → IsClosed (R : Set H) → R ≠ ⊥ → M ≤ R

section Rel

variable {H : Type u} [Group H] {U QA : Subgroup H}

/-- `x ∈ q U` -/
def RelU (U : Subgroup H) (x q : H) : Prop := ∃ u ∈ U, x = q * u

theorem RelU.mul (hc : ∀ q ∈ QA, ∀ u ∈ U, q * u * q⁻¹ ∈ U) {x y q r : H} (hx : RelU U x q)
    (hy : RelU U y r) (hr : r ∈ QA) : RelU U (x * y) (q * r) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨r⁻¹ * u * r * v, U.mul_mem ?_ hv, by simp only [mul_assoc, mul_inv_cancel_left]⟩
  have := hc r⁻¹ (QA.inv_mem hr) u hu
  rwa [inv_inv] at this

theorem RelU.inv (hc : ∀ q ∈ QA, ∀ u ∈ U, q * u * q⁻¹ ∈ U) {x q : H} (hx : RelU U x q) (hq : q ∈ QA) :
    RelU U x⁻¹ q⁻¹ := by
  obtain ⟨u, hu, rfl⟩ := hx
  exact ⟨_, hc q hq _ (U.inv_mem hu), by simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]⟩

theorem RelU.conj_mem (hc : ∀ q ∈ QA, ∀ u ∈ U, q * u * q⁻¹ ∈ U) {x q : H} (hx : RelU U x q)
    (hq : q ∈ QA) {u : H} (hu : u ∈ U) : x * u * x⁻¹ ∈ U := by
  obtain ⟨v, hv, rfl⟩ := hx
  have := hc q hq _ (U.mul_mem (U.mul_mem hv hu) (U.inv_mem hv))
  simpa only [mul_inv_rev, mul_assoc] using this

theorem RelU.comm (hc : ∀ q ∈ QA, ∀ u ∈ U, q * u * q⁻¹ ∈ U) {x y q r : H} (hx : RelU U x q)
    (hy : RelU U y r) (hq : q ∈ QA) (hr : r ∈ QA) : RelU U ⁅x, y⁆ ⁅q, r⁆ :=
  ((hx.mul hc hy hr).mul hc (hx.inv hc hq) (QA.inv_mem hq)).mul hc (hy.inv hc hr) (QA.inv_mem hr)

theorem relU_of_mem {x : H} (hx : x ∈ U) : RelU U x 1 := ⟨x, hx, (one_mul x).symm⟩

end Rel

variable {H : Type u} [Group H] {Λ : Type} [LinearOrder Λ] {D : Base H} {Q : Type} [Group Q]
  {τ : Q →* (Λ ≃o Λ)} [TopologicalSpace H] [TDLCSC H] [D.CompactOpen] [Countable Λ]
  [TopologicalSpace Q] [DiscreteTopology Q]

/-- The conclusion of Step 4 for one of the two compact sets: `Pi` is the finite set `P i`. -/
def Quots (I Pi : Set (Idx Λ D)) (μ : Λ) (X : Subgroup (HH D τ)) : Prop :=
  ∃ (O : Type u) (f : H → O), (range f).Finite ∧ ∀ α β, f α = f β →
    ∃ g ∈ GG I, SemidirectProduct.inl g ∈ X ∧ ∃ j₀ ∈ Pi, (∃ u ∈ D.U, g (zi D μ) = α⁻¹ * u * β) ∧
      (∀ j, j ≠ zi D μ → j ≠ j₀ → g j ∈ D.U) ∧ ∃ u ∈ D.U, ∃ u' ∈ D.U, g j₀ = u * α * β⁻¹ * u'

omit [TopologicalSpace H] [TDLCSC H] [D.CompactOpen] [Countable Λ] [TopologicalSpace Q]
  [DiscreteTopology Q] in
/-- The labels of elements with labels in `Q_A U`: for every `q ∈ Q_A` there is `g ∈ X ∩ G_*` with label in
`q U` at `i`, with labels in `Q_A U` on `I`, and with labels in `U` outside of `{i} ∪ P i`. -/
theorem Quots.exists_label {I Pi : Set (Idx Λ D)} {μ : Λ} {X : Subgroup (HH D τ)}
    (h : Quots I Pi μ X) (hiI : zi D μ ∈ I) {QA : Subgroup H} (hQ : NoFin QA)
    (hc : ∀ q ∈ QA, ∀ u ∈ D.U, q * u * q⁻¹ ∈ D.U) {q : H} (hq : q ∈ QA) :
    ∃ g ∈ GG I, SemidirectProduct.inl g ∈ X ∧ RelU D.U (g (zi D μ)) q ∧
      (∀ j ∈ I, ∃ r ∈ QA, RelU D.U (g j) r) ∧ ∀ j, j ≠ zi D μ → j ∉ Pi → g j ∈ D.U := by
  obtain ⟨O, f, hf, h⟩ := h
  have hoff : ∀ g ∈ GG I, (∀ j ∈ I, j ≠ zi D μ → j ∉ Pi → g j ∈ D.U) →
      ∀ j, j ≠ zi D μ → j ∉ Pi → g j ∈ D.U := fun g hg h j hj hj' => by
    by_cases hjI : j ∈ I
    exacts [h j hjI hj hj', hg.2 j hjI]
  let S : Subgroup QA :=
    { carrier := {q | ∃ g ∈ GG I, SemidirectProduct.inl g ∈ X ∧ RelU D.U (g (zi D μ)) q ∧
        (∀ j ∈ I, ∃ r ∈ QA, RelU D.U (g j) r) ∧ ∀ j, j ≠ zi D μ → j ∉ Pi → g j ∈ D.U}
      one_mem' := ⟨1, one_mem _, by rw [map_one]; exact one_mem X, relU_of_mem D.U.one_mem,
        fun j _ => ⟨1, one_mem _, relU_of_mem D.U.one_mem⟩, fun _ _ _ => D.U.one_mem⟩
      mul_mem' := by
        rintro a b ⟨g, hg, h1, h2, h3, h4⟩ ⟨g', hg', h1', h2', h3', h4'⟩
        refine ⟨g * g', mul_mem hg hg', by rw [map_mul]; exact mul_mem h1 h1', ?_, fun j hj => ?_,
          hoff _ (mul_mem hg hg') fun j hjI hj hj' => ?_⟩
        · rw [GG_mul_apply hg' hiI]; exact h2.mul hc h2' b.2
        · obtain ⟨r, hr, h5⟩ := h3 j hj
          obtain ⟨r', hr', h5'⟩ := h3' j hj
          exact ⟨r * r', mul_mem hr hr', by rw [GG_mul_apply hg' hj]; exact h5.mul hc h5' hr'⟩
        · rw [GG_mul_apply hg' hjI]; exact mul_mem (h4 j hj hj') (h4' j hj hj')
      inv_mem' := by
        rintro a ⟨g, hg, h1, h2, h3, h4⟩
        refine ⟨g⁻¹, inv_mem hg, by rw [map_inv]; exact inv_mem h1, ?_, fun j hj => ?_,
          hoff _ (inv_mem hg) fun j hjI hj hj' => ?_⟩
        · rw [GG_inv_apply hg hiI]; exact h2.inv hc a.2
        · obtain ⟨r, hr, h5⟩ := h3 j hj
          exact ⟨r⁻¹, inv_mem hr, by rw [GG_inv_apply hg hj]; exact h5.inv hc hr⟩
        · rw [GG_inv_apply hg hjI]; exact inv_mem (h4 j hj hj') }
  have hS : S = ⊤ := by
    refine hQ.eq_top (fun q : QA => f q) (hf.subset (by rintro _ ⟨q, rfl⟩; exact ⟨_, rfl⟩))
      fun α β hαβ => ?_
    obtain ⟨g, hg, h1, j₀, hj₀, ⟨u, hu, h2⟩, h3, v, hv, v', hv', h4⟩ := h _ _ hαβ
    have hi : RelU D.U (g (zi D μ)) (α⁻¹ * β) := by
      refine ⟨_, hc β⁻¹ (QA.inv_mem β.2) u hu, ?_⟩
      rw [h2]; simp only [Subgroup.coe_inv, mul_assoc, inv_inv, mul_inv_cancel_left]
    refine ⟨g, hg, h1, hi, fun j _ => ?_, fun j hj hj' => h3 j hj fun h => hj' (h ▸ hj₀)⟩
    by_cases hji : j = zi D μ
    · rw [hji]; exact ⟨_, (α⁻¹ * β).2, hi⟩
    by_cases hj' : j = j₀
    · refine ⟨1 * (α * β⁻¹ : QA) * 1, mul_mem (mul_mem (one_mem _) (α * β⁻¹).2) (one_mem _), ?_⟩
      rw [hj', h4, mul_assoc v]
      exact ((relU_of_mem hv).mul hc ⟨1, D.U.one_mem, (mul_one _).symm⟩ (α * β⁻¹).2).mul hc
        (relU_of_mem hv') (one_mem QA)
    · exact ⟨1, one_mem _, relU_of_mem (h3 j hji hj')⟩
  have : (⟨q, hq⟩ : QA) ∈ S := by rw [hS]; trivial
  exact this

omit [TopologicalSpace H] [TDLCSC H] [D.CompactOpen] [Countable Λ] [TopologicalSpace Q]
  [DiscreteTopology Q] in
/-- **Step 5**, formula (11): `X ∩ L_i` contains an element with label in `q U` at `i` for every
`q ∈ Q_A`. -/
theorem exists_mem_LL {I P₁ P₂ : Set (Idx Λ D)} (hP : Disjoint P₁ P₂) {μ : Λ} {X : Subgroup (HH D τ)}
    (h₁ : Quots I P₁ μ X) (h₂ : Quots I P₂ μ X) (hiI : zi D μ ∈ I) {QA : Subgroup H} (hQ : NoFin QA)
    (hQp : Group.IsPerfect QA) (hc : ∀ q ∈ QA, ∀ u ∈ D.U, q * u * q⁻¹ ∈ D.U) {q : H} (hq : q ∈ QA) :
    ∃ g ∈ LL D μ, SemidirectProduct.inl g ∈ X ∧ RelU D.U (g (zi D μ)) q := by
  let S : Subgroup QA :=
    { carrier := {q | ∃ g ∈ LL D μ, SemidirectProduct.inl g ∈ X ∧ RelU D.U (g (zi D μ)) q}
      one_mem' := ⟨1, one_mem _, by rw [map_one]; exact one_mem X, relU_of_mem D.U.one_mem⟩
      mul_mem' := by
        rintro a b ⟨g, hg, h1, h2⟩ ⟨g', hg', h1', h2'⟩
        refine ⟨g * g', mul_mem hg hg', by rw [map_mul]; exact mul_mem h1 h1', ?_⟩
        rw [NN.mul_apply, LL_smul hg']; exact h2.mul hc h2' b.2
      inv_mem' := by
        rintro a ⟨g, hg, h1, h2⟩
        refine ⟨g⁻¹, inv_mem hg, by rw [map_inv]; exact inv_mem h1, ?_⟩
        rw [NN.inv_apply, inv_smul_eq_iff.2 (LL_smul hg).symm]; exact h2.inv hc a.2 }
  have hS : S = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← hQp.commutator_eq_top, commutator_def, Subgroup.commutator_le]
    intro s _ t _
    obtain ⟨g, hg, a1, a2, a3, a4⟩ := h₁.exists_label hiI hQ hc s.2
    obtain ⟨h, hh, b1, b2, b3, b4⟩ := h₂.exists_label hiI hQ hc t.2
    have hev : ∀ j ∈ I, ⁅g, h⁆ j = ⁅g j, h j⁆ := fun j hj => by
      rw [commutatorElement_def, GG_mul_apply (inv_mem hh) hj, GG_mul_apply (inv_mem hg) hj,
        GG_mul_apply hh hj, GG_inv_apply hh hj, GG_inv_apply hg hj, commutatorElement_def]
    have hgh : ⁅g, h⁆ ∈ GG I := mul_mem (mul_mem (mul_mem hg hh) (inv_mem hg)) (inv_mem hh)
    refine ⟨⁅g, h⁆, fun j hj => ?_, ?_, ?_⟩
    · by_cases hjI : j ∈ I
      swap
      · exact hgh.2 j hjI
      rw [hev j hjI]
      by_cases hj1 : j ∈ P₁
      · obtain ⟨r, hr, h5⟩ := a3 j hjI
        have h6 := b4 j hj (disjoint_left.1 hP hj1)
        exact mul_mem (h5.conj_mem hc hr h6) (inv_mem h6)
      · obtain ⟨r, hr, h5⟩ := b3 j hjI
        have h6 := a4 j hj hj1
        have h7 := mul_mem h6 (h5.conj_mem hc hr (inv_mem h6))
        simpa only [commutatorElement_def, mul_assoc] using h7
    · rw [map_commutatorElement]
      exact mul_mem (mul_mem (mul_mem a1 b1) (inv_mem a1)) (inv_mem b1)
    · rw [hev _ hiI]
      exact a2.comm hc b2 s.2 t.2
  have : (⟨q, hq⟩ : QA) ∈ S := by rw [hS]; trivial
  exact this

/-- `π_i` is a closed map. -/
theorem isClosedMap_piL (l : Λ) : IsClosedMap (piL D l) := by
  have := TDLCSC.of_isOpen (isOpen_LL (D := D) l)
  exact (isProperMap_iff_isCompact_preimage.2 ⟨continuous_piL l, fun _ hK =>
    isCompact_preimage_of_ker (piL D l) (isOpenQuotientMap_piL l) (isCompact_ker_piL l) hK⟩).isClosedMap

omit [DiscreteTopology Q] in
/-- **Steps 5 and 6** of the proof of Proposition 3. -/
theorem forall_exists_label {M QA : Subgroup H} (hF : PropF H) (hL : Layer D M QA)
    {I P₁ P₂ : Set (Idx Λ D)} (hI : I.Finite) {μ : Λ} (hIμ : ∀ j ∈ I, j.lev = μ) (hiI : zi D μ ∈ I)
    (hP : Disjoint P₁ P₂) {X : Subgroup (HH D τ)} (hX : IsClosed (X : Set (HH D τ)))
    (h₁ : Quots I P₁ μ X) (h₂ : Quots I P₂ μ X) (a : H) :
    ∃ g ∈ LL D μ, SemidirectProduct.inl g ∈ X ∧ g (zi D μ) = a := by
  have hc := hL.conj_mem
  -- the group `J`
  let J : Subgroup H := ((X.comap SemidirectProduct.inl).subgroupOf (LL D μ)).map (piL D μ)
  have hJmem : ∀ a, a ∈ J ↔ ∃ g ∈ LL D μ, SemidirectProduct.inl g ∈ X ∧ g (zi D μ) = a := fun a =>
    ⟨by rintro ⟨g, hg, rfl⟩; exact ⟨g.1, g.2, hg, rfl⟩,
      by rintro ⟨g, hg, hg', rfl⟩; exact ⟨⟨g, hg⟩, hg', rfl⟩⟩
  have hJ : IsClosed (J : Set H) := isClosedMap_piL μ _
    ((hX.preimage SimpleElementaryGroupsRank.continuous_inl).preimage continuous_subtype_val)
  -- the dense group `A₁`
  let A₁ : Subgroup H :=
    { carrier := {a | ∃ g ∈ GG I, SemidirectProduct.inl g ∈ X ∧ g (zi D μ) = a}
      one_mem' := ⟨1, one_mem _, by rw [map_one]; exact one_mem X, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨g, hg, h1, rfl⟩ ⟨g', hg', h1', rfl⟩
        exact ⟨g * g', mul_mem hg hg', by rw [map_mul]; exact mul_mem h1 h1', GG_mul_apply hg' hiI⟩
      inv_mem' := by
        rintro _ ⟨g, hg, h1, rfl⟩
        exact ⟨g⁻¹, inv_mem hg, by rw [map_inv]; exact inv_mem h1, GG_inv_apply hg hiI⟩ }
  have hA₁ : Dense (A₁ : Set H) := by
    obtain ⟨O, f, hf, h⟩ := h₁
    have := hf.to_subtype
    refine hF.dense (Base.CompactOpen.isOpen (D := D)) Base.CompactOpen.isCompact
      (s := range fun o : range f => o.2.choose) (finite_range _) fun α => ?_
    let o : range f := ⟨f α, α, rfl⟩
    obtain ⟨g, hg, h1, -, -, ⟨u, hu, h2⟩, -⟩ := h α o.2.choose o.2.choose_spec.symm
    refine ⟨_, ⟨o, rfl⟩, u, hu, (g (zi D μ))⁻¹, A₁.inv_mem ⟨g, hg, h1, rfl⟩, ?_⟩
    rw [h2]; simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  -- the closed subgroups of finite index of `J`
  let 𝒥 : Set (Subgroup H) := {J' | J' ≤ J ∧ IsClosed (J' : Set H) ∧ J'.relIndex J ≠ 0}
  have hJ𝒥 : J ∈ 𝒥 := ⟨le_rfl, hJ, by rw [Subgroup.relIndex_self]; exact one_ne_zero⟩
  have hinf : ∀ J₁ ∈ 𝒥, ∀ J₂ ∈ 𝒥, J₁ ⊓ J₂ ∈ 𝒥 := fun J₁ h1 J₂ h2 =>
    ⟨inf_le_left.trans h1.1, h1.2.1.inter h2.2.1, Subgroup.relIndex_inf_ne_zero h1.2.2 h2.2.2⟩
  let R : Subgroup H := sInf 𝒥
  have hRcl : IsClosed (R : Set H) := by
    rw [Subgroup.coe_sInf]
    exact isClosed_biInter fun J' h => h.2.1
  -- `J` is commensurated by `A₁`
  have hcomm : ∀ a ∈ A₁, ∀ J' ∈ 𝒥, J ⊓ J'.comap (MulAut.conj a).toMonoidHom ∈ 𝒥 := by
    rintro _ ⟨g, hg, hgX, rfl⟩ J' hJ'
    let a := g (zi D μ)
    let cj : H →* H := (MulAut.conj a).toMonoidHom
    have hcj : ∀ x, cj x = a * x * a⁻¹ := fun _ => rfl
    have hcjc : Continuous cj := by
      change Continuous fun x => a * x * a⁻¹
      fun_prop
    let Lg : Subgroup (NN Λ D) :=
      { carrier := {k | k ∈ LL D μ ∧ (∀ j ∈ I, k • j = j) ∧
          ∀ j ∈ I, j ≠ zi D μ → g j * k j * (g j)⁻¹ ∈ D.U}
        one_mem' := ⟨one_mem _, fun j _ => one_smul _ j, fun j _ _ => by simp [D.U.one_mem]⟩
        mul_mem' := by
          rintro k k' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
          refine ⟨mul_mem h1 h1', fun j hj => by rw [mul_smul, h2' j hj, h2 j hj], fun j hj hj' => ?_⟩
          have := D.U.mul_mem (h3 j hj hj') (h3' j hj hj')
          rw [NN.mul_apply, h2' j hj]
          simpa only [mul_assoc, inv_mul_cancel_left] using this
        inv_mem' := by
          rintro k ⟨h1, h2, h3⟩
          refine ⟨inv_mem h1, fun j hj => inv_smul_eq_iff.2 (h2 j hj).symm, fun j hj hj' => ?_⟩
          have := D.U.inv_mem (h3 j hj hj')
          rw [NN.inv_apply, inv_smul_eq_iff.2 (h2 j hj).symm]
          simpa only [mul_inv_rev, inv_inv, mul_assoc] using this }
    have hLg : IsOpen (Lg : Set (NN Λ D)) := by
      refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
      have h1 : ∀ᶠ k in 𝓝 (1 : NN Λ D), ∀ j ∈ I, g j * k j * (g j)⁻¹ ∈ D.U := by
        refine (eventually_all_finite hI).2 fun j _ => ?_
        have h2 : ContinuousAt (fun k : NN Λ D => g j * k j * (g j)⁻¹) 1 :=
          (continuousAt_const.mul (continuousAt_label j)).mul continuousAt_const
        exact h2.preimage_mem_nhds ((Base.CompactOpen.isOpen (D := D)).mem_nhds (by
          simp [D.U.one_mem]))
      filter_upwards [(isOpen_LL μ).mem_nhds (one_mem _), (isOpen_fix hI).mem_nhds
        (fun j _ => one_smul _ j), h1] with k h2 h3 h4
      exact ⟨h2, h3, fun j hj _ => h4 j hj⟩
    have hsg : ∀ h, sg (zi D μ) h ∈ Lg := fun h =>
      ⟨sg_mem_LL μ h, fun j hj => sg_smul_of_le (hIμ j hj).ge h, fun j hj hj' => by
        rw [sg_ne hj', mul_one, mul_inv_cancel]; exact D.U.one_mem⟩
    -- the elements of `J` with `a x a⁻¹ ∈ J`
    let J₁ : Subgroup H := J ⊓ J.comap cj
    have hJ₁ : J₁.relIndex J ≠ 0 := by
      have : DiscreteTopology (NN Λ D ⧸ Lg) := QuotientGroup.discreteTopology hLg
      choose k hk hkX hkx using fun x : J => (hJmem x).1 x.2
      let w : J → NN Λ D := fun x => k x * (sg (zi D μ) x)⁻¹
      have hw : ∀ x, w x ∈ wU Λ D := fun x j => by
        change (k x * (sg (zi D μ) x)⁻¹) j ∈ D.U
        rw [← map_inv]
        by_cases hj : j = zi D μ
        · rw [hj, NN.mul_apply, sg_smul_self, sg_same, hkx, mul_inv_cancel]; exact D.U.one_mem
        · exact mul_mem (hk x) (sg_mem_LL μ _) j hj
      refine relIndex_ne_zero (fun x : J => (w x : NN Λ D ⧸ Lg)) ?_ fun x y hxy => ?_
      · refine ((isCompact_wU.image (QuotientGroup.continuous_mk (N := Lg))).finite_of_discrete).subset ?_
        rintro _ ⟨x, rfl⟩
        exact ⟨w x, hw x, rfl⟩
      · have h1 : (w x)⁻¹ * w y ∈ Lg := QuotientGroup.eq.1 hxy
        have h2 : (k x)⁻¹ * k y ∈ Lg := by
          have := Lg.mul_mem (Lg.mul_mem (Lg.inv_mem (hsg x)) h1) (hsg y)
          simpa only [w, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel,
            mul_one] using this
        refine ⟨J.mul_mem (J.inv_mem x.2) y.2, ?_⟩
        have h3 : ((k x)⁻¹ * k y) (zi D μ) = (x : H)⁻¹ * y := by
          rw [NN.mul_apply, LL_smul (hk y), NN.inv_apply,
            inv_smul_eq_iff.2 (LL_smul (hk x)).symm, hkx, hkx]
        have h4 : (SemidirectProduct.inl ((k x)⁻¹ * k y) : HH D τ) ∈ X := by
          rw [map_mul, map_inv]; exact mul_mem (inv_mem (hkX x)) (hkX y)
        generalize (k x)⁻¹ * k y = z at h2 h3 h4
        obtain ⟨h5, h6, h7⟩ := h2
        have hzG : z ∈ GG I := ⟨h6, fun j hj => h5 j fun h => hj (h ▸ hiI)⟩
        have hgz : g * z * g⁻¹ ∈ GG I := mul_mem (mul_mem hg hzG) (inv_mem hg)
        have hev : ∀ j ∈ I, (g * z * g⁻¹) j = g j * z j * (g j)⁻¹ := fun j hj => by
          rw [GG_mul_apply (inv_mem hg) hj, GG_mul_apply hzG hj, GG_inv_apply hg hj]
        refine (hJmem _).2 ⟨g * z * g⁻¹, fun j hj => ?_, ?_, ?_⟩
        · by_cases hjI : j ∈ I
          · rw [hev j hjI]; exact h7 j hjI hj
          · exact hgz.2 j hjI
        · rw [map_mul, map_mul, map_inv]
          exact mul_mem (mul_mem hgX h4) (inv_mem hgX)
        · rw [hev _ hiI, h3]; rfl
    refine ⟨inf_le_left, hJ.inter (hJ'.2.1.preimage hcjc), ?_⟩
    have h1 : (J ⊓ J'.comap cj).relIndex J₁ ≠ 0 := by
      have hfi : (J'.subgroupOf J).FiniteIndex := ⟨hJ'.2.2⟩
      have hfin : Finite (J ⧸ J'.subgroupOf J) := Subgroup.finite_quotient_of_finiteIndex
      refine relIndex_ne_zero (fun x : J₁ => ((⟨cj x, x.2.2⟩ : J) : J ⧸ J'.subgroupOf J))
        (toFinite _) fun x y hxy => ⟨J.mul_mem (J.inv_mem x.2.1) y.2.1, ?_⟩
      have h2 : (⟨cj x, x.2.2⟩ : J)⁻¹ * ⟨cj y, y.2.2⟩ ∈ J'.subgroupOf J := QuotientGroup.eq.1 hxy
      have h2 : (cj x)⁻¹ * cj y ∈ J' := h2
      change cj _ ∈ J'
      rwa [map_mul, map_inv]
    have h3 := Subgroup.relIndex_mul_relIndex (J ⊓ J'.comap cj) J₁ J
      (inf_le_inf_left _ (Subgroup.comap_mono hJ'.1)) inf_le_left
    change (J ⊓ J'.comap cj).relIndex J ≠ 0
    rw [← h3]
    exact mul_ne_zero h1 hJ₁
  -- `R` is normal in `H`
  have hR1 : ∀ a ∈ A₁, ∀ x ∈ R, a * x * a⁻¹ ∈ R := fun a ha x hx =>
    Subgroup.mem_sInf.2 fun J' hJ' => (Subgroup.mem_sInf.1 hx _ (hcomm a ha J' hJ')).2
  have hRn : R.Normal := by
    refine ⟨fun x hx a => ?_⟩
    have h1 : IsClosed {a : H | a * x * a⁻¹ ∈ R} :=
      hRcl.preimage (by fun_prop : Continuous fun a => a * x * a⁻¹)
    have h2 := closure_minimal (show (A₁ : Set H) ⊆ _ from fun a ha => hR1 a ha x hx) h1
    rw [hA₁.closure_eq] at h2
    exact h2 (mem_univ a)
  -- `R` meets every coset `U q`
  have hRq : ∀ q ∈ QA, ∃ u ∈ D.U, u * q ∈ R := by
    intro q hq
    have h1 : ∀ q ∈ QA, ∃ u ∈ D.U, u * q ∈ J := by
      intro q hq
      obtain ⟨g, hg, hgX, u, hu, h⟩ := exists_mem_LL hP h₁ h₂ hiI hL.noFin hL.perfect hc hq
      exact ⟨_, hc q hq u hu, by rw [inv_mul_cancel_right, ← h]; exact (hJmem _).2 ⟨g, hg, hgX, rfl⟩⟩
    have h2 : ∀ J' ∈ 𝒥, ∀ q ∈ QA, ∃ u ∈ D.U, u * q ∈ J' := by
      intro J' hJ' q hq
      let S : Subgroup QA :=
        { carrier := {q | ∃ u ∈ D.U, u * q ∈ J'}
          one_mem' := ⟨1, D.U.one_mem, by simp [J'.one_mem]⟩
          mul_mem' := by
            rintro a b ⟨u, hu, h⟩ ⟨v, hv, h'⟩
            refine ⟨u * (a * v * a⁻¹), D.U.mul_mem hu (hc a a.2 v hv), ?_⟩
            have := J'.mul_mem h h'
            simpa only [Subgroup.coe_mul, mul_assoc, inv_mul_cancel_left, InvMemClass.coe_inv] using this
          inv_mem' := by
            rintro a ⟨u, hu, h⟩
            refine ⟨a⁻¹ * u⁻¹ * a, ?_, ?_⟩
            · have := hc _ (QA.inv_mem a.2) _ (D.U.inv_mem hu)
              rwa [inv_inv] at this
            · have := J'.inv_mem h
              simpa only [mul_inv_rev, Subgroup.coe_inv, mul_assoc, mul_inv_cancel, mul_one] using this }
      choose u hu huJ using fun q : QA => h1 q q.2
      have hfi : (J'.subgroupOf J).FiniteIndex := ⟨hJ'.2.2⟩
      have hfin : Finite (J ⧸ J'.subgroupOf J) := Subgroup.finite_quotient_of_finiteIndex
      have hS : S = ⊤ := by
        refine hL.noFin.eq_top (fun q => ((⟨_, huJ q⟩ : J) : J ⧸ J'.subgroupOf J)) (toFinite _)
          fun x y hxy => ?_
        have h3 : (⟨_, huJ x⟩ : J)⁻¹ * ⟨_, huJ y⟩ ∈ J'.subgroupOf J := QuotientGroup.eq.1 hxy
        have h3 : (u x * x : H)⁻¹ * (u y * y) ∈ J' := h3
        refine ⟨x⁻¹ * ((u x)⁻¹ * u y) * x, ?_, ?_⟩
        · have := hc _ (QA.inv_mem x.2) _ (D.U.mul_mem (D.U.inv_mem (hu x)) (hu y))
          rwa [inv_inv] at this
        · simpa only [mul_inv_rev, Subgroup.coe_inv, Subgroup.coe_mul, mul_assoc,
            mul_inv_cancel_left] using h3
      have : (⟨q, hq⟩ : QA) ∈ S := by rw [hS]; trivial
      exact this
    have : Nonempty 𝒥 := ⟨⟨J, hJ𝒥⟩⟩
    have hK : ∀ J' : 𝒥, IsClosed ((D.U : Set H) ∩ {u | u * q ∈ J'.1}) := fun J' =>
      Base.CompactOpen.isCompact.isClosed.inter
        (J'.2.2.1.preimage (by fun_prop : Continuous fun u => u * q))
    obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun J' : 𝒥 => (D.U : Set H) ∩ {u | u * q ∈ J'.1})
      (fun J₁ J₂ => ⟨⟨_, hinf _ J₁.2 _ J₂.2⟩, fun u hu => ⟨hu.1, hu.2.1⟩, fun u hu => ⟨hu.1, hu.2.2⟩⟩)
      (fun J' => by
        obtain ⟨u, hu, h⟩ := h2 J' J'.2 q hq
        exact ⟨u, hu, h⟩)
      (fun J' => Base.CompactOpen.isCompact.of_isClosed_subset (hK J') inter_subset_left) hK
    rw [mem_iInter] at hu
    exact ⟨u, (hu ⟨J, hJ𝒥⟩).1, Subgroup.mem_sInf.2 fun J' hJ' => (hu ⟨J', hJ'⟩).2⟩
  have hR0 : R ≠ ⊥ := by
    intro h
    have := hL.nontrivial
    obtain ⟨⟨q, hq⟩, hq1⟩ := exists_ne (1 : QA)
    obtain ⟨u, hu, h1⟩ := hRq q hq
    rw [h, Subgroup.mem_bot] at h1
    refine hq1 (Subtype.ext (hL.eq_one q hq ?_))
    rw [← inv_eq_of_mul_eq_one_right h1]
    exact D.U.inv_mem hu
  have hMR := hL.le_normal R hRn hRcl hR0
  have hR : R = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← hL.sup]
    refine sup_le hMR fun q hq => ?_
    obtain ⟨u, hu, h1⟩ := hRq q hq
    exact (R.mul_mem_cancel_left (hMR (hL.le hu))).1 h1
  refine (hJmem a).1 (sInf_le hJ𝒥 ?_)
  change a ∈ R
  rw [hR]; trivial

end NonElementaryGroupWithoutUrs
