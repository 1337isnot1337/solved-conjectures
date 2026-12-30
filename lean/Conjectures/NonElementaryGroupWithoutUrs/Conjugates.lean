import Conjectures.NonElementaryGroupWithoutUrs.LemmaTwo

/-!
# Proposition 3, Step 4: products of two conjugates

Let `i = (μ, 0)`, let `P` be a compact subset of the group `M_μ` such that `p i ≠ i` for all `p ∈ P`, and let
`X` be a subgroup that contains for each `α ∈ H` an element `(α^[i])⁻¹ p α^[i]` with `p ∈ P`.  The file
computes the labels of the quotients of two of these elements.
-/

namespace NonElementaryGroupWithoutUrs

open Topology Set Filter AmenableNonElementaryGroup SimpleElementaryGroupsRank
open SimpleElementaryGroupsRank.NN

universe u

variable {H : Type u} [Group H] {Λ : Type} [LinearOrder Λ] {D : Base H} {Q : Type} [Group Q]
  {τ : Q →* (Λ ≃o Λ)}

variable (D τ) in
/-- The group `M_μ` of all `x = n q` such that `q` is the identity on the levels up to `μ` and the labels
of `x` at these levels lie in `U`. -/
def MM (μ : Λ) : Subgroup (HH D τ) where
  carrier := {x | (∀ κ ≤ μ, τ x.right κ = κ) ∧ ∀ j : Idx Λ D, j.lev ≤ μ → lab x j ∈ D.U}
  one_mem' := ⟨fun κ _ => by rw [SemidirectProduct.one_right, map_one]; rfl, fun _ _ => D.U.one_mem⟩
  mul_mem' := fun {x y} hx hy => by
    refine ⟨fun κ hκ => ?_, fun j hj => ?_⟩
    · rw [SemidirectProduct.mul_right, map_mul]
      change τ x.right (τ y.right κ) = κ
      rw [hy.1 κ hκ, hx.1 κ hκ]
    · rw [lab_mul]
      exact D.U.mul_mem (hx.2 _ (by rw [hh_lev, hy.1 _ hj]; exact hj)) (hy.2 j hj)
  inv_mem' := fun {x} hx => by
    have h1 : ∀ κ ≤ μ, τ x⁻¹.right κ = κ := fun κ hκ => by
      rw [SemidirectProduct.inv_right, map_inv]
      conv_lhs => rw [← hx.1 κ hκ]
      rw [RelIso.inv_apply_self]
    refine ⟨h1, fun j hj => ?_⟩
    rw [lab_inv]
    exact D.U.inv_mem (hx.2 _ (by rw [hh_lev, h1 _ hj]; exact hj))

/-- The group of all elements of `N` that fix the set `I` pointwise and whose labels outside of `I` lie
in `U`. -/
def GG (I : Set (Idx Λ D)) : Subgroup (NN Λ D) where
  carrier := {g | (∀ j ∈ I, g • j = j) ∧ ∀ j ∉ I, g j ∈ D.U}
  one_mem' := ⟨fun j _ => one_smul _ j, fun _ _ => D.U.one_mem⟩
  mul_mem' := fun {g h} hg hh => by
    refine ⟨fun j hj => by rw [mul_smul, hh.1 j hj, hg.1 j hj], fun j hj => ?_⟩
    rw [NN.mul_apply]
    refine D.U.mul_mem (hg.2 _ fun h' => hj ?_) (hh.2 j hj)
    have := hh.1 _ h'
    rwa [smul_left_cancel h this] at h'
  inv_mem' := fun {g} hg => by
    refine ⟨fun j hj => inv_smul_eq_iff.2 (hg.1 j hj).symm, fun j hj => ?_⟩
    rw [NN.inv_apply]
    refine D.U.inv_mem (hg.2 _ fun h' => hj ?_)
    have := hg.1 _ h'
    rw [smul_inv_smul] at this
    rwa [← this] at h'

theorem GG_mul_apply {I : Set (Idx Λ D)} {g h : NN Λ D} (hh : h ∈ GG I) {j : Idx Λ D} (hj : j ∈ I) :
    (g * h) j = g j * h j := by rw [NN.mul_apply, hh.1 j hj]

theorem GG_inv_apply {I : Set (Idx Λ D)} {g : NN Λ D} (hg : g ∈ GG I) {j : Idx Λ D} (hj : j ∈ I) :
    g⁻¹ j = (g j)⁻¹ := by rw [NN.inv_apply, inv_smul_eq_iff.2 (hg.1 j hj).symm]

variable [TopologicalSpace H] [TDLCSC H] [D.CompactOpen] [Countable Λ]
  [TopologicalSpace Q] [DiscreteTopology Q]

omit [TopologicalSpace Q] [DiscreteTopology Q] in
/-- An intersection of finitely many stabilisers of indices is open. -/
theorem isOpen_fix {I : Set (Idx Λ D)} (hI : I.Finite) : IsOpen {g : NN Λ D | ∀ j ∈ I, g • j = j} := by
  simp only [ofPred_forall]
  exact hI.isOpen_biInter fun j _ => isOpen_stabilizer_idx j

theorem isOpen_MM (μ : Λ) : IsOpen (MM D τ μ : Set (HH D τ)) := by
  refine Subgroup.isOpen_mono (H₁ := WW D τ) ?_ isOpen_WW
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨fun κ _ => by simp, fun j _ => by rw [lab_inl]; exact hw j⟩

/-- **Step 4** of the proof of Proposition 3, formula (9). -/
theorem exists_quotients {P : Set (HH D τ)} (hP : IsCompact P) {μ : Λ} (hPM : P ⊆ MM D τ μ)
    (hPi : ∀ p ∈ P, p • zi D μ ≠ zi D μ) {I : Set (Idx Λ D)} (hI : I.Finite)
    (hIμ : ∀ j ∈ I, j.lev = μ) (hiI : zi D μ ∈ I) (hPI : ∀ p ∈ P, p • zi D μ ∈ I) {X : Subgroup (HH D τ)}
    (hX : ∀ α : H, ∃ p ∈ P, (SemidirectProduct.inl (sg (zi D μ) α))⁻¹ * p *
      SemidirectProduct.inl (sg (zi D μ) α) ∈ X) :
    ∃ (O : Type u) (f : H → O), (range f).Finite ∧ ∀ α β, f α = f β →
      ∃ g ∈ GG I, SemidirectProduct.inl g ∈ X ∧ ∃ p ∈ P, (∃ u ∈ D.U, g (zi D μ) = α⁻¹ * u * β) ∧
        (∀ j, j ≠ zi D μ → j ≠ p • zi D μ → g j ∈ D.U) ∧
          ∃ u ∈ D.U, ∃ u' ∈ D.U, g (p • zi D μ) = u * α * β⁻¹ * u' := by
  have hac := isTopologicalGroup_semidirect (continuous_action (D := D) (τ := τ))
  choose p hpP hpX using hX
  let i := zi D μ
  -- the group `W_*`
  let T₀ : Subgroup (NN Λ D) :=
    { carrier := {w | w ∈ wU Λ D ∧ ∀ j ∈ I, w • j = j}
      one_mem' := ⟨one_mem _, fun j _ => one_smul _ j⟩
      mul_mem' := fun hv hw => ⟨mul_mem hv.1 hw.1, fun j hj => by rw [mul_smul, hw.2 j hj, hv.2 j hj]⟩
      inv_mem' := fun hw => ⟨inv_mem hw.1, fun j hj => inv_smul_eq_iff.2 (hw.2 j hj).symm⟩ }
  let T : Subgroup (HH D τ) := T₀.map SemidirectProduct.inl
  have hT₀ : IsOpen (T₀ : Set (NN Λ D)) := (isOpen_of_wU_le (V := wU Λ D) le_rfl).inter (isOpen_fix hI)
  have hT : IsOpen (T : Set (HH D τ)) := isOpenEmbedding_inl.isOpenMap _ hT₀
  have : DiscreteTopology (HH D τ ⧸ T) := QuotientGroup.discreteTopology hT
  refine ⟨HH D τ ⧸ T, fun α => ((p α)⁻¹ : HH D τ), ?_, fun α β hαβ => ?_⟩
  · refine ((hP.image (f := fun x : HH D τ => ((x⁻¹ : HH D τ) : HH D τ ⧸ T))
      (QuotientGroup.continuous_mk.comp continuous_inv)).finite_of_discrete).subset ?_
    rintro _ ⟨α, rfl⟩
    exact ⟨p α, hpP α, rfl⟩
  obtain ⟨w, ⟨hwU, hwI⟩, hw⟩ : (p α)⁻¹⁻¹ * (p β)⁻¹ ∈ T := QuotientGroup.eq.1 hαβ
  rw [inv_inv] at hw
  have hα := hPM (hpP α)
  have hβ := (MM D τ μ).inv_mem (hPM (hpP β))
  have hwi : w • i = i := hwI i hiI
  have hpβi : p β • i ≠ i := hPi _ (hpP β)
  have hβi : ∀ j, (p β)⁻¹ • j = i ↔ j = p β • i := fun j => inv_smul_eq_iff
  -- the middle factor
  let e : NN Λ D := sg i (α * β⁻¹)
  obtain ⟨y, hy⟩ : ∃ y : NN Λ D, SemidirectProduct.inl y =
      p α * (SemidirectProduct.inl e : HH D τ) * (p β)⁻¹ := by
    refine ⟨(p α * (SemidirectProduct.inl e : HH D τ) * (p β)⁻¹).left,
      SemidirectProduct.ext rfl ?_⟩
    have h1 := congrArg SemidirectProduct.right hw
    simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl, mul_one] at h1 ⊢
    exact h1
  have hylab : ∀ j, y j = lab (p α) (e • (p β)⁻¹ • j) * e ((p β)⁻¹ • j) * lab (p β)⁻¹ j := fun j => by
    rw [← lab_inl (τ := τ) y, hy, lab_mul, lab_mul, lab_inl, inl_smul_idx]
  have hwlab : ∀ j, w j = lab (p α) ((p β)⁻¹ • j) * lab (p β)⁻¹ j := fun j => by
    rw [← lab_inl (τ := τ) w, hw, lab_mul]
  have hβlev : ∀ j : Idx Λ D, j.lev ≤ μ → ((p β)⁻¹ • j).lev = j.lev := fun j hj => hβ.1 _ hj
  have hβlev' : ∀ j : Idx Λ D, μ ≤ j.lev → μ ≤ ((p β)⁻¹ • j).lev := fun j hj => by
    rw [hh_lev]
    conv_lhs => rw [← hβ.1 μ le_rfl]
    exact (τ (p β)⁻¹.right).le_iff_le.2 hj
  have he : ∀ j : Idx Λ D, μ ≤ j.lev → e • j = j := fun j hj => sg_smul_of_le hj _
  have hysmul : ∀ j : Idx Λ D, μ ≤ j.lev → y • j = w • j := fun j hj => by
    rw [← inl_smul_idx (τ := τ) y, ← inl_smul_idx (τ := τ) w, hy, hw, mul_smul, mul_smul, mul_smul,
      inl_smul_idx, he _ (hβlev' j hj)]
  -- the labels of the middle factor
  have hyU : ∀ j, j ≠ p β • i → y j ∈ D.U := by
    intro j hj
    have hj' : (p β)⁻¹ • j ≠ i := fun h => hj ((hβi j).1 h)
    rcases le_or_gt j.lev μ with h | h
    · rw [hylab, show e ((p β)⁻¹ • j) = 1 from sg_ne hj' _, mul_one]
      exact D.U.mul_mem (hα.2 _ (by rw [NN.smul_lev, hβlev j h]; exact h)) (hβ.2 j h)
    · rw [hylab, he _ (hβlev' j h.le), show e ((p β)⁻¹ • j) = 1 from sg_ne hj' _, mul_one, ← hwlab]
      exact hwU j
  -- the product
  let a := sg i α
  let b := sg i β
  let g := a⁻¹ * y * b
  have hsm : ∀ (h : H) (j : Idx Λ D), μ ≤ j.lev → sg i h • j = j := fun h j hj => sg_smul_of_le hj h
  have hai : ∀ j, j ≠ i → a⁻¹ j = 1 := fun j hj => by
    change (sg i α)⁻¹ j = 1
    rw [← map_inv]; exact sg_ne hj _
  have hainv : ∀ j : Idx Λ D, μ ≤ j.lev → a⁻¹ • j = j := fun j hj =>
    inv_smul_eq_iff.2 (hsm α j hj).symm
  have hgsm : ∀ j : Idx Λ D, j.lev = μ → g • j = w • j := fun j hj => by
    change (a⁻¹ * y * b) • j = _
    rw [mul_smul, mul_smul, hsm β j hj.ge, hysmul j hj.ge, hainv (w • j) hj.ge]
  have hglab : ∀ j, g j = a⁻¹ (y • b • j) * y (b • j) * b j := fun j => by
    change (a⁻¹ * y * b) j = _
    rw [NN.mul_apply, NN.mul_apply]
  have hg1 : ∀ j, j ≠ i → g j = y (b • j) := by
    intro j hj
    rw [hglab, show b j = 1 from sg_ne hj _, mul_one, hai, one_mul]
    intro h
    have hl : j.lev = μ := congrArg Idx.lev h
    rw [hsm β j hl.ge, hysmul j hl.ge] at h
    exact hj (smul_left_cancel w (h.trans hwi.symm))
  have hplev : (p β • i).lev = μ := by
    rw [hh_lev]; exact (hPM (hpP β)).1 μ le_rfl
  have hbp : b • p β • i = p β • i := hsm β _ hplev.ge
  have hgU : ∀ j, j ≠ i → j ≠ p β • i → g j ∈ D.U := by
    intro j hj hj'
    rw [hg1 j hj]
    refine hyU _ fun h => hj' ?_
    rw [← hbp] at h
    exact smul_left_cancel b h
  refine ⟨g, ⟨fun j hj => ?_, fun j hj => ?_⟩, ?_, p β, hpP β, ?_, hgU, ?_⟩
  · rw [hgsm j (hIμ j hj), hwI j hj]
  · exact hgU j (fun h => hj (h ▸ hiI)) fun h => hj (h ▸ hPI _ (hpP β))
  · have h1 := X.mul_mem (hpX α) (X.inv_mem (hpX β))
    have h2 : (SemidirectProduct.inl g : HH D τ) = (SemidirectProduct.inl a)⁻¹ * p α *
        SemidirectProduct.inl a * ((SemidirectProduct.inl b)⁻¹ * p β * SemidirectProduct.inl b)⁻¹ := by
      change SemidirectProduct.inl (a⁻¹ * y * b) = _
      rw [map_mul, map_mul, hy, map_inv]
      have h3 : (SemidirectProduct.inl e : HH D τ) =
          SemidirectProduct.inl a * (SemidirectProduct.inl b)⁻¹ := by
        rw [← map_inv, ← map_mul]
        congr 1
        change sg i (α * β⁻¹) = sg i α * (sg i β)⁻¹
        rw [map_mul, map_inv]
      rw [h3]
      simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [h2]; exact h1
  · refine ⟨y i, hyU i hpβi.symm, ?_⟩
    change g i = _
    have h1 : a⁻¹ i = α⁻¹ := by
      change (sg i α)⁻¹ i = _
      rw [← map_inv, sg_same]
    rw [hglab, hsm β i le_rfl, hysmul i le_rfl, hwi, h1, show b i = β from sg_same i β]
  · refine ⟨_, hα.2 (e • i) (by rw [NN.smul_lev]; exact le_rfl), _, hβ.2 (p β • i) hplev.le, ?_⟩
    change g (p β • i) = _
    rw [hg1 _ hpβi, hbp, hylab, inv_smul_smul, show e i = α * β⁻¹ from sg_same i _]
    simp only [mul_assoc]

end NonElementaryGroupWithoutUrs
