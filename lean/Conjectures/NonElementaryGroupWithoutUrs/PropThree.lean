import Conjectures.NonElementaryGroupWithoutUrs.Chabauty
import Conjectures.NonElementaryGroupWithoutUrs.Layer

/-!
# Proposition 3

Closed invariant sets of closed subgroups of `H' = N ⋊ Q` that do not contain the trivial subgroup.
-/

namespace NonElementaryGroupWithoutUrs

open Topology Set Filter SimpleElementaryGroupsRank
open AmenableNonElementaryGroup hiding map_mul
open SimpleElementaryGroupsRank.NN
open scoped Pointwise

universe u

variable {H : Type u} [Group H] {Λ : Type} [LinearOrder Λ] {D : Base H} {Q : Type} [Group Q]
  {τ : Q →* (Λ ≃o Λ)}

/-- The set `P` displaces the cone of `j`: `p Ω_j` is disjoint from `Ω_j` for all `p ∈ P`. -/
def Displ (P : Set (HH D τ)) (j : Idx Λ D) : Prop := ∀ p ∈ P, ∀ z ∈ j.cone, p • z ∉ j.cone

/-- The set `P` is a piece: it is compact and displaces a cone. -/
def Piece [TopologicalSpace H] [TopologicalSpace Q] [TDLCSC H] [D.CompactOpen] [Countable Λ]
    (P : Set (HH D τ)) : Prop := IsCompact P ∧ ∃ j, Displ P j

omit [Group Q] in
theorem cone_mono {j : Idx Λ D} {z : Om Λ D} (hz : z ∈ j.cone) {κ : Λ} (hκ : κ ≤ j.lev) :
    (Idx.mk' κ z).cone ⊆ j.cone := fun w hw => by
  have hw : Idx.mk' κ w = Idx.mk' κ z := hw
  have hz : Idx.mk' j.lev z = j := hz
  change Idx.mk' j.lev w = j
  rw [← hz]
  exact Idx.mk'_eq.2 fun k hk => Idx.mk'_eq.1 hw k (hκ.trans_lt hk)

theorem cone_zi_mono {κ l : Λ} (h : κ ≤ l) : (zi D κ).cone ⊆ (zi D l).cone :=
  cone_mono (zero_mem_cone l) h

/-- The groups `M_μ` increase if `μ` decreases. -/
theorem MM_anti {μ ν : Λ} (h : μ ≤ ν) : MM D τ ν ≤ MM D τ μ := fun _ hx =>
  ⟨fun κ hκ => hx.1 κ (hκ.trans h), fun j hj => hx.2 j (hj.trans h)⟩

variable [NoMinOrder Λ]

/-- Every element of `H'` lies in the group `M_μ` for some `μ`. -/
theorem exists_mem_MM (hτ : GoodShift τ) (x : HH D τ) : ∃ μ, x ∈ MM D τ μ := by
  obtain ⟨μ, hμ⟩ := hτ.low x.right
  obtain ⟨ν, hν⟩ : ∃ ν, ∀ j, x.left j ∉ D.U → ν < j.lev := by
    have : Nonempty Λ := ⟨μ⟩
    obtain ⟨ν₀, h⟩ := (x.left.2.image Idx.lev).bddBelow
    obtain ⟨ν, hν⟩ := exists_lt ν₀
    exact ⟨ν, fun j hj => hν.trans_le (h ⟨j, hj, rfl⟩)⟩
  refine ⟨min μ ν, fun κ hκ => hμ κ (hκ.trans (min_le_left _ _)), fun j hj => ?_⟩
  by_contra h
  have h1 := hν _ h
  rw [show (τ x.right • j).lev = τ x.right j.lev from rfl, hμ _ (hj.trans (min_le_left _ _))] at h1
  exact absurd (hj.trans (min_le_right _ _)) (not_le.2 h1)

variable [TopologicalSpace H] [TDLCSC H] [D.CompactOpen] [Countable Λ]
  [TopologicalSpace Q] [DiscreteTopology Q]

omit [NoMinOrder Λ] in
instance : T2Space (HH D τ) := (homeoProd _).isEmbedding.t2Space

/-- A compact subset of `H'` lies in `M_μ` for some `μ`. -/
theorem exists_subset_MM [Nonempty Λ] (hτ : GoodShift τ) {P : Set (HH D τ)} (hP : IsCompact P) :
    ∃ μ, P ⊆ MM D τ μ := by
  obtain ⟨μ, hμ⟩ := hP.elim_directed_cover (fun μ => (MM D τ μ : Set (HH D τ))) isOpen_MM
    (fun x _ => mem_iUnion.2 (exists_mem_MM hτ x)) fun μ ν =>
      ⟨min μ ν, MM_anti (min_le_left _ _), MM_anti (min_le_right _ _)⟩
  exact ⟨μ, hμ⟩

/-- **Step 1** of the proof of Proposition 3: a compact set that does not contain 1 is a finite union of
pieces. -/
theorem exists_pieces (hτ : GoodShift τ) {P : Set (HH D τ)} (hP : IsCompact P) (h1 : 1 ∉ P) :
    ∃ (n : ℕ) (R : Fin n → Set (HH D τ)), (∀ r, Piece (R r)) ∧ P ⊆ ⋃ r, R r := by
  have hf := faithful_hh (D := D) hτ.injective
  have key : ∀ p ∈ P, ∃ j : Idx Λ D, p • j ≠ j ∧ (p • j).lev = j.lev := by
    intro p hp
    obtain ⟨z, hz⟩ : ∃ z : Om Λ D, p • z ≠ z := by
      by_contra h
      push Not at h
      exact h1 (by rw [← hf.eq_of_smul_eq_smul (m₁ := p) (m₂ := 1) (fun z => by rw [h z, one_smul])]
                   exact hp)
    obtain ⟨k, hk⟩ : ∃ k, (p • z) k ≠ z k := by
      by_contra h
      push Not at h
      exact hz (Om.ext h)
    obtain ⟨μ, hμ⟩ := hτ.low p.right
    obtain ⟨ν, hν⟩ := exists_lt (min μ k)
    have h2 : τ p.right ν = ν := hμ ν (hν.le.trans (min_le_left _ _))
    refine ⟨Idx.mk' ν z, fun h => ?_, by rw [hh_lev]; exact h2⟩
    rw [hh_mk', h2] at h
    exact hk (Idx.mk'_eq.1 h k (hν.trans_le (min_le_right _ _)))
  have : Nonempty (Idx Λ D) := ⟨Idx.mk' (hτ.low 1).choose 0⟩
  choose! j hj hjl using key
  obtain ⟨F, hF, hPF⟩ := hP.elim_nhds_subcover (fun p => {x : HH D τ | x • j p = p • j p})
    fun p _ => (hh_isOpen_smul _ _).mem_nhds rfl
  let e := F.equivFin.symm
  refine ⟨F.card, fun r => P ∩ {x | x • j (e r) = (e r).1 • j (e r)}, fun r => ⟨?_, j (e r), ?_⟩, ?_⟩
  · refine hP.inter_right ?_
    have : {x : HH D τ | x • j (e r) = (e r).1 • j (e r)}ᶜ =
        ⋃ i ∈ {i | i ≠ (e r).1 • j (e r)}, {x : HH D τ | x • j (e r) = i} := by
      ext x; simp
    rw [← isOpen_compl_iff, this]
    exact isOpen_biUnion fun i _ => hh_isOpen_smul _ i
  · rintro p ⟨-, hp⟩ z hz hz'
    have hp : p • j (e r) = (e r).1 • j (e r) := hp
    have h2 := (hh_smul_mem_cone p _ z).2 hz
    have hF' := hF _ (e r).2
    rw [hp] at h2
    exact disjoint_left.1 (Idx.disjoint_cone (hj _ hF') (hjl _ hF')) h2 hz'
  · intro p hp
    obtain ⟨q, hq, h⟩ := mem_iUnion₂.1 (hPF hp)
    refine mem_iUnion.2 ⟨e.symm ⟨q, hq⟩, hp, ?_⟩
    simpa using h

/-- **Steps 1 and 2** of the proof of Proposition 3, with the normalisation of the cone. -/
theorem exists_displacing (hτ : GoodShift τ) {𝒳 : Set (ClosedSubgroup (HH D τ))}
    (hne : 𝒳.Nonempty) (hcl : IsClosed 𝒳) (hinv : Invt 𝒳) (h1 : botC (HH D τ) ∉ 𝒳) :
    ∃ X ∈ 𝒳, ∃ (P : Set (HH D τ)) (l : Λ), IsCompact P ∧ Displ P (zi D l) ∧
      ∀ γ : HH D τ, (∀ z ∉ (zi D l).cone, γ • z = z) → ∃ x ∈ X, γ * x * γ⁻¹ ∈ P := by
  have hcj : ∀ g : HH D τ, Continuous fun x : HH D τ => g * x * g⁻¹ := fun g => by fun_prop
  let Good : ℕ → Prop := fun n => ∃ R : Fin n → Set (HH D τ), (∀ r, Piece (R r)) ∧
    ∀ X ∈ 𝒳, ∃ r, ∃ x ∈ X, x ∈ R r
  have hex : ∃ n, Good n := by
    obtain ⟨P, hP, h1P, hPX⟩ := exists_compact_meet hcl h1
    obtain ⟨n, R, hR, hPR⟩ := exists_pieces hτ hP h1P
    refine ⟨n, R, hR, fun X hX => ?_⟩
    obtain ⟨x, hx, hxP⟩ := hPX X hX
    obtain ⟨r, hr⟩ := mem_iUnion.1 (hPR hxP)
    exact ⟨r, x, hx, hr⟩
  classical
  obtain ⟨n, ⟨R, hR, hRX⟩, hmin⟩ : ∃ n, Good n ∧ ∀ m < n, ¬ Good m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  cases n with
  | zero => obtain ⟨X, hX⟩ := hne; obtain ⟨r, -⟩ := hRX X hX; exact r.elim0
  | succ n =>
  choose hRc j hj using hR
  -- disjoint cones
  obtain ⟨k₀, k, hk₀d, hkd, hdis⟩ : ∃ (k₀ : Idx Λ D) (k : Fin n → Idx Λ D),
      Displ (R 0) k₀ ∧ (∀ r, Displ (R r.succ) (k r)) ∧ ∀ r, Disjoint k₀.cone (k r).cone := by
    let z₀ : Om Λ D := (j 0).s
    have hz₀ : z₀ ∈ (j 0).cone := Idx.mk'_self _
    have h2 : ∀ r : Fin n, ∃ z ∈ (j r.succ).cone, ∃ l, z₀ l ≠ z l := by
      intro r
      let i := j r.succ
      obtain ⟨c, hc⟩ := exists_ne (z₀ i.lev)
      refine ⟨Om.upd i.s i.lev c, ?_, i.lev, by rw [Om.upd_same]; exact hc.symm⟩
      change Idx.mk' i.lev _ = i
      conv_rhs => rw [← Idx.mk'_self i]
      exact Idx.mk'_eq.2 fun k hk => Om.upd_ne _ hk.ne' _
    choose z hz l hl using h2
    obtain ⟨κ, hκ0, hκ⟩ : ∃ κ, κ ≤ (j 0).lev ∧ ∀ r, κ ≤ (j r.succ).lev ∧ κ < l r := by
      obtain ⟨κ₀, h⟩ : ∃ κ₀, ∀ r, κ₀ ≤ min (j r.succ).lev (l r) ∧ κ₀ ≤ (j 0).lev := by
        have : Nonempty Λ := ⟨(j 0).lev⟩
        obtain ⟨b, hb⟩ := (finite_range fun r : Fin n =>
          min (min (j r.succ).lev (l r)) (j 0).lev).bddBelow
        exact ⟨b, fun r => le_min_iff.1 (hb ⟨r, rfl⟩)⟩
      obtain ⟨κ, h'⟩ := exists_lt (min κ₀ (j 0).lev)
      exact ⟨κ, h'.le.trans (min_le_right _ _), fun r => ⟨h'.le.trans ((min_le_left _ _).trans
        ((h r).1.trans (min_le_left _ _))), h'.trans_le ((min_le_left _ _).trans
        ((h r).1.trans (min_le_right _ _)))⟩⟩
    refine ⟨Idx.mk' κ z₀, fun r => Idx.mk' κ (z r),
      fun p hp w hw hw' => hj 0 p hp w (cone_mono hz₀ hκ0 hw) (cone_mono hz₀ hκ0 hw'),
      fun r p hp w hw hw' => hj r.succ p hp w (cone_mono (hz r) (hκ r).1 hw)
        (cone_mono (hz r) (hκ r).1 hw'),
      fun r => Idx.disjoint_cone (fun h => hl r (Idx.mk'_eq.1 h _ (hκ r).2)) rfl⟩
  -- one subgroup `X` for all `γ`
  let Γ : Set (HH D τ) := {γ | ∀ z ∉ k₀.cone, γ • z = z}
  have hΓk : ∀ γ ∈ Γ, ∀ r, ∀ z ∈ (k r).cone, γ • z = z := fun γ hγ r z hz =>
    hγ z (disjoint_right.1 (hdis r) hz)
  obtain ⟨X, hX, hXΓ⟩ : ∃ X ∈ 𝒳, ∀ γ ∈ Γ, ∃ x ∈ X, γ * x * γ⁻¹ ∈ R 0 := by
    let F : Γ → Set (ClosedSubgroup (HH D τ)) := fun γ =>
      {X | ∃ x ∈ X, x ∈ (fun x => γ.1⁻¹ * x * γ.1⁻¹⁻¹) '' R 0}
    have hF : ∀ γ, IsClosed (F γ) := fun γ => isClosed_meet ((hRc 0).image (hcj _))
    obtain ⟨X, hX, hXF⟩ : (𝒳 ∩ ⋂ γ, F γ).Nonempty := by
      refine hcl.isCompact.inter_iInter_nonempty F hF fun O => ?_
      by_contra hcon
      refine hmin n (Nat.lt_succ_self n)
        ⟨fun r => ⋃ γ ∈ O, (fun x => γ.1⁻¹ * x * γ.1⁻¹⁻¹) '' R r.succ, fun r => ⟨?_, k r, ?_⟩,
          fun X hX => ?_⟩
      · exact O.isCompact_biUnion fun γ _ => (hRc r.succ).image (hcj _)
      · rintro p hp w hw hw'
        obtain ⟨γ, -, q, hq, rfl⟩ := mem_iUnion₂.1 hp
        simp only [inv_inv, mul_smul] at hw'
        rw [hΓk _ γ.2 r w hw] at hw'
        have h2 := hΓk _ γ.2 r _ hw'
        rw [smul_inv_smul] at h2
        rw [← h2] at hw'
        exact hkd r q hq w hw hw'
      · have h2 : ∃ γ ∈ O, X ∉ F γ := by
          by_contra h
          push Not at h
          exact hcon ⟨X, hX, mem_iInter₂.2 h⟩
        obtain ⟨γ, hγ, hXγ⟩ := h2
        obtain ⟨r, x, hx, hxr⟩ := hRX _ (hinv γ.1 X hX)
        have h3 : (fun x => γ.1⁻¹ * x * γ.1⁻¹⁻¹) x ∈ X := by
          change γ.1⁻¹ * x * γ.1⁻¹⁻¹ ∈ X
          rw [inv_inv]; exact hx
        cases r using Fin.cases with
        | zero => exact absurd ⟨_, h3, x, hxr, rfl⟩ hXγ
        | succ r => exact ⟨r, _, h3, mem_iUnion₂.2 ⟨γ, hγ, x, hxr, rfl⟩⟩
    refine ⟨X, hX, fun γ hγ => ?_⟩
    obtain ⟨_, hx, y, hy, rfl⟩ := mem_iInter.1 hXF ⟨γ, hγ⟩
    refine ⟨_, hx, ?_⟩
    simpa [mul_assoc] using hy
  -- the normalisation
  obtain ⟨g, hg, -⟩ := exists_smul_idx (i := k₀) (j := zi D k₀.lev) rfl
  let g' : HH D τ := SemidirectProduct.inl g
  have hg' : g' • k₀ = zi D k₀.lev := by rw [inl_smul_idx, hg]
  refine ⟨conjC g' X, hinv g' X hX, (fun x => g' * x * g'⁻¹) '' R 0, k₀.lev,
    (hRc 0).image (hcj _), ?_, fun γ hγ => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ z hz hz'
    rw [← hg'] at hz hz'
    have h2 : z = g' • g'⁻¹ • z := (smul_inv_smul _ _).symm
    rw [h2, hh_smul_mem_cone] at hz
    simp only [mul_smul] at hz'
    rw [hh_smul_mem_cone] at hz'
    exact hk₀d p hp _ hz hz'
  · obtain ⟨x, hx, hxR⟩ := hXΓ (g'⁻¹ * γ * g') fun z hz => by
      rw [mul_smul, mul_smul, hγ, inv_smul_smul]
      rwa [← hg', hh_smul_mem_cone]
    refine ⟨g' * x * g'⁻¹, conj_mem_conjC g' hx, _, hxR, ?_⟩
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]

/-- **Proposition 3.** Let `H` have property (F) and the structure (6), and let `𝒳` be a nonempty closed
invariant set of closed subgroups of `H'` that does not contain the trivial subgroup.  Then for every level
`l` there is `X ∈ 𝒳` with `π_i(X ∩ L_i) = H` for `i = (l, 0)`. -/
theorem proposition_3 [DenselyOrdered Λ] {M QA : Subgroup H} (hF : PropF H) (hL : Layer D M QA)
    (hτ : GoodShift τ) {𝒳 : Set (ClosedSubgroup (HH D τ))} (hne : 𝒳.Nonempty) (hcl : IsClosed 𝒳)
    (hinv : Invt 𝒳) (h1 : botC (HH D τ) ∉ 𝒳) (l : Λ) :
    ∃ X ∈ 𝒳, ∀ a : H, ∃ g ∈ LL D l, SemidirectProduct.inl g ∈ X ∧ g (zi D l) = a := by
  obtain ⟨X, hX, P, l₀, hP, hPd, hXP⟩ := exists_displacing hτ hne hcl hinv h1
  -- it is enough to consider one level
  suffices h : ∃ μ, ∀ a : H, ∃ g ∈ LL D μ, SemidirectProduct.inl g ∈ X ∧ g (zi D μ) = a by
    obtain ⟨μ, h⟩ := h
    obtain ⟨q, hq, -⟩ := hτ.move μ l ∅ finite_empty (by simp)
    have h2 : τ q • zi D μ = zi D l := by
      change τ q • Idx.mk' μ 0 = Idx.mk' l 0
      rw [sh_mk', hq]
      exact Idx.mk'_eq.2 fun _ _ => rfl
    refine ⟨conjC (SemidirectProduct.inr q) X, hinv _ X hX, fun a => ?_⟩
    obtain ⟨g, hg, hgX, hga⟩ := h a
    refine ⟨shN (τ q) g, fun j hj => ?_, ?_, ?_⟩
    · rw [shN_apply]
      exact hg _ fun h' => hj (by rw [← h2, ← h', smul_inv_smul])
    · have h3 := conj_mem_conjC (SemidirectProduct.inr q) hgX
      rwa [inr_inl, mul_inv_cancel_right] at h3
    · rw [shN_apply, ← h2, inv_smul_smul, hga]
  have hP' : ∃ μ < l₀, P ⊆ MM D τ μ := by
    have : Nonempty Λ := ⟨l₀⟩
    obtain ⟨μ, hμ⟩ := exists_subset_MM hτ hP
    obtain ⟨ν, hν⟩ := exists_lt (min μ l₀)
    exact ⟨ν, hν.trans_le (min_le_right _ _), hμ.trans (MM_anti (hν.le.trans (min_le_left _ _)))⟩
  obtain ⟨μ, hμ, hPM⟩ := hP'
  let i := zi D μ
  have hil : i.cone ⊆ (zi D l₀).cone := cone_zi_mono hμ.le
  have hPi : ∀ p ∈ P, p • i ≠ i := fun p hp h => by
    have h2 := (hh_smul_mem_cone p i 0).2 (zero_mem_cone μ)
    rw [h] at h2
    exact hPd p hp 0 (zero_mem_cone _) (hil h2)
  -- the element `g₀`
  obtain ⟨c, hc⟩ := exists_ne D.o
  obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq H D.o c
  have hval : ∀ κ, μ < κ → ∀ m, μ < m → (sg (zi D κ) h • i).s m = if m = κ then h • D.o else D.o := by
    intro κ hκ m hm
    change (sg (zi D κ) h • Idx.mk' μ 0).s m = _
    rw [smul_mk']
    change Om.res μ _ m = _
    rw [Om.res_of_lt hm]
    split_ifs with hmκ
    · rw [hmκ]
      exact sg_smul_apply (zero_mem_cone κ) h
    · rw [NN.smul_apply, sg_ne (Idx.ne_of_lev hmκ), one_smul]; rfl
  obtain ⟨κ, ⟨hμκ, hκl⟩, hκ⟩ : ∃ κ ∈ Ioo μ l₀, ∀ p ∈ P, ∀ p' ∈ P, p • sg (zi D κ) h • i ≠ p' • i := by
    have hfin := finite_smul_of_isCompact ((hP.inv).mul hP) i
    by_contra hcon
    push Not at hcon
    have h2 : MapsTo (fun κ => sg (zi D κ) h • i) (Ioo μ l₀) ((fun x : HH D τ => x • i) '' (P⁻¹ * P)) := by
      intro κ hκ
      obtain ⟨p, hp, p', hp', h3⟩ := hcon κ hκ
      refine ⟨p⁻¹ * p', mul_mem_mul (inv_mem_inv.2 hp) hp', ?_⟩
      change (p⁻¹ * p') • i = _
      rw [mul_smul, ← h3, inv_smul_smul]
    have h3 : InjOn (fun κ => sg (zi D κ) h • i) (Ioo μ l₀) := by
      intro κ hκ κ' hκ' h3
      have h4 := congrArg (fun j => j.s κ) h3
      simp only [hval κ hκ.1 κ hκ.1, hval κ' hκ'.1 κ hκ.1, ite_true] at h4
      by_contra h5
      rw [ite_eq_right h5] at h4
      exact hc h4
    exact (Ioo_infinite hμ) (Set.Finite.of_injOn h2 h3 hfin)
  let g₀ : HH D τ := SemidirectProduct.inl (sg (zi D κ) h)
  let i' := g₀ • i
  have hi' : i' = sg (zi D κ) h • i := inl_smul_idx _ _
  have hg₀ : ∀ z ∉ (zi D κ).cone, g₀ • z = z := fun z hz => by
    rw [inl_smul]; exact sg_smul_of_notMem hz h
  have hκc : (zi D κ).cone ⊆ (zi D l₀).cone := cone_zi_mono hκl.le
  have hg₀0 : g₀ • (0 : Om Λ D) ∈ (zi D l₀).cone := by
    by_contra h2
    have h3 := hg₀ _ fun h => h2 (hκc h)
    rw [smul_left_cancel_iff] at h3
    rw [h3] at h2
    exact h2 (zero_mem_cone _)
  have hg₀i : g₀ • (0 : Om Λ D) ∈ i'.cone := (hh_smul_mem_cone g₀ i 0).2 (zero_mem_cone μ)
  have hi'l : i'.lev = μ := by rw [hi', NN.smul_lev]; rfl
  have hi'c : i'.cone ⊆ (zi D l₀).cone := by
    have h2 := cone_mono hg₀0 (κ := μ) hμ.le
    have h3 : Idx.mk' i'.lev (g₀ • (0 : Om Λ D)) = i' := hg₀i
    rw [hi'l] at h3
    rwa [h3] at h2
  have hg₀M : g₀ ∈ MM D τ μ := ⟨fun _ _ => by simp [g₀], fun j hj => by
    rw [lab_inl, sg_ne (Idx.ne_of_lev (hj.trans_lt hμκ).ne)]; exact D.U.one_mem⟩
  -- `g₀` fixes the indices `p i'`
  have hfix : ∀ p ∈ P, g₀⁻¹ • p • i' = p • i' := by
    intro p hp
    have h2 : (p • i') = Idx.mk' μ (p • g₀ • (0 : Om Λ D)) := by
      have h3 := (hh_smul_mem_cone p i' _).2 hg₀i
      have h4 : (p • i').lev = μ := by rw [hh_lev, hi'l]; exact (hPM hp).1 μ le_rfl
      rw [← show Idx.mk' (p • i').lev _ = p • i' from h3, h4]
    rw [inv_smul_eq_iff, h2, hh_mk', hg₀ _ fun h3 => hPd p hp _ hg₀0 (hκc h3), hg₀M.1 μ le_rfl]
  let P₂ : Set (HH D τ) := (fun x => g₀⁻¹ * x * g₀) '' P
  have hP₂ : IsCompact P₂ := hP.image (by fun_prop)
  have hP₂M : P₂ ⊆ MM D τ μ := by
    rintro _ ⟨p, hp, rfl⟩
    exact mul_mem (mul_mem (inv_mem hg₀M) (hPM hp)) hg₀M
  have hP₂s : ∀ p ∈ P, (g₀⁻¹ * p * g₀) • i = p • i' := fun p hp => by
    rw [mul_smul, mul_smul]; exact hfix p hp
  have hP₂i : ∀ p ∈ P₂, p • i ≠ i := by
    rintro _ ⟨p, hp, rfl⟩ h2
    change (g₀⁻¹ * p * g₀) • i = i at h2
    have h3 : p • i' = i' := by
      rw [mul_smul, mul_smul, inv_smul_eq_iff] at h2
      exact h2
    have h4 := (hh_smul_mem_cone p i' _).2 hg₀i
    rw [h3] at h4
    exact hPd p hp _ hg₀0 (hi'c h4)
  -- the finite sets of indices
  let I₁ : Set (Idx Λ D) := (fun x => x • i) '' P
  let I₂ : Set (Idx Λ D) := (fun x => x • i) '' P₂
  let I : Set (Idx Λ D) := insert i (I₁ ∪ I₂)
  have hdis : Disjoint I₁ I₂ := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨_, ⟨p', hp', rfl⟩, h2⟩
    change (g₀⁻¹ * p' * g₀) • i = p • i at h2
    rw [hP₂s p' hp', hi'] at h2
    exact hκ p' hp' p hp h2
  have hI : I.Finite := ((finite_smul_of_isCompact hP i).union (finite_smul_of_isCompact hP₂ i)).insert i
  have hIμ : ∀ j ∈ I, j.lev = μ := by
    rintro j (rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · rfl
    · exact (hPM hp).1 μ le_rfl
    · exact (hP₂M hp).1 μ le_rfl
  have hsgΓ : ∀ α, ∀ z ∉ (zi D l₀).cone, (SemidirectProduct.inl (sg i α) : HH D τ) • z = z :=
    fun α z hz => by rw [inl_smul]; exact sg_smul_of_notMem (fun h => hz (hil h)) α
  have quots : ∀ R : Set (HH D τ), IsCompact R → R ⊆ MM D τ μ → (∀ p ∈ R, p • i ≠ i) →
      (∀ p ∈ R, p • i ∈ I) → (∀ α, ∃ x ∈ X, (SemidirectProduct.inl (sg i α) : HH D τ) * x *
        (SemidirectProduct.inl (sg i α))⁻¹ ∈ R) → Quots I ((fun x => x • i) '' R) μ X.toSubgroup := by
    intro R hR hRM hRi hRI hRX
    obtain ⟨O, f, hf, h2⟩ := exists_quotients hR hRM hRi hI hIμ (mem_insert i _) hRI (X := X.toSubgroup)
      fun α => by
        obtain ⟨x, hx, hxR⟩ := hRX α
        refine ⟨_, hxR, ?_⟩
        change (SemidirectProduct.inl (sg i α) : HH D τ)⁻¹ * _ * SemidirectProduct.inl (sg i α) ∈ X
        rwa [← mul_assoc, inv_mul_cancel_right, inv_mul_cancel_left]
    refine ⟨O, f, hf, fun α β hαβ => ?_⟩
    obtain ⟨g, hg, hgX, p, hp, h3, h4, h5⟩ := h2 α β hαβ
    exact ⟨g, hg, hgX, _, ⟨p, hp, rfl⟩, h3, h4, h5⟩
  refine ⟨μ, fun a => forall_exists_label hF hL hI hIμ (mem_insert i _) hdis (X := X.toSubgroup)
    X.isClosed' (quots P hP hPM hPi (fun p hp => .inr (.inl ⟨p, hp, rfl⟩)) fun α => hXP _ (hsgΓ α))
    (quots P₂ hP₂ hP₂M hP₂i (fun p hp => .inr (.inr ⟨p, hp, rfl⟩)) fun α => ?_) a⟩
  obtain ⟨x, hx, hxP⟩ := hXP (g₀ * SemidirectProduct.inl (sg i α)) fun z hz => by
    rw [mul_smul, hsgΓ α z hz, hg₀ z fun h => hz (hκc h)]
  exact ⟨x, hx, _, hxP, by simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_mul_cancel,
    mul_one]⟩

end NonElementaryGroupWithoutUrs
