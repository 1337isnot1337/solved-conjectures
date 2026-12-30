import Conjectures.PeriodicDecompositionAbelianGroups.PadicCase

/-!
# The conditions of Theorem 2, and Lemma 6

`CondA`, `CondB` and `CondC` are the conditions (a), (b) and (c) of Theorem 2. If all three fail, the
group contains a closed subgroup of one of two special kinds that is not open (`lemma6`).
-/

open Filter Topology Set Pointwise

namespace PeriodicDecompositionAbelianGroups

universe u

section Conditions

/-- `A` has an open subgroup that is isomorphic to `B` as a topological group. -/
def HasOpenCopy (B : Type*) [AddCommGroup B] [TopologicalSpace B] (A : Type u) [AddCommGroup A]
    [TopologicalSpace A] : Prop :=
  ∃ U : AddSubgroup A, IsOpen (U : Set A) ∧ Nonempty (U ≃ₜ+ B)

/-- Condition (a): each element of `A` is compact, that is, it generates a subgroup with compact
closure. -/
def CondA (A : Type u) [AddCommGroup A] [TopologicalSpace A] : Prop :=
  ∀ a : A, IsCompact (closure (AddSubgroup.zmultiples a : Set A))

/-- Condition (b): `A` has an open subgroup that is a compact torsion group. -/
def CondB (A : Type u) [AddCommGroup A] [TopologicalSpace A] : Prop :=
  ∃ U : AddSubgroup A, IsOpen (U : Set A) ∧ IsCompact (U : Set A) ∧ ∀ x ∈ U, IsOfFinAddOrder x

/-- Condition (c): `A` has an open subgroup isomorphic to `ℝ`, to `𝕋 = ℝ / ℤ` or to the group of
`p`-adic integers for a prime `p`. -/
def CondC (A : Type u) [AddCommGroup A] [TopologicalSpace A] : Prop :=
  HasOpenCopy ℝ A ∨ HasOpenCopy UnitAddCircle A ∨
    ∃ (p : ℕ) (_ : Fact p.Prime), HasOpenCopy ℤ_[p] A

end Conditions

variable {A : Type u} [AddCommGroup A] [TopologicalSpace A]

lemma hasOpenCopy_iff {B : Type*} [AddCommGroup B] [TopologicalSpace B] :
    HasOpenCopy B A ↔ ∃ φ : B →+ A, IsOpenEmbedding φ := by
  constructor
  · rintro ⟨U, hU, ⟨e⟩⟩
    exact ⟨U.subtype.comp (e.symm : B →+ U),
      hU.isOpenEmbedding_subtypeVal.comp e.symm.toHomeomorph.isOpenEmbedding⟩
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.range, hφ.isOpen_range, ⟨ContinuousAddEquiv.symm
      { AddMonoidHom.ofInjective hφ.injective with
        continuous_toFun := hφ.continuous.subtype_mk _
        continuous_invFun := ?_ }⟩⟩
    refine hφ.isEmbedding.continuous_iff.2 ?_
    have : φ ∘ (AddMonoidHom.ofInjective hφ.injective).symm = Subtype.val := by
      funext x
      exact congrArg Subtype.val ((AddMonoidHom.ofInjective hφ.injective).apply_symm_apply x)
    show Continuous (φ ∘ (AddMonoidHom.ofInjective hφ.injective).symm)
    rw [this]; exact continuous_subtype_val

variable [IsTopologicalAddGroup A]

lemma condA_iff : CondA A ↔ ∀ a : A, CompactElt a := Iff.rfl

variable [T2Space A]

omit [T2Space A] in
/-- An isolated element has no nonzero multiple in a compact subgroup. -/
lemma Isolated.eq_zero_of_mem {d : A} (hd : Isolated d) {K : AddSubgroup A}
    (hK : IsCompact (K : Set A)) {n : ℤ} (hn : n • d ∈ K) : n = 0 := by
  by_contra hne
  have hfin := hd.isoHom.finite_preimage hK
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℤ => k * n)
    (mul_left_injective₀ hne) (fun k => ?_) hfin
  show (k * n) • d ∈ K
  rw [mul_smul]; exact zsmul_mem hn k

/-- The sum of a discrete cyclic group and a compact group is closed. -/
lemma Isolated.isClosed_sup {d : A} (hd : Isolated d) {K : AddSubgroup A}
    (hK : IsCompact (K : Set A)) : IsClosed ((AddSubgroup.zmultiples d ⊔ K : AddSubgroup A) : Set A) := by
  have h1 : ((AddSubgroup.zmultiples d ⊔ K : AddSubgroup A) : Set A) =
      (AddSubgroup.zmultiples d : Set A) + K := by
    ext x; simp only [SetLike.mem_coe, AddSubgroup.mem_sup, Set.mem_add]
  rw [h1]
  exact IsClosed.add_right_of_isCompact hd.isoHom.isClosed hK

omit [T2Space A] in
/-- Transfer of `InfOpen` to a compact subgroup. -/
lemma infOpen_of {K : AddSubgroup A}
    (h : ∀ c ∈ K, ¬ IsOfFinAddOrder c →
      IsOpen ((AddSubgroup.zmultiples c).topologicalClosure : Set A)) : InfOpen K := by
  intro c hc
  have h1 := h c c.2 (by
    rwa [← AddSubgroup.coe_subtype, Subtype.val_injective.isOfFinAddOrder_iff (f := K.subtype)])
  have h2 : ((AddSubgroup.zmultiples c).topologicalClosure : Set K) =
      Subtype.val ⁻¹' ((AddSubgroup.zmultiples (c : A)).topologicalClosure : Set A) := by
    rw [AddSubgroup.topologicalClosure_coe, AddSubgroup.topologicalClosure_coe,
      IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    congr 2
    ext x
    simp only [mem_image, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨k • c, ⟨k, rfl⟩, rfl⟩
  rw [h2]; exact h1.preimage continuous_subtype_val

variable [LocallyCompactSpace A]

/-- **Lemma 6.** If (a), (b) and (c) all fail, then `A` has a closed subgroup `H` that is not open of
one of two kinds. In case (R) it is the image of a closed embedding of the real line. In case (Z) it
is `ℤ d + C`, where `d` generates an infinite discrete group and `C` is the compact closure of `ℤ c`
for an element `c` of infinite order. -/
theorem lemma6 (ha : ¬ CondA A) (hb : ¬ CondB A) (hc : ¬ CondC A) :
    (∃ φ : ℝ →+ A, IsClosedEmbedding φ ∧ ¬ IsOpen (range φ)) ∨
    ∃ d c : A, Isolated d ∧ CompactElt c ∧ ¬ IsOfFinAddOrder c ∧
      ¬ IsOpen ((AddSubgroup.zmultiples d ⊔ (AddSubgroup.zmultiples c).topologicalClosure :
        AddSubgroup A) : Set A) := by
  classical
  simp only [CondC, hasOpenCopy_iff] at hc
  push Not at hc
  obtain ⟨hcR, hcT, hcP⟩ := hc
  rcases compact_open_or_real (A := A) with ⟨K, hKo, hKc⟩ | ⟨P, χ, hPcl, hχ, hs, hR⟩
  · right
    have hcl : ∀ c ∈ K, (AddSubgroup.zmultiples c).topologicalClosure ≤ K := fun c hc =>
      AddSubgroup.topologicalClosure_minimal _ (by simpa using hc) hKc.isClosed
    have hcomp : ∀ c ∈ K, CompactElt c := fun c hc =>
      hKc.of_isClosed_subset (AddSubgroup.isClosed_topologicalClosure _) (hcl c hc)
    rw [condA_iff] at ha
    push Not at ha
    obtain ⟨d, hd⟩ := ha
    replace hd := (compactElt_or_isolated d).resolve_left hd
    by_cases hex : ∃ c ∈ K, ¬ IsOfFinAddOrder c ∧
        ¬ IsOpen ((AddSubgroup.zmultiples c).topologicalClosure : Set A)
    · obtain ⟨c, hcK, hci, hco⟩ := hex
      refine ⟨d, c, hd, hcomp c hcK, hci, fun ho => hco ?_⟩
      refine AddSubgroup.isOpen_of_mem_nhds _ (g := 0) ?_
      filter_upwards [ho.mem_nhds (zero_mem _), hKo.mem_nhds (zero_mem _)] with x hx hxK
      obtain ⟨_, ⟨n, rfl⟩, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hx
      have h1 : n • d ∈ K := by simpa using sub_mem hxK (hcl c hcK hz)
      rw [show (n • d + z) = z by rw [hd.eq_zero_of_mem hKc h1, zero_smul, zero_add]]
      exact hz
    · exfalso
      push Not at hex
      obtain ⟨c₀, hc₀K, hc₀⟩ : ∃ c ∈ K, ¬ IsOfFinAddOrder c := by
        by_contra hcon
        push Not at hcon
        exact hb ⟨K, hKo, hKc, hcon⟩
      have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
      have hK : InfOpen K := infOpen_of hex
      have hval := hKo.isOpenEmbedding_subtypeVal
      by_cases hsurj : ∃ γ : K →ₜ+ UnitAddCircle, Function.Surjective γ
      · obtain ⟨γ, hγ⟩ := hsurj
        obtain ⟨φ, hφ⟩ := circle_case hK γ hγ
        exact hcT (K.subtype.comp φ) (hval.comp hφ)
      · push Not at hsurj
        have hc₀' : ¬ IsOfFinAddOrder (⟨c₀, hc₀K⟩ : K) := by
          rwa [← Subtype.val_injective.isOfFinAddOrder_iff (f := K.subtype)]
        obtain ⟨p, hp, φ, hφ⟩ := padic_case hK (fun γ => char_finite γ (hsurj γ)) hc₀'
        exact hcP p hp (K.subtype.comp φ) (hval.comp hφ)
  · have hPv := hPcl.isClosedEmbedding_subtypeVal
    have hker : IsCompact (χ.ker : Set P) := by
      have : (χ.ker : Set P) = {x | |χ x| ≤ 0} := by
        ext x; exact (abs_nonpos_iff (a := χ x)).symm
      rw [this]; exact hR 0
    by_cases htor : ∀ x ∈ χ.ker, IsOfFinAddOrder x
    · left
      have : CompactSpace χ.ker := isCompact_iff_compactSpace.1 hker
      obtain ⟨N, hN, hNk⟩ := exists_exponent (A := χ.ker) fun x => by
        rw [← Subtype.val_injective.isOfFinAddOrder_iff (f := χ.ker.subtype)]
        exact htor x x.2
      obtain ⟨φ, hφ, hφχ⟩ := exists_section (isQuotientMap_real hχ hs hR) (N := N)
        fun x hx => congrArg Subtype.val (hNk ⟨x, hx⟩)
      have hχφ : ∀ t, χ (φ t) = N * t := fun t => by
        obtain ⟨x, rfl⟩ := hs t
        rw [hφχ, map_nsmul, nsmul_eq_mul]
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have hemb : IsClosedEmbedding φ := by
        refine ⟨IsEmbedding.of_comp hφ hχ ?_, ?_⟩
        · rw [show χ ∘ φ = fun t => (N : ℝ) * t from funext hχφ]
          exact (Homeomorph.mulLeft₀ (N : ℝ) hN0).isEmbedding
        · have : range φ = {x | φ (χ x / N) = x} := by
            ext x
            constructor
            · rintro ⟨t, rfl⟩
              show φ (χ (φ t) / N) = φ t
              rw [hχφ, mul_div_cancel_left₀ _ hN0]
            · intro hx; exact ⟨_, hx⟩
          rw [this]
          exact isClosed_eq (hφ.comp (hχ.div_const _)) continuous_id
      have hemb' : IsClosedEmbedding (P.subtype.comp φ) := hPv.comp hemb
      exact ⟨_, hemb', fun ho => hcR _ ⟨hemb'.isEmbedding, ho⟩⟩
    · right
      push Not at htor
      obtain ⟨c, hcK, hci⟩ := htor
      obtain ⟨d, hd⟩ := hs 1
      let K : AddSubgroup A := χ.ker.map P.subtype
      have hKc : IsCompact (K : Set A) := by
        rw [AddSubgroup.coe_map]; exact hker.image continuous_subtype_val
      have hcl : (AddSubgroup.zmultiples (c : A)).topologicalClosure ≤ K :=
        AddSubgroup.topologicalClosure_minimal _
          (AddSubgroup.zmultiples_le_of_mem ⟨c, hcK, rfl⟩) hKc.isClosed
      have hdi : Isolated (d : A) := by
        refine (compactElt_or_isolated _).resolve_left fun hdc => ?_
        have h1 : IsCompact (Subtype.val ⁻¹' ((AddSubgroup.zmultiples (d : A)).topologicalClosure :
          Set A) : Set P) := hPv.isCompact_preimage hdc
        obtain ⟨R, hR'⟩ := (h1.image hχ).isBounded.exists_norm_le
        obtain ⟨n, hn⟩ := exists_nat_gt R
        have h2 := hR' _ ⟨n • d, AddSubgroup.le_topologicalClosure _
          (nsmul_mem (AddSubgroup.mem_zmultiples (d : A)) n), rfl⟩
        rw [map_nsmul, hd, nsmul_eq_mul, mul_one, Real.norm_natCast] at h2
        linarith
      refine ⟨d, c, hdi, hKc.of_isClosed_subset (AddSubgroup.isClosed_topologicalClosure _) hcl, ?_,
        fun ho => ?_⟩
      · rwa [← AddSubgroup.coe_subtype, Subtype.val_injective.isOfFinAddOrder_iff (f := P.subtype)]
      · obtain ⟨x, hx, h0, h1⟩ := exists_small hχ hs hR
          ((ho.preimage continuous_subtype_val).mem_nhds (x := (0 : P)) (by rw [mem_preimage]; exact zero_mem _))
        obtain ⟨_, ⟨n, rfl⟩, z, hz, hxz⟩ := AddSubgroup.mem_sup.1 hx
        obtain ⟨z', hz', rfl⟩ := hcl hz
        have h2 : x = n • d + z' := Subtype.ext hxz.symm
        have h3 : χ x = n := by
          rw [h2, map_add, map_zsmul, hd, show χ z' = 0 from hz']; simp
        rw [h3] at h0 h1
        have h4 : 0 < n := by exact_mod_cast h0
        have h5 : n < 1 := by exact_mod_cast h1
        omega

end PeriodicDecompositionAbelianGroups
