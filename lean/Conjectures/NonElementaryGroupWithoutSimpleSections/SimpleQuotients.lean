import Conjectures.AmenableNonElementaryGroup
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Homomorphisms onto a non-discrete compactly generated topologically simple group

Lemma 2, Lemma 6 and Lemma 7 of the written proof.  `ClassS S` says that `S` belongs to the class `𝒮`, and
`Elementary` is Wesolek's class; both are defined in `Conjectures.AmenableNonElementaryGroup`.
-/

namespace NonElementaryGroupWithoutSimpleSections

open Topology Filter
open AmenableNonElementaryGroup hiding map_mul

universe u

section Normal

variable {S : Type*} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]

/-- A subgroup that is normalised by an open subgroup and by a dense subgroup is normal. -/
theorem normal_of_dense {A O D : Subgroup S} (hO : IsOpen (O : Set S)) (hD : Dense (D : Set S))
    (h1 : ∀ g ∈ O, ∀ a ∈ A, g * a * g⁻¹ ∈ A) (h2 : ∀ g ∈ D, ∀ a ∈ A, g * a * g⁻¹ ∈ A) : A.Normal := by
  let M : Subgroup S := Subgroup.normalizer (A : Set S)
  have key : ∀ {B : Subgroup S}, (∀ g ∈ B, ∀ a ∈ A, g * a * g⁻¹ ∈ A) → B ≤ M := by
    intro B hB g hg
    refine Subgroup.mem_normalizer_iff.2 fun a => ⟨hB g hg a, fun h => ?_⟩
    have := hB g⁻¹ (B.inv_mem hg) _ h
    simpa [mul_assoc] using this
  have hM : IsOpen (M : Set S) := Subgroup.isOpen_mono (key h1) hO
  have hM' : (M : Set S) = Set.univ :=
    (M.isClosed_of_isOpen hM).closure_eq.symm.trans ((hD.mono (key h2)).closure_eq)
  refine ⟨fun a ha g => ?_⟩
  have : g ∈ M := by rw [← SetLike.mem_coe, hM']; trivial
  exact (Subgroup.mem_normalizer_iff.1 this a).1 ha

end Normal

/-! ### Lemma 2 -/

section Lemma2

variable {S : Type u} [Group S] [TopologicalSpace S]

theorem simple_eq_top_of_open (hS : ClassS S) {N : Subgroup S} (hN : N.Normal) (hNo : IsOpen (N : Set S)) :
    N = ⊤ := by
  have := hS.tdlc
  rcases hS.simple.2 N hN (N.isClosed_of_isOpen hNo) with h | h
  · refine absurd (discreteTopology_of_isOpen_singleton_one ?_) hS.not_discrete
    simpa [h] using hNo
  · exact h

theorem simple_res_eq_top (hS : ClassS S) : Res S = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_res.2 fun N hN hNo => by rw [(simple_eq_top_of_open hS) hN hNo]; trivial

/-- Lemma 2: `S` is not compact. -/
theorem simple_not_compact (hS : ClassS S) : ¬ CompactSpace S := fun _ => by
  have := hS.tdlc
  have := hS.simple.1
  exact bot_ne_top (res_eq_bot_of_compact.symm.trans (simple_res_eq_top hS))

/-- Lemma 2: `S` is not elementary. -/
theorem simple_not_elementary (hS : ClassS S) : ¬ Elementary S := fun hE => by
  have := hS.tdlc
  have := hS.simple.1
  let T : S →* (⊤ : Subgroup S) := Subgroup.topEquiv.symm.toMonoidHom
  have hT : Continuous T := continuous_id.subtype_mk _
  have : TDLC (⊤ : Subgroup S) := .of_isOpen isOpen_univ
  have h1 : xi S ≤ xi (Res (⊤ : Subgroup S)) :=
    xi_le_of_injective hE.ranked.res (T.codRestrict _ fun x => res_map hT (by rw [(simple_res_eq_top hS)]; trivial))
      (hT.subtype_mk _) fun x y h =>
        congrArg (fun z : Res (⊤ : Subgroup S) => ((z : (⊤ : Subgroup S)) : S)) h
  exact absurd h1 (not_le.2 (xi_res_lt hE.ranked isOpen_univ
    (hS.cg.of_surjective T hT Subgroup.topEquiv.symm.surjective)))

/-- Lemma 2: the centre of `S` is trivial. -/
theorem simple_center_eq_bot (hS : ClassS S) : Subgroup.center S = ⊥ := by
  have := hS.tdlc
  have hc : IsClosed (Subgroup.center S : Set S) := by
    have : (Subgroup.center S : Set S) = ⋂ g : S, {z | g * z = z * g} := by
      ext z; simp [Subgroup.mem_center_iff]
    rw [this]
    exact isClosed_iInter fun g => isClosed_eq (by fun_prop) (by fun_prop)
  refine (hS.simple.2 _ inferInstance hc).resolve_right fun h => ?_
  obtain ⟨U, hU, hUc, -⟩ := exists_compactOpen (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : S))
  have hn : U.Normal := ⟨fun a ha g => by
    have : a ∈ Subgroup.center S := by rw [h]; trivial
    rw [Subgroup.mem_center_iff.1 this g, mul_inv_cancel_right]; exact ha⟩
  refine (simple_not_compact hS) ⟨?_⟩
  rw [(simple_eq_top_of_open hS) hn hU] at hUc
  simpa using hUc

/-- Lemma 2: no quotient of a compactly generated residually discrete t.d.l.c. group is isomorphic to `S`. -/
theorem simple_not_quotient (hS : ClassS S) {P : Type*} [Group P] [TopologicalSpace P] [TDLC P] (hP : CG P)
    (hR : Res P = ⊥) (χ : P →* S) (hχ : IsOpenQuotientMap χ) : False := by
  have := hS.tdlc
  obtain ⟨U, hU, hUc, -⟩ := exists_compactOpen (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : P))
  obtain ⟨M, hM, hMo, h⟩ := exists_normal_le_mul_res hP hU hUc
  have hMU : (M : Set P) ⊆ U := fun m hm => by
    obtain ⟨u, hu, r, hr, rfl⟩ := h m hm
    rw [hR, Subgroup.mem_bot] at hr
    rw [hr, mul_one]; exact hu
  have hMc : IsCompact (M : Set P) := hUc.of_isClosed_subset (M.isClosed_of_isOpen hMo) hMU
  have h1 := (simple_eq_top_of_open hS) (hM.map χ hχ.surjective) (isOpen_map hχ.isOpenMap hMo)
  have h2 : IsCompact (M.map χ : Set S) := by rw [Subgroup.coe_map]; exact hMc.image hχ.continuous
  rw [h1] at h2
  exact (simple_not_compact hS) ⟨by simpa using h2⟩

/-- Lemma 2: every open subgroup of finite index in `S` is equal to `S`. -/
theorem simple_eq_top_of_finiteIndex (hS : ClassS S) {A : Subgroup S} (hA : IsOpen (A : Set S))
    [A.FiniteIndex] : A = ⊤ := by
  have := hS.tdlc
  have h1 : IsOpen (A.normalCore : Set S) :=
    A.normalCore.isOpen_of_isClosed_of_finiteIndex (A.normalCore_isClosed (A.isClosed_of_isOpen hA))
  exact eq_top_iff.2 (((simple_eq_top_of_open hS) inferInstance h1).ge.trans A.normalCore_le)

/-- A non-trivial normal subgroup of `S` is dense. -/
theorem simple_dense_of_normal (hS : ClassS S) {A : Subgroup S} (hA : A.Normal) (h : ∃ a ∈ A, a ≠ 1) :
    Dense (A : Set S) := by
  have := hS.tdlc
  have hn : A.topologicalClosure.Normal := A.is_normal_topologicalClosure
  rcases hS.simple.2 _ hn A.isClosed_topologicalClosure with h1 | h1
  · obtain ⟨a, ha, ha1⟩ := h
    have : a ∈ A.topologicalClosure := A.le_topologicalClosure ha
    rw [h1] at this
    exact absurd this ha1
  · intro x
    rw [← Subgroup.topologicalClosure_coe, h1]; trivial

/-- An element that commutes with a dense subset is trivial. -/
theorem simple_eq_one_of_commute (hS : ClassS S) {B : Set S} (hB : Dense B) {a : S}
    (h : ∀ b ∈ B, a * b = b * a) : a = 1 := by
  have := hS.tdlc
  have h1 : ∀ b, a * b = b * a := fun b =>
    closure_minimal (t := {b | a * b = b * a}) h (isClosed_eq (by fun_prop) (by fun_prop)) (hB b)
  have : a ∈ Subgroup.center S := Subgroup.mem_center_iff.2 fun b => (h1 b).symm
  rwa [(simple_center_eq_bot hS)] at this

end Lemma2

/-! ### Lemma 6 -/

section Lemma6

variable {S : Type u} [Group S] [TopologicalSpace S] {Q : Type u} [Group Q] [TopologicalSpace Q]

/-- The core of Lemma 6: a continuous homomorphism from an elementary group to `S` with normal image is
trivial. -/
theorem simple_trivial_of_elementary (hS : ClassS S) [TDLCSC S] (hQ : Elementary Q) (χ : Q →* S)
    (hχ : Continuous χ) (hn : χ.range.Normal) (q : Q) : χ q = 1 := by
  by_contra hq
  have := hQ.tdlcsc
  have hk : IsClosed (χ.ker : Set Q) := isClosed_singleton.preimage hχ
  have := TDLCSC.quotient χ.ker hk
  have hE : Elementary (Q ⧸ χ.ker) := .quotient Q _ (QuotientGroup.mk' χ.ker) (isOpenQuotientMap_mk _) hQ
  have hr : (QuotientGroup.kerLift χ).range = χ.range := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩; exact ⟨(z : Q ⧸ χ.ker), rfl⟩
  have hd : DenseRange (QuotientGroup.kerLift χ) := by
    have := (simple_dense_of_normal hS) hn ⟨_, ⟨q, rfl⟩, hq⟩
    rwa [← hr] at this
  exact (simple_not_elementary hS) (hE.of_denseNormal (QuotientGroup.kerLift χ)
    (continuous_quot_lift _ hχ) (QuotientGroup.kerLift_injective χ) hd (hr ▸ hn))

/-- **Lemma 6(a)**.  Here `Q` is any t.d.l.c.s.c. group with a continuous homomorphism `χ` to `S` with normal image,
for example a closed subgroup of `J` and the restriction of `φ`. -/
theorem lemma_6a (hS : ClassS S) [TDLCSC S] [TDLCSC Q] (χ : Q →* S) (hχ : Continuous χ)
    (hn : χ.range.Normal) {E : Type u} [Group E] [TopologicalSpace E] (hE : Elementary E) (ψ : Q →* E)
    (hψ : Continuous ψ) (h : ∀ q, ψ q = 1 → χ q = 1) (q : Q) : χ q = 1 := by
  have := hE.tdlcsc
  have hk : IsClosed (ψ.ker : Set Q) := isClosed_singleton.preimage hψ
  have := TDLCSC.quotient ψ.ker hk
  have h1 : Elementary (Q ⧸ ψ.ker) := hE.of_injective (QuotientGroup.kerLift ψ) (continuous_quot_lift _ hψ)
    (QuotientGroup.kerLift_injective ψ)
  let χ' : Q ⧸ ψ.ker →* S := QuotientGroup.lift ψ.ker χ h
  have hr : χ'.range = χ.range := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩; exact ⟨(z : Q ⧸ ψ.ker), rfl⟩
  exact (simple_trivial_of_elementary hS) h1 χ' (continuous_quot_lift _ hχ) (hr ▸ hn) (q : Q ⧸ ψ.ker)

/-- **Lemma 6(c)** -/
theorem lemma_6c (hS : ClassS S) [TDLCSC S] (χ : Q →* S) (hχ : Continuous χ)
    (hn : χ.range.Normal) (hE : Elementary (Q ⧸ χ.ker)) (q : Q) : χ q = 1 := by
  have hr : (QuotientGroup.kerLift χ).range = χ.range := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩; exact ⟨(z : Q ⧸ χ.ker), rfl⟩
  exact (simple_trivial_of_elementary hS) hE (QuotientGroup.kerLift χ) (continuous_quot_lift _ hχ) (hr ▸ hn)
    (q : Q ⧸ χ.ker)

/-- **Lemma 6(b)** -/
theorem lemma_6b (hS : ClassS S) [TDLCSC S] [TDLCSC Q] (χ : Q →* S) (hχ : Continuous χ)
    (hn : χ.range.Normal) {O : Subgroup Q} (hO : IsOpen (O : Set Q)) (h : ∀ q ∈ O, χ q = 1) (q : Q) :
    χ q = 1 := by
  have hk : IsOpen (χ.ker : Set Q) := Subgroup.isOpen_mono (H₁ := O) h hO
  have := TDLCSC.quotient χ.ker (χ.ker.isClosed_of_isOpen hk)
  have : DiscreteTopology (Q ⧸ χ.ker) := QuotientGroup.discreteTopology hk
  exact lemma_6c hS χ hχ hn (.discrete _) q

end Lemma6

/-! ### Lemma 7 -/

section Lemma7

variable {S : Type u} [Group S] [TopologicalSpace S] [TDLCSC S] {J : Type u} [Group J] [TopologicalSpace J]
  {Z : Type u} {L : Z → Type u} [∀ z, Group (L z)] {C : Subgroup J}

/-- The group `C_E(D)` as a subgroup of `C`: all `x ∈ C` with `λ_z(x) ∈ V_z` for `z ∉ E` and `λ_z(x) = 1` for
`z ∈ D`. -/
def CE (lam : ∀ z, C →* L z) (V : ∀ z, Subgroup (L z)) (E D : Set Z) : Subgroup C where
  carrier := {x | (∀ z ∉ E, lam z x ∈ V z) ∧ ∀ z ∈ D, lam z x = 1}
  one_mem' := ⟨fun z _ => by rw [map_one]; exact (V z).one_mem, fun z _ => map_one _⟩
  mul_mem' ha hb := ⟨fun z hz => by rw [map_mul]; exact (V z).mul_mem (ha.1 z hz) (hb.1 z hz),
    fun z hz => by rw [map_mul, ha.2 z hz, hb.2 z hz, one_mul]⟩
  inv_mem' ha := ⟨fun z hz => by rw [map_inv]; exact (V z).inv_mem (ha.1 z hz),
    fun z hz => by rw [map_inv, ha.2 z hz, inv_one]⟩

omit [TopologicalSpace J] in
theorem mem_CE {lam : ∀ z, C →* L z} {V : ∀ z, Subgroup (L z)} {E D : Set Z} {x : C} :
    x ∈ CE lam V E D ↔ (∀ z ∉ E, lam z x ∈ V z) ∧ ∀ z ∈ D, lam z x = 1 := Iff.rfl

/-- Conjugation by `g ∈ J` on a normal subgroup `C`. -/
def cj (hC : C.Normal) (g : J) (x : C) : C := ⟨g * x * g⁻¹, hC.conj_mem x x.2 g⟩

variable [∀ z, TopologicalSpace (L z)] [∀ z, TDLCSC (L z)]

/-- **Lemma 7.**  `J` acts on the countable set `Z` through `α`, with open point stabilisers.  `lam z` is the
homomorphism `λ_z` on the closed normal subgroup `C`, and `V z` is the given compact open subgroup.  `CE lam V E ∅`
is the group `C_E`.  The set `𝒦` of all `z` with `φ(ker λ_z) = {1}` is finite, not empty and invariant, and the
stabilisers of its elements have finite index in `J`. -/
theorem lemma_7 (hS : ClassS S) [TDLCSC J] {φ : J →* S} (hφ : IsOpenQuotientMap φ) (hC : C.Normal)
    (hCc : IsClosed (C : Set J)) (hCφ : ∃ x ∈ C, φ x ≠ 1) [Countable Z] (α : J →* Equiv.Perm Z)
    (hα : ∀ z, IsOpen {g : J | α g z = z}) (lam : ∀ z, C →* L z) (hlam : ∀ z, Continuous (lam z))
    (V : ∀ z, Subgroup (L z)) (_hVo : ∀ z, IsOpen (V z : Set (L z))) (hVc : ∀ z, IsCompact (V z : Set (L z)))
    (h1 : ∀ E : Set Z, E.Finite → IsOpen (CE lam V E ∅ : Set C))
    (h1' : ∀ x : C, ∃ E : Set Z, E.Finite ∧ x ∈ CE lam V E ∅)
    (h2 : ∀ (g : J) (z : Z) (x : C), lam z x = 1 ↔ lam (α g z) (cj hC g x) = 1)
    {U : Subgroup J} (hUo : IsOpen (U : Set J)) (hUc : IsCompact (U : Set J))
    (h2' : ∀ g ∈ U, ∀ (E : Set Z) (x : C), x ∈ CE lam V E ∅ ↔ cj hC g x ∈ CE lam V (α g '' E) ∅)
    (h3 : ∀ x : C, (∀ z, lam z x = 1) → φ x = 1) :
    {z | ∀ x : C, lam z x = 1 → φ x = 1}.Finite ∧ (∃ z, ∀ x : C, lam z x = 1 → φ x = 1) ∧
      (∀ (g : J) (z : Z), (∀ x : C, lam z x = 1 → φ x = 1) → ∀ x : C, lam (α g z) x = 1 → φ x = 1) ∧
        ∀ z, (∀ x : C, lam z x = 1 → φ x = 1) →
          ((MulAction.stabilizer (Equiv.Perm Z) z).comap α).FiniteIndex := by
  have hCt : TDLCSC C := .of_isClosed hCc
  let χ : C →* S := φ.comp C.subtype
  have hχ : Continuous χ := hφ.continuous.comp continuous_subtype_val
  -- `φ(C)` is dense
  have hχn : χ.range.Normal := by
    refine ⟨?_⟩
    rintro _ ⟨x, rfl⟩ s
    obtain ⟨g, rfl⟩ := hφ.surjective s
    exact ⟨cj hC g x, by simp [χ, cj]⟩
  obtain ⟨x₀, hx₀, hx₀1⟩ := hCφ
  have hχd : Dense (χ.range : Set S) := (simple_dense_of_normal hS) hχn ⟨_, ⟨⟨x₀, hx₀⟩, rfl⟩, hx₀1⟩
  have hφU : IsOpen (U.map φ : Set S) := isOpen_map hφ.isOpenMap hUo
  -- the finite `U`-invariant set `E`
  have horb : ∀ z, (Set.image (fun g => α g z) (U : Set J)).Finite := by
    intro z
    have : ∃ T : Finset J, (U : Set J) ⊆ ⋃ g ∈ T, {x | α (g⁻¹ * x) z = z} :=
      hUc.elim_finite_subcover (fun g : J => {x | α (g⁻¹ * x) z = z})
        (fun g => (hα z).preimage (continuous_const_mul g⁻¹)) fun g _ => Set.mem_iUnion.2 ⟨g, by simp⟩
    obtain ⟨T, hT⟩ := this
    refine (T.finite_toSet.image fun g => α g z).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨t, ht, h⟩ := Set.mem_iUnion₂.1 (hT hg)
    refine ⟨t, ht, ?_⟩
    have h' : α (t⁻¹ * g) z = z := h
    rw [map_mul, map_inv] at h'
    exact (Equiv.symm_apply_eq (α t)).1 h' |>.symm
  have hmono : ∀ {E E' : Set Z}, E ⊆ E' → CE lam V E ∅ ≤ CE lam V E' ∅ := fun h x hx =>
    ⟨fun z hz => hx.1 z fun hz' => hz (h hz'), hx.2⟩
  obtain ⟨E, hE, hEU, hgen⟩ : ∃ E : Set Z, E.Finite ∧ (∀ g ∈ U, α g '' E = E) ∧
      (CE lam V E ∅).map χ ⊔ U.map φ = ⊤ := by
    obtain ⟨T, hT, hTS⟩ := hS.cg
    obtain ⟨F, hF⟩ : ∃ F : Finset C, T ⊆ ⋃ x ∈ F, {s | (χ x)⁻¹ * s ∈ U.map φ} := by
      refine hT.elim_finite_subcover (fun x : C => {s | (χ x)⁻¹ * s ∈ U.map φ})
        (fun x => hφU.preimage (continuous_const_mul _)) fun s _ => ?_
      obtain ⟨_, ⟨x, rfl⟩, hy⟩ := hχd.exists_mem_open (hφU.preimage (show Continuous fun y : S => y⁻¹ * s by
        fun_prop)) ⟨s, by
          rw [Set.mem_preimage, inv_mul_cancel]; exact (U.map φ).one_mem⟩
      exact Set.mem_iUnion.2 ⟨x, hy⟩
    choose e he hex using h1'
    let E₀ : Set Z := ⋃ x ∈ F, e x
    have hE₀ : E₀.Finite := F.finite_toSet.biUnion fun x _ => he x
    let E : Set Z := ⋃ z ∈ E₀, (fun g => α g z) '' (U : Set J)
    have hE₀E : E₀ ⊆ E := fun z hz => Set.mem_iUnion₂.2 ⟨z, hz, 1, U.one_mem, by simp⟩
    have hsub : ∀ g ∈ U, α g '' E ⊆ E := by
      rintro g hg _ ⟨z, hz, rfl⟩
      obtain ⟨z₀, hz₀, k, hk, rfl⟩ := Set.mem_iUnion₂.1 hz
      exact Set.mem_iUnion₂.2 ⟨z₀, hz₀, g * k, U.mul_mem hg hk, by simp⟩
    refine ⟨E, hE₀.biUnion fun z _ => horb z, fun g hg => (hsub g hg).antisymm fun z hz => ?_, ?_⟩
    · exact ⟨α g⁻¹ z, hsub _ (U.inv_mem hg) ⟨z, hz, rfl⟩, by rw [map_inv]; exact (α g).apply_symm_apply z⟩
    · rw [eq_top_iff, ← hTS, Subgroup.closure_le]
      intro s hs
      obtain ⟨x, hx, hxs⟩ := Set.mem_iUnion₂.1 (hF hs)
      have h4 : x ∈ CE lam V E ∅ :=
        hmono (fun z hz => hE₀E (Set.mem_iUnion₂.2 ⟨x, hx, hz⟩)) (hex x)
      have h5 : s = χ x * ((χ x)⁻¹ * s) := by group
      rw [SetLike.mem_coe, h5]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨x, h4, rfl⟩) (Subgroup.mem_sup_right hxs)
  -- the image `A` of `C_E` is normal, nontrivial and dense
  let A : Subgroup S := (CE lam V E ∅).map χ
  have hχcj : ∀ g x, χ (cj hC g x) = φ g * χ x * (φ g)⁻¹ := fun g x => by simp [χ, cj]
  have hAU : ∀ s ∈ U.map φ, ∀ a ∈ A, s * a * s⁻¹ ∈ A := by
    rintro _ ⟨g, hg, rfl⟩ _ ⟨x, hx, rfl⟩
    refine ⟨cj hC g x, ?_, hχcj g x⟩
    have := (h2' g hg E x).1 hx
    rwa [hEU g hg] at this
  have hAn : A.Normal := by
    have h4 : A ⊔ U.map φ ≤ Subgroup.normalizer (A : Set S) := by
      refine sup_le Subgroup.le_normalizer fun s hs => ?_
      refine Subgroup.mem_normalizer_iff.2 fun a => ⟨hAU s hs a, fun h => ?_⟩
      have := hAU s⁻¹ ((U.map φ).inv_mem hs) _ h
      simpa [mul_assoc] using this
    refine ⟨fun a ha s => ?_⟩
    have : s ∈ A ⊔ U.map φ := by rw [hgen]; trivial
    exact (Subgroup.mem_normalizer_iff.1 (h4 this) a).1 ha
  have hA1 : ∃ a ∈ A, a ≠ 1 := by
    by_contra hc
    push Not at hc
    have h4 : A = ⊥ := (Subgroup.eq_bot_iff_forall A).2 hc
    have h5 : U.map φ = ⊤ := by rw [← hgen]; change _ = A ⊔ _; rw [h4, bot_sup_eq]
    have h6 : IsCompact (U.map φ : Set S) := by rw [Subgroup.coe_map]; exact hUc.image hφ.continuous
    rw [h5] at h6
    exact (simple_not_compact hS) ⟨by simpa using h6⟩
  have hAd : Dense (A : Set S) := (simple_dense_of_normal hS) hAn hA1
  -- all images of the groups `C_E(D)` with `D ⊆ E` are normal
  let UE : Subgroup J := U ⊓ ⨅ z ∈ E, (MulAction.stabilizer (Equiv.Perm Z) z).comap α
  have hUE : ∀ {g}, g ∈ UE ↔ g ∈ U ∧ ∀ z ∈ E, α g z = z := by
    intro g
    simp only [UE, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap, MulAction.mem_stabilizer_iff]
    exact Iff.rfl
  have hUEo : IsOpen (UE : Set J) := by
    have : (UE : Set J) = (U : Set J) ∩ ⋂ z ∈ E, {g | α g z = z} := by
      ext g
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact hUE
    rw [this]
    exact hUo.inter (hE.isOpen_biInter fun z _ => hα z)
  have hDn : ∀ D ⊆ E, ((CE lam V E D).map χ).Normal := by
    intro D hD
    refine normal_of_dense (O := UE.map φ) (D := A) (isOpen_map hφ.isOpenMap hUEo) hAd ?_ ?_
    · rintro _ ⟨g, hg, rfl⟩ _ ⟨x, hx, rfl⟩
      obtain ⟨hgU, hgE⟩ := hUE.1 hg
      refine ⟨cj hC g x, ⟨?_, fun z hz => ?_⟩, hχcj g x⟩
      · have := (h2' g hgU E x).1 ⟨hx.1, fun _ h => h.elim⟩
        rw [hEU g hgU] at this
        exact this.1
      · have := (h2 g z x).1 (hx.2 z hz)
        rwa [hgE z (hD hz)] at this
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
      refine ⟨y * x * y⁻¹, ⟨fun z hz => ?_, fun z hz => ?_⟩, by simp⟩
      · rw [map_mul, map_mul, map_inv]
        exact (V z).mul_mem ((V z).mul_mem (hy.1 z hz) (hx.1 z hz)) ((V z).inv_mem (hy.1 z hz))
      · rw [map_mul, map_mul, map_inv, hx.2 z hz]; simp
  have hcl : ∀ D : Set Z, IsClosed (CE lam V E D : Set C) := by
    intro D
    have : (CE lam V E D : Set C) = (⋂ z ∉ E, lam z ⁻¹' V z) ∩ ⋂ z ∈ D, lam z ⁻¹' {1} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact Iff.rfl
    rw [this]
    exact (isClosed_biInter fun z _ => (hVc z).isClosed.preimage (hlam z)).inter
      (isClosed_biInter fun z _ => isClosed_singleton.preimage (hlam z))
  have hVt : ∀ z, TDLCSC (V z) := fun z => .of_isClosed (hVc z).isClosed
  have hVcs : ∀ z, CompactSpace (V z) := fun z => isCompact_iff_compactSpace.1 (hVc z)
  -- the restriction of `χ` to `C_E(D)`
  have hrange : ∀ D : Set Z, (χ.comp (CE lam V E D).subtype).range = (CE lam V E D).map χ := fun D => by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  -- `φ(C_E(E))` is trivial
  have hEE : ∀ x ∈ CE lam V E E, χ x = 1 := by
    have := TDLCSC.of_isClosed (hcl E)
    let ψ : CE lam V E E →* ∀ z : {z // z ∉ E}, V z :=
      MonoidHom.pi fun z => ((lam z).comp (CE lam V E E).subtype).codRestrict (V z) fun x => x.2.1 z z.2
    have hψ : Continuous ψ := continuous_pi fun z =>
      ((hlam z).comp continuous_subtype_val).subtype_mk _
    have : TDLCSC (∀ z : {z // z ∉ E}, V z) :=
      { toSecondCountableTopology := inferInstance }
    intro x hx
    refine lemma_6a hS (χ.comp (CE lam V E E).subtype) (hχ.comp continuous_subtype_val)
      (hrange E ▸ hDn E subset_rfl) (.profinite _) ψ hψ (fun y hy => h3 y.1 fun z => ?_) ⟨x, hx⟩
    by_cases hz : z ∈ E
    · exact y.2.2 z hz
    · exact congrArg Subtype.val (congrFun hy ⟨z, hz⟩)
  -- `φ(C_E({z}))` is trivial for some `z ∈ E`
  have hone : ∀ D : Finset Z, (D : Set Z) ⊆ E → (∀ x ∈ CE lam V E D, χ x = 1) →
      ∃ z ∈ E, ∀ x ∈ CE lam V E {z}, χ x = 1 := by
    classical
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _ h
      obtain ⟨_, ⟨x, hx, rfl⟩, hx1⟩ := hA1
      exact absurd (h x (by simpa using hx)) hx1
    | insert z D _ ih =>
      intro hD h
      have hz : z ∈ E := hD (by simp)
      have hD' : (D : Set Z) ⊆ E := fun y hy => hD (by simp [Finset.mem_coe.1 hy])
      by_cases h4 : ∀ x ∈ CE lam V E {z}, χ x = 1
      · exact ⟨z, hz, h4⟩
      · refine ih hD' fun x hx => ?_
        push Not at h4
        obtain ⟨y, hy, hy1⟩ := h4
        have hd := (simple_dense_of_normal hS) (hDn {z} (by simpa using hz)) ⟨_, ⟨y, hy, rfl⟩, hy1⟩
        refine (simple_eq_one_of_commute hS) hd ?_
        rintro _ ⟨w, hw, rfl⟩
        -- the commutator lies in `C_E(D ∪ {z})`
        have h5 : x * w * x⁻¹ * w⁻¹ ∈ CE lam V E ↑(insert z D) := by
          refine ⟨fun a ha => ?_, fun a ha => ?_⟩
          · simp only [map_mul, map_inv]
            have h6 := hx.1 a ha
            have h7 := hw.1 a ha
            exact (V a).mul_mem ((V a).mul_mem ((V a).mul_mem h6 h7) ((V a).inv_mem h6)) ((V a).inv_mem h7)
          · simp only [map_mul, map_inv]
            rcases Finset.mem_insert.1 (Finset.mem_coe.1 ha) with rfl | ha
            · rw [hw.2 a rfl]; simp
            · rw [hx.2 a ha]; simp
        have h6 := h _ h5
        simp only [map_mul, map_inv] at h6
        exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h6)
  have hEfin : ((hE.toFinset : Finset Z) : Set Z) = E := hE.coe_toFinset
  obtain ⟨z, hz, hz1⟩ := hone hE.toFinset hEfin.le (by rw [hEfin]; exact hEE)
  -- `φ(ker λ_z)` is trivial
  have hzK : ∀ x : C, lam z x = 1 → φ x = 1 := by
    have hkc : IsClosed ((lam z).ker : Set C) := isClosed_singleton.preimage (hlam z)
    have := TDLCSC.of_isClosed hkc
    have hr : (χ.comp (lam z).ker.subtype).range = (lam z).ker.map χ := by
      rw [MonoidHom.range_comp, Subgroup.range_subtype]
    have hkn : ((lam z).ker.map χ).Normal := by
      refine normal_of_dense (O := ((MulAction.stabilizer (Equiv.Perm Z) z).comap α).map φ) (D := χ.range)
        (isOpen_map hφ.isOpenMap (hα z)) hχd ?_ ?_
      · rintro _ ⟨g, hg, rfl⟩ _ ⟨x, hx, rfl⟩
        refine ⟨cj hC g x, ?_, hχcj g x⟩
        have := (h2 g z x).1 hx
        rwa [show α g z = z from hg] at this
      · rintro _ ⟨y, rfl⟩ _ ⟨x, hx, rfl⟩
        exact ⟨y * x * y⁻¹, (lam z).normal_ker.conj_mem x hx y, by simp⟩
    intro x hx
    refine lemma_6b hS (χ.comp (lam z).ker.subtype) (hχ.comp continuous_subtype_val) (hr ▸ hkn)
      (O := (CE lam V E ∅).subgroupOf (lam z).ker) ((h1 E hE).preimage continuous_subtype_val) (fun y hy => ?_)
      ⟨x, hx⟩
    exact hz1 y.1 ⟨hy.1, fun a ha => by rw [Set.mem_singleton_iff.1 ha]; exact y.2⟩
  have hfin : {z | ∀ x : C, lam z x = 1 → φ x = 1}.Finite := by
    refine hE.subset fun y hy => ?_
    by_contra hyE
    have := TDLCSC.of_isClosed (hcl ∅)
    obtain ⟨_, ⟨x, hx, rfl⟩, hx1⟩ := hA1
    refine hx1 (lemma_6a hS (χ.comp (CE lam V E ∅).subtype) (hχ.comp continuous_subtype_val)
      (hrange ∅ ▸ hDn ∅ (Set.empty_subset _)) (.profinite (V y))
      (((lam y).comp (CE lam V E ∅).subtype).codRestrict (V y) fun x => x.2.1 y hyE)
      (((hlam y).comp continuous_subtype_val).subtype_mk _)
      (fun w hw => hy w.1 (congrArg Subtype.val hw)) ⟨x, hx⟩)
  have hinv : ∀ (g : J) (z : Z), (∀ x : C, lam z x = 1 → φ x = 1) →
      ∀ x : C, lam (α g z) x = 1 → φ x = 1 := by
    intro g z hz x hx
    have h4 : cj hC g (cj hC g⁻¹ x) = x := Subtype.ext (by simp [cj, mul_assoc])
    have h5 := hz (cj hC g⁻¹ x) ((h2 g z _).2 (by rw [h4]; exact hx))
    have h6 : φ x = φ g * φ (cj hC g⁻¹ x) * (φ g)⁻¹ := by simp [cj, mul_assoc]
    rw [h6, h5]; simp
  refine ⟨hfin, ⟨z, hzK⟩, hinv, fun z hz => ?_⟩
  -- the orbit of `z` is finite
  let H := (MulAction.stabilizer (Equiv.Perm Z) z).comap α
  have : Finite {z | ∀ x : C, lam z x = 1 → φ x = 1} := hfin.to_subtype
  let f : J ⧸ H → {z | ∀ x : C, lam z x = 1 → φ x = 1} := fun q => ⟨α q.out z, hinv _ _ hz⟩
  have hf : Function.Injective f := by
    intro a b hab
    have h4 : α a.out z = α b.out z := congrArg Subtype.val hab
    rw [← a.out_eq', ← b.out_eq']
    refine QuotientGroup.eq.2 ?_
    change α (a.out⁻¹ * b.out) z = z
    rw [map_mul, map_inv, Equiv.Perm.mul_apply, ← h4]
    exact (α a.out).symm_apply_apply z
  have : Finite (J ⧸ H) := Finite.of_injective f hf
  exact Subgroup.finiteIndex_of_finite_quotient

end Lemma7

end NonElementaryGroupWithoutSimpleSections
