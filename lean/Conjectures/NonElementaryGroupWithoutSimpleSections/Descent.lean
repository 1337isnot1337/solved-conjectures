import Conjectures.NonElementaryGroupWithoutSimpleSections.Length
import Conjectures.NonElementaryGroupWithoutSimpleSections.LocalVertex
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# The end of the proof

Section 9 of the written proof.  Let `J` be a compactly generated group with a continuous open surjection `φ`
onto a group `S ∈ 𝒮`.  Then there is no continuous homomorphism `ρ : J → G` with `ker ρ ≤ ker φ`
(`no_quotient`).
-/

namespace NonElementaryGroupWithoutSimpleSections

open Equiv X Topology Filter
open AmenableNonElementaryGroup hiding map_mul

variable {S : Type} [Group S] [TopologicalSpace S] [TDLCSC S] {J : Type} [Group J] [TopologicalSpace J]
  [TDLCSC J] {φ : J →* S}

/-! ### The sequence of local actions -/

/-- An open subgroup `J'` of finite index in `J` with a continuous homomorphism `ρ' : J' → G` such that
`ker ρ' ≤ ker φ`. -/
structure Stage (φ : J →* S) where
  grp : Subgroup J
  isOpen : IsOpen (grp : Set J)
  fin : grp.FiniteIndex
  ρ : grp →* GG
  cont : Continuous ρ
  ker : ∀ x, ρ x = 1 → φ x = 1

/-- The step (9.1) from `ρ_k` to `ρ_{k+1}`, given by Proposition 8. -/
theorem exists_next (hS : ClassS S) (hφ : IsOpenQuotientMap φ) (s : Stage φ) : ∃ (t : Stage φ) (y : X),
    (∀ x, x ∈ t.grp ↔ ∃ h : x ∈ s.grp, vl (s.ρ ⟨x, h⟩) y = y) ∧
      (∀ x h h', t.ρ ⟨x, h⟩ = labG (s.ρ ⟨x, h'⟩) y) ∧
        ∀ x, (∀ z, comp z = comp y → vl (s.ρ x) z = z) → φ x = 1 := by
  obtain ⟨y, h1, hTo, hTf, hc, h3⟩ := proposition_8 hS hφ s.isOpen s.fin s.cont s.ker
  let T : Subgroup J := (St s.ρ y).map s.grp.subtype
  have hT : ∀ x, x ∈ T ↔ ∃ h : x ∈ s.grp, vl (s.ρ ⟨x, h⟩) y = y := fun x =>
    ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨x, h⟩, hx, rfl⟩⟩
  let e : T →* St s.ρ y :=
    { toFun := fun x => ⟨⟨x, ((hT x).1 x.2).1⟩, ((hT x).1 x.2).2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have he : Continuous e := (continuous_subtype_val.subtype_mk _).subtype_mk _
  exact ⟨⟨T, hTo, hTf, (loc s.ρ y).comp e, hc.comp he, fun x hx => h3 (e x) hx⟩, y, hT, fun _ _ _ => rfl, h1⟩

/-- The intersection of all open subgroups of finite index. -/
def DD (J : Type) [Group J] [TopologicalSpace J] : Subgroup J :=
  sInf {H | IsOpen (H : Set J) ∧ H.FiniteIndex}

omit [TDLCSC J] in
theorem mem_DD {x : J} : x ∈ DD J ↔ ∀ H : Subgroup J, IsOpen (H : Set J) → H.FiniteIndex → x ∈ H := by
  simp [DD, Subgroup.mem_sInf]

/-- (9.1), restricted to the group `D`: the homomorphisms `ρ_k : D → G` and the vertices `y_k`. -/
theorem exists_sequence (hS : ClassS S) (hφ : IsOpenQuotientMap φ) {ρ : J →* GG} (hρ : Continuous ρ)
    (hker : ∀ x, ρ x = 1 → φ x = 1) : ∃ (r : ℕ → DD J →* GG) (y : ℕ → X), (∀ k, Continuous (r k)) ∧
      (∀ k x, r (k + 1) x = labG (r k x) (y k)) ∧
        ∀ k x, (∀ z, comp z = comp (y k) → vl (r k x) z = z) → φ x = 1 := by
  choose next y h1 h2 h3 using exists_next hS hφ
  let s₀ : Stage φ := ⟨⊤, isOpen_univ, inferInstance, ρ.comp (⊤ : Subgroup J).subtype,
    hρ.comp continuous_subtype_val, fun x hx => hker x hx⟩
  let s : ℕ → Stage φ := fun k => Nat.rec s₀ (fun _ => next) k
  have hs : ∀ k, s (k + 1) = next (s k) := fun _ => rfl
  have hD : ∀ k, DD J ≤ (s k).grp := fun k x hx => mem_DD.1 hx _ (s k).isOpen (s k).fin
  refine ⟨fun k => (s k).ρ.comp (Subgroup.inclusion (hD k)), fun k => y (s k),
    fun k => (s k).cont.comp (continuous_inclusion (hD k)), fun k x => ?_, fun k x => h3 (s k) _⟩
  exact h2 (s k) x _ (hD k x.2)

/-! ### The group `D` -/

omit [TDLCSC J] in
theorem normal_DD [IsTopologicalGroup J] : (DD J).Normal := by
  refine ⟨fun x hx g => mem_DD.2 fun H hH hf => ?_⟩
  have h1 : IsOpen (H.normalCore : Set J) :=
    H.normalCore.isOpen_of_isClosed_of_finiteIndex (H.normalCore_isClosed (H.isClosed_of_isOpen hH))
  exact H.normalCore_le ((inferInstance : H.normalCore.Normal).conj_mem x (mem_DD.1 hx _ h1 inferInstance) g)

theorem isClosed_DD : IsClosed (DD J : Set J) := by
  have : (DD J : Set J) = ⋂ (H : Subgroup J) (_ : IsOpen (H : Set J)) (_ : H.FiniteIndex), (H : Set J) := by
    ext x; simp only [Set.mem_iInter]; exact mem_DD
  rw [this]
  exact isClosed_iInter fun H => isClosed_iInter fun hH => isClosed_iInter fun _ => H.isClosed_of_isOpen hH

omit [TDLCSC S] in
/-- (9.2) -/
theorem exists_DD_ne_one (hS : ClassS S) (hφ : IsOpenQuotientMap φ) (hJ : CG J) : ∃ x ∈ DD J, φ x ≠ 1 := by
  by_contra hc
  push Not at hc
  have hn := normal_DD (J := J)
  have := TDLCSC.quotient (DD J) isClosed_DD
  have hq := isOpenQuotientMap_mk (DD J)
  have hres : Res (J ⧸ DD J) = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun q hq' => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    refine (QuotientGroup.eq_one_iff x).2 (mem_DD.2 fun H hH hf => ?_)
    have h1 : IsOpen (H.normalCore : Set J) :=
      H.normalCore.isOpen_of_isClosed_of_finiteIndex (H.normalCore_isClosed (H.isClosed_of_isOpen hH))
    obtain ⟨z, hz, hzx⟩ := mem_res.1 hq' (H.normalCore.map (QuotientGroup.mk' (DD J)))
      ((inferInstance : H.normalCore.Normal).map _ hq.surjective) (isOpen_map hq.isOpenMap h1)
    have h2 : z⁻¹ * x ∈ H := mem_DD.1 (QuotientGroup.eq.1 hzx) H hH hf
    have h3 := H.mul_mem (H.normalCore_le hz) h2
    rwa [mul_inv_cancel_left] at h3
  let χ : J ⧸ DD J →* S := QuotientGroup.lift (DD J) φ hc
  have hχ : Continuous χ := continuous_quot_lift _ hφ.continuous
  refine simple_not_quotient hS (hJ.of_surjective _ hq.continuous hq.surjective) hres χ ⟨?_, hχ, ?_⟩
  · intro s
    obtain ⟨x, rfl⟩ := hφ.surjective s
    exact ⟨(x : J ⧸ DD J), rfl⟩
  · exact IsOpenMap.of_comp (f := QuotientGroup.mk' (DD J)) hq.continuous hq.surjective hφ.isOpenMap

/-! ### The contradiction -/

/-- Let `r k` be a sequence of homomorphisms as in (9.1).  There is an increasing sequence of subgroups `O k` with
union `D` such that `r k` maps `O k` to `Y`, and `O k` is open for all large `k`.  The proof takes for `O k` the
group `D^(k)` of all `x` with `r m x ∈ Y` for all `m ≥ k`. -/
theorem exists_open_stage {D : Type} [Group D] [TopologicalSpace D] [TDLCSC D] {r : ℕ → D →* GG} {y : ℕ → X}
    (hr : ∀ k, Continuous (r k)) (hry : ∀ k x, r (k + 1) x = labG (r k x) (y k)) :
    ∃ O : ℕ → Subgroup D, Monotone O ∧ (∀ x, ∃ k, x ∈ O k) ∧ (∀ k, ∀ x ∈ O k, r k x ∈ YY) ∧
      ∃ k₀, ∀ k ≥ k₀, IsOpen (O k : Set D) := by
  let O : ℕ → Subgroup D := fun k => ⨅ m ≥ k, YY.comap (r m)
  have hO : ∀ k x, x ∈ O k ↔ ∀ m ≥ k, r m x ∈ YY := fun k x => by
    simp only [O, Subgroup.mem_iInf, Subgroup.mem_comap]
  have hmono : Monotone O := fun a b h x hx => (hO b x).2 fun m hm => (hO a x).1 hx m (h.trans hm)
  have hex : ∀ x, ∃ k, x ∈ O k := by
    intro x
    -- the length does not increase, and it decreases at every step outside `Y`
    have h1 : ∀ n k, ell (r k x) ≤ n → ∃ k, x ∈ O k := by
      intro n
      induction n with
      | zero =>
        intro k hk
        have h2 : ∀ m ≥ k, ell (r m x) ≤ 0 := fun m hm => by
          induction m, hm using Nat.le_induction with
          | base => exact hk
          | succ m _ ih => rw [hry]; exact (ell_labG_le _ _).trans ih
        refine ⟨k, (hO k x).2 fun m hm => ?_⟩
        by_contra h
        have h3 := ell_labG_lt h (y m)
        have h4 := h2 m hm
        omega
      | succ n ih =>
        intro k hk
        by_cases h : x ∈ O k
        · exact ⟨k, h⟩
        · rw [hO] at h
          push Not at h
          obtain ⟨m, hm, h⟩ := h
          have h2 : ell (r m x) ≤ n + 1 := by
            clear h
            induction m, hm using Nat.le_induction with
            | base => exact hk
            | succ m _ ih => rw [hry]; exact (ell_labG_le _ _).trans ih
          have h3 := ell_labG_lt h (y m)
          rw [← hry] at h3
          exact ih (m + 1) (by omega)
    exact h1 _ 0 le_rfl
  have hcl : ∀ k, IsClosed (O k : Set D) := by
    intro k
    have : (O k : Set D) = ⋂ (m : ℕ) (_ : m ≥ k), r m ⁻¹' (YY : Set GG) := by
      ext x; simp only [Set.mem_iInter]; exact hO k x
    rw [this]
    exact isClosed_iInter fun m => isClosed_iInter fun _ => (YY.isClosed_of_isOpen isOpen_YY).preimage (hr m)
  obtain ⟨k₀, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hcl
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (hex x))
  have h0 : IsOpen (O k₀ : Set D) := (O k₀).isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx)
  exact ⟨O, hmono, hex, fun k x hx => (hO k x).1 hx k le_rfl, k₀, fun k hk => Subgroup.isOpen_mono (hmono hk) h0⟩

/-- **Section 9.**  A compactly generated t.d.l.c.s.c. group `J` with a continuous open surjection `φ` onto a group
in `𝒮` has no continuous homomorphism `ρ` to `G` with `ker ρ ≤ ker φ`. -/
theorem no_quotient (hS : ClassS S) (hφ : IsOpenQuotientMap φ) (hJ : CG J) {ρ : J →* GG} (hρ : Continuous ρ)
    (hker : ∀ x, ρ x = 1 → φ x = 1) : False := by
  obtain ⟨r, y, hr, hry, hrφ⟩ := exists_sequence hS hφ hρ hker
  obtain ⟨d, hd, hd1⟩ := exists_DD_ne_one hS hφ hJ
  have hDt : TDLCSC (DD J) := .of_isClosed isClosed_DD
  obtain ⟨O, hmono, hex, hOY, k₀, hOo⟩ := exists_open_stage hr hry
  let χ : DD J →* S := φ.comp (DD J).subtype
  have hχ : Continuous χ := hφ.continuous.comp continuous_subtype_val
  have hχn : χ.range.Normal := map_eq_range (φ := φ) (DD J) ▸ normal_DD.map φ hφ.surjective
  refine hd1 (lemma_6c hS χ hχ hχn ?_ ⟨d, hd⟩)
  -- `D/(D ∩ ker φ)` is elementary
  have hkc : IsClosed (χ.ker : Set (DD J)) := isClosed_singleton.preimage hχ
  have := TDLCSC.quotient χ.ker hkc
  let q := QuotientGroup.mk' χ.ker
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_mk χ.ker
  have hO' : ∀ k, IsOpen ((O (k₀ + k)).map q : Set (DD J ⧸ χ.ker)) := fun k =>
    isOpen_map hq.isOpenMap (hOo _ (by omega))
  refine .directedUnion _ ℕ (fun k => (O (k₀ + k)).map q) hO'
    (Monotone.directed_le fun a b h => Subgroup.map_mono (hmono (by omega))) (fun x => ?_) fun k => ?_
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨k, hk⟩ := hex x
    exact ⟨k, x, hmono (by omega) hk, rfl⟩
  · -- one group `D^(k)`
    generalize hm : k₀ + k = m
    have hOm : IsOpen (O m : Set (DD J)) := hOo _ (by omega)
    have := TDLCSC.of_isOpen hOm
    have : TDLCSC ((O m).map q) := .of_isOpen (isOpen_map hq.isOpenMap hOm)
    let i := comp (y m)
    let ψ : O m →* YY ⧸ Yi i :=
      (QuotientGroup.mk' (Yi i)).comp (((r m).comp (O m).subtype).codRestrict YY fun x => hOY m x x.2)
    have hψ : Continuous ψ := (isOpenQuotientMap_mk (Yi i)).continuous.comp
      (((hr m).comp continuous_subtype_val).subtype_mk _)
    have hψφ : ∀ x, ψ x = 1 → φ x = 1 := fun x hx =>
      hrφ m x fun z hz => (QuotientGroup.eq_one_iff (N := Yi i) _).1 hx z hz
    have hψc : IsClosed (ψ.ker : Set (O m)) := by
      have := TDLCSC.quotient (Yi i) (isClosed_Yi i)
      exact isClosed_singleton.preimage hψ
    have := TDLCSC.quotient ψ.ker hψc
    have hE : Elementary (O m ⧸ ψ.ker) := (elementary_YY_quotient i).of_injective (QuotientGroup.kerLift ψ)
      (continuous_quot_lift _ hψ) (QuotientGroup.kerLift_injective ψ)
    have hq1 := isOpenQuotientMap_subgroupMap hq hOm
    have hq2 := isOpenQuotientMap_mk ψ.ker
    let l : O m ⧸ ψ.ker →* (O m).map q := QuotientGroup.lift ψ.ker (q.subgroupMap (O m)) fun x hx =>
      Subtype.ext ((QuotientGroup.eq_one_iff (N := χ.ker) (x : DD J)).2 (hψφ x hx))
    refine .quotient _ _ l ⟨?_, continuous_quot_lift _ hq1.continuous, ?_⟩ hE
    · intro s
      obtain ⟨x, rfl⟩ := hq1.surjective s
      exact ⟨(x : O m ⧸ ψ.ker), rfl⟩
    · exact IsOpenMap.of_comp (f := QuotientGroup.mk' ψ.ker) hq2.continuous hq2.surjective hq1.isOpenMap

end NonElementaryGroupWithoutSimpleSections
