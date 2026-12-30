import Conjectures.NonElementaryGroupWithoutSimpleSections.SimpleQuotients
import Conjectures.NonElementaryGroupWithoutSimpleSections.TheGroup
import Mathlib.GroupTheory.Index

/-!
# Passing to a local action

Proposition 8 of the written proof.  Let `φ : J → S` be a continuous open surjection onto a group `S ∈ 𝒮` and
let `ρ : J → G` be a continuous homomorphism with `ker ρ ≤ ker φ`.  Then `J` has an open subgroup of finite index
that fixes a vertex `y`, such that the local action at `y` still has its kernel in `ker φ`.  `exists_component`
is Step 1 of the proof.  Steps 2 and 3 are in the file `LocalVertex`.
-/

namespace NonElementaryGroupWithoutSimpleSections

open Equiv X Topology Filter
open AmenableNonElementaryGroup hiding map_mul

variable {S : Type} [Group S] [TopologicalSpace S] [TDLCSC S] {J : Type} [Group J] [TopologicalSpace J]
  [TDLCSC J] {φ : J →* S} {ρ : J →* GG}

/-! ### Lemma 6 for subgroups of `J` -/

omit [TopologicalSpace S] [TDLCSC S] [TopologicalSpace J] [TDLCSC J] in
theorem map_eq_range (Q : Subgroup J) : Q.map φ = (φ.comp Q.subtype).range := by
  rw [MonoidHom.range_comp, Subgroup.range_subtype]

/-- Lemma 6(a) for a closed subgroup `Q` of `J`. -/
theorem trivial_a (hS : ClassS S) (hφ : Continuous φ) {Q : Subgroup J} (hQ : IsClosed (Q : Set J))
    (hn : (Q.map φ).Normal) {E : Type} [Group E] [TopologicalSpace E] (hE : Elementary E) (ψ : Q →* E)
    (hψ : Continuous ψ) (h : ∀ q, ψ q = 1 → φ q = 1) : ∀ x ∈ Q, φ x = 1 := by
  intro x hx
  have : TDLCSC Q := .of_isClosed hQ
  exact lemma_6a hS (φ.comp Q.subtype) (hφ.comp continuous_subtype_val) (map_eq_range (φ := φ) Q ▸ hn) hE ψ hψ h ⟨x, hx⟩

/-- Lemma 6(b) for a closed subgroup `Q` of `J`. -/
theorem trivial_b (hS : ClassS S) (hφ : Continuous φ) {Q : Subgroup J} (hQ : IsClosed (Q : Set J))
    (hn : (Q.map φ).Normal) {O : Subgroup J} (hO : IsOpen (O : Set J)) (h : ∀ x ∈ Q, x ∈ O → φ x = 1) :
    ∀ x ∈ Q, φ x = 1 := by
  intro x hx
  have : TDLCSC Q := .of_isClosed hQ
  exact lemma_6b hS (φ.comp Q.subtype) (hφ.comp continuous_subtype_val) (map_eq_range (φ := φ) Q ▸ hn)
    (O := O.subgroupOf Q) (hO.preimage continuous_subtype_val) (fun q hq => h q q.2 hq) ⟨x, hx⟩

omit [TopologicalSpace S] [TDLCSC S] [TopologicalSpace J] [TDLCSC J] in
theorem map_normal {P Q : Subgroup J} (h : ∀ g ∈ P, ∀ x ∈ Q, g * x * g⁻¹ ∈ Q) (hP : P.map φ = ⊤) :
    (Q.map φ).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨x, hx, rfl⟩ s
  have : s ∈ P.map φ := by rw [hP]; trivial
  obtain ⟨g, hg, rfl⟩ := this
  exact ⟨g * x * g⁻¹, h g hg x hx, by simp⟩

omit [TDLCSC S] [TDLCSC J] in
/-- The image of an open subgroup of finite index is `S`. -/
theorem map_eq_top (hS : ClassS S) (hφ : IsOpenQuotientMap φ) {B : Subgroup J} (hB : IsOpen (B : Set J))
    [B.FiniteIndex] : B.map φ = ⊤ := by
  have : (B.map φ).FiniteIndex := ⟨fun h => by
    have h1 := B.index_map_dvd hφ.surjective
    rw [h] at h1
    exact Subgroup.FiniteIndex.index_ne_zero (H := B) (Nat.eq_zero_of_zero_dvd h1)⟩
  exact simple_eq_top_of_finiteIndex hS (isOpen_map hφ.isOpenMap hB)

omit [TDLCSC S] [TDLCSC J] in
/-- The restriction of `φ` to an open subgroup of finite index is again a continuous open surjection. -/
theorem restrict_quotientMap (hS : ClassS S) (hφ : IsOpenQuotientMap φ) {B : Subgroup J}
    (hB : IsOpen (B : Set J)) [B.FiniteIndex] : IsOpenQuotientMap (φ.comp B.subtype) := by
  refine ⟨?_, hφ.continuous.comp continuous_subtype_val, hφ.isOpenMap.comp hB.isOpenMap_subtype_val⟩
  rw [← MonoidHom.range_eq_top, ← map_eq_range]
  exact map_eq_top hS hφ hB

/-! ### Step 1: a component -/

/-- The action of `G` on the set `I` of the components. -/
def iact : GG →* Perm Ix where
  toFun g :=
    { toFun := fun i => comp (vl g (sp i 0))
      invFun := fun i => comp ((vl g)⁻¹ (sp i 0))
      left_inv := fun i => by
        have := (comp_eq_of (PP.inv_mem (vl_PP g)) (x := sp (comp (vl g (sp i 0))) 0) (y := vl g (sp i 0)) rfl).1
        rw [inv_app] at this; exact this
      right_inv := fun i => by
        have := (comp_eq_of (vl_PP g) (x := sp (comp ((vl g)⁻¹ (sp i 0))) 0) (y := (vl g)⁻¹ (sp i 0)) rfl).1
        rw [app_inv] at this; exact this }
  map_one' := Equiv.ext fun i => by simp
  map_mul' g h := Equiv.ext fun i => by
    change comp (vl (g * h) (sp i 0)) = comp (vl g (sp (comp (vl h (sp i 0))) 0))
    rw [map_mul]
    exact (comp_eq_of (vl_PP g) (x := vl h (sp i 0)) (y := sp (comp (vl h (sp i 0))) 0) rfl).1

theorem comp_vl (g : GG) (x : X) : comp (vl g x) = iact g (comp x) :=
  (comp_eq_of (vl_PP g) (x := x) (y := sp (comp x) 0) rfl).1

theorem isOpen_iact (i j : Ix) : IsOpen {g : GG | iact g i = j} :=
  (isOpen_discrete {x | comp x = j}).preimage (continuous_evalG (sp i 0))

theorem iact_of_W {g : GG} (hg : vl g ∈ W) : iact g = 1 := Equiv.ext fun i => by
  change comp (vl g (sp i 0)) = i
  rw [W_sp hg]; rfl

/-- `g` acts on the component of `i` like an element of `W`. -/
def LikeW (g : Perm X) (i : Ix) : Prop := ∃ w ∈ W, ∀ x, comp x = i → g x = w x

/-- For all but finitely many `i`, conjugation by `h` maps the restriction of `W` to the component of `i` into
the restriction of `W` to the component of `h(i)`. -/
def Cof (h : GG) : Prop :=
  {i | ¬ ∀ w ∈ W, ∃ w' ∈ W, ∀ x, comp x = i → vl h (w x) = w' (vl h x)}.Finite

theorem Cof.mul {h k : GG} (hh : Cof h) (hk : Cof k) : Cof (h * k) := by
  refine (hk.union (hh.preimage (iact k).injective.injOn)).subset fun i hi => ?_
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or, not_not] at hc
  refine hi fun w hw => ?_
  obtain ⟨w', hw', h1⟩ := hc.1 w hw
  obtain ⟨w'', hw'', h2⟩ := hc.2 w' hw'
  refine ⟨w'', hw'', fun x hx => ?_⟩
  rw [map_mul, Perm.mul_apply, Perm.mul_apply, h1 x hx, h2 _ (by rw [comp_vl, hx])]

theorem cof_of_norm {h : GG} (hh : Norm (vl h)) : Cof h := by
  refine Set.finite_empty.subset fun i hi => hi fun w hw => ⟨_, hh w hw, fun x _ => ?_⟩
  rw [Perm.mul_apply, Perm.mul_apply, inv_app]

theorem cof_FF {h : GG} {e : Perm (Fin 3)} (hh : vl h = FF e) : Cof h := by
  refine (Set.finite_singleton ist).subset fun i hi => ?_
  by_contra hne
  refine hi fun w hw => ⟨w, hw, fun x hx => ?_⟩
  have h1 : comp x ≠ ist := fun h => hne (hx.symm.trans h)
  rw [hh, FF_ne_ist e h1, FF_ne_ist e (by rwa [W_comp hw])]

theorem cof (h : GG) : Cof h := by
  suffices Cof h ∧ Cof h⁻¹ from this.1
  have hh : h ∈ Subgroup.closure (Set.range kap ∪ vl ⁻¹' Gen) := by rw [closure_GG]; trivial
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hh
  · rintro h (⟨w, rfl⟩ | hg)
    · have : ∀ w : W, Norm (vl (kap w)) := fun w v hv => W.mul_mem (W.mul_mem w.2 hv) (W.inv_mem w.2)
      exact ⟨cof_of_norm (this w), by rw [← map_inv]; exact cof_of_norm (this _)⟩
    · have key : ∀ g : Perm X, Norm g → Norm g⁻¹ → vl h = g → Cof h ∧ Cof h⁻¹ := fun g h1 h2 h3 =>
        ⟨cof_of_norm (h3 ▸ h1), cof_of_norm (by rw [map_inv, h3]; exact h2)⟩
      rcases hg with ⟨e, he⟩ | h1 | h1 | h1 | h1
      · exact ⟨cof_FF he.symm, cof_FF (e := e⁻¹) (by rw [map_inv, ← he, map_inv])⟩
      · exact key _ norm_pb norm_pb_inv h1
      · exact key _ norm_pc norm_pc_inv h1
      · exact key _ norm_pt norm_pt_inv h1
      · exact key _ norm_pf norm_pf_inv h1
  · have : Cof 1 := cof_of_norm (by rw [map_one]; exact norm_one)
    exact ⟨this, by rwa [inv_one]⟩
  · rintro x y - - ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨h1.mul h3, by rw [mul_inv_rev]; exact h4.mul h2⟩
  · rintro x - ⟨h1, h2⟩
    exact ⟨h2, by rwa [inv_inv]⟩

theorem LikeW.mul {g h : Perm X} {i : Ix} (hg : LikeW g i) (hh : LikeW h i) : LikeW (g * h) i := by
  obtain ⟨w, hw, h1⟩ := hg
  obtain ⟨w', hw', h2⟩ := hh
  refine ⟨w * w', W.mul_mem hw hw', fun x hx => ?_⟩
  rw [Perm.mul_apply, Perm.mul_apply, h2 x hx, h1 _ (by rw [W_comp hw', hx])]

theorem LikeW.inv {g : Perm X} {i : Ix} (hg : LikeW g i) : LikeW g⁻¹ i := by
  obtain ⟨w, hw, h1⟩ := hg
  refine ⟨w⁻¹, W.inv_mem hw, fun x hx => (Equiv.symm_apply_eq g).2 ?_⟩
  rw [h1 _ (by rw [W_comp (W.inv_mem hw), hx]), app_inv]

theorem likeW_of_mem {w : Perm X} (hw : w ∈ W) (i : Ix) : LikeW w i := ⟨w, hw, fun _ _ => rfl⟩

/-- The group `A` of all elements of `G` that act trivially on `I` and act like elements of `W` on all but
finitely many components. -/
def AA : Subgroup GG where
  carrier := {g | iact g = 1 ∧ {i | ¬ LikeW (vl g) i}.Finite}
  one_mem' := ⟨map_one _, Set.finite_empty.subset fun i hi => hi (by
    rw [map_one]; exact likeW_of_mem W.one_mem i)⟩
  mul_mem' ha hb := ⟨by rw [map_mul, ha.1, hb.1, one_mul], (ha.2.union hb.2).subset fun i hi => by
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    exact hi (by rw [map_mul]; exact hc.1.mul hc.2)⟩
  inv_mem' ha := ⟨by rw [map_inv, ha.1, inv_one], ha.2.subset fun i hi h =>
    hi (by rw [map_inv]; exact h.inv)⟩

theorem WG_le_AA : WG ≤ AA := fun _ hg =>
  ⟨iact_of_W hg, Set.finite_empty.subset fun i hi => hi (likeW_of_mem hg i)⟩

theorem isOpen_AA : IsOpen (AA : Set GG) := Subgroup.isOpen_mono WG_le_AA isOpen_WG

instance normal_AA : AA.Normal := by
  refine ⟨fun a ha h => ⟨by rw [map_mul, map_mul, ha.1, map_inv]; simp, ?_⟩⟩
  refine ((ha.2.union (cof h)).image (iact h)).subset fun i hi => ?_
  by_contra hc
  refine hi ?_
  have h1 : iact h (iact h⁻¹ i) = i := by rw [map_inv]; exact app_inv _ i
  have h2 : iact h⁻¹ i ∉ {i | ¬ LikeW (vl a) i} ∪ {i | ¬ ∀ w ∈ W, ∃ w' ∈ W, ∀ x, comp x = i →
      vl h (w x) = w' (vl h x)} := fun h' => hc ⟨_, h', h1⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h2
  obtain ⟨⟨w, hw, h3⟩, h4⟩ := h2
  obtain ⟨w', hw', h5⟩ := h4 w hw
  refine ⟨w', hw', fun x hx => ?_⟩
  have h6 : comp (vl h⁻¹ x) = iact h⁻¹ i := by rw [comp_vl, hx]
  rw [map_mul, map_mul, Perm.mul_apply, Perm.mul_apply, h3 _ h6, h5 _ h6, map_inv, app_inv]

/-- The elements of `A` that fix the component of `i` pointwise. -/
def Ai (i : Ix) : Subgroup AA where
  carrier := {g | ∀ x, comp x = i → vl g x = x}
  one_mem' x _ := by simp
  mul_mem' ha hb x hx := by simp [hb x hx, ha x hx]
  inv_mem' ha x hx := by
    rw [Subgroup.coe_inv, map_inv]; exact inv_fix (ha x hx)

theorem mem_Ai {i : Ix} {g : AA} : g ∈ Ai i ↔ ∀ x, comp x = i → vl g x = x := Iff.rfl

theorem AA_comp {g : GG} (hg : g ∈ AA) (x : X) : comp (vl g x) = comp x := by rw [comp_vl, hg.1]; rfl

instance normal_Ai (i : Ix) : (Ai i).Normal := by
  refine ⟨fun a ha h x hx => ?_⟩
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, Perm.mul_apply]
  rw [ha, app_inv]
  have := AA_comp (AA.inv_mem h.2) x
  rw [map_inv] at this
  rw [this, hx]

theorem isClosed_Ai (i : Ix) : IsClosed (Ai i : Set AA) := by
  have : (Ai i : Set AA) = ⋂ (x : X) (_ : comp x = i), {g : AA | vl g x = x} := by
    ext g; simp only [Set.mem_iInter]; exact Iff.rfl
  rw [this]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    (isClosed_discrete {x}).preimage ((continuous_evalG x).comp continuous_subtype_val)

/-- The image of `W` in `A/A_(i)`. -/
def Vi (i : Ix) : Subgroup (AA ⧸ Ai i) := (WG.subgroupOf AA).map (QuotientGroup.mk' (Ai i))

theorem mem_Vi {i : Ix} {g : AA} : (g : AA ⧸ Ai i) ∈ Vi i ↔ LikeW (vl g) i := by
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨vl w, hw, fun x hx => ?_⟩
    have h1 : w⁻¹ * g ∈ Ai i := QuotientGroup.eq.1 h
    have h2 := h1 x hx
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, Perm.mul_apply] at h2
    exact (Equiv.symm_apply_eq (vl w)).1 h2
  · rintro ⟨w, hw, h⟩
    refine ⟨⟨kap ⟨w, hw⟩, WG_le_AA hw⟩, hw, QuotientGroup.eq.2 fun x hx => ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, Perm.mul_apply, vl_kap]
    rw [h x hx, inv_app]

omit [TopologicalSpace J] [TDLCSC J] in
theorem comp_conj (g : J) {x : J} {i : Ix} (h : ∀ z, comp z = i → vl (ρ x) z = z) (z : X)
    (hz : comp z = iact (ρ g) i) : vl (ρ (g * x * g⁻¹)) z = z := by
  have h1 : comp (vl (ρ g)⁻¹ z) = i := by rw [comp_vl, hz, map_inv, inv_app]
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, Perm.mul_apply, Perm.mul_apply, h _ h1, map_inv, app_inv]

omit [TopologicalSpace J] [TDLCSC J] in
/-- An implication between two properties that is stable under conjugation is an equivalence. -/
theorem iff_of_conj {C : Subgroup J} (hC : C.Normal) {Y : Type*} (α : J →* Perm Y) {p : Y → C → Prop}
    (U : Subgroup J) (h : ∀ g ∈ U, ∀ y x, p y x → p (α g y) (cj hC g x)) {g : J} (hg : g ∈ U) (y : Y) (x : C) :
    p y x ↔ p (α g y) (cj hC g x) := by
  refine ⟨h g hg y x, fun h1 => ?_⟩
  have h2 := h g⁻¹ (U.inv_mem hg) _ _ h1
  rw [map_inv, inv_app] at h2
  convert h2 using 1
  exact Subtype.ext (by simp [cj, mul_assoc])

/-- **Step 1**: there is a component with a stabiliser of finite index in `J` such that `φ` is trivial on the
pointwise stabiliser of the component. -/
theorem exists_component (hS : ClassS S) (hφ : IsOpenQuotientMap φ) (hρ : Continuous ρ)
    (hker : ∀ x, ρ x = 1 → φ x = 1) : ∃ i : Ix,
      ((MulAction.stabilizer (Perm Ix) i).comap (iact.comp ρ)).FiniteIndex ∧
        ∀ x, (∀ z, comp z = i → vl (ρ x) z = z) → φ x = 1 := by
  let C : Subgroup J := AA.comap ρ
  have hC : C.Normal := inferInstanceAs (AA.comap ρ).Normal
  have hCo : IsOpen (C : Set J) := isOpen_AA.preimage hρ
  have hCφ : ∃ x ∈ C, φ x ≠ 1 := by
    by_contra hc
    push Not at hc
    refine hS.not_discrete (discreteTopology_of_isOpen_singleton_one ?_)
    have h1 := hφ.isOpenMap _ hCo
    convert h1 using 1
    ext s
    constructor
    · rintro rfl; exact ⟨1, C.one_mem, map_one φ⟩
    · rintro ⟨x, hx, rfl⟩; exact hc x hx
  have hAt : TDLCSC AA := .of_isOpen isOpen_AA
  have hL : ∀ i, TDLCSC (AA ⧸ Ai i) := fun i => TDLCSC.quotient _ (isClosed_Ai i)
  let ρA : C →* AA := (ρ.comp C.subtype).codRestrict AA fun x => x.2
  have hρA : Continuous ρA := (hρ.comp continuous_subtype_val).subtype_mk _
  let lam : ∀ i, C →* AA ⧸ Ai i := fun i => (QuotientGroup.mk' (Ai i)).comp ρA
  have hlam1 : ∀ i x, lam i x = 1 ↔ ∀ z, comp z = i → vl (ρ x) z = z := fun i x =>
    QuotientGroup.eq_one_iff (ρA x)
  have hlamV : ∀ i x, lam i x ∈ Vi i ↔ LikeW (vl (ρ x)) i := fun i x => mem_Vi (g := ρA x)
  obtain ⟨U, hUo, hUc, hUW⟩ := exists_compactOpen
    ((isOpen_WG.preimage hρ).mem_nhds (show (1 : J) ∈ ρ ⁻¹' (WG : Set GG) by simp [WG.one_mem]))
  have hWA : IsCompact ((WG.subgroupOf AA : Subgroup AA) : Set AA) :=
    (AA.isClosed_of_isOpen isOpen_AA).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_WG
  obtain ⟨hK1, ⟨i, hi⟩, -, hK3⟩ := lemma_7 hS hφ hC (C.isClosed_of_isOpen hCo) hCφ (iact.comp ρ)
    (fun i => (isOpen_iact i i).preimage hρ) lam
    (fun i => (isOpenQuotientMap_mk (Ai i)).continuous.comp hρA) Vi
    (fun i => isOpen_map (isOpenQuotientMap_mk (Ai i)).isOpenMap (isOpen_WG.preimage continuous_subtype_val))
    (fun i => by
      rw [Vi, Subgroup.coe_map]; exact hWA.image (isOpenQuotientMap_mk (Ai i)).continuous)
    (fun E _ => Subgroup.isOpen_mono (H₁ := (WG.comap ρ).subgroupOf C) (fun x hx =>
      ⟨fun i _ => (hlamV i x).2 (likeW_of_mem hx i), fun _ h => h.elim⟩)
      ((isOpen_WG.preimage hρ).preimage continuous_subtype_val))
    (fun x => ⟨{i | ¬ LikeW (vl (ρ x)) i}, x.2.2, fun i hi => (hlamV i x).2 (not_not.1 hi),
      fun _ h => h.elim⟩)
    (fun g i x => iff_of_conj hC (iact.comp ρ) (p := fun i x => lam i x = 1) ⊤ (fun g _ i x h => by
      rw [hlam1] at h ⊢
      exact comp_conj g h) (Subgroup.mem_top g) i x)
    hUo hUc (fun g hg E x => by
      have hE : ∀ g ∈ U, (iact.comp ρ) g = 1 := fun g hg => iact_of_W (hUW hg)
      have key : ∀ g ∈ U, ∀ x, x ∈ CE lam Vi E ∅ → cj hC g x ∈ CE lam Vi E ∅ := by
        intro g hg x hx
        refine ⟨fun i hi => (hlamV _ _).2 ?_, fun _ h => h.elim⟩
        have h1 := (hlamV i x).1 (hx.1 i hi)
        have h2 : LikeW (vl (ρ g)) i := likeW_of_mem (hUW hg) i
        have h3 := (h2.mul h1).mul h2.inv
        simpa [cj] using h3
      have h4 := iff_of_conj hC (1 : J →* Perm Unit) (p := fun _ x => x ∈ CE lam Vi E ∅) U
        (fun g hg _ x h => key g hg x h) hg () x
      rw [hE g hg]
      simpa using h4)
    (fun x hx => hker _ (vl_injective (Equiv.ext fun z => by
      rw [map_one]; exact (hlam1 _ x).1 (hx (comp z)) z rfl)))
  refine ⟨i, hK3 i hi, fun x hx => ?_⟩
  -- `φ(x)` commutes with the dense group `φ(C)`
  obtain ⟨y₀, hy₀, hy₀1⟩ := hCφ
  have hd := simple_dense_of_normal hS (hC.map φ hφ.surjective) ⟨_, ⟨y₀, hy₀, rfl⟩, hy₀1⟩
  refine simple_eq_one_of_commute hS hd ?_
  rintro _ ⟨y, hy, rfl⟩
  have h1 : x * y * x⁻¹ * y⁻¹ ∈ C := C.mul_mem (hC.conj_mem y hy x) (C.inv_mem hy)
  have h2 := hi ⟨_, h1⟩ ((hlam1 _ _).2 fun z hz => ?_)
  · simp only [map_mul, map_inv] at h2
    exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h2)
  · have h3 : comp ((vl (ρ y))⁻¹ z) = i := by
      have := AA_comp (AA.inv_mem hy) z
      rw [map_inv] at this
      rw [this, hz]
    simp only [map_mul, map_inv, Perm.mul_apply]
    rw [inv_fix (hx _ h3), app_inv, hx z hz]

end NonElementaryGroupWithoutSimpleSections
