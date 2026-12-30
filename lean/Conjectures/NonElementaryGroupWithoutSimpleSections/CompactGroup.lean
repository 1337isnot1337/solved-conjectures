import Conjectures.NonElementaryGroupWithoutSimpleSections.Elements
import Conjectures.AmenableNonElementaryGroup.Groups
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# The compact group `W`

`W` is the union of all admissible sets of permutations of `X` (Section 4 of the written proof).  With the
topology of pointwise convergence it is a compact group, and an element of `W` is the same as a family of
labels in `W` (Lemma 3(a), `isCompact_W` and `labHomeo`).  Lemma 3(b) is `FF_mem_W_iff` and `iota_mem_W`,
Lemma 3(c) is `isOpen_Wb`, `FF_conj_Wb` and `closure_W_F`.  Lemma 4 is `norm_pb`, `norm_pc`,
`norm_pt` and `norm_pf`, with the inverses in `norm_pb_inv`, `norm_pc_inv`, `norm_pt_inv` and `norm_pf_inv`.
-/

namespace NonElementaryGroupWithoutSimpleSections

open Equiv X Topology AmenableNonElementaryGroup

/-! ### The topology of pointwise convergence -/

instance : TopologicalSpace X := ⊥
instance : DiscreteTopology X := ⟨rfl⟩

/-- The topology of pointwise convergence on the permutations of the discrete set `X`. -/
instance permTopology : TopologicalSpace (Perm X) := .induced (fun g x => g x) inferInstance

theorem isEmbedding_coe : IsEmbedding fun (g : Perm X) (x : X) => g x :=
  ⟨⟨rfl⟩, fun _ _ h => Equiv.ext fun x => congrFun h x⟩

theorem continuous_perm_iff {Y : Type*} [TopologicalSpace Y] {f : Y → Perm X} :
    Continuous f ↔ ∀ x, Continuous fun a => f a x := by
  rw [isEmbedding_coe.continuous_iff, continuous_pi_iff]; rfl

theorem continuous_eval (x : X) : Continuous fun g : Perm X => g x := continuous_perm_iff.1 continuous_id x

theorem eventually_eval (g : Perm X) (x : X) : ∀ᶠ h in 𝓝 g, h x = g x :=
  (continuous_eval x).continuousAt.eventually_mem ((isOpen_discrete {g x}).mem_nhds rfl)

theorem isClosed_eval (x : X) (S : Set X) : IsClosed {g : Perm X | g x ∈ S} :=
  (isClosed_discrete S).preimage (continuous_eval x)

theorem isOpen_eval (x : X) (S : Set X) : IsOpen {g : Perm X | g x ∈ S} :=
  (isOpen_discrete S).preimage (continuous_eval x)

instance : IsTopologicalGroup (Perm X) where
  continuous_mul := continuous_perm_iff.2 fun x => continuous_iff_continuousAt.2 fun p =>
    tendsto_const_nhds.congr' (by
      filter_upwards [continuous_snd.continuousAt.eventually (eventually_eval p.2 x),
        continuous_fst.continuousAt.eventually (eventually_eval p.1 (p.2 x))] with q h1 h2
      rw [Perm.mul_apply, Perm.mul_apply, h1, h2])
  continuous_inv := continuous_perm_iff.2 fun x => continuous_iff_continuousAt.2 fun p =>
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_eval p (p⁻¹ x)] with q h
      rw [app_inv] at h
      exact (Equiv.symm_apply_eq q).2 h.symm |>.symm)

instance : T2Space (Perm X) := isEmbedding_coe.t2Space
instance : SecondCountableTopology (Perm X) := isEmbedding_coe.secondCountableTopology
instance : TotallyDisconnectedSpace (Perm X) :=
  ⟨isEmbedding_coe.isTotallyDisconnected (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

theorem isClosed_PP : IsClosed (PP : Set (Perm X)) := by
  have : (PP : Set (Perm X)) = ⋂ x, {g | g (par x) = par (g x)} := by
    ext g; simp only [Set.mem_iInter]; exact Iff.rfl
  rw [this]
  exact isClosed_iInter fun x => isClosed_eq (continuous_eval _)
    ((continuous_of_discreteTopology (f := par)).comp (continuous_eval _))

/-- A closed set of permutations is compact if it is closed under inverses and has finite orbits. -/
theorem isCompact_of_finite {S : Set (Perm X)} (hS : IsClosed S) (hi : ∀ g ∈ S, g⁻¹ ∈ S) (B : X → Set X)
    (hB : ∀ x, (B x).Finite) (h : ∀ g ∈ S, ∀ x, g x ∈ B x) : IsCompact S := by
  let j : Perm X → (X → X) × (X → X) := fun g => (fun x => g x, fun x => g⁻¹ x)
  have hj : Continuous j := isEmbedding_coe.continuous.prodMk
    (isEmbedding_coe.continuous.comp continuous_inv)
  have hje : IsEmbedding j := .of_comp hj continuous_fst isEmbedding_coe
  have hr : Set.range j = ⋂ x, {p | p.1 (p.2 x) = x ∧ p.2 (p.1 x) = x} := by
    ext p
    simp only [Set.mem_range, Set.mem_iInter]
    constructor
    · rintro ⟨g, rfl⟩ x
      exact ⟨app_inv g x, inv_app g x⟩
    · exact fun hp => ⟨⟨p.1, p.2, fun x => (hp x).2, fun x => (hp x).1⟩, rfl⟩
  have hev : ∀ (q : (X → X) × (X → X)) x, ∀ᶠ p in 𝓝 q, p.1 x = q.1 x ∧ p.2 x = q.2 x := fun q x =>
    (((continuous_apply x).comp continuous_fst).continuousAt.eventually_mem
      ((isOpen_discrete {q.1 x}).mem_nhds rfl)).and
    (((continuous_apply x).comp continuous_snd).continuousAt.eventually_mem
      ((isOpen_discrete {q.2 x}).mem_nhds rfl))
  have hcl : IsClosedEmbedding j := by
    refine ⟨hje, ?_⟩
    rw [hr]
    refine isClosed_iInter fun x => ?_
    have h1 : Continuous fun p : (X → X) × (X → X) => p.1 (p.2 x) := by
      refine continuous_iff_continuousAt.2 fun q => tendsto_const_nhds.congr' ?_
      filter_upwards [hev q x, hev q (q.2 x)] with p h1 h2
      rw [h1.2, h2.1]
    have h2 : Continuous fun p : (X → X) × (X → X) => p.2 (p.1 x) := by
      refine continuous_iff_continuousAt.2 fun q => tendsto_const_nhds.congr' ?_
      filter_upwards [hev q x, hev q (q.1 x)] with p h1 h2
      rw [h1.1, h2.2]
    exact (isClosed_eq h1 continuous_const).inter (isClosed_eq h2 continuous_const)
  have hc : IsCompact ((Set.univ.pi B) ×ˢ (Set.univ.pi B) : Set ((X → X) × (X → X))) :=
    (isCompact_univ_pi fun x => (hB x).isCompact).prod (isCompact_univ_pi fun x => (hB x).isCompact)
  exact (hcl.isCompact_preimage hc).of_isClosed_subset hS fun g hg =>
    ⟨fun x _ => h g hg x, fun x _ => h _ (hi g hg) x⟩

/-! ### Admissible sets -/

/-- A set `T` of elements of `P` is admissible if every `w ∈ T` fixes `(i; a_m)` for all sufficiently large
`m`, preserves `Ξ`, fixes `o`, and has all its labels in `T`. -/
def Admissible (T : Set (Perm X)) : Prop := ∀ w ∈ T, w ∈ PP ∧
  (∀ i, ∃ M, ∀ m ≥ M, w (sp i m) = sp i m) ∧ (w '' Set.range xi = Set.range xi ∧ w o = o) ∧ ∀ y, lab w y ∈ T

/-- The union of all admissible sets. -/
def WS : Set (Perm X) := ⋃₀ {T | Admissible T}

theorem admissible_WS : Admissible WS := by
  rintro w ⟨T, hT, hw⟩
  obtain ⟨h1, h2, h3, h4⟩ := hT w hw
  exact ⟨h1, h2, h3, fun y => ⟨T, hT, h4 y⟩⟩

theorem subset_WS {T : Set (Perm X)} (hT : Admissible T) : T ⊆ WS := fun _ hw => ⟨T, hT, hw⟩

theorem Admissible.union {S T : Set (Perm X)} (hS : Admissible S) (hT : ∀ w ∈ T, w ∈ PP ∧
    (∀ i, ∃ M, ∀ m ≥ M, w (sp i m) = sp i m) ∧ (w '' Set.range xi = Set.range xi ∧ w o = o) ∧
      ∀ y, lab w y ∈ S ∪ T) : Admissible (S ∪ T) := by
  rintro w (hw | hw)
  · obtain ⟨h1, h2, h3, h4⟩ := hS w hw
    exact ⟨h1, h2, h3, fun y => .inl (h4 y)⟩
  · exact hT w hw

theorem WS_sp {w : Perm X} (hw : w ∈ WS) (i : Ix) (m : ℤ) : w (sp i m) = sp i m := by
  obtain ⟨h1, h2, -, h4⟩ := admissible_WS w hw
  obtain ⟨M, hM⟩ := h2 i
  have key : ∀ n : ℕ, w (sp i (M - n)) = sp i (M - n) := by
    intro n
    induction n with
    | zero => exact hM _ (by simp)
    | succ n ih =>
      rw [show (M - (n + 1 : ℕ) : ℤ) = M - n - 1 by push_cast; ring, ← ch_spine, map_ch h1, ih,
        (admissible_WS _ (h4 _)).2.2.1.2]
  rcases le_total M m with h | h
  · exact hM m h
  · obtain ⟨n, hn⟩ := Int.le.dest h
    rw [show m = M - n by omega]; exact key n

/-- An element of `P` that fixes `*` acts on `Ξ` like its label at `*` if that label preserves `Ξ`. -/
theorem xi_eq_lab {g : Perm X} (hg : g ∈ PP) (h : g star = star) {a b : Fin 3} (hb : lab g star (xi a) = xi b) :
    g (xi a) = lab g star (xi a) := by
  conv_lhs => rw [← ch_star_xi]
  rw [map_ch hg, h, hb, ch_star_xi]

theorem exists_xi {w : Perm X} (h : w '' Set.range xi = Set.range xi) (a : Fin 3) : ∃ b, w (xi a) = xi b := by
  have : w (xi a) ∈ Set.range xi := h ▸ ⟨xi a, ⟨a, rfl⟩, rfl⟩
  obtain ⟨b, hb⟩ := this
  exact ⟨b, hb.symm⟩

/-- The conditions on `Ξ` pass from the label at `*` to the permutation. -/
theorem xi_cond {g : Perm X} (hg : g ∈ PP) (h : g star = star)
    (hl : lab g star '' Set.range xi = Set.range xi ∧ lab g star o = o) :
    g '' Set.range xi = Set.range xi ∧ g o = o := by
  have h1 : ∀ a, g (xi a) = lab g star (xi a) := fun a =>
    have ⟨_, hb⟩ := exists_xi hl.1 a
    xi_eq_lab hg h hb
  refine ⟨?_, (h1 0).trans hl.2⟩
  refine (Set.image_congr ?_).trans hl.1
  rintro _ ⟨a, rfl⟩
  exact h1 a

/-- The compact group `W`. -/
def W : Subgroup (Perm X) where
  carrier := WS
  one_mem' := subset_WS (T := {1}) (by
    rintro _ rfl
    exact ⟨PP.one_mem, fun i => ⟨0, fun _ _ => rfl⟩, ⟨by simp, rfl⟩, fun y => lab_one y⟩) rfl
  mul_mem' {a b} ha hb := subset_WS (T := {g | ∃ a ∈ WS, ∃ b ∈ WS, g = a * b}) (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨h1, -, h3, h4⟩ := admissible_WS a ha
    obtain ⟨h1', -, h3', h4'⟩ := admissible_WS b hb
    refine ⟨PP.mul_mem h1 h1', fun i => ⟨0, fun m _ => by rw [Perm.mul_apply, WS_sp hb, WS_sp ha]⟩, ⟨?_, ?_⟩,
      fun y => ⟨_, h4 (b y), _, h4' y, lab_mul h1 h1' y⟩⟩
    · rw [Perm.coe_mul, Set.image_comp, h3'.1, h3.1]
    · rw [Perm.mul_apply, h3'.2, h3.2]) ⟨a, ha, b, hb, rfl⟩
  inv_mem' {a} ha := subset_WS (T := {g | g⁻¹ ∈ WS}) (by
    intro g hg
    obtain ⟨h1, -, h3, h4⟩ := admissible_WS _ hg
    have hP : g ∈ PP := by simpa using PP.inv_mem h1
    refine ⟨hP, fun i => ⟨0, fun m _ => ?_⟩, ⟨?_, ?_⟩, fun y => ?_⟩
    · conv_lhs => rw [← WS_sp hg i m, app_inv]
    · conv_lhs => rw [← h3.1, ← Set.image_comp]
      convert Set.image_id _
      exact funext fun x => app_inv g x
    · conv_lhs => rw [← h3.2, app_inv]
    · have := h4 (g y)
      rw [lab_inv hP, inv_app] at this
      exact this) (by simpa using ha)

theorem admissible_W : Admissible W := admissible_WS

theorem subset_W {T : Set (Perm X)} (hT : Admissible T) : T ⊆ W := subset_WS hT

section WBasic

variable {w : Perm X} (hw : w ∈ W)

include hw

theorem W_le_PP : w ∈ PP := (admissible_W w hw).1
theorem lab_mem_W (y : X) : lab w y ∈ W := (admissible_W w hw).2.2.2 y
theorem W_sp (i : Ix) (m : ℤ) : w (sp i m) = sp i m := WS_sp hw i m
theorem W_o : w o = o := W_sp hw _ _
theorem W_star : w star = star := W_sp hw _ _
theorem W_xi (a : Fin 3) : ∃ b, w (xi a) = xi b := exists_xi (admissible_W w hw).2.2.1.1 a
theorem W_comp (x : X) : comp (w x) = comp x := (comp_of_fix (W_le_PP hw) (W_sp hw _ 0) rfl).1
theorem W_ht (x : X) : ht (w x) = ht x := (comp_of_fix (W_le_PP hw) (W_sp hw _ 0) rfl).2

/-- (4.2) -/
theorem W_xi_eq (a : Fin 3) : w (xi a) = lab w star (xi a) :=
  have ⟨_, hb⟩ := W_xi (lab_mem_W hw star) a
  xi_eq_lab (W_le_PP hw) (W_star hw) hb

/-- An element of `W` maps a vertex that is not of the form `(i; a_m)` to another such vertex. -/
theorem W_eq_sp_iff {x : X} (i : Ix) (m : ℤ) : w x = sp i m ↔ x = sp i m :=
  ⟨fun h => w.injective (h.trans (W_sp hw i m).symm), fun h => h ▸ W_sp hw i m⟩

end WBasic

/-! ### Compactness -/

theorem continuousOn_lab (y : X) : ContinuousOn (fun g : Perm X => lab g y) PP := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_perm_iff]
  intro x
  have h : Continuous fun g : PP => last ((g : Perm X) (ch y x)) :=
    (continuous_of_discreteTopology (f := last)).comp ((continuous_eval (ch y x)).comp continuous_subtype_val)
  exact h.congr fun g => (lab_apply g.2 y x).symm

theorem isClosed_W : IsClosed (W : Set (Perm X)) := by
  refine isClosed_of_closure_subset ?_
  have hP : closure (W : Set (Perm X)) ⊆ PP :=
    closure_minimal (fun w hw => W_le_PP hw) isClosed_PP
  have hs : ∀ i m, closure (W : Set (Perm X)) ⊆ {g | g (sp i m) ∈ ({sp i m} : Set X)} := fun i m =>
    closure_minimal (fun w hw => W_sp hw i m) (isClosed_eval _ _)
  refine subset_W fun w hw => ⟨hP hw, fun i => ⟨0, fun m _ => hs i m hw⟩, ⟨?_, hs _ _ hw⟩, fun y => ?_⟩
  · have h1 : Set.MapsTo w (Set.range xi) (Set.range xi) := by
      rintro _ ⟨a, rfl⟩
      exact closure_minimal (t := {g | g (xi a) ∈ Set.range xi})
        (fun w hw => have ⟨b, hb⟩ := W_xi hw a; ⟨b, hb.symm⟩) (isClosed_eval _ _) hw
    exact ((Set.finite_range xi).image w).eq_of_subset_of_encard_le h1.image_subset
      (w.injective.encard_image (Set.range xi)).ge
  · have h1 := ((continuousOn_lab y).continuousWithinAt (hP hw)).mono
      (show (W : Set (Perm X)) ⊆ PP from fun w hw => W_le_PP hw)
    exact closure_mono (Set.image_subset_iff.2 fun w hw => lab_mem_W hw y) (h1.mem_closure_image hw)

/-- The orbits of `W` on `X` are finite. -/
theorem finite_orbit (x : X) : ∃ B : Set X, B.Finite ∧ ∀ w ∈ W, w x ∈ B := by
  refine ind (p := fun x => ∃ B : Set X, B.Finite ∧ ∀ w ∈ W, w x ∈ B) ?_ ?_ ?_ ?_ x
  · exact fun i m => ⟨{sp i m}, Set.finite_singleton _, fun w hw => W_sp hw i m⟩
  · exact ⟨Set.range xi, Set.finite_range _, fun w hw => have ⟨b, hb⟩ := W_xi hw 1; ⟨b, hb.symm⟩⟩
  · exact ⟨Set.range xi, Set.finite_range _, fun w hw => have ⟨b, hb⟩ := W_xi hw 2; ⟨b, hb.symm⟩⟩
  · rintro y x - ⟨B, hB, h⟩ ⟨C, hC, h'⟩
    refine ⟨Set.image2 ch B C, hB.image2 _ hC, fun w hw => ?_⟩
    rw [map_ch (W_le_PP hw)]
    exact ⟨_, h w hw, _, h' _ (lab_mem_W hw y), rfl⟩

/-- Lemma 3(a), first part: `W` is compact. -/
theorem isCompact_W : IsCompact (W : Set (Perm X)) := by
  choose B hB h using finite_orbit
  exact isCompact_of_finite isClosed_W (fun _ => W.inv_mem) B hB fun w hw x => h x w hw

instance : CompactSpace W := isCompact_iff_compactSpace.1 isCompact_W

instance : TDLCSC W where
  toSecondCountableTopology := TopologicalSpace.Subtype.secondCountableTopology _

/-- Lemma 3(a): every family of labels in `W` belongs to an element of `W`. -/
theorem exists_mem_W (h : X → W) : ∃ w ∈ W, ∀ y, lab w y = h y := by
  obtain ⟨g, hg, hl, hs⟩ := exists_perm (fun y => (h y : Perm X)) (fun _ => 0) 1 0 fun i m _ => W_o (h _).2
  have hs' : ∀ i m, 0 ≤ m → g (sp i m) = sp i m := fun i m hm => by simpa using hs i m hm
  refine ⟨g, subset_W (T := W ∪ {g}) (admissible_W.union ?_) (.inr rfl), hl⟩
  rintro _ rfl
  refine ⟨hg, fun i => ⟨0, hs' i⟩, xi_cond hg (hs' _ _ le_rfl) ?_, fun y => .inl (by rw [hl]; exact (h y).2)⟩
  rw [hl]; exact (admissible_W _ (h star).2).2.2.1

/-- The label at `y` as a map from `W` to `W`. -/
noncomputable def labW (w : W) (y : X) : W := ⟨lab w y, lab_mem_W w.2 y⟩

theorem continuous_labW : Continuous labW := by
  refine continuous_pi fun y => Continuous.subtype_mk ?_ _
  exact (continuousOn_lab y).comp_continuous continuous_subtype_val fun w => W_le_PP w.2

theorem labW_injective : Function.Injective labW := fun w w' h => Subtype.ext <|
  ext_labels (W_le_PP w.2) (W_le_PP w'.2) (fun i => ⟨0, by rw [W_sp w.2, W_sp w'.2]⟩) fun y =>
    congrArg Subtype.val (congrFun h y)

theorem labW_surjective : Function.Surjective labW := fun h => by
  obtain ⟨w, hw, hl⟩ := exists_mem_W h
  exact ⟨⟨w, hw⟩, funext fun y => Subtype.ext (hl y)⟩

/-- Lemma 3(a), second part: `w ↦ (w_y)_y` is a homeomorphism from `W` onto `W^X`. -/
noncomputable def labHomeo : W ≃ₜ (X → W) :=
  continuous_labW.homeoOfEquivCompactToT2 (f := Equiv.ofBijective labW ⟨labW_injective, labW_surjective⟩)

/-- The element of `W` with given labels. -/
noncomputable def wl (h : X → W) : W := labHomeo.symm h

theorem continuous_wl : Continuous wl := labHomeo.symm.continuous

theorem labW_wl (h : X → W) (y : X) : labW (wl h) y = h y := congrFun (labHomeo.apply_symm_apply h) y

@[simp] theorem lab_wl (h : X → W) (y : X) : lab (wl h : Perm X) y = h y := congrArg Subtype.val (labW_wl h y)

theorem W_ext {w w' : Perm X} (hw : w ∈ W) (hw' : w' ∈ W) (h : ∀ y, lab w y = lab w' y) : w = w' :=
  ext_labels (W_le_PP hw) (W_le_PP hw') (fun i => ⟨0, by rw [W_sp hw, W_sp hw']⟩) h

/-! ### Lemma 3(b) and 3(c) -/

/-- Lemma 3(b), second part. -/
theorem iota_mem_W (y : X) {h : Perm X} (hh : h ∈ W) : iota y h ∈ W := by
  classical
  obtain ⟨w, hw, hl⟩ := exists_mem_W fun z => if z = y then ⟨h, hh⟩ else 1
  rwa [← iota_ext (W_le_PP hw) (by rw [hl, ite_eq_left rfl]) (fun z hz => by rw [hl, ite_eq_right hz]; rfl)
    fun i => ⟨ht y, le_rfl, W_sp hw _ _⟩]

/-- Lemma 3(b), first part: `F ∩ W = F_0`. -/
theorem FF_mem_W_iff {e : Perm (Fin 3)} : FF e ∈ W ↔ e 0 = 0 := by
  constructor
  · intro h
    refine xi_injective ?_
    rw [← FF_xi]; exact W_o h
  · intro h
    refine subset_W (T := W ∪ {FF e}) (admissible_W.union ?_) (.inr rfl)
    rintro _ rfl
    refine ⟨FF_mem e, fun i => ⟨0, fun m hm => FF_fix e hm⟩, ⟨?_, by rw [← xi_zero, FF_xi, h]⟩, fun y => ?_⟩
    · ext x
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨e a, (FF_xi e a).symm⟩
      · rintro ⟨a, rfl⟩; exact ⟨xi (e⁻¹ a), ⟨_, rfl⟩, by rw [FF_xi]; exact congrArg xi (e.apply_symm_apply a)⟩
    · by_cases hy : y = X.star
      · rw [hy, lab_FF_star]; exact .inr rfl
      · rw [lab_FF_ne e hy]; exact .inl W.one_mem

/-- The subgroup `W^♭` of all elements of `W` that fix `Ξ` pointwise. -/
def Wb : Subgroup (Perm X) where
  carrier := {w | w ∈ W ∧ ∀ a, w (xi a) = xi a}
  one_mem' := ⟨W.one_mem, fun _ => rfl⟩
  mul_mem' ha hb := ⟨W.mul_mem ha.1 hb.1, fun x => by rw [Perm.mul_apply, hb.2, ha.2]⟩
  inv_mem' ha := ⟨W.inv_mem ha.1, fun x => by conv_lhs => rw [← ha.2 x, inv_app]⟩

theorem mem_Wb {w : Perm X} : w ∈ Wb ↔ w ∈ W ∧ ∀ a, w (xi a) = xi a := Iff.rfl

/-- Lemma 3(c): `W^♭` is open in `W`. -/
theorem isOpen_Wb : IsOpen (Wb.subgroupOf W : Set W) := by
  have : (Wb.subgroupOf W : Set W) = ⋂ a, (↑) ⁻¹' {g : Perm X | g (xi a) ∈ ({xi a} : Set X)} := by
    ext w
    simp only [Set.mem_iInter]
    exact ⟨fun h a => h.2 a, fun h => ⟨w.2, h⟩⟩
  rw [this]
  exact isOpen_iInter_of_finite fun a => (isOpen_eval _ _).preimage continuous_subtype_val

/-- The labels of a conjugate. -/
theorem lab_conj {g w : Perm X} (hg : g ∈ PP) (hw : w ∈ PP) (y : X) :
    lab (g * w * g⁻¹) (g y) = lab g (w y) * lab w y * (lab g y)⁻¹ := by
  rw [lab_mul (PP.mul_mem hg hw) (PP.inv_mem hg), lab_inv hg, inv_app, lab_mul hg hw]

theorem conj_mem_PP {g w : Perm X} (hg : g ∈ PP) (hw : w ∈ PP) : g * w * g⁻¹ ∈ PP :=
  PP.mul_mem (PP.mul_mem hg hw) (PP.inv_mem hg)

theorem inv_fix {g : Perm X} {x : X} (h : g x = x) : g⁻¹ x = x := by conv_lhs => rw [← h, inv_app]

/-- Lemma 3(c): `W^♭` is normalised by `F`. -/
theorem FF_conj_Wb (e : Perm (Fin 3)) {w : Perm X} (hw : w ∈ Wb) : FF e * w * (FF e)⁻¹ ∈ Wb := by
  have hx : ∀ {e : Perm (Fin 3)} {w}, w ∈ Wb → ∀ a, (FF e * w * (FF e)⁻¹) (xi a) = xi a := fun {e w} hw a => by
    rw [Perm.mul_apply, Perm.mul_apply, ← map_inv, FF_xi, hw.2, FF_xi, app_inv]
  refine ⟨subset_W (T := W ∪ {g | ∃ e, ∃ w ∈ Wb, g = FF e * w * (FF e)⁻¹}) (admissible_W.union ?_)
    (.inr ⟨e, w, hw, rfl⟩), hx hw⟩
  rintro _ ⟨e, w, hw, rfl⟩
  have hs : ∀ i m, 0 ≤ m → (FF e * w * (FF e)⁻¹) (sp i m) = sp i m := fun i m hm => by
    rw [Perm.mul_apply, Perm.mul_apply, inv_fix (FF_fix e (x := sp i m) hm), W_sp hw.1,
      FF_fix e (x := sp i m) hm]
  refine ⟨conj_mem_PP (FF_mem e) (W_le_PP hw.1), fun i => ⟨0, hs i⟩, ⟨?_, hx hw 0⟩, fun z => ?_⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, (hx hw a).symm⟩
    · rintro ⟨a, rfl⟩; exact ⟨xi a, ⟨a, rfl⟩, hx hw a⟩
  · obtain ⟨y, rfl⟩ := (FF e).surjective z
    rw [lab_conj (FF_mem e) (W_le_PP hw.1)]
    by_cases hy : y = X.star
    · subst hy
      rw [W_star hw.1, lab_FF_star]
      exact .inr ⟨e, _, ⟨lab_mem_W hw.1 _, fun a => by rw [← W_xi_eq hw.1, hw.2]⟩, rfl⟩
    · rw [lab_FF_ne e hy, lab_FF_ne e fun h => hy ((W_eq_sp_iff hw.1 _ _).1 h)]
      simpa using .inl (lab_mem_W hw.1 y)

/-- `W = W^♭ F_0`. -/
theorem exists_Wb_mul {w : Perm X} (hw : w ∈ W) : ∃ e : Perm (Fin 3), e 0 = 0 ∧ w * (FF e)⁻¹ ∈ Wb := by
  choose a ha using W_xi hw
  have hinj : Function.Injective a := fun x y h => xi_injective (w.injective (by rw [ha, ha, h]))
  let e : Perm (Fin 3) := Equiv.ofBijective a (Finite.injective_iff_bijective.1 hinj)
  have he : ∀ x, w (xi x) = xi (e x) := ha
  have h0 : e 0 = 0 := xi_injective (by rw [← he]; exact W_o hw)
  refine ⟨e, h0, W.mul_mem hw (W.inv_mem (FF_mem_W_iff.2 h0)), fun x => ?_⟩
  rw [Perm.mul_apply, ← map_inv, FF_xi, he, app_inv]

/-- The group `W^♭ F`. -/
noncomputable def WbF : Subgroup (Perm X) where
  carrier := {g | ∃ w ∈ Wb, ∃ e, g = w * FF e}
  one_mem' := ⟨1, Wb.one_mem, 1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨w, hw, e, rfl⟩ ⟨w', hw', e', rfl⟩
    exact ⟨w * (FF e * w' * (FF e)⁻¹), Wb.mul_mem hw (FF_conj_Wb e hw'), e * e', by rw [map_mul]; group⟩
  inv_mem' := by
    rintro _ ⟨w, hw, e, rfl⟩
    refine ⟨_, FF_conj_Wb e⁻¹ (Wb.inv_mem hw), e⁻¹, by rw [map_inv]; group⟩

/-- Lemma 3(c): `⟨W, F⟩ = W^♭ F`. -/
theorem closure_W_F : Subgroup.closure ((W : Set (Perm X)) ∪ Set.range FF) = WbF := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
  · rintro g (hg | ⟨e, rfl⟩)
    · obtain ⟨e, -, he⟩ := exists_Wb_mul hg
      exact ⟨_, he, e, by group⟩
    · exact ⟨1, Wb.one_mem, e, by simp⟩
  · rintro _ ⟨w, hw, e, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (.inl hw.1)) (Subgroup.subset_closure (.inr ⟨e, rfl⟩))

/-! ### Lemma 4 -/

/-- Lemma 4 for permutations with trivial labels, in particular for `b`, `c`, `t` and their inverses. -/
theorem tr_conj_W (π : Perm Ix) (k : ℤ) {w : Perm X} (hw : w ∈ W) : tr π k * w * (tr π k)⁻¹ ∈ W := by
  refine subset_W (T := W ∪ {g | ∃ w ∈ W, g = tr π k * w * (tr π k)⁻¹}) (admissible_W.union ?_)
    (.inr ⟨w, hw, rfl⟩)
  rintro _ ⟨w, hw, rfl⟩
  have hs : ∀ i m, (tr π k * w * (tr π k)⁻¹) (sp i m) = sp i m := fun i m => by
    rw [Perm.mul_apply, Perm.mul_apply, tr_inv, tr_sp, W_sp hw, tr_sp]; simp
  have hP := conj_mem_PP (tr_mem π k) (W_le_PP hw)
  have hl : ∀ z, lab (tr π k * w * (tr π k)⁻¹) z ∈ W := fun z => by
    obtain ⟨y, rfl⟩ := (tr π k).surjective z
    rw [lab_conj (tr_mem _ _) (W_le_PP hw)]
    simpa using lab_mem_W hw y
  exact ⟨hP, fun i => ⟨0, fun m _ => hs i m⟩, xi_cond hP (hs _ _) (admissible_W _ (hl star)).2.2.1,
    fun z => .inl (hl z)⟩

/-- `g` normalises `W`. -/
def Norm (g : Perm X) : Prop := ∀ w ∈ W, g * w * g⁻¹ ∈ W

theorem norm_one : Norm 1 := fun w hw => by simpa using hw
theorem norm_pb : Norm pb := fun _ => tr_conj_W _ _
theorem norm_pc : Norm pc := fun _ => tr_conj_W _ _
theorem norm_pt : Norm pt := fun _ => tr_conj_W _ _
theorem norm_pb_inv : Norm pb⁻¹ := by rw [pb, tr_inv]; exact fun _ => tr_conj_W _ _
theorem norm_pc_inv : Norm pc⁻¹ := by rw [pc, tr_inv]; exact fun _ => tr_conj_W _ _
theorem norm_pt_inv : Norm pt⁻¹ := by rw [pt, tr_inv]; exact fun _ => tr_conj_W _ _

theorem norm_of_labels {g : Perm X} (hg : g ∈ PP) (hs : ∀ x, 0 ≤ ht x → g x = x) (hx : ∀ a, g (xi a) = xi a)
    (h0 : ∀ i, lab g (sp i 0) = g ∨ Norm (lab g (sp i 0))) (h1 : ∀ y, (∀ i, y ≠ sp i 0) → lab g y = 1) :
    Norm g := by
  intro w hw
  refine subset_W (T := W ∪ {h | ∃ w ∈ W, h = g * w * g⁻¹}) (admissible_W.union ?_) (.inr ⟨w, hw, rfl⟩)
  rintro _ ⟨w, hw, rfl⟩
  have hw' : ∀ a, (g * w * g⁻¹) (xi a) = w (xi a) := fun a => by
    obtain ⟨b, hb⟩ := W_xi hw a
    rw [Perm.mul_apply, Perm.mul_apply, inv_fix (hx a), hb, hx]
  refine ⟨conj_mem_PP hg (W_le_PP hw), fun i => ⟨0, fun m hm => ?_⟩, ?_, fun z => ?_⟩
  · rw [Perm.mul_apply, Perm.mul_apply, inv_fix (hs (sp i m) hm), W_sp hw, hs (sp i m) hm]
  · refine ⟨?_, (hw' 0).trans (W_o hw)⟩
    refine (Set.image_congr ?_).trans (admissible_W _ hw).2.2.1.1
    rintro _ ⟨a, rfl⟩
    exact hw' a
  · obtain ⟨y, rfl⟩ := g.surjective z
    rw [lab_conj hg (W_le_PP hw)]
    by_cases hy : ∃ i, y = sp i 0
    · obtain ⟨i, rfl⟩ := hy
      rw [W_sp hw]
      rcases h0 i with h | h
      · rw [h]; exact .inr ⟨_, lab_mem_W hw _, rfl⟩
      · exact .inl (h _ (lab_mem_W hw _))
    · push Not at hy
      rw [h1 y hy, h1 _ fun i h => hy i ((W_eq_sp_iff hw _ _).1 h)]
      simpa using .inl (lab_mem_W hw y)

theorem lab_pf_sp (i : Ix) : lab pf (sp i 0) = pf ∨ lab pf (sp i 0) = pb ∨ lab pf (sp i 0) = pc ∨
    lab pf (sp i 0) = pt ∨ lab pf (sp i 0) = 1 := by
  by_cases h : ∃ (l : Fin 4) (q : ℤ), 0 ≤ q ∧ sp i 0 = sp (((l : ℕ) : ℤ), q) 0
  · obtain ⟨l, q, hq, h⟩ := h
    rw [h, lab_pf l hq]
    fin_cases l <;> simp [ps]
  · push Not at h
    exact .inr (.inr (.inr (.inr (lab_pf_other h))))

/-- Lemma 4 for `f`. -/
theorem norm_pf : Norm pf := by
  refine norm_of_labels pf_mem (fun _ => pf_fix) (fun a => pf_ist (comp_xi a)) (fun i => ?_) fun y hy =>
    lab_pf_other fun l q _ => hy _
  rcases lab_pf_sp i with h | h | h | h | h
  · exact .inl h
  · exact .inr (h ▸ norm_pb)
  · exact .inr (h ▸ norm_pc)
  · exact .inr (h ▸ norm_pt)
  · exact .inr (h ▸ norm_one)

/-- Lemma 4 for `f⁻¹`. -/
theorem norm_pf_inv : Norm pf⁻¹ := by
  have hl : ∀ y, lab pf⁻¹ y = (lab pf (pf⁻¹ y))⁻¹ := lab_inv pf_mem
  refine norm_of_labels (PP.inv_mem pf_mem) (fun _ h => inv_fix (pf_fix h))
    (fun a => inv_fix (pf_ist (comp_xi a))) (fun i => ?_) fun y hy => ?_
  · rw [hl, inv_fix (pf_fix (ht_sp i 0).ge)]
    rcases lab_pf_sp i with h | h | h | h | h
    · exact .inl (by rw [h])
    · exact .inr (h ▸ norm_pb_inv)
    · exact .inr (h ▸ norm_pc_inv)
    · exact .inr (h ▸ norm_pt_inv)
    · exact .inr (h ▸ by simpa using norm_one)
  · rw [hl, lab_pf_other, inv_one]
    intro l q _ h
    exact hy (((l : ℕ) : ℤ), q) (by rw [← app_inv pf y, h, pf_fix (ht_sp _ 0).ge])

end NonElementaryGroupWithoutSimpleSections
