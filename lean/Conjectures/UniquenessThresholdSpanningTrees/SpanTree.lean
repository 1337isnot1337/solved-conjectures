import Conjectures.MinimalSpanningForests
import Conjectures.UniquenessThresholdSpanningTrees.Extinct
import Conjectures.UniquenessThresholdSpanningTrees.Graph

/-!
# The random spanning tree

A random configuration is made from independent labels on `Γ` and a uniform element of `ℤ/3`. The
position `0` in a coset of `⟨ω⟩` or `⟨η⟩` is the element with the largest label. So in each of these
cycles the edge that starts at the largest label is deleted. The type of a vertex is its image under
a homomorphism from `Γ` to `ℤ/3`, plus the uniform element. The law of the tree is invariant
(`hasInvariantSpanningTree`).
-/

open MeasureTheory Set Monoid
open MinimalSpanningForests (ltr HasInvariantSpanningTree cayTr pull sub_pull measurableSet_isTree)
open WiredMinimalSpanningForestEnds (sub)

namespace UniquenessThresholdSpanningTrees

lemma gn_pow_injective : ∀ i j : ZMod 3, gn ^ i.val = gn ^ j.val → i = j := by decide

noncomputable section

open scoped Classical

/-! ## Translations of labels -/

/-- The translate of the labels. -/
def shv (g : G) : Lb ≃ᵐ Lb :=
  MeasurableEquiv.piCongrLeft (fun _ ↦ unitInterval) (Equiv.mulLeft g).symm

lemma shv_apply (g : G) (U : Lb) (x : G) : shv g U x = U (g * x) := by
  have := Equiv.piCongrLeft_apply_apply (fun _ : G ↦ unitInterval) (Equiv.mulLeft g).symm U (g * x)
  rwa [show (Equiv.mulLeft g).symm (g * x) = x from inv_mul_cancel_left g x] at this

lemma measurePreserving_shv (g : G) : MeasurePreserving (shv g) lw lw :=
  ⟨(shv g).measurable, Measure.infinitePi_map_piCongrLeft
    (fun _ : G ↦ (volume : Measure unitInterval)) (Equiv.mulLeft g).symm⟩

/-- Almost surely all labels are different. -/
lemma ae_inj : ∀ᵐ U ∂lw, Function.Injective U := by
  have h : ∀ᵐ U ∂lw, ∀ x y : G, x ≠ y → U x ≠ U y := by
    refine ae_all_iff.2 fun x ↦ ae_all_iff.2 fun y ↦ ?_
    by_cases hxy : x = y
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hxy h
    have hind := (ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : G ↦ (volume : Measure unitInterval)) (X := fun _ u ↦ u)
      fun _ ↦ measurable_id).indepFun hxy
    have hmap : ∀ a : G, lw.map (fun U : Lb ↦ U a) = volume := fun a ↦
      Measure.infinitePi_map_eval (fun _ : G ↦ (volume : Measure unitInterval)) a
    have h := hind.map_prod_eq_prod_map_map (measurable_pi_apply x).aemeasurable
      (measurable_pi_apply y).aemeasurable
    change lw.map (fun U : Lb ↦ (U x, U y)) =
      (lw.map fun U : Lb ↦ U x).prod (lw.map fun U : Lb ↦ U y) at h
    rw [hmap, hmap] at h
    have hdiag : MeasurableSet {z : unitInterval × unitInterval | z.1 = z.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have h0 : ((volume : Measure unitInterval).prod volume) {z | z.1 = z.2} = 0 := by
      rw [Measure.measure_prod_null hdiag]
      refine Filter.Eventually.of_forall fun u ↦ ?_
      have : Prod.mk u ⁻¹' {z : unitInterval × unitInterval | z.1 = z.2} = {u} := by
        ext v; exact eq_comm
      change volume (Prod.mk u ⁻¹' {z : unitInterval × unitInterval | z.1 = z.2}) = 0
      rw [this]
      exact measure_singleton u
    rw [← h, Measure.map_apply (by fun_prop) hdiag] at h0
    rw [ae_iff]
    refine (congrArg _ (Set.ext fun U ↦ ?_)).trans h0
    exact ⟨fun h ↦ not_not.1 fun h' ↦ h fun _ ↦ h', fun h h' ↦ h' hxy h⟩
  exact h.mono fun U hU x y hxy ↦ by_contra fun hne ↦ hU x y hne hxy

/-! ## Positions in cycles -/

section Pos

variable (s : G) (N : ℕ) [NeZero N]

/-- The largest label in the coset `x ⟨s⟩` is at `x s ^ m`. -/
def Mx (U : Lb) (x : G) (m : ZMod N) : Prop := ∀ j, j ≠ m → U (x * s ^ j.val) < U (x * s ^ m.val)

/-- The position of `x` in its coset relative to the largest label. -/
def cp (U : Lb) (x : G) : ZMod N := if h : ∃ m, Mx s N U x m then -h.choose else 0

variable {s N}

omit [NeZero N] in
lemma Mx.unique {U : Lb} {x : G} {m m' : ZMod N} (h : Mx s N U x m) (h' : Mx s N U x m') :
    m = m' :=
  by_contra fun hne ↦ lt_asymm (h m' (Ne.symm hne)) (h' m hne)

lemma cp_eq {U : Lb} {x : G} {m : ZMod N} (h : Mx s N U x m) : cp s N U x = -m := by
  have h1 : ∃ m, Mx s N U x m := ⟨m, h⟩
  rw [cp, dite_eq_left h1, h1.choose_spec.unique h]

lemma cp_step (hs : s ^ N = 1) (hi : Function.Injective fun j : ZMod N ↦ s ^ j.val) {U : Lb}
    (hU : Function.Injective U) (x : G) : cp s N U (x * s) = cp s N U x + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, Mx s N U x m := by
    obtain ⟨m, hm⟩ := Finite.exists_max fun j : ZMod N ↦ U (x * s ^ j.val)
    exact ⟨m, fun j hj ↦ lt_of_le_of_ne (hm j) fun h ↦ hj (hi (mul_left_cancel (hU h)))⟩
  have h1 : ∀ j : ZMod N, x * s * s ^ j.val = x * s ^ (j + 1).val := fun j ↦ by
    rw [mul_assoc, ← pow_succ', pow_eq_pow_mod _ hs, ZMod.val_add, ZMod.val_one_eq_one_mod,
      Nat.add_mod_mod]
  have h2 : Mx s N U (x * s) (m - 1) := fun j hj ↦ by
    rw [h1, h1, sub_add_cancel]
    exact hm _ fun h ↦ hj (eq_sub_of_add_eq h)
  rw [cp_eq hm, cp_eq h2]; ring

lemma cp_shv (g : G) (U : Lb) (x : G) : cp s N (shv g U) x = cp s N U (g * x) := by
  have : Mx s N (shv g U) x = Mx s N U (g * x) := funext fun m ↦ by
    simp only [Mx, shv_apply, mul_assoc]
  unfold cp
  rw [this]

lemma measurableSet_Mx (x : G) (m : ZMod N) : MeasurableSet {U : Lb | Mx s N U x m} := by
  have : {U : Lb | Mx s N U x m} =
      ⋂ j, ⋂ _ : j ≠ m, {U : Lb | U (x * s ^ j.val) < U (x * s ^ m.val)} := by
    ext U; simp [Mx]
  rw [this]
  exact .iInter fun j ↦ .iInter fun _ ↦
    measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

lemma measurableSet_cp (x : G) : MeasurableSet {U : Lb | cp s N U x ≠ 0} := by
  have : {U : Lb | cp s N U x ≠ 0} = ⋃ m, ⋃ _ : m ≠ 0, {U : Lb | Mx s N U x m} := by
    ext U
    simp only [mem_iUnion]
    refine ⟨fun h ↦ ?_, fun ⟨m, h1, h2⟩ ↦ ?_⟩
    · by_cases h1 : ∃ m, Mx s N U x m
      · obtain ⟨m, hm⟩ := h1
        refine ⟨m, fun h2 ↦ h ?_, hm⟩
        rw [cp_eq hm, h2, neg_zero]
      · exact (h (dite_eq_right h1)).elim
    · change cp s N U x ≠ 0
      rw [cp_eq h2]; exact neg_ne_zero.2 h1
  rw [this]
  exact .iUnion fun m ↦ .iUnion fun _ ↦ measurableSet_Mx x m

end Pos

/-! ## Types -/

/-- The homomorphism from `C'` to `ℤ/3` with `ζ ↦ 1` and `ζ' ↦ -1`. -/
def chZ : C →* Z3 := CoprodI.lift fun t : Bool ↦
  (if t then MonoidHom.id Z3 else invMonoidHom : Z3 →* Z3)

lemma chZ_true (u : Z3) : chZ (ltr true u) = u := CoprodI.lift_of _ _

lemma chZ_false (u : Z3) : chZ (ltr false u) = u⁻¹ := CoprodI.lift_of _ _

lemma chZ_cc : (1 : C →* Z3) cc = chZ cc := by
  rw [cc, map_mul chZ, chZ_true, chZ_false, mul_inv_cancel]; rfl

/-- The homomorphism from `Γ` to `ℤ/3` with `ζ ↦ 1` and `ζ' ↦ -1` that is trivial on `Λ`. -/
def chG : G →* Z3 := gLift (aLift 1 chZ chZ_cc) 1 fun c ↦ (aLift_aC 1 chZ chZ_cc c).symm

lemma chG_aZ (c : C) : chG (gA (aZ c)) = chZ c :=
  (gLift_gA _ _ _ _).trans (aLift_aZ 1 chZ chZ_cc c)

lemma chG_zG : chG zG = gn := (chG_aZ _).trans (chZ_true _)

lemma chG_yG : chG yG = gn⁻¹ := (chG_aZ _).trans (chZ_false _)

/-! ## The random tree -/

/-- The random configuration. -/
def cfg (t : ZMod 3) (U : Lb) : Cf where
  s1 := cp wG nn U
  s2 := cp nG 3 U
  ty x := (chG x).toAdd + t
  bt := bit U

lemma cfg_ok {U : Lb} (hU : Function.Injective U) (t : ZMod 3) : (cfg t U).Ok where
  h1 := cp_step wG_pow (fun i j h ↦ by
    simp only [wG_pow_eq, ZMod.natCast_zmod_val] at h
    exact om_inj.1 (gL_injective h)) hU
  h2 := cp_step nG_pow (fun i j h ↦ by
    simp only [nG, ← map_pow] at h
    exact gn_pow_injective i j (et_inj.1 (gL_injective h))) hU
  h3 x := by
    change (chG (x * zG)).toAdd + t = (chG x).toAdd + t + 1
    rw [map_mul, chG_zG, toAdd_mul, add_right_comm]; rfl
  h4 x := by
    change (chG (x * yG)).toAdd + t = (chG x).toAdd + t - 1
    rw [map_mul, chG_yG, toAdd_mul, add_right_comm, sub_eq_add_neg]; rfl

lemma te_cfg (g : G) (t : ZMod 3) (U : Lb) (a b : G) :
    Te (cfg t (shv g U)) a b ↔ Te (cfg (t - (chG g).toAdd) U) (g * a) (g * b) := by
  have e1 : ∀ x, (cfg t (shv g U)).s1 x = (cfg (t - (chG g).toAdd) U).s1 (g * x) := cp_shv g U
  have e2 : ∀ x, (cfg t (shv g U)).s2 x = (cfg (t - (chG g).toAdd) U).s2 (g * x) := cp_shv g U
  have e3 : ∀ x, (cfg t (shv g U)).ty x = (cfg (t - (chG g).toAdd) U).ty (g * x) := fun x ↦ by
    change (chG x).toAdd + t = (chG (g * x)).toAdd + (t - (chG g).toAdd)
    rw [map_mul, toAdd_mul]; ring
  have e4 : ∀ x, (cfg t (shv g U)).bt x = (cfg (t - (chG g).toAdd) U).bt (g * x) := fun x ↦ by
    change decide _ = decide _
    rw [shv_apply]
  unfold Te
  rw [e1, e2, mul_assoc g a, mul_right_inj, mul_assoc g a, mul_right_inj]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  refine (Equiv.mulLeft g).exists_congr fun f ↦ ?_
  rw [e3, e4, Equiv.coe_mulLeft]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · rw [mul_assoc g, mul_assoc g, mul_right_inj]
  · split_ifs
    · rw [mul_right_inj]
    · rw [mul_assoc g, mul_right_inj]

/-- The edge set of the random tree. -/
def Es (R : ℕ) (t : ZMod 3) (U : Lb) : Set (SimpleGraph.mulCayley (gens R)).edgeSet :=
  {e | ∃ a b, (e : Sym2 G) = s(a, b) ∧ Te (cfg t U) a b}

lemma te_adj {R : ℕ} (hR : 1 ≤ R) {q : Cf} {a b : G} (h : Te q a b) : (Gr R).Adj a b := by
  have h1 : ∀ z u x, u ≠ 1 → (Gr R).Adj x (x * gA (lt z true u)) := fun z u x hu ↦
    ad_adj ⟨_, B1_sub hR (lt_mem _ _ _), fun h ↦ hu (by
      have h2 := congrArg rho h
      have h3 : rho (lt z true u) = ltr true u := by cases z <;> simp [lt]
      rw [h3, map_one] at h2
      exact MinimalSpanningForests.ltr_eq_one.1 h2), rfl⟩
  have hz : ∀ x, (Gr R).Adj x (x * zG) := fun x ↦ h1 false gn x (by decide)
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨f, -, rfl, rfl⟩
  · exact w_adj R a
  · have := h1 true gn a (by decide)
    rwa [show gA (lt true true gn) = nG by rw [nG, ← jL_true, gL_jL]; rfl] at this
  · split_ifs
    · have := hz (f * zG * zG)
      rwa [z3_pow_mul zG_pow] at this
    · exact (hz _).symm

lemma sub_Es {R : ℕ} (hR : 1 ≤ R) (t : ZMod 3) (U : Lb) :
    sub (SimpleGraph.mulCayley (gens R)) (Es R t U) = TG (cfg t U) := by
  ext a b
  constructor
  · rintro ⟨h, c, d, h1, h2⟩
    refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨h.ne, ?_⟩
    rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl h2, Or.inr h2]
  · intro h
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with h | h
    · exact ⟨te_adj hR h, a, b, rfl, h⟩
    · exact ⟨(te_adj hR h).symm, b, a, Sym2.eq_swap, h⟩

lemma Es_shv (R : ℕ) (g : G) (t : ZMod 3) (U : Lb) :
    pull (cayTr (gens R) g) (Es R (t - (chG g).toAdd) U) = Es R t (shv g U) := by
  ext ⟨e, he⟩
  induction e using Sym2.ind with
  | h a b =>
    have h1 : ((cayTr (gens R) g).mapEdgeSet ⟨s(a, b), he⟩ : Sym2 G) = s(g * a, g * b) := rfl
    change (∃ c d, ((cayTr (gens R) g).mapEdgeSet ⟨s(a, b), he⟩ : Sym2 G) = s(c, d) ∧ _) ↔
      ∃ c d, s(a, b) = s(c, d) ∧ _
    rw [h1]
    constructor
    · rintro ⟨c, d, h2, h3⟩
      rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨a, b, rfl, (te_cfg _ _ _ _ _).2 h3⟩
      · exact ⟨b, a, Sym2.eq_swap, (te_cfg _ _ _ _ _).2 h3⟩
    · rintro ⟨c, d, h2, h3⟩
      have h4 := (te_cfg _ _ _ _ _).1 h3
      rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, _, rfl, h4⟩
      · exact ⟨_, _, Sym2.eq_swap, h4⟩

lemma measurable_Es (R : ℕ) (t : ZMod 3) : Measurable (Es R t) := by
  refine measurable_set_iff.2 fun e ↦ measurableSet_setOfPred.1 ?_
  have mb : ∀ x b, MeasurableSet {U : Lb | bit U x = b} := fun x b ↦
    Fm_le univ _ (measurableSet_bit (mem_univ x) b)
  have h1 : ∀ a b, MeasurableSet {U : Lb | Te (cfg t U) a b} := fun a b ↦ by
    have h2 : {U : Lb | Te (cfg t U) a b} =
        ({U | b = a * wG} ∩ {U | cp wG nn U a ≠ 0}) ∪ (({U | b = a * nG} ∩ {U | cp nG 3 U a ≠ 0}) ∪
          ⋃ f, ({U | (chG f).toAdd + t = 0 ∧ a = f * zG * zG} ∩
            (({U | bit U f = true} ∩ {U | b = f}) ∪ ({U | bit U f = false} ∩ {U | b = f * zG})))) := by
      ext U
      simp only [mem_union, mem_iUnion, mem_inter_iff]
      refine or_congr Iff.rfl (or_congr Iff.rfl (exists_congr fun f ↦ ?_))
      rw [← and_assoc]
      refine and_congr Iff.rfl ?_
      change (b = if bit U f = true then f else f * zG) ↔
        (bit U f = true ∧ b = f) ∨ (bit U f = false ∧ b = f * zG)
      cases bit U f <;> simp
    rw [h2]
    exact ((MeasurableSet.const _).inter (measurableSet_cp a)).union
      (((MeasurableSet.const _).inter (measurableSet_cp a)).union (.iUnion fun f ↦
        (MeasurableSet.const _).inter (((mb f true).inter (.const _)).union
          ((mb f false).inter (.const _)))))
  have h3 : {U : Lb | e ∈ Es R t U} = ⋃ a, ⋃ b, ({U | (e : Sym2 G) = s(a, b)} ∩
      {U | Te (cfg t U) a b}) := by
    ext U; simp only [mem_iUnion]; rfl
  rw [h3]
  exact .iUnion fun a ↦ .iUnion fun b ↦ (MeasurableSet.const _).inter (h1 a b)

/-- **Section 2.** The Cayley graph has a random spanning tree whose law is invariant under the
group. -/
theorem hasInvariantSpanningTree {R : ℕ} (hR : 1 ≤ R) : HasInvariantSpanningTree (gens R) := by
  have h3 : (3 : ENNReal)⁻¹ * 3 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  refine ⟨(3 : ENNReal)⁻¹ • ∑ t : ZMod 3, lw.map (Es R t), ⟨?_⟩, ?_, fun g ↦ ?_⟩
  · have h1 : ∀ t, lw.map (Es R t) univ = 1 := fun t ↦ by
      rw [Measure.map_apply (measurable_Es R t) MeasurableSet.univ]; exact measure_univ
    rw [Measure.smul_apply, Measure.finsetSum_apply, Finset.sum_congr rfl fun t _ ↦ h1 t]
    simpa using h3
  · refine Measure.ae_smul_measure ?_ _
    rw [ae_iff, Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    refine ae_iff.1 ((ae_map_iff (measurable_Es R t).aemeasurable measurableSet_isTree).2 ?_)
    filter_upwards [ae_inj, ae_Ex'] with U h1 h2
    rw [sub_Es hR]
    exact isTree_TG _ (cfg_ok h1 t) h2
  · have mp := MinimalSpanningForests.measurable_pull (cayTr (gens R) g)
    have h0 := Measure.map_finset_sum' (m := fun t ↦ lw.map (Es R t)) mp.aemeasurable
    rw [Measure.map_smul _ mp.aemeasurable, h0]
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight (chG g).toAdd) _ _ fun t ↦ ?_
    rw [Measure.map_map mp (measurable_Es R t)]
    have h1 : pull (cayTr (gens R) g) ∘ Es R t = Es R (t + (chG g).toAdd) ∘ shv g := by
      funext U
      have := Es_shv R g (t + (chG g).toAdd) U
      rwa [add_sub_cancel_right] at this
    rw [h1, ← Measure.map_map (measurable_Es R _) (shv g).measurable,
      (measurePreserving_shv g).map_eq]
    rfl

end

end UniquenessThresholdSpanningTrees
