import Conjectures.UniquenessThresholdSpanningTrees.Nodes

/-!
# The probability of a chain

The conditions on the other faces of different nodes depend on disjoint sets of edges, and they do
not depend on the `A`-edges of the face `A`. The theorem `law_EV_le` bounds the probability that
given vertices of `A` are bad and given nodes are weak by a product of weights.
-/

open MeasureTheory Set
open scoped ENNReal
open WiredMinimalSpanningForestEnds (Labels law openGraph)
open MinimalSpanningForests (ltr law_closed measure_inter_of_disjoint dependsOn_mono)

namespace UniquenessThresholdSpanningTrees

variable {R : ℕ} {p : ℝ}

/-- The edges in the bush of the other face of a node, and the edges from there to `A`. -/
def Tz (R : ℕ) (z : Nod) : Set (Gr R).edgeSet :=
  {e | (∀ v ∈ (e : Sym2 G), v ∈ Bu z ∨ fc v = fc 1) ∧ ∃ v ∈ (e : Sym2 G), v ∈ Bu z}

lemma fc_notMem_Bu {z : Nod} {x : G} (hx : x ∈ Bu z) (h : fc x = fc 1) : False := by
  refine vv_ne z.1 (Eq.trans (Eq.symm hx) ((la_fc h).trans ?_))
  rw [← map_one gA]; exact la_gA _ _

lemma Tz_disjoint {z z' : Nod} (h : z ≠ z') : Disjoint (Tz R z) (Tz R z') := by
  refine disjoint_left.2 fun e he he' ↦ ?_
  obtain ⟨v, hv, hz⟩ := he.2
  rcases he'.1 v hv with h1 | h1
  exacts [disjoint_left.1 (Bu_disjoint h) hz h1, fc_notMem_Bu hz h1]

lemma Tz_disjoint_face (z : Nod) : Disjoint (eIn R {y | fc y = fc 1}) (Tz R z) := by
  refine disjoint_left.2 fun e he he' ↦ ?_
  obtain ⟨v, hv, hz⟩ := he'.2
  exact fc_notMem_Bu hz (he v hv)

lemma eIn_subset_Tz {z : Nod} {U : Set G} (hU : U ⊆ Bu z) : eIn R U ⊆ Tz R z := fun e he ↦ by
  obtain ⟨v, hv⟩ := exists_mem e
  exact ⟨fun w hw ↦ Or.inl (hU (he w hw)), v, hv, hU (he v hv)⟩

lemma la_sw (a : A) (t : Bool) (x : G) : la (gA a * sw t) x = ve 1 ↔ la (gA a) x = vv t := by
  rw [la, mul_inv_rev, mul_assoc, sw, ← map_inv, lab_gL_mul, inv_smul_eq_iff, smul_ve, mul_one]; rfl

lemma eG_mem_Bu (t : Bool) (a : A) (u : Z3) : eG t a u ∈ Bu (nd t a) := by
  rw [mem_Bu, eG_eq, la_mul_gA, sw, la_gL]; rfl

lemma eF_fc (t : Bool) (a : A) (u : Z3) : fc (eF t a u) = fc 1 := by
  rw [eF, ← one_mul (gA _), fc_mul_gA]

lemma eF_injective (t : Bool) (a : A) : Function.Injective (eF t a) := fun u v h ↦ by
  have := aC_injective (mul_left_cancel (gA_injective h))
  exact Monoid.CoprodI.of_injective (M := fun _ : Bool ↦ Z3) _ this

lemma Wg_dependsOn (p : ℝ) (N : ℕ) (t : Bool) (a : A) :
    DependsOn (· ∈ Wg R p N t a) (Tz R (nd t a)) := by
  intro ω ω' h
  refine propext (or_congr (forall_congr' fun u ↦ not_congr (openGraph_congr fun h' ↦ h _ ⟨?_, ?_⟩))
    (or_congr (exists_congr fun u ↦ not_congr (Eq.to_iff ?_)) (Eq.to_iff ?_)))
  · intro v hv
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    exacts [Or.inr (eF_fc _ _ _), Or.inl (eG_mem_Bu _ _ _)]
  · exact ⟨_, Sym2.mem_mk_right _ _, eG_mem_Bu _ _ _⟩
  · refine good_dependsOn p _ fun e he ↦ h e (eIn_subset_Tz (fun y (hy : fc y = _) ↦ ?_) he)
    rw [mem_Bu, la_fc hy, ← mem_Bu]; exact eG_mem_Bu _ _ _
  · refine CrN_dependsOn N _ _ fun e he ↦ h e (eIn_subset_Tz (fun y hy ↦ ?_) he)
    rw [mem_Bu]; exact (la_sw a t y).1 hy

lemma measurableSet_openGraph (p : ℝ) (x y : G) :
    MeasurableSet {ω : Om R | (openGraph ω p).Adj x y} :=
  MinimalSpanningForests.measurableSet_openAdj p x y

lemma measurableSet_Wg (N : ℕ) (t : Bool) (a : A) : MeasurableSet (Wg R p N t a) := by
  have : Wg R p N t a = (⋂ u, {ω | (openGraph ω p).Adj (eF t a u) (eG t a u)}ᶜ) ∪
      ((⋃ u, {ω | ¬ good ω p (eG t a u)}) ∪ CrN R p N (gA a * sw t) (!t)) := by
    ext ω; simp [Wg]
  rw [this]
  exact (MeasurableSet.iInter fun u ↦ (measurableSet_openGraph p _ _).compl).union
    ((MeasurableSet.iUnion fun u ↦ measurableSet_bad p _).union (measurableSet_CrN _ _ _))

/-- The bound for the probability of the conditions on the other face of a node. -/
noncomputable def rr (R : ℕ) (p : ℝ) (χ : ℝ≥0∞) : ℝ≥0∞ := qc p ^ 3 + (3 * eps R + χ)

lemma law_Wg_le (hM : Big R) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) {N : ℕ} {χ : ℝ≥0∞}
    (hχ : ∀ t, law (Gr R) (CrN R p N 1 t) ≤ χ) (t : Bool) (a : A) :
    law (Gr R) (Wg R p N t a) ≤ rr R p χ := by
  classical
  have e : Wg R p N t a = {ω | ∀ u, ¬ (openGraph ω p).Adj (eF t a u) (eG t a u)} ∪
      ((⋃ u, {ω | ¬ good ω p (eG t a u)}) ∪ CrN R p N (gA a * sw t) (!t)) := by
    ext ω; simp [Wg]
  rw [e]
  refine (measure_union_le _ _).trans (add_le_add ?_ ((measure_union_le _ _).trans
    (add_le_add ?_ ?_)))
  · obtain ⟨b, hb, hbe⟩ : ∃ b : Z3 → (Gr R).edgeSet, Function.Injective b ∧
        ∀ u, (b u : Sym2 G) = s(eF t a u, eG t a u) := by
      cases t
      · refine ⟨fun u ↦ bE R (eG false a u), fun u v h ↦ eF_injective false a
          (mul_right_cancel (b := sw false) (bE_inj h)), fun u ↦ ?_⟩
        change s(eG false a u, eG false a u * wG) = _
        have e : eG false a u * wG = eF false a u := by
          rw [eG, sw, si, Bool.cond_false, om_neg, map_inv, wG, inv_mul_cancel_right]
        rw [e, Sym2.eq_swap]
      · exact ⟨fun u ↦ bE R (eF true a u), fun u v h ↦ eF_injective true a (bE_inj h), fun u ↦ rfl⟩
    have h := law_closed (G := Gr R) (by linarith) h1 (Finset.univ.map ⟨b, hb⟩)
    rw [Finset.card_map] at h
    refine (measure_mono fun ω hω ↦ ?_).trans h.le
    intro e' he'
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 he'
    by_contra hcon
    have hadj : (Gr R).Adj (eF t a u) (eG t a u) := by
      have := (b u).2; rw [hbe] at this; exact this
    refine hω u ⟨hadj, ?_⟩
    have : (⟨s(eF t a u, eG t a u), hadj⟩ : (Gr R).edgeSet) = b u := Subtype.ext (hbe u).symm
    rw [this]; exact not_lt.1 hcon
  · refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (eps R)
      fun u _ ↦ law_bad_one hM h0 h1 _).trans (le_of_eq ?_))
    rw [nsmul_eq_mul, show (Finset.univ : Finset Z3).card = 3 by decide]; rfl
  · rw [law_CrN]; exact hχ _

/-- The eighth root of `ε`. -/
noncomputable def q8 (R : ℕ) : ℝ≥0∞ := ENNReal.ofReal (epsR R ^ (1 / 8 : ℝ))

lemma q8_pow (R : ℕ) : q8 R ^ 8 = eps R := by
  rw [q8, ← ENNReal.ofReal_pow (Real.rpow_nonneg (epsR_nonneg R) _), ← Real.rpow_natCast,
    ← Real.rpow_mul (epsR_nonneg R), eps]
  norm_num

lemma q8_le_one (hM : Big R) : q8 R ≤ 1 := by
  rw [q8, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one (epsR_nonneg R)
    (hM.epsR_le.trans (by norm_num)) (by norm_num))

open scoped Classical in
/-- **The probability of a chain.** -/
theorem law_Wk_le (hM : Big R) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) {N : ℕ} {χ : ℝ≥0∞}
    (hχ : ∀ t, law (Gr R) (CrN R p N 1 t) ≤ χ) (V : Finset A) (Y : Finset Nod) :
    law (Gr R) {ω | (∀ a ∈ V, ¬ good ω p (gA a)) ∧ ∀ z ∈ Y, ω ∈ Wk R p N z.1 (rp z)} ≤
      (q8 R ^ 6) ^ V.card * (3 * q8 R + rr R p χ) ^ Y.card := by
  let w : Option Z3 → ℝ≥0∞ := fun o ↦ o.elim (rr R p χ) fun _ ↦ q8 R
  let pnt : (Y → Option Z3) → Y → A := fun U z ↦ rp z.1 * aC (ltr z.1.1 ((U z).getD 1))
  let so : (Y → Option Z3) → Finset Y := fun U ↦ Finset.univ.filter fun z ↦ U z ≠ none
  let X : (Y → Option Z3) → Finset A := fun U ↦ V ∪ (so U).image (pnt U)
  let E : (Y → Option Z3) → Set (Om R) := fun U ↦
    {ω | ∀ x ∈ (X U).image gA, ¬ good ω p x} ∩
      ⋂ z ∈ Finset.univ.filter (fun z : Y ↦ U z = none), Wg R p N z.1.1 (rp z.1)
  have hsub : {ω : Om R | (∀ a ∈ V, ¬ good ω p (gA a)) ∧ ∀ z ∈ Y, ω ∈ Wk R p N z.1 (rp z)} ⊆
      ⋃ U, E U := by
    rintro ω ⟨hV, hY⟩
    have : ∀ z : Y, ∃ o : Option Z3, (o = none → ω ∈ Wg R p N z.1.1 (rp z.1)) ∧
        (o ≠ none → ¬ good ω p (eF z.1.1 (rp z.1) (o.getD 1))) := by
      intro z
      rcases hY z.1 z.2 with ⟨u, hu⟩ | h
      · exact ⟨some u, fun h ↦ (Option.some_ne_none u h).elim, fun _ ↦ hu⟩
      · exact ⟨none, fun _ ↦ h, fun h ↦ (h rfl).elim⟩
    choose U h2 h3 using this
    refine mem_iUnion.2 ⟨U, ?_, mem_iInter₂.2 fun z hz ↦ h2 z (Finset.mem_filter.1 hz).2⟩
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
    rcases Finset.mem_union.1 hb with hb | hb
    · exact hV b hb
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hb
      exact h3 z (Finset.mem_filter.1 hz).2
  have hE : ∀ U, law (Gr R) (E U) ≤ (q8 R ^ 6) ^ V.card * ∏ z, w (U z) := by
    intro U
    have hdep : DependsOn (· ∈ {ω : Om R | ∀ x ∈ (X U).image gA, ¬ good ω p x})
        (eIn R {y | fc y = fc 1}) := by
      intro ω ω' h
      refine propext (forall₂_congr fun x hx ↦ not_congr (Eq.to_iff ?_))
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hx
      refine good_dependsOn p _ fun e he ↦ h e (eIn_mono (fun y (hy : fc y = _) ↦ ?_) he)
      exact hy.trans (by rw [← one_mul (gA b), fc_mul_gA])
    have hdepW : ∀ z ∈ Finset.univ.filter (fun z : Y ↦ U z = none),
        DependsOn (· ∈ Wg R p N z.1.1 (rp z.1)) (Tz R z.1) := fun z _ ↦ by
      have := Wg_dependsOn (R := R) p N z.1.1 (rp z.1)
      rwa [nd_rp] at this
    have hi : law (Gr R) (E U) = law (Gr R) {ω | ∀ x ∈ (X U).image gA, ¬ good ω p x} *
        law (Gr R) (⋂ z ∈ Finset.univ.filter (fun z : Y ↦ U z = none),
          Wg R p N z.1.1 (rp z.1)) := by
      refine measure_inter_of_disjoint (fun _ : (Gr R).edgeSet ↦ (volume : Measure unitInterval))
        (S := eIn R {y | fc y = fc 1})
        (T := ⋃ z ∈ Finset.univ.filter (fun z : Y ↦ U z = none), Tz R z.1) ?_ ?_ ?_ hdep ?_
      · exact disjoint_iUnion₂_right.2 fun z _ ↦ Tz_disjoint_face _
      · have : {ω : Om R | ∀ x ∈ (X U).image gA, ¬ good ω p x} =
            ⋂ x ∈ (X U).image gA, {ω | ¬ good ω p x} := by ext; simp
        rw [this]
        exact Finset.measurableSet_biInter _ fun x _ ↦ measurableSet_bad p x
      · exact Finset.measurableSet_biInter _ fun z _ ↦ measurableSet_Wg _ _ _
      · intro ω ω' h
        simp only [mem_iInter]
        exact propext (forall₂_congr fun z hz ↦
          (hdepW z hz fun e he ↦ h e (mem_iUnion₂.2 ⟨z, hz, he⟩)).to_iff)
    rw [hi, law_biInter _ (fun z ↦ measurableSet_Wg _ _ _) hdepW fun z _ z' _ hz ↦
      Tz_disjoint fun h ↦ hz (Subtype.ext h)]
    have hprod : ∏ z, w (U z) =
        q8 R ^ (so U).card * ∏ z ∈ Finset.univ.filter (fun z : Y ↦ U z = none), rr R p χ := by
      have h4 : (Finset.univ.filter fun z : Y ↦ ¬ U z = none) = so U := rfl
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun z : Y ↦ U z = none), mul_comm,
        h4]
      congr 1
      · rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun z hz ↦ ?_
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (Finset.mem_filter.1 hz).2
        rw [hu]; rfl
      · refine Finset.prod_congr rfl fun z hz ↦ ?_
        rw [(Finset.mem_filter.1 hz).2]; rfl
    rw [hprod, ← mul_assoc]
    refine mul_le_mul' ?_ (Finset.prod_le_prod fun z _ ↦ law_Wg_le hM h0 h1 hχ _ _)
    refine (law_bad_le hM h0 h1 _).trans ?_
    rw [Finset.card_image_of_injective _ gA_injective, ← q8_pow, ← pow_mul, ← pow_mul, ← pow_add]
    refine pow_le_pow_right_of_le_one' (q8_le_one hM) ?_
    have h5 : V.card ≤ (X U).card := Finset.card_le_card Finset.subset_union_left
    have h6 : (so U).card ≤ 2 * (X U).card := by
      have h7 : (so U).card ≤ ((Finset.univ : Finset Bool) ×ˢ (X U)).card := by
        refine Finset.card_le_card_of_injOn (fun z ↦ (z.1.1, pnt U z)) (fun z hz ↦ ?_) ?_
        · exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_univ _,
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)⟩)
        · intro z _ z' _ h
          have e1 : z.1.1 = z'.1.1 := congrArg Prod.fst h
          have e2 : pnt U z = pnt U z' := congrArg Prod.snd h
          refine Subtype.ext ?_
          rw [← nd_rp z.1, ← nd_rp z'.1, ← nd_mul z.1.1 (rp z.1) ((U z).getD 1),
            ← nd_mul z'.1.1 (rp z'.1) ((U z').getD 1)]
          change nd _ (pnt U z) = nd _ (pnt U z')
          rw [e1, e2]
      rwa [Finset.card_product, show (Finset.univ : Finset Bool).card = 2 by decide] at h7
    omega
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun U _ ↦ hE U).trans (le_of_eq ?_)))
  rw [← Finset.mul_sum]
  congr 1
  have h8 := (Finset.prod_univ_sum (fun _ : Y ↦ (Finset.univ : Finset (Option Z3)))
    fun _ o ↦ w o).symm
  rw [Fintype.piFinset_univ] at h8
  rw [h8, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  congr 1
  rw [Fintype.sum_option, add_comm]
  change ∑ _ : Z3, q8 R + rr R p χ = _
  rw [Finset.sum_const, nsmul_eq_mul, show (Finset.univ : Finset Z3).card = 3 by decide]; rfl

/-- The weights of the vertices and of the nodes. -/
noncomputable def wv (R : ℕ) (p : ℝ) (χ : ℝ≥0∞) : VN → ℝ≥0∞
  | .inl _ => q8 R ^ 6
  | .inr _ => 3 * q8 R + rr R p χ

theorem law_EV_le (hM : Big R) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) {N : ℕ} {χ : ℝ≥0∞}
    (hχ : ∀ t, law (Gr R) (CrN R p N 1 t) ≤ χ) (F : Finset VN) :
    law (Gr R) (⋂ w ∈ F, EV R p N w) ≤ ∏ w ∈ F, wv R p χ w := by
  have h := law_Wk_le hM h0 h1 hχ F.toLeft F.toRight
  have e : (⋂ w ∈ F, EV R p N w) = {ω | (∀ a ∈ F.toLeft, ¬ good ω p (gA a)) ∧
      ∀ z ∈ F.toRight, ω ∈ Wk R p N z.1 (rp z)} := by
    ext ω
    simp only [mem_iInter, Sum.forall, mem_ofPred, Finset.mem_toLeft, Finset.mem_toRight]; rfl
  rw [e]
  refine h.trans (le_of_eq ?_)
  rw [← Finset.toLeft_disjSum_toRight (u := F), Finset.prod_disjSum, Finset.toLeft_disjSum,
    Finset.toRight_disjSum]
  simp only [wv, Finset.prod_const]

end UniquenessThresholdSpanningTrees
