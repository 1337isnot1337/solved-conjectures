import Conjectures.UniquenessThresholdSpanningTrees.Barrier
import Conjectures.MinimalSpanningForests.SeveralBarriers

/-!
# The jump

The theorem `aa_le_sq` is Lemma 5 of the written proof: `a ≤ 4 n² a²`, where `n = 100`. In the
estimate for one edge at the fixed vertex, two of the three bridges are used instead of all three.
The factor is then `3/10` instead of `1/7`, which is enough.
-/

open MeasureTheory Set
open scoped ENNReal Pointwise
open WiredMinimalSpanningForestEnds (Labels law openGraph)
open MinimalSpanningForests (law_closed measurableSet_closed dependsOn_mono dependsOn_mul
  dependsOn_prod dependsOn_indicator indicator_biInter wgt dependsOn_wgt measurable_wgt
  lintegral_ind_le lintegral_prod_le measure_inter_of_disjoint lintegral_mul_of_disjoint
  lintegral_tsum_rpow_le)

namespace UniquenessThresholdSpanningTrees

variable {R : ℕ} {p : ℝ}

/-- The edges with an endpoint in a bush of a vertex in `U`. -/
def eT (R : ℕ) (U : Set Ver) : Set (Gr R).edgeSet := {e | ∃ v ∈ (e : Sym2 G), lab v ∈ U}

lemma eL_subset_eT {U U' : Set Ver} (h : U ⊆ U') : eL R U ⊆ eT R U' := fun e he ↦ by
  obtain ⟨v, hv⟩ := exists_mem e
  exact ⟨v, hv, h (he v hv)⟩

lemma eL_disjoint_eT {U U' : Set Ver} (h : Disjoint U U') : Disjoint (eL R U) (eT R U') :=
  disjoint_left.2 fun _ he ⟨v, hv, hv'⟩ ↦ disjoint_left.1 h (he v hv) hv'

lemma dependsOn_compl {β : Type*} {f : Om R → β} {S T : Set (Gr R).edgeSet}
    (hf : DependsOn f S) (h : Disjoint S T) : DependsOn f Tᶜ :=
  dependsOn_mono hf fun _ he he' ↦ disjoint_left.1 h he he'

section Edges

variable {i : Z3} (hi : i ≠ 1) (d : Bool)

/-- The bridges number `m + 1`. -/
def Br (i : Z3) (d : Bool) (R m : ℕ) : Set (Gr R).edgeSet := {e | ∃ c, e = bE R (gL (bp i d m c))}

/-- The edges on which the event `CC` depends. -/
def FF (i : Z3) (d : Bool) (R m : ℕ) : Set (Gr R).edgeSet := Br i d R m ∪ eL R {iv i d m}

/-- The edges on which the last step depends. -/
def FT (i : Z3) (d : Bool) (R k : ℕ) (j : ZMod nn) : Set (Gr R).edgeSet :=
  FF i d R k ∪ eL R ((pv (et i) d (k + 1) * om j) • BV)

/-- The edges in the bush of the fixed vertex. -/
def FO (i : Z3) (d : Bool) (R : ℕ) : Set (Gr R).edgeSet := eL R {fv i d}

lemma fv_cases (i : Z3) (d : Bool) : fv i d = ve 1 ∨ fv i d = ve (om 1) := by
  have h := ve_et_om 1 i d
  rw [one_mul, one_mul] at h
  have h1 : fv i d = ve (et i * om (cond d 1 0)) := rfl
  rw [h1, h]
  cases d
  · left; rw [Bool.cond_false, om_zero]
  · right; rfl

lemma fv_notMem (i' : Z3) : fv i d ∉ FV i' := fun h ↦ (fv_cases i d).elim h.1 h.2.1

/-- A bridge with an endpoint in the fixed vertex is not inside a region that does not contain
it. -/
lemma Br_disjoint (m : ℕ) {U : Set Ver} (h : fv i d ∉ U) : Disjoint (Br i d R m) (eL R U) :=
  disjoint_left.2 fun e ⟨c, he⟩ he' ↦ h (by
    rw [← ve_ou i d m c, ← lab_gL]
    exact he' _ (by rw [he, bE_bp]; exact Sym2.mem_mk_left _ _))

lemma FO_disjoint_eT (i' : Z3) : Disjoint (FO i d R) (eT R (FV i')) :=
  eL_disjoint_eT (disjoint_singleton_left.2 (fv_notMem d i'))

include hi

lemma FF_subset (m : ℕ) : FF i d R m ⊆ eT R (FV i) := by
  rintro e (⟨c, rfl⟩ | he)
  · refine ⟨gL (inn i d m c), by rw [bE_bp]; exact Sym2.mem_mk_right _ _, ?_⟩
    rw [lab_gL, ve_inn]; exact inner_mem_FV hi d m
  · exact eL_subset_eT (singleton_subset_iff.2 (inner_mem_FV hi d m)) he

lemma FT_subset (k : ℕ) {j : ZMod nn} (hj : j ∈ J1 d k) : FT i d R k j ⊆ eT R (FV i) :=
  union_subset (FF_subset hi d k)
    (eL_subset_eT (region_subset hi d k (Finset.mem_filter.1 hj).2.1 (Finset.mem_filter.1 hj).2.2))

/-- The edges that are used for one part have no endpoint in another part. -/
lemma eT_disjoint_FF {i' : Z3} (h : i ≠ i') (m : ℕ) : Disjoint (FF i d R m) (eT R (FV i')) := by
  refine disjoint_left.2 ?_
  have h1 : iv i d m ∈ FV i := inner_mem_FV hi d m
  rintro e (⟨c, rfl⟩ | he) ⟨v, hv, hv'⟩
  · rw [bE_bp] at hv
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · rw [lab_gL, ve_ou] at hv'; exact fv_notMem d i' hv'
    · rw [lab_gL, ve_inn] at hv'; exact disjoint_left.1 (FV_disjoint h) h1 hv'
  · have := he v hv
    rw [mem_ofPred, mem_singleton_iff] at this
    rw [this] at hv'; exact disjoint_left.1 (FV_disjoint h) h1 hv'

lemma FF_disjoint {m m' : ℕ} (h : m ≠ m') : Disjoint (FF i d R m) (FF i d R m') := by
  have h1 : ∀ m, fv i d ∉ ({iv i d m} : Set Ver) := fun m h ↦
    inner_ne_outer (i := i) d (m + 1) (mem_singleton_iff.1 h).symm
  refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨?_, Br_disjoint d m (h1 m')⟩,
    disjoint_union_right.2 ⟨(Br_disjoint d m' (h1 m)).symm, eL_disjoint ?_⟩⟩
  · refine disjoint_left.2 ?_
    rintro e ⟨c, rfl⟩ ⟨c', h'⟩
    have h2 := congrArg (fun x : L ↦ MinimalSpanningForests.len x.left) (gL_injective (bE_inj h'))
    dsimp only [bp] at h2
    rw [len_pv_tw hi, len_pv_tw hi] at h2
    omega
  · rw [disjoint_singleton]
    intro h'
    have := inner_injective' hi d h'
    omega

lemma FF_disjoint_FT {m k : ℕ} (h : m < k) {j : ZMod nn} (hj : j ∈ J1 d k) :
    Disjoint (FF i d R m) (FT i d R k j) := by
  obtain ⟨-, h0, h1⟩ := Finset.mem_filter.1 hj
  refine disjoint_union_right.2 ⟨FF_disjoint hi d h.ne, disjoint_union_left.2
    ⟨Br_disjoint d m (outer_notMem d (k + 1) h0 h1), eL_disjoint ?_⟩⟩
  exact disjoint_singleton_left.2 (inner_notMem hi d (Nat.succ_lt_succ h) h0)

end Edges

/-! ## The factors -/

section Factors

variable (i : Z3) (d : Bool)

lemma measurableSet_CC (p : ℝ) (m : ℕ) : MeasurableSet (CC i d R p m) := by
  have : CC i d R p m = ⋂ c, ({ω | p < (ω (bE R (gL (bp i d m c))) : ℝ)} ∪
      {ω | ¬ good ω p (gL (inn i d m c))}) := by ext ω; simp [CC]
  rw [this]
  exact .iInter fun c ↦ (measurableSet_closed _).union (measurableSet_bad p _)

lemma measurableSet_Oo (p : ℝ) (m : ℕ) : MeasurableSet (Oo i d R p m) := by
  have : Oo i d R p m = ⋂ c, {ω | good ω p (gL (ou i d m c))} := by ext ω; simp [Oo]
  rw [this]; exact .iInter fun c ↦ measurableSet_good p _

lemma hh_eq (p : ℝ) (m : ℕ) : hh i d R p m = (Oo i d R p m)ᶜ ∪ CC i d R p m :=
  Set.ext fun _ ↦ imp_iff_not_or

lemma measurableSet_hh (p : ℝ) (m : ℕ) : MeasurableSet (hh i d R p m) := by
  rw [hh_eq]; exact (measurableSet_Oo i d p m).compl.union (measurableSet_CC i d p m)

lemma Oo_dependsOn (p : ℝ) (m : ℕ) : DependsOn (· ∈ Oo i d R p m) (FO i d R) := by
  intro ω ω' h
  refine propext (forall_congr' fun c ↦ ?_)
  refine (good_gL_dependsOn p (ou i d m c) ?_).to_iff
  rw [ve_ou]; exact h

lemma CC_dependsOn (p : ℝ) (m : ℕ) : DependsOn (· ∈ CC i d R p m) (FF i d R m) := by
  intro ω ω' h
  refine propext (forall_congr' fun c ↦ or_congr ?_ (not_congr ?_))
  · rw [h _ (Or.inl ⟨c, rfl⟩)]
  · refine (good_gL_dependsOn p (inn i d m c) ?_).to_iff
    rw [ve_inn]; exact fun e he ↦ h e (Or.inr he)

lemma hh_dependsOn (p : ℝ) (m : ℕ) : DependsOn (· ∈ hh i d R p m) (FO i d R ∪ FF i d R m) :=
  fun _ _ h ↦ propext (imp_congr (Oo_dependsOn i d p m fun e he ↦ h e (Or.inl he)).to_iff
    (CC_dependsOn i d p m fun e he ↦ h e (Or.inr he)).to_iff)

/-- The factor for the edge number `m + 1`. -/
noncomputable def ww (R : ℕ) (p : ℝ) (m : ℕ) : Om R → ℝ≥0∞ :=
  wgt (ENNReal.ofReal (3 / 10)) (Oo i d R p m)

lemma measurable_ww (p : ℝ) (m : ℕ) : Measurable (ww i d R p m) :=
  measurable_wgt (measurableSet_Oo i d p m)

lemma ww_dependsOn (p : ℝ) (m : ℕ) : DependsOn (ww i d R p m) (FO i d R) :=
  dependsOn_wgt (Oo_dependsOn i d p m)

/-- The sum `S_i` of the written proof. -/
noncomputable def SS (R : ℕ) (p : ℝ) (ω : Om R) : ℝ≥0∞ :=
  97 + 98 * ∑' d, ∑' k : ℕ, ∏ m ∈ Finset.range (k + 1), ww i d R p m ω

lemma measurable_SS (p : ℝ) : Measurable (SS i R p) :=
  measurable_const.add ((Measurable.tsum fun d ↦ Measurable.tsum fun _ ↦
    Finset.measurable_prod _ fun _ _ ↦ measurable_ww i d p _).const_mul _)

lemma SS_dependsOn (p : ℝ) : DependsOn (SS i R p) (FO i true R ∪ FO i false R) := by
  intro ω ω' h
  unfold SS
  congr 2
  refine tsum_congr fun d ↦ tsum_congr fun n ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  refine ww_dependsOn i d p _ fun e he ↦ h e ?_
  cases d
  · exact Or.inr he
  · exact Or.inl he

end Factors

lemma law_closed_two (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) {e e' : (Gr R).edgeSet} (h : e ≠ e') :
    law (Gr R) {ω | p < (ω e : ℝ) ∧ p < (ω e' : ℝ)} ≤ ENNReal.ofReal (1 / 4) := by
  classical
  have := law_closed (G := Gr R) (by linarith : 0 ≤ p) h1 {e, e'}
  rw [Finset.card_pair h] at this
  have e1 : {ω : Om R | p < (ω e : ℝ) ∧ p < (ω e' : ℝ)} =
      {ω | ∀ e'' ∈ ({e, e'} : Finset _), p < (ω e'' : ℝ)} := by ext ω; simp
  rw [e1, this, ← ENNReal.ofReal_pow (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

lemma bp_ne (i : Z3) (d : Bool) (m : ℕ) :
    bE R (gL (bp i d m false)) ≠ bE R (gL (bp i d m true)) := fun h ↦ by
  have := et_inj.1 (mul_left_cancel (gL_injective (bE_inj h)))
  revert this; decide

/-- The last factor: the two bridges before the path leaves the fixed vertex, and the event after
that. -/
lemma law_CC_inter_le (hM : Big R) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (i : Z3) (d : Bool) (m : ℕ)
    {D : Set (Om R)} {U : Set Ver} (hD : MeasurableSet D) (hDU : DependsOn (· ∈ D) (eL R U))
    (hU : fv i d ∉ U) (hb : ∀ x, law (Gr R) (D ∩ {ω : Om R | ¬ good ω p x}) ≤
      eps R * law (Gr R) D) :
    law (Gr R) (CC i d R p m ∩ D) ≤ ENNReal.ofReal (3 / 10) * law (Gr R) D := by
  let E : Set (Om R) := {ω | p < (ω (bE R (gL (bp i d m false))) : ℝ) ∧
    p < (ω (bE R (gL (bp i d m true))) : ℝ)}
  have hE : MeasurableSet E := (measurableSet_closed _).inter (measurableSet_closed _)
  have hsub : CC i d R p m ∩ D ⊆ (E ∩ D) ∪ ((D ∩ {ω | ¬ good ω p (gL (inn i d m false))}) ∪
      (D ∩ {ω | ¬ good ω p (gL (inn i d m true))})) := by
    rintro ω ⟨h, hd⟩
    rcases h false with a | a
    · rcases h true with b | b
      · exact Or.inl ⟨⟨a, b⟩, hd⟩
      · exact Or.inr (Or.inr ⟨hd, b⟩)
    · exact Or.inr (Or.inl ⟨hd, a⟩)
  have h2 : law (Gr R) (E ∩ D) = law (Gr R) E * law (Gr R) D :=
    measure_inter_of_disjoint (fun _ : (Gr R).edgeSet ↦ (volume : Measure unitInterval))
      (Br_disjoint d m hU) hE hD (fun ω ω' h ↦ by
        change (_ ∧ _) = (_ ∧ _)
        rw [h _ ⟨false, rfl⟩, h _ ⟨true, rfl⟩]) hDU
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add h2.le ((measure_union_le _ _).trans (add_le_add (hb _) (hb _)))).trans ?_
  rw [← add_mul, ← add_mul]
  refine mul_le_mul_left ?_ _
  refine (add_le_add_left (law_closed_two h0 h1 (bp_ne i d m)) _).trans ?_
  have := epsR_nonneg R
  rw [eps, ← ENNReal.ofReal_add this this, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := hM.epsR_le
  norm_num at this ⊢; linarith

lemma law_CC_le (hM : Big R) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (i : Z3) (d : Bool) (m : ℕ) :
    law (Gr R) (CC i d R p m) ≤ ENNReal.ofReal (3 / 10) := by
  have := law_CC_inter_le hM h0 h1 i d m (D := univ) (U := ∅) .univ (fun _ _ _ ↦ rfl)
    (notMem_empty _) fun x ↦ by
      rw [univ_inter, measure_univ, mul_one]; exact law_bad_one hM h0 h1 x
  rwa [inter_univ, measure_univ, mul_one] at this

section Estimate

variable {i : Z3} (hi : i ≠ 1)

include hi

lemma FO_disjoint_FF (d : Bool) (m : ℕ) : Disjoint (FO i d R) (FF i d R m) :=
  (FO_disjoint_eT d i).mono_right (FF_subset hi d m)

/-- The bound for the first `n` edges at the fixed vertex. -/
lemma lintegral_hh_le (hM : Big R) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (d : Bool) (n : ℕ)
    {Φ : Om R → ℝ≥0∞} (hΦ : Measurable Φ) (hd : ∀ m ∈ Finset.range n, DependsOn Φ (FF i d R m)ᶜ) :
    ∫⁻ ω, Φ ω * ∏ m ∈ Finset.range n, (hh i d R p m).indicator 1 ω ∂law (Gr R) ≤
      ∫⁻ ω, Φ ω * ∏ m ∈ Finset.range n, ww i d R p m ω ∂law (Gr R) := by
  have hO := FO_disjoint_FF (R := R) hi d
  have := lintegral_prod_le (fun _ : (Gr R).edgeSet ↦ (volume : Measure unitInterval))
    (Finset.range n) (h := fun m ↦ (hh i d R p m).indicator 1) (w := ww i d R p)
    (F := FF i d R) (c := 1)
    (fun m _ ↦ measurable_one.indicator (measurableSet_hh i d p m))
    (fun m _ ↦ measurable_ww i d p m) ?_ ?_ ?_ Φ hΦ hd
  · rwa [one_pow, one_mul] at this
  · intro k _ m _ hkm
    exact dependsOn_indicator (dependsOn_compl (hh_dependsOn i d p m)
      ((hO k).union_left (FF_disjoint hi d hkm.symm)))
  · exact fun k _ m _ _ ↦ dependsOn_compl (ww_dependsOn i d p m) (hO k)
  · intro k _ Ψ hΨ hΨd
    refine lintegral_ind_le _ (S := FF i d R k) (T := (FF i d R k)ᶜ)
      (C := CC i d R p k) (G := univ) disjoint_compl_left hΨ hΨd (measurableSet_Oo i d p k)
      (dependsOn_compl (Oo_dependsOn i d p k) (hO k)) (measurableSet_CC i d p k)
      (CC_dependsOn i d p k) .univ (fun _ _ _ ↦ rfl) ?_ prob_le_one ?_
    · rw [inter_univ, mul_one]; exact law_CC_le hM h0 h1 i d k
    · intro ω; rw [inter_univ]; exact le_rfl

omit hi in
lemma measurableSet_TT (d : Bool) (p : ℝ) (k : ℕ) (j : ZMod nn) :
    MeasurableSet (TT i d R p k j) :=
  (Finset.measurableSet_biInter _ fun m _ ↦ measurableSet_hh i d p m).inter (measurableSet_Is p _)

/-- The bound for a path that leaves the fixed vertex. -/
lemma lintegral_TT_le (hM : Big R) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1)
    (hU : ∀ᵐ ω ∂law (Gr R), Un ω p) (d : Bool) (k : ℕ) {j : ZMod nn} (hj : j ∈ J1 d k)
    {Φ : Om R → ℝ≥0∞} (hΦ : Measurable Φ) (hd : DependsOn Φ (eT R (FV i))ᶜ) :
    ∫⁻ ω, Φ ω * (TT i d R p k j).indicator 1 ω ∂law (Gr R) ≤
      aa R p * ∫⁻ ω, Φ ω * ∏ m ∈ Finset.range (k + 1), ww i d R p m ω ∂law (Gr R) := by
  have hO := FO_disjoint_FF (R := R) hi d
  have hOT : Disjoint (FO i d R) (FT i d R k j) := (FO_disjoint_eT d i).mono_right (FT_subset hi d k hj)
  let P : Om R → ℝ≥0∞ := fun ω ↦ ∏ m ∈ Finset.range k, (hh i d R p m).indicator 1 ω
  have hPm : Measurable P := Finset.measurable_prod _ fun m _ ↦
    measurable_one.indicator (measurableSet_hh i d p m)
  have hPd : DependsOn P (FT i d R k j)ᶜ := dependsOn_prod fun m hm ↦
    dependsOn_indicator (dependsOn_compl (hh_dependsOn i d p m) (hOT.union_left
      (FF_disjoint_FT hi d (Finset.mem_range.1 hm) hj)))
  have hdT : DependsOn Φ (FT i d R k j)ᶜ :=
    dependsOn_mono hd (compl_subset_compl.2 (FT_subset hi d k hj))
  obtain ⟨-, j0, j1⟩ := Finset.mem_filter.1 hj
  have hI : law (Gr R) (CC i d R p k ∩ Is R p (pv (et i) d (k + 1) * om j)) ≤
      ENNReal.ofReal (3 / 10) * aa R p := by
    have := law_CC_inter_le hM h0 h1 i d k (measurableSet_Is p (pv (et i) d (k + 1) * om j))
      (Is_dependsOn p _) (outer_notMem d (k + 1) j0 j1) fun x ↦
        (stable_sep (br _) (fun h ↦ ve_ne_om _ (fc_gL.1 h))).law_bad_le hM h0 h1 hU
          (measurableSet_Is p _) x
    rwa [law_Is] at this
  have step := lintegral_ind_le (fun _ : (Gr R).edgeSet ↦ (volume : Measure unitInterval))
    (f := fun ω ↦ Φ ω * P ω)
    (g := (hh i d R p k ∩ Is R p (pv (et i) d (k + 1) * om j)).indicator 1) (S := FT i d R k j)
    (T := (FT i d R k j)ᶜ) (O := Oo i d R p k) (C := CC i d R p k)
    (G := Is R p (pv (et i) d (k + 1) * om j)) (r := ENNReal.ofReal (3 / 10)) (c := aa R p)
    disjoint_compl_left (hΦ.mul hPm) (dependsOn_mul hdT hPd) (measurableSet_Oo i d p k)
    (dependsOn_compl (Oo_dependsOn i d p k) hOT) (measurableSet_CC i d p k)
    (dependsOn_mono (CC_dependsOn i d p k) subset_union_left) (measurableSet_Is p _)
    (dependsOn_mono (Is_dependsOn p _) subset_union_right) hI (law_Is p _).le fun _ ↦ le_rfl
  calc ∫⁻ ω, Φ ω * (TT i d R p k j).indicator 1 ω ∂law (Gr R)
      = ∫⁻ ω, Φ ω * P ω *
          (hh i d R p k ∩ Is R p (pv (et i) d (k + 1) * om j)).indicator 1 ω ∂law (Gr R) := by
        refine lintegral_congr fun ω ↦ ?_
        rw [mul_assoc]; congr 1
        rw [TT, inter_indicator_one, inter_indicator_one, Pi.mul_apply, Pi.mul_apply, ← mul_assoc,
          indicator_biInter, Finset.prod_range_succ]
    _ ≤ aa R p * ∫⁻ ω, Φ ω * P ω * ww i d R p k ω ∂law (Gr R) := step
    _ = aa R p * ∫⁻ ω, Φ ω * ww i d R p k ω * P ω ∂law (Gr R) := by
        congr 1; exact lintegral_congr fun ω ↦ mul_right_comm _ _ _
    _ ≤ aa R p * ∫⁻ ω, Φ ω * ww i d R p k ω *
          ∏ m ∈ Finset.range k, ww i d R p m ω ∂law (Gr R) := by
        refine mul_le_mul_right (lintegral_hh_le hi hM h0 h1 d k (hΦ.mul (measurable_ww i d p _))
          fun m _ ↦ dependsOn_mul ?_ (dependsOn_compl (ww_dependsOn i d p _) (hO m))) _
        exact dependsOn_mono hd (compl_subset_compl.2 (FF_subset hi d m))
    _ = _ := by
        congr 1
        refine lintegral_congr fun ω ↦ ?_
        rw [Finset.prod_range_succ]; ring

end Estimate

/-! ## Moments -/

/-- An exponential moment of the number of bad vertices in a finite set. -/
lemma lintegral_prod_bad_le (hM : Big R) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (s : ℝ≥0∞) (X : Finset G) :
    ∫⁻ ω, ∏ v ∈ X, (1 + s * {ω : Om R | ¬ good ω p v}.indicator 1 ω) ∂law (Gr R) ≤
      (1 + s * eps R) ^ X.card := by
  classical
  have hm : ∀ Y : Finset G, MeasurableSet (⋂ v ∈ Y, {ω : Om R | ¬ good ω p v}) := fun Y ↦
    Finset.measurableSet_biInter _ fun v _ ↦ measurableSet_bad p v
  simp_rw [Finset.prod_one_add, Finset.prod_mul_distrib, Finset.prod_const, ← indicator_biInter]
  rw [lintegral_finsetSum _ fun Y _ ↦ (measurable_one.indicator (hm Y)).const_mul _,
    ← Finset.prod_const (1 + s * eps R), Finset.prod_one_add]
  refine Finset.sum_le_sum fun Y _ ↦ ?_
  rw [lintegral_const_mul _ (measurable_one.indicator (hm Y)), lintegral_indicator_one (hm Y),
    Finset.prod_const, mul_pow]
  refine mul_le_mul_right (le_trans (le_of_eq ?_) (law_bad_le hM h0 h1 Y)) _
  congr 1; ext ω; simp

lemma ww_sq_le (i : Z3) (d : Bool) (m : ℕ) (ω : Om R) : ww i d R p m ω ^ 2 ≤
    ENNReal.ofReal (9 / 100) * ∏ c : Bool,
      (1 + ENNReal.ofReal (100 / 9) *
        {ω : Om R | ¬ good ω p (gL (ou i d m c))}.indicator 1 ω) := by
  classical
  have e : ENNReal.ofReal (9 / 100) * ENNReal.ofReal (100 / 9) = 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  by_cases h : ω ∈ Oo i d R p m
  · rw [ww, wgt, ite_eq_left h, ← ENNReal.ofReal_pow (by norm_num)]
    refine le_trans (ENNReal.ofReal_le_ofReal (by norm_num)) (le_mul_of_one_le_right' ?_)
    exact Finset.one_le_prod fun c _ ↦ le_self_add
  · rw [ww, wgt, ite_eq_right h, one_pow]
    change ¬ ∀ c, _ at h
    push Not at h
    obtain ⟨c, hc⟩ := h
    have h2 : 1 + ENNReal.ofReal (100 / 9) ≤ ∏ c : Bool, (1 + ENNReal.ofReal (100 / 9) *
        {ω : Om R | ¬ good ω p (gL (ou i d m c))}.indicator 1 ω) := by
      refine le_trans (le_of_eq ?_) (Finset.single_le_prod (fun c _ ↦ le_self_add)
        (Finset.mem_univ c))
      rw [indicator_of_mem (by exact hc), Pi.one_apply, mul_one]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (9 / 100) * ENNReal.ofReal (100 / 9) := e.symm
      _ ≤ _ := mul_le_mul_right (le_add_self.trans h2) _

lemma lintegral_ww_sq_le (hM : Big R) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) {i : Z3} (hi : i ≠ 1)
    (d : Bool) (n : ℕ) :
    ∫⁻ ω, (∏ m ∈ Finset.range n, ww i d R p m ω) ^ 2 ∂law (Gr R) ≤ ENNReal.ofReal (1 / 9) ^ n := by
  classical
  let X : Finset G := (Finset.range n ×ˢ Finset.univ).map
    ⟨fun q : ℕ × Bool ↦ gL (ou i d q.1 q.2), gL_injective.comp (outer_injective hi d)⟩
  have hX : X.card = n * 2 := by
    rw [Finset.card_map, Finset.card_product, Finset.card_range]; rfl
  have e1 : ∀ ω : Om R, (∏ m ∈ Finset.range n, ww i d R p m ω) ^ 2 ≤
      ENNReal.ofReal (9 / 100) ^ n * ∏ v ∈ X, (1 + ENNReal.ofReal (100 / 9) *
        {ω : Om R | ¬ good ω p v}.indicator 1 ω) := by
    intro ω
    rw [← Finset.prod_pow]
    refine (Finset.prod_le_prod fun m _ ↦ ww_sq_le i d m ω).trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_map,
      Finset.prod_product]
    rfl
  refine (lintegral_mono e1).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  refine (mul_le_mul_right (lintegral_prod_bad_le hM h0 h1 _ X) _).trans ?_
  rw [hX, mul_comm n 2, pow_mul, ← mul_pow]
  refine pow_le_pow_left' ?_ n
  have h2 := hM.epsR_le
  have h3 := epsR_nonneg R
  rw [eps, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : 1 + 100 / 9 * epsR R ≤ 101 / 100 := by norm_num at h2; linarith
  have h5 : (1 + 100 / 9 * epsR R) ^ 2 ≤ (101 / 100) ^ 2 := by gcongr
  linarith

/-- The second moment of `S_i`. -/
theorem SS_moment_le (hM : Big R) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) {i : Z3} (hi : i ≠ 1) :
    (∫⁻ ω, SS i R p ω ^ (2 : ℝ) ∂law (Gr R)) ^ (1 / 2 : ℝ) ≤ 200 := by
  have hside : ∀ d, (∫⁻ ω, (∑' k : ℕ, ∏ m ∈ Finset.range (k + 1), ww i d R p m ω) ^ (2 : ℝ)
      ∂law (Gr R)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (1 / 2) := by
    intro d
    refine (lintegral_tsum_rpow_le (law (Gr R)) (by norm_num) fun n ↦
      Finset.measurable_prod _ fun _ _ ↦ measurable_ww i d p _).trans ?_
    have hterm : ∀ n : ℕ, (∫⁻ ω, (∏ m ∈ Finset.range (n + 1), ww i d R p m ω) ^ (2 : ℝ)
        ∂law (Gr R)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ((1 / 3) ^ n * (1 / 3)) := by
      intro n
      simp_rw [ENNReal.rpow_two]
      refine (ENNReal.rpow_le_rpow (lintegral_ww_sq_le hM h0 h1 hi d (n + 1))
        (by norm_num)).trans (le_of_eq ?_)
      have : ENNReal.ofReal (1 / 9) = ENNReal.ofReal (1 / 3) ^ (2 : ℝ) := by
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by norm_num)]; norm_num
      rw [this, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        mul_left_comm, mul_one_div_cancel two_ne_zero, mul_one, ENNReal.rpow_natCast, ← pow_succ,
        ENNReal.ofReal_pow (by norm_num)]
    refine (ENNReal.tsum_le_tsum hterm).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _), tsum_mul_right,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hm : ∀ d, Measurable fun ω ↦ ∑' k : ℕ, ∏ m ∈ Finset.range (k + 1), ww i d R p m ω :=
    fun d ↦ Measurable.tsum fun _ ↦ Finset.measurable_prod _ fun _ _ ↦ measurable_ww i d p _
  have e : SS i R p = (fun _ ↦ 97) + fun ω ↦ 98 * ((fun ω ↦ ∑' k : ℕ,
      ∏ m ∈ Finset.range (k + 1), ww i false R p m ω) + fun ω ↦ ∑' k : ℕ,
      ∏ m ∈ Finset.range (k + 1), ww i true R p m ω) ω :=
    funext fun ω ↦ congrArg (fun t ↦ 97 + 98 * t) (tsum_bool _)
  rw [e]
  refine (ENNReal.lintegral_Lp_add_le measurable_const.aemeasurable
    (((hm false).add (hm true)).const_mul _).aemeasurable (by norm_num)).trans ?_
  have h2 := (ENNReal.lintegral_Lp_add_le (μ := law (Gr R)) (hm false).aemeasurable
    (hm true).aemeasurable (by norm_num : (1 : ℝ) ≤ 2)).trans (add_le_add (hside false) (hside true))
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), add_halves, ENNReal.ofReal_one] at h2
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  rw [lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero,
    ENNReal.rpow_one, lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (by norm_num)), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
  calc (97 : ℝ≥0∞) + 98 * _ ≤ 97 + 98 * 1 := by gcongr
    _ ≤ 200 := by norm_num

/-- A path of separating edges that never leaves the fixed vertex has probability zero. -/
lemma law_TI (hM : Big R) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) {i : Z3} (hi : i ≠ 1) (d : Bool) :
    law (Gr R) (TI i d R p) = 0 := by
  have hn : ∀ n : ℕ, law (Gr R) (TI i d R p) ≤ ENNReal.ofReal (1 / 3) ^ n := by
    intro n
    have hm : MeasurableSet (⋂ m ∈ Finset.range n, hh i d R p m) :=
      Finset.measurableSet_biInter _ fun _ _ ↦ measurableSet_hh i d p _
    have hsub : TI i d R p ⊆ ⋂ m ∈ Finset.range n, hh i d R p m := fun ω h ↦
      mem_iInter₂.2 fun j _ ↦ mem_iInter.1 h j
    refine (measure_mono hsub).trans ?_
    rw [← lintegral_indicator_one hm]
    have h2 := lintegral_hh_le hi hM h0 h1 d n (Φ := fun _ ↦ 1) measurable_const fun _ _ _ _ _ ↦ rfl
    simp only [one_mul] at h2
    simp only [indicator_biInter]
    refine h2.trans ?_
    have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq (law (Gr R)) Real.HolderConjugate.two_two
      (f := fun ω ↦ ∏ m ∈ Finset.range n, ww i d R p m ω) (g := 1)
      (Finset.measurable_prod _ fun _ _ ↦ measurable_ww i d p _).aemeasurable
      measurable_one.aemeasurable
    simp only [mul_one, Pi.mul_apply, Pi.one_apply, ENNReal.one_rpow, lintegral_const, measure_univ] at h3
    simp only [ENNReal.rpow_two] at h3
    refine h3.trans ?_
    refine (ENNReal.rpow_le_rpow (lintegral_ww_sq_le hM h0 h1 hi d n) (by norm_num)).trans
      (le_of_eq ?_)
    have : ENNReal.ofReal (1 / 9) = ENNReal.ofReal (1 / 3) ^ (2 : ℝ) := by
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by norm_num)]; norm_num
    rw [this, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_left_comm, mul_one_div_cancel two_ne_zero, mul_one, ENNReal.rpow_natCast]
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_) hn) zero_le
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
  norm_num

/-! ## The inequality -/

lemma card_J0 : J0.card = 97 := by decide

lemma card_J1 (d : Bool) (k : ℕ) : (J1 d k).card = 98 := by
  unfold J1; cases dl d (k + 1) <;> decide

section One

variable {i : Z3} (hi : i ≠ 1)

include hi

omit hi in
lemma measurableSet_JJ (p : ℝ) : MeasurableSet (JJ i R p) :=
  (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Is p _).union
    (.iUnion fun d ↦ (MeasurableSet.iInter fun m ↦ measurableSet_hh i d p m).union
      (.iUnion fun k ↦ Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_TT d p k _))

/-- The bound for one of the two parts. -/
lemma lintegral_JJ_le (hM : Big R) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1)
    (hU : ∀ᵐ ω ∂law (Gr R), Un ω p) {Φ : Om R → ℝ≥0∞} (hΦ : Measurable Φ)
    (hd : DependsOn Φ (eT R (FV i))ᶜ) :
    ∫⁻ ω, Φ ω * (JJ i R p).indicator 1 ω ∂law (Gr R) ≤
      aa R p * ∫⁻ ω, Φ ω * SS i R p ω ∂law (Gr R) := by
  classical
  have hT : ∀ d k j, Measurable fun ω ↦ Φ ω * (TT i d R p k j).indicator 1 ω := fun d k j ↦
    hΦ.mul (measurable_one.indicator (measurableSet_TT d p k j))
  have hI : ∀ j, Measurable fun ω ↦ Φ ω * (Is R p (et i * om j)).indicator 1 ω := fun j ↦
    hΦ.mul (measurable_one.indicator (measurableSet_Is p _))
  have e1 : ∀ᵐ ω ∂law (Gr R), Φ ω * (JJ i R p).indicator 1 ω ≤
      ∑ j ∈ J0, Φ ω * (Is R p (et i * om j)).indicator 1 ω +
      ∑' d, ∑' k, ∑ j ∈ J1 d k, Φ ω * (TT i d R p k j).indicator 1 ω := by
    have h : ∀ d, ∀ᵐ ω ∂law (Gr R), ω ∉ TI i d R p := fun d ↦ by
      rw [ae_iff]; simp only [not_not]; exact law_TI hM h0 h1 hi d
    filter_upwards [ae_all_iff.2 h] with ω hω
    by_cases hJ : ω ∈ JJ i R p
    · rw [indicator_of_mem hJ]
      rcases hJ with hJ | hJ
      · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 hJ
        refine le_trans ?_ le_self_add
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ ↦ zero_le) hj)
        rw [indicator_of_mem h]
      · obtain ⟨d, hd⟩ := mem_iUnion.1 hJ
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hd.resolve_left (hω d))
        obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 hk
        refine le_trans ?_ le_add_self
        refine le_trans ?_ (ENNReal.le_tsum d)
        refine le_trans ?_ (ENNReal.le_tsum k)
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ ↦ zero_le) hj)
        rw [indicator_of_mem h]
    · rw [indicator_of_notMem hJ, mul_zero]; exact zero_le
  have hm : ∀ d (k : ℕ), Measurable fun ω ↦
      Φ ω * ∏ m ∈ Finset.range (k + 1), ww i d R p m ω := fun d k ↦
    hΦ.mul (Finset.measurable_prod _ fun _ _ ↦ measurable_ww i d p _)
  have e2 : ∫⁻ ω, Φ ω * SS i R p ω ∂law (Gr R) = ∑ _j ∈ J0, ∫⁻ ω, Φ ω ∂law (Gr R) +
      ∑' d, ∑' k : ℕ, ∑ _j ∈ J1 d k,
        ∫⁻ ω, Φ ω * ∏ m ∈ Finset.range (k + 1), ww i d R p m ω ∂law (Gr R) := by
    have h3 : ∀ ω, Φ ω * SS i R p ω = 97 * Φ ω +
        98 * ∑' d, ∑' k : ℕ, Φ ω * ∏ m ∈ Finset.range (k + 1), ww i d R p m ω := by
      intro ω
      simp only [SS, ENNReal.tsum_mul_left]; ring
    simp_rw [h3]
    rw [lintegral_add_left (hΦ.const_mul _), lintegral_const_mul _ hΦ,
      lintegral_const_mul _ (Measurable.tsum fun d ↦ Measurable.tsum fun k ↦ hm d k),
      lintegral_tsum fun d ↦ (Measurable.tsum fun n ↦ hm d n).aemeasurable]
    simp_rw [Finset.sum_const, card_J0, card_J1, nsmul_eq_mul, ENNReal.tsum_mul_left]
    congr 2
    refine tsum_congr fun d ↦ ?_
    rw [← lintegral_tsum fun n ↦ (hm d n).aemeasurable]
    simp_rw [ENNReal.tsum_mul_left]
  refine (lintegral_mono_ae e1).trans ?_
  rw [lintegral_add_left (Finset.measurable_sum _ fun j _ ↦ hI j), e2, mul_add,
    lintegral_finsetSum _ fun j _ ↦ hI j, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun j hj ↦ ?_) ?_
  · obtain ⟨-, j0, j1, j2⟩ := Finset.mem_filter.1 hj
    have := lintegral_mul_of_disjoint (fun _ : (Gr R).edgeSet ↦ (volume : Measure unitInterval))
      (disjoint_compl_left (a := eT R (FV i))) hΦ
      (measurable_one.indicator (measurableSet_Is p (et i * om j))) hd
      (dependsOn_indicator (dependsOn_mono (Is_dependsOn p _)
        (eL_subset_eT (region_subset_zero hi j0 j1 j2))))
    refine this.le.trans ?_
    rw [lintegral_indicator_one (measurableSet_Is p _)]
    change _ * law (Gr R) _ ≤ _
    rw [law_Is, mul_comm]; exact le_rfl
  · rw [lintegral_tsum fun d ↦ (Measurable.tsum fun k ↦
      Finset.measurable_sum _ fun j _ ↦ hT d k j).aemeasurable, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun d ↦ ?_
    rw [lintegral_tsum fun k ↦ (Finset.measurable_sum _ fun j _ ↦ hT d k j).aemeasurable,
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun k ↦ ?_
    rw [lintegral_finsetSum _ fun j _ ↦ hT d k j, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦ lintegral_TT_le hi hM h0 h1 hU d k hj hΦ hd

lemma JJ_dependsOn {i' : Z3} (h : i ≠ i') : DependsOn (· ∈ JJ i R p) (eT R (FV i'))ᶜ := by
  intro ω ω' hω
  have hhh : ∀ d m, ω ∈ hh i d R p m ↔ ω' ∈ hh i d R p m := fun d m ↦
    (dependsOn_compl (hh_dependsOn i d p m)
      ((FO_disjoint_eT d i').union_left (eT_disjoint_FF hi d h m)) hω).to_iff
  have hI : ∀ z, z • BV ⊆ FV i → (ω ∈ Is R p z ↔ ω' ∈ Is R p z) := fun z hz ↦
    (dependsOn_compl (Is_dependsOn p z) (eL_disjoint_eT ((FV_disjoint h).mono_left hz)) hω).to_iff
  refine propext (or_congr ?_ ?_)
  · simp only [mem_iUnion]
    refine exists_congr fun j ↦ exists_congr fun hj ↦ hI _ ?_
    obtain ⟨-, j0, j1, j2⟩ := Finset.mem_filter.1 hj
    exact region_subset_zero hi j0 j1 j2
  · simp only [mem_iUnion, mem_union, TI, TT, mem_iInter, mem_inter_iff, hhh]
    refine exists_congr fun d ↦ or_congr Iff.rfl (exists_congr fun k ↦ exists_congr fun j ↦
      exists_congr fun hj ↦ and_congr Iff.rfl (hI _ ?_))
    obtain ⟨-, j0, j1⟩ := Finset.mem_filter.1 hj
    exact region_subset hi d k j0 j1

end One

/-- **Lemma 5**: `a ≤ 4 n² a²`. -/
theorem aa_le_sq (hM : Big R) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (hU : ∀ᵐ ω ∂law (Gr R), Un ω p) :
    aa R p ≤ 4 * (nn : ℝ≥0∞) ^ 2 * aa R p ^ 2 := by
  classical
  have g1 : gn ≠ 1 := gn_ne_one
  have g2 : gn⁻¹ ≠ 1 := inv_ne_one.2 g1
  have g3 : gn ≠ gn⁻¹ := gn_ne_inv
  have e1 : aa R p ≤ law (Gr R) (JJ gn R p ∩ JJ gn⁻¹ R p) := by
    refine measure_mono_ae ?_
    filter_upwards [hU, ae_Ex hM h0 h1] with ω hU hE h
    exact ⟨Is_subset_JJ g1 hU hE h, Is_subset_JJ g2 hU hE h⟩
  refine e1.trans ?_
  have hm1 : Measurable ((JJ gn R p).indicator (1 : Om R → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_JJ p)
  have a1 := lintegral_JJ_le g2 hM h0 h1 hU hm1
    (dependsOn_indicator (JJ_dependsOn (R := R) (p := p) g1 g3))
  have a2 := lintegral_JJ_le g1 hM h0 h1 hU (measurable_SS (R := R) gn⁻¹ p)
    (dependsOn_compl (SS_dependsOn (R := R) gn⁻¹ p)
      ((FO_disjoint_eT true gn).union_left (FO_disjoint_eT false gn)))
  have a3 := ENNReal.lintegral_mul_le_Lp_mul_Lq (law (Gr R)) Real.HolderConjugate.two_two
    (measurable_SS (R := R) gn⁻¹ p).aemeasurable (measurable_SS (R := R) gn p).aemeasurable
  have a4 := a3.trans (mul_le_mul' (SS_moment_le hM h0 h1 g2) (SS_moment_le hM h0 h1 g1))
  calc law (Gr R) (JJ gn R p ∩ JJ gn⁻¹ R p)
      = ∫⁻ ω, (JJ gn R p).indicator 1 ω * (JJ gn⁻¹ R p).indicator 1 ω ∂law (Gr R) := by
        rw [← lintegral_indicator_one ((measurableSet_JJ p).inter (measurableSet_JJ p))]
        refine lintegral_congr fun ω ↦ ?_
        rw [inter_indicator_one]; rfl
    _ ≤ aa R p * ∫⁻ ω, (JJ gn R p).indicator 1 ω * SS gn⁻¹ R p ω ∂law (Gr R) := a1
    _ = aa R p * ∫⁻ ω, SS gn⁻¹ R p ω * (JJ gn R p).indicator 1 ω ∂law (Gr R) := by
        congr 1; exact lintegral_congr fun ω ↦ mul_comm _ _
    _ ≤ aa R p * (aa R p * ∫⁻ ω, SS gn⁻¹ R p ω * SS gn R p ω ∂law (Gr R)) := by gcongr
    _ ≤ aa R p * (aa R p * (200 * 200)) := by gcongr; exact a4
    _ = _ := by rw [nn]; push_cast; ring

/-- **Lemma 5**, the jump: `a = 0` or `a ≥ 1 / (4 n²)`. -/
theorem aa_jump (hM : Big R) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (hU : ∀ᵐ ω ∂law (Gr R), Un ω p) :
    aa R p = 0 ∨ ENNReal.ofReal (1 / (4 * (nn : ℝ) ^ 2)) ≤ aa R p := by
  by_cases h : aa R p = 0
  · exact Or.inl h
  right
  have ht : aa R p ≠ ∞ := measure_ne_top _ _
  have h2 := aa_le_sq hM h0 h1 hU
  have h3 : 1 ≤ 4 * (nn : ℝ≥0∞) ^ 2 * aa R p := by
    rw [pow_two (aa R p), ← mul_assoc] at h2
    exact (ENNReal.mul_le_mul_iff_left h ht).1 (by rwa [one_mul])
  calc ENNReal.ofReal (1 / (4 * (nn : ℝ) ^ 2))
      ≤ ENNReal.ofReal (1 / (4 * (nn : ℝ) ^ 2)) * (4 * (nn : ℝ≥0∞) ^ 2 * aa R p) :=
        le_mul_of_one_le_right' h3
    _ = ENNReal.ofReal (1 / (4 * (nn : ℝ) ^ 2)) * ENNReal.ofReal (4 * (nn : ℝ) ^ 2) * aa R p := by
        rw [← mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    _ = aa R p := by
        rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel (by rw [nn]; norm_num),
          ENNReal.ofReal_one, one_mul]

end UniquenessThresholdSpanningTrees
