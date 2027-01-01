import Conjectures.UniquenessThresholdSpanningTrees.Cut
import Conjectures.UniquenessThresholdSpanningTrees.Barrier

/-!
# The probability that the two ends of an edge are separated by closed edges

Lemma 6 (b) of the written proof: `a(p) ≥ 0.7` if `(1 - p)^3 ≥ 3 / (n - 1)`. The same estimate shows
that with positive probability the closed edges of a sheet separate the two ends of a given edge in
the whole graph. This is used for the lower bound of the uniqueness threshold.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise
open WiredMinimalSpanningForestEnds (Labels law openGraph)
open MinimalSpanningForests (law_closed measurableSet_closed measure_inter_of_disjoint dependsOn_mono
  reach_induction measurableSet_reachable shift shift_apply law_shift)

namespace UniquenessThresholdSpanningTrees

variable {R : ℕ} {p : ℝ}

/-- The bridge of `y` is open. -/
def Oq (ω : Om R) (p : ℝ) (y : L) : Prop := (ω (bE R (gL y)) : ℝ) ≤ p

/-- The bridges of the elements of `E`, as edges of the graph. -/
def bs (R : ℕ) (E : Set L) : Set (Gr R).edgeSet := {e | ∃ y ∈ E, e = bE R (gL y)}

lemma bs_mono {E E' : Set L} (h : E ⊆ E') : bs R E ⊆ bs R E' := fun _ ⟨y, hy, e⟩ ↦ ⟨y, h hy, e⟩

lemma bs_disjoint {E E' : Set L} (h : Disjoint E E') : Disjoint (bs R E) (bs R E') := by
  refine disjoint_left.2 ?_
  rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', e⟩
  exact disjoint_left.1 h hy (gL_injective (bE_inj e) ▸ hy')

instance : Countable Ver :=
  Function.Surjective.countable (f := ve) fun v ↦ QuotientGroup.mk_surjective v

/-- The ends of the edge of `z` are not joined by open bridges in `z E`. -/
def Nd (R : ℕ) (p : ℝ) (E : Set L) (z : L) : Set (Om R) :=
  {ω | ¬ (HH (z • E) (Oq ω p)).Reachable (ve z) (ve (z * om 1))}

/-- The edge of `z` is closed. -/
def Cz (R : ℕ) (p : ℝ) (z : L) : Set (Om R) := {ω | ∀ u, ¬ Oq ω p (z * et u)}

lemma Nd_dependsOn (p : ℝ) (E : Set L) (z : L) : DependsOn (· ∈ Nd R p E z) (bs R (z • E)) := by
  intro ω ω' h
  have : HH (z • E) (Oq ω p) = HH (z • E) (Oq ω' p) := by
    ext v w
    refine and_congr Iff.rfl (exists_congr fun y ↦ and_congr_right fun hy ↦ and_congr ?_ Iff.rfl)
    rw [Oq, Oq, h _ ⟨y, hy, rfl⟩]
  change (¬ _) = (¬ _)
  rw [this]

lemma Cz_dependsOn (p : ℝ) (z : L) : DependsOn (· ∈ Cz R p z) (bs R (z • range et)) := by
  intro ω ω' h
  refine propext (forall_congr' fun u ↦ ?_)
  have h1 : bE R (gL (z * et u)) ∈ bs R (z • range et) := ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, rfl⟩
  rw [Oq, Oq, h _ h1]

lemma measurableSet_Oq (p : ℝ) (y : L) : MeasurableSet {ω : Om R | Oq ω p y} := by
  have : {ω : Om R | Oq ω p y} = {ω | p < (ω (bE R (gL y)) : ℝ)}ᶜ := by
    ext ω; exact (not_lt (a := p)).symm
  rw [this]; exact (measurableSet_closed _).compl

lemma measurableSet_Cz (p : ℝ) (z : L) : MeasurableSet (Cz R p z) := by
  have : Cz R p z = ⋂ u, {ω | Oq ω p (z * et u)}ᶜ := by ext ω; simp [Cz]
  rw [this]; exact .iInter fun u ↦ (measurableSet_Oq p _).compl

lemma measurableSet_HH (p : ℝ) (E : Set L) (v w : Ver) :
    MeasurableSet {ω : Om R | (HH E (Oq ω p)).Reachable v w} := by
  refine measurableSet_reachable (fun v w ↦ ?_) v w
  have : {ω : Om R | (HH E (Oq ω p)).Adj v w} = ⋃ y : L, {ω | Oq ω p y} ∩ {_ω | v ≠ w ∧ y ∈ E ∧
      ((v = ve y ∧ w = ve (y * om 1)) ∨ (w = ve y ∧ v = ve (y * om 1)))} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred]
    exact ⟨fun ⟨h1, y, h2, h3, h4⟩ ↦ ⟨y, h3, h1, h2, h4⟩, fun ⟨y, h3, h1, h2, h4⟩ ↦ ⟨h1, y, h2, h3, h4⟩⟩
  rw [this]
  exact .iUnion fun y ↦ (measurableSet_Oq p y).inter (.const _)

lemma measurableSet_Nd (p : ℝ) (E : Set L) (z : L) : MeasurableSet (Nd R p E z) :=
  (measurableSet_HH p _ _ _).compl

lemma bE_shift (z y : L) (ω : Om R) :
    shift (tr R (gL z)) ω (bE R (gL y)) = ω (bE R (gL (z * y))) := by
  rw [shift_apply]
  congr 1
  refine Subtype.ext ?_
  change s(gL z * gL y, gL z * (gL y * wG)) = s(gL (z * y), gL (z * y) * wG)
  rw [map_mul, mul_assoc]

lemma law_Nd (p : ℝ) (E : Set L) (z : L) :
    (law (Gr R)).real (Nd R p E z) = (law (Gr R)).real (Nd R p E 1) := by
  refine congrArg ENNReal.toReal ?_
  rw [← law_shift (tr R (gL z)) (Nd R p E 1)]
  congr 1
  ext ω
  have h1 := HH_smul_reachable z E (Oq ω p) (ve 1) (ve (om 1))
  rw [smul_ve, smul_ve, mul_one] at h1
  refine not_congr (h1.trans ?_)
  have h2 : (fun y ↦ Oq ω p (z * y)) = Oq (shift (tr R (gL z)) ω) p := by
    funext y; rw [Oq, Oq, bE_shift]
  rw [h2, one_smul, one_mul]

lemma real_inter_of_disjoint {S T : Set (Gr R).edgeSet} (h : Disjoint S T) {A B : Set (Om R)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAS : DependsOn (· ∈ A) S)
    (hBT : DependsOn (· ∈ B) T) :
    (law (Gr R)).real (A ∩ B) = (law (Gr R)).real A * (law (Gr R)).real B := by
  have := measure_inter_of_disjoint (fun _ : (Gr R).edgeSet ↦ (volume : Measure unitInterval)) h
    hA hB hAS hBT
  exact (congrArg ENNReal.toReal this).trans ENNReal.toReal_mul

/-- Events that depend on disjoint sets of edges are independent. -/
lemma law_biInter {K : Type*} (s : Finset K) {A : K → Set (Om R)} {T : K → Set (Gr R).edgeSet}
    (hA : ∀ k, MeasurableSet (A k)) (hT : ∀ k ∈ s, DependsOn (· ∈ A k) (T k))
    (hd : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → Disjoint (T k) (T l)) :
    law (Gr R) (⋂ k ∈ s, A k) = ∏ k ∈ s, law (Gr R) (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert hk,
      ← ih (fun l hl ↦ hT l (Finset.mem_insert_of_mem hl)) fun l hl m hm ↦
        hd l (Finset.mem_insert_of_mem hl) m (Finset.mem_insert_of_mem hm)]
    refine measure_inter_of_disjoint (fun _ : (Gr R).edgeSet ↦ (volume : Measure unitInterval))
      (S := T k) (T := ⋃ l ∈ s, T l) ?_ (hA k)
      (Finset.measurableSet_biInter _ fun l _ ↦ hA l) (hT k (Finset.mem_insert_self _ _)) ?_
    · refine disjoint_iUnion₂_right.2 fun l hl ↦ hd k (Finset.mem_insert_self _ _) l
        (Finset.mem_insert_of_mem hl) ?_
      rintro rfl; exact hk hl
    · intro ω ω' h
      simp only [mem_iInter]
      refine propext (forall₂_congr fun l hl ↦ ?_)
      exact (hT l (Finset.mem_insert_of_mem hl) fun e he ↦ h e (mem_iUnion₂.2 ⟨l, hl, he⟩)).to_iff

lemma real_biInter {K : Type*} (s : Finset K) {A : K → Set (Om R)} {T : K → Set (Gr R).edgeSet}
    (hA : ∀ k, MeasurableSet (A k)) (hT : ∀ k ∈ s, DependsOn (· ∈ A k) (T k))
    (hd : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → Disjoint (T k) (T l)) :
    (law (Gr R)).real (⋂ k ∈ s, A k) = ∏ k ∈ s, (law (Gr R)).real (A k) :=
  (congrArg ENNReal.toReal (law_biInter s hA hT hd)).trans (ENNReal.toReal_prod _ _)

lemma law_Cz (h0 : 0 ≤ p) (h1 : p ≤ 1) (z : L) : (law (Gr R)).real (Cz R p z) = (1 - p) ^ 3 := by
  classical
  have hinj : Function.Injective fun u : Z3 ↦ bE R (gL (z * et u)) := fun u v h ↦
    et_inj.1 (mul_left_cancel (gL_injective (bE_inj h)))
  have h := law_closed (G := Gr R) h0 h1 (Finset.univ.map ⟨_, hinj⟩)
  have e : Cz R p z = {ω : Labels (Gr R) | ∀ e ∈ Finset.univ.map ⟨_, hinj⟩, p < (ω e : ℝ)} := by
    ext ω
    simp only [Cz, Oq, mem_ofPred, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, forall_exists_index, forall_apply_eq_imp_iff, not_le]
  rw [e, measureReal_def, h, Finset.card_map, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by linarith)]
  rfl

/-- The edge of `z` is closed, and its ends are not joined in `z E`. -/
def AA (R : ℕ) (p : ℝ) (E : Set L) (z : L) : Set (Om R) := Cz R p z ∩ Nd R p E z

lemma et_disjoint {E : Set L} (hE : E ⊆ Bs) : Disjoint (range et) E :=
  disjoint_left.2 fun _ ⟨u, hu⟩ h ↦ (hE h).2 u hu.symm

lemma smul_disjoint {E E' : Set L} (h : Disjoint E E') (z : L) : Disjoint (z • E) (z • E') := by
  refine disjoint_left.2 ?_
  rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', e⟩
  exact disjoint_left.1 h hy (mul_left_cancel e ▸ hy')

lemma law_AA (h0 : 0 ≤ p) (h1 : p ≤ 1) {E : Set L} (hE : E ⊆ Bs) (z : L) :
    (law (Gr R)).real (AA R p E z) = (1 - p) ^ 3 * (law (Gr R)).real (Nd R p E 1) := by
  rw [AA, real_inter_of_disjoint (bs_disjoint ?_) (measurableSet_Cz p z) (measurableSet_Nd p E z)
    (Cz_dependsOn p z) (Nd_dependsOn p E z), law_Cz h0 h1, law_Nd]
  exact smul_disjoint (et_disjoint hE) z

lemma AA_dependsOn (p : ℝ) (E : Set L) (i : Z3) (j : ZMod nn) :
    DependsOn (· ∈ AA R p E (et i * om j)) (bs R (Sd E i j)) := fun _ _ h ↦
  propext (and_congr
    (Cz_dependsOn p _ fun e he ↦ h e (bs_mono (smul_set_mono subset_union_left) he)).to_iff
    (Nd_dependsOn p E _ fun e he ↦ h e (bs_mono (smul_set_mono subset_union_right) he)).to_iff)

/-- The sides of a polygon except one. -/
def Jn : Finset (ZMod nn) := Finset.univ.filter fun j ↦ j ≠ 0

lemma card_Jn : Jn.card = 99 := by decide

/-- Each polygon `η^i ⟨ω⟩`, `i ∈ I`, has a closed side whose ends are not joined beyond it. -/
def UU (R : ℕ) (p : ℝ) (E : Set L) (I : Finset Z3) : Set (Om R) :=
  ⋂ i ∈ I, ⋃ j ∈ Jn, AA R p E (et i * om j)

lemma law_UU (h0 : 0 ≤ p) (h1 : p ≤ 1) {E : Set L} (hE : E ⊆ Bs) (I : Finset Z3) :
    (law (Gr R)).real (UU R p E I) =
      (1 - (1 - (1 - p) ^ 3 * (law (Gr R)).real (Nd R p E 1)) ^ 99) ^ I.card := by
  have hm : ∀ i, ∀ j, MeasurableSet (AA R p E (et i * om j)) := fun i j ↦
    (measurableSet_Cz p _).inter (measurableSet_Nd p E _)
  have hJ : ∀ {j}, j ∈ Jn → j ≠ 0 := fun h ↦ (Finset.mem_filter.1 h).2
  have hone : ∀ i, (law (Gr R)).real (⋃ j ∈ Jn, AA R p E (et i * om j)) =
      1 - (1 - (1 - p) ^ 3 * (law (Gr R)).real (Nd R p E 1)) ^ 99 := by
    intro i
    have h2 := real_biInter (R := R) Jn (A := fun j ↦ (AA R p E (et i * om j))ᶜ)
      (T := fun j ↦ bs R (Sd E i j)) (fun j ↦ (hm i j).compl)
      (fun j _ ω ω' h ↦ congrArg Not (AA_dependsOn p E i j h))
      fun j hj k hk hjk ↦ bs_disjoint (Sd_disjoint hE (hJ hj) (hJ hk) (Or.inr hjk))
    have h3 : ∀ j ∈ Jn, (law (Gr R)).real (AA R p E (et i * om j))ᶜ =
        1 - (1 - p) ^ 3 * (law (Gr R)).real (Nd R p E 1) := fun j _ ↦ by
      rw [probReal_compl_eq_one_sub (hm i j), law_AA h0 h1 hE]
    rw [Finset.prod_congr rfl h3, Finset.prod_const, card_Jn] at h2
    have h4 : (⋃ j ∈ Jn, AA R p E (et i * om j)) = (⋂ j ∈ Jn, (AA R p E (et i * om j))ᶜ)ᶜ := by
      simp only [compl_iInter, compl_compl]
    rw [h4, probReal_compl_eq_one_sub
      (Finset.measurableSet_biInter _ fun j _ ↦ (hm i j).compl), h2]
  have h5 := real_biInter (R := R) I (A := fun i ↦ ⋃ j ∈ Jn, AA R p E (et i * om j))
    (T := fun i ↦ ⋃ j ∈ Jn, bs R (Sd E i j))
    (fun i ↦ Finset.measurableSet_biUnion _ fun j _ ↦ hm i j) (fun i _ ω ω' h ↦ by
      simp only [mem_iUnion]
      exact propext (exists_congr fun j ↦ exists_congr fun hj ↦
        (AA_dependsOn p E i j fun e he ↦ h e (mem_iUnion₂.2 ⟨j, hj, he⟩)).to_iff))
    fun i _ k _ hik ↦ disjoint_iUnion₂_left.2 fun j hj ↦ disjoint_iUnion₂_right.2 fun l hl ↦
      bs_disjoint (Sd_disjoint hE (hJ hj) (hJ hl) (Or.inl hik))
  rw [UU, h5, Finset.prod_congr rfl fun i _ ↦ hone i, Finset.prod_const]

/-- On `UU R p E I` the ends of the edge `⟨η⟩` are not joined through the polygons in `I`. -/
lemma UU_subset {E : Set L} (hE : E ⊆ Bs) (I : Finset Z3) :
    UU R p E I ⊆ Nd R p (⋃ i ∈ (I : Set Z3), ⋃ j ∈ {j : ZMod nn | j ≠ 0}, Sd E i j) 1 := by
  classical
  intro ω hω
  have h1 : ∀ i, ∃ j, i ∈ I → j ≠ 0 ∧ ω ∈ AA R p E (et i * om j) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 (mem_iInter₂.1 hω i hi)
      exact ⟨j, fun _ ↦ ⟨(Finset.mem_filter.1 hj).2, h⟩⟩
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  choose J hJ using h1
  have := cut (I := (I : Set Z3)) hE (O := Oq ω p) (J := J) (fun i hi ↦ (hJ i hi).1)
    (fun i hi ↦ (hJ i hi).2.1) fun i hi ↦ by
      have h2 := (hJ i hi).2.2
      rw [Nd, mem_ofPred, mul_assoc, ← om_add] at h2
      exact h2
  change ¬ (HH (_ • _) _).Reachable _ _
  rw [one_smul, one_mul]; exact this

/-- The numerical step: if `(1 - p)^3 ≥ 3 / 99` and `y ≥ 0.7`, then `1 - (1 - (1 - p)^3 y)^99 ≥ 0.85`. -/
lemma num_step {δ y : ℝ} (hδ : 3 / 99 ≤ δ) (hδ1 : δ ≤ 1) (hy : 7 / 10 ≤ y) (hy1 : y ≤ 1) :
    17 / 20 ≤ 1 - (1 - δ * y) ^ 99 := by
  have h1 : 3 / 99 * (7 / 10) ≤ δ * y := mul_le_mul hδ hy (by norm_num) (by linarith)
  have h2 : δ * y ≤ 1 := by nlinarith
  have h3 : (1 - δ * y) ^ 99 ≤ (1 - 3 / 99 * (7 / 10)) ^ 99 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 99
  have h4 : (1 - 3 / 99 * (7 / 10) : ℝ) ^ 99 ≤ 3 / 20 := by norm_num
  have h5 := h3.trans h4
  generalize (1 - δ * y) ^ 99 = t at h5 ⊢
  linarith

section Bound

variable (h0 : 0 ≤ p) (hp : 3 / 99 ≤ (1 - p) ^ 3) (h1 : p ≤ 1)

include h0 hp h1

omit hp in
lemma cube_le : (1 - p) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)

/-- The bound `y_d ≥ 0.7`. -/
lemma law_Nd_Ed (d : ℕ) : 7 / 10 ≤ (law (Gr R)).real (Nd R p (Ed d) 1) := by
  induction d with
  | zero =>
    have : Nd R p (Ed 0) 1 = univ := by
      refine eq_univ_of_forall fun ω hr ↦ ?_
      have h2 := reach_induction (P := fun v ↦ v = ve 1) (fun a b (hab : (HH _ _).Adj a b) _ ↦ by
        obtain ⟨_, y, hy, _⟩ := hab
        rw [Ed, smul_set_empty] at hy; exact hy.elim) hr rfl
      exact ve_ne_om 1 h2.symm
    rw [this, probReal_univ]; norm_num
  | succ d ih =>
    have h2 : UU R p (Ed d) {gn, gn⁻¹} ⊆ Nd R p (Ed (d + 1)) 1 := by
      refine (UU_subset (Ed_subset d) _).trans (le_of_eq ?_)
      have : ((({gn, gn⁻¹} : Finset Z3)) : Set Z3) = {i | i ≠ 1} := by
        ext i; revert i; simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff, mem_ofPred]; decide
      rw [this]; rfl
    refine le_trans ?_ (measureReal_mono h2)
    rw [law_UU h0 h1 (Ed_subset d), show ({gn, gn⁻¹} : Finset Z3).card = 2 by decide]
    have h3 := num_step hp (cube_le h0 h1) ih measureReal_le_one
    generalize 1 - (1 - (1 - p) ^ 3 * (law (Gr R)).real (Nd R p (Ed d) 1)) ^ 99 = t at h3 ⊢
    nlinarith

/-- **Lemma 6 (b)**, in terms of the closed edges: with probability at least `0.7` the two ends of the
edge `⟨η⟩` are not joined by open bridges beyond it. -/
lemma law_Nd_Bs : 7 / 10 ≤ (law (Gr R)).real (Nd R p Bs 1) := by
  have h2 : Tendsto (fun d ↦ law (Gr R) (Nd R p (Ed d) 1)) atTop
      (𝓝 (law (Gr R) (⋂ d, Nd R p (Ed d) 1))) :=
    tendsto_measure_iInter_atTop (fun k ↦ (measurableSet_Nd _ _ _).nullMeasurableSet)
      (fun a b hab ω hω hr ↦ hω (hr.mono (HH_mono (smul_set_mono (Ed_mono hab)) _)))
      ⟨0, measure_ne_top _ _⟩
  have h3 := ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h2) fun d ↦
    law_Nd_Ed (R := R) h0 hp h1 d
  refine h3.trans (measureReal_mono fun ω hω hr ↦ ?_)
  rw [one_smul] at hr
  obtain ⟨d, hd⟩ := HH_exhaust (fun _ _ h ↦ Ed_mono h) (fun x hx _ ↦ exists_mem_Ed hx) hr
  refine mem_iInter.1 hω d ?_
  rwa [one_smul]

/-- The closed edges of the sheet `Λ` separate the ends of the edge `⟨η⟩` with positive
probability. -/
lemma law_Nd_univ : 1 / 99 ≤ (law (Gr R)).real (Nd R p univ 1) := by
  have h4 : ∀ d, 1 / 2 ≤ (law (Gr R)).real (Nd R p (Ef d) 1) := by
    intro d
    have h2 : UU R p (Ed d) Finset.univ ⊆ Nd R p (Ef d) 1 := by
      refine (UU_subset (Ed_subset d) _).trans (le_of_eq ?_)
      rw [Finset.coe_univ]; rfl
    refine le_trans ?_ (measureReal_mono h2)
    rw [law_UU h0 h1 (Ed_subset d), show (Finset.univ : Finset Z3).card = 3 by decide]
    have h3 := num_step hp (cube_le h0 h1) (law_Nd_Ed (R := R) h0 hp h1 d) measureReal_le_one
    have h5 : (17 / 20 : ℝ) ^ 3 ≤ (1 - (1 - (1 - p) ^ 3 *
        (law (Gr R)).real (Nd R p (Ed d) 1)) ^ 99) ^ 3 := by gcongr
    exact le_trans (by norm_num) h5
  have h2 : Tendsto (fun d ↦ law (Gr R) (Nd R p (Ef d) 1)) atTop
      (𝓝 (law (Gr R) (⋂ d, Nd R p (Ef d) 1))) :=
    tendsto_measure_iInter_atTop (fun k ↦ (measurableSet_Nd _ _ _).nullMeasurableSet)
      (fun a b hab ω hω hr ↦ hω (hr.mono (HH_mono (smul_set_mono (Ef_mono hab)) _)))
      ⟨0, measure_ne_top _ _⟩
  have h3 : 1 / 2 ≤ (law (Gr R)).real (Nd R p (range et)ᶜ 1) := by
    refine (ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h2) h4).trans
      (measureReal_mono fun ω hω hr ↦ ?_)
    rw [one_smul] at hr
    obtain ⟨d, hd⟩ := HH_exhaust (fun _ _ h ↦ Ef_mono h)
      (fun x (hx : x ∈ (range et)ᶜ) _ ↦ exists_mem_Ef fun v h ↦ hx ⟨v, h.symm⟩) hr
    refine mem_iInter.1 hω d ?_
    rwa [one_smul]
  have h5 : Cz R p 1 ∩ Nd R p (range et)ᶜ 1 ⊆ Nd R p univ 1 := by
    rintro ω ⟨hc, hn⟩ hr
    refine hn (hr.mono ?_)
    rintro a b ⟨hab, y, -, hO, hend⟩
    refine ⟨hab, y, ?_, hO, hend⟩
    rw [one_smul]
    rintro ⟨u, rfl⟩
    exact hc u (by rwa [one_mul])
  refine le_trans ?_ (measureReal_mono h5)
  rw [real_inter_of_disjoint (bs_disjoint (smul_disjoint disjoint_compl_right 1))
    (measurableSet_Cz p 1) (measurableSet_Nd p _ 1) (Cz_dependsOn p 1) (Nd_dependsOn p _ 1),
    law_Cz h0 h1]
  nlinarith

end Bound

/-! ## Connections in the graph -/

/-- A connection in the graph gives a connection in the complex `X`. -/
lemma HH_of_hb {S : Set G} {E : Set L} (hS : ∀ y, gL y ∈ S → y ∈ E) {ω : Om R} {u v : G}
    (h : (hb S ω p).Reachable u v) : (HH E (Oq ω p)).Reachable (lab u) (lab v) := by
  have key : ∀ x ∈ S, (hb S ω p).Adj x (x * wG) →
      (HH E (Oq ω p)).Reachable (lab x) (lab (x * wG)) := by
    intro x hx hadj
    by_cases h : x ∈ Sh
    · obtain ⟨y, rfl⟩ : ∃ y, gL y = x := h
      rw [wG, ← map_mul, lab_gL, lab_gL]
      obtain ⟨⟨h', hle⟩, -⟩ := hadj
      exact (HH_adj (hS y hx) hle).reachable
    · rw [wG, lab_mul_gL h]
  refine reach_induction (P := fun v ↦ (HH E (Oq ω p)).Reachable (lab u) (lab v)) ?_ h .rfl
  intro a b hab ha
  refine ha.trans ?_
  rcases hab.2 with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [lab_fc (ad_fc h)]
  · exact key a h hab
  · exact (key b h hab.symm).symm

/-- **Lemma 6 (b).** If `(1 - p)^3 ≥ 3 / (n - 1)`, then `a(p) ≥ 0.7`. -/
theorem aa_ge (h0 : 0 ≤ p) (hp : 3 / ((nn : ℝ) - 1) ≤ (1 - p) ^ 3) (h1 : p ≤ 1) :
    ENNReal.ofReal (7 / 10) ≤ aa R p := by
  have h2 := law_Nd_Bs (R := R) h0 (by rw [nn] at hp; norm_num at hp ⊢; exact hp) h1
  have h3 : Nd R p Bs 1 ⊆ Is R p 1 := by
    intro ω hω u v hu hv _ _ hr
    have h4 := HH_of_hb (E := Bs) (fun y hy ↦ by rwa [gL_mem_br, inv_one, one_mul] at hy) hr
    rw [lab_fc hu, lab_fc hv, lab_gL, lab_gL] at h4
    exact hω (by rwa [one_smul])
  refine le_trans ?_ (measure_mono h3)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (law (Gr R)) (Nd R p Bs 1))]
  exact ENNReal.ofReal_le_ofReal h2

end UniquenessThresholdSpanningTrees
