import Conjectures.MinimalSpanningForests.ClosedPaths
import Conjectures.MinimalSpanningForests.Crossing

/-!
# The probability of passing a face

This file proves Lemma 8: the probability of `Cr x` is at most `4 ε`.
-/

open MeasureTheory Set
open scoped ENNReal
open WiredMinimalSpanningForestEnds (Labels law openGraph)

namespace MinimalSpanningForests

variable {B : Type} [Group B]

/-! ## Measurability, translations and locality -/

lemma measurableSet_Wk [Finite B] (R : Set (Gam B)) (p : ℝ) (S : Set (Gam B)) (n : ℕ) :
    ∀ a b : Gam B, MeasurableSet {ω : Om B | Wk (hg R ω p) S n a b} := by
  induction n with
  | zero =>
    intro a b
    by_cases h : a = b ∧ a ∈ S
    · obtain ⟨rfl, h⟩ := h
      have : {ω : Om B | Wk (hg R ω p) S 0 a a} = univ := eq_univ_of_forall fun _ ↦ .nil a h
      rw [this]; exact .univ
    · have : {ω : Om B | Wk (hg R ω p) S 0 a b} = ∅ := eq_empty_of_forall_notMem fun ω hω ↦ by
        cases hω with | nil _ h' => exact h ⟨rfl, h'⟩
      rw [this]; exact .empty
  | succ n ih =>
    intro a c
    by_cases hc : c ∈ S
    · have : {ω : Om B | Wk (hg R ω p) S (n + 1) a c} =
          ⋃ b, {ω | Wk (hg R ω p) S n a b} ∩ {ω | (hg R ω p).Adj b c} := by
        ext ω
        simp only [mem_iUnion, mem_inter_iff, mem_ofPred]
        constructor
        · intro h
          cases h with | snoc h1 h2 _ => exact ⟨_, h1, h2⟩
        · rintro ⟨b, h1, h2⟩; exact .snoc h1 h2 hc
      rw [this]; exact .iUnion fun b ↦ (ih a b).inter (measurableSet_hg R p b c)
    · have : {ω : Om B | Wk (hg R ω p) S (n + 1) a c} = ∅ :=
        eq_empty_of_forall_notMem fun ω hω ↦ hc hω.right_mem
      rw [this]; exact .empty

lemma measurableSet_Jn [Finite B] (R : Set (Gam B)) (p : ℝ) (a : Gam B) :
    MeasurableSet {ω : Om B | Jn R ω p a} := by
  have : {ω : Om B | Jn R ω p a} = ⋃ u, ⋃ (_ : fc u = fc a), {ω | good ω p u} ∩
      {ω | (hg R ω p).Reachable a u} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred, exists_prop]; rfl
  rw [this]
  exact .iUnion fun u ↦ .iUnion fun _ ↦ (measurableSet_good p u).inter (measurableSet_hgr R p a u)

lemma measurableSet_CrN [Finite B] (p : ℝ) (N : ℕ) (x : Gam B) : MeasurableSet (CrN p N x) := by
  have : CrN p N x = ⋃ n : ℤ, ⋃ m : ℤ, ⋃ (_ : n < 0), ⋃ (_ : 0 < m),
      (⋃ k, ⋃ (_ : k ≤ N), {ω | Wk (hg (Ro x) ω p) univ k (mv x (gm ^ n)) (mv x (gm ^ m))}) ∩
        {ω | Jn (Ro x) ω p (mv x (gm ^ n))}ᶜ := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred, exists_prop, mem_compl_iff]; rfl
  rw [this]
  exact .iUnion fun n ↦ .iUnion fun m ↦ .iUnion fun _ ↦ .iUnion fun _ ↦
    (MeasurableSet.iUnion fun k ↦ .iUnion fun _ ↦ measurableSet_Wk _ p _ k _ _).inter
      (measurableSet_Jn _ p _).compl

lemma Ro_shift (g x v : Gam B) : v ∈ Ro x ↔ g * v ∈ Ro (g * x) := by
  change _ ≠ _ ↔ _ ≠ _
  rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, Ne, Ne, mul_right_inj,
    EmbeddingLike.apply_eq_iff_eq]

lemma Wk_shift (g : Gam B) {R R' : Set (Gam B)} (hR : ∀ x, x ∈ R' ↔ g * x ∈ R) (ω : Om B) (p : ℝ)
    {n : ℕ} {a b : Gam B} (h : Wk (hg R' (shift (tr g) ω) p) univ n a b) :
    Wk (hg R ω p) univ n (g * a) (g * b) := by
  induction h with
  | nil => exact .nil _ trivial
  | snoc _ h _ ih => exact .snoc ih ((hg_shift g hR ω p _ _).1 h) trivial

lemma Jn_shift (g : Gam B) {R R' : Set (Gam B)} (hR : ∀ x, x ∈ R' ↔ g * x ∈ R) (ω : Om B) (p : ℝ)
    {a : Gam B} : Jn R' (shift (tr g) ω) p a ↔ Jn R ω p (g * a) := by
  constructor
  · rintro ⟨u, h1, h2, h3⟩
    exact ⟨g * u, (fc_mul_left g).2 h1, (good_shift _ _ _ _).1 h2,
      (hg_shift_reachable g hR _ _ _ _).1 h3⟩
  · rintro ⟨u, h1, h2, h3⟩
    refine ⟨g⁻¹ * u, ?_, ?_, ?_⟩
    · rwa [← fc_mul_left g, mul_inv_cancel_left]
    · rwa [good_shift, mul_inv_cancel_left]
    · rwa [hg_shift_reachable g hR, mul_inv_cancel_left]

lemma CrN_shift_sub (p : ℝ) (N : ℕ) (g x : Gam B) :
    shift (tr g) ⁻¹' CrN p N x ⊆ CrN p N (g * x) := by
  rintro ω ⟨n, m, hn, hm, ⟨k, hk, hw⟩, hj⟩
  refine ⟨n, m, hn, hm, ⟨k, hk, ?_⟩, ?_⟩
  · rw [← mul_mv, ← mul_mv]; exact Wk_shift g (Ro_shift g x) ω p hw
  · rw [← mul_mv]; exact fun h ↦ hj ((Jn_shift g (Ro_shift g x) ω p).2 h)

/-- The probability of `CrN N x` does not depend on `x`. -/
noncomputable def chi (B : Type) [Group B] (p : ℝ) (N : ℕ) : ℝ≥0∞ :=
  law (Gr B) (CrN p N (1 : Gam B))

lemma law_CrN (p : ℝ) (N : ℕ) (x : Gam B) : law (Gr B) (CrN p N x) = chi B p N := by
  refine le_antisymm ?_ ?_
  · rw [← law_shift (tr x⁻¹) (CrN p N x)]
    refine measure_mono ((CrN_shift_sub p N x⁻¹ x).trans ?_)
    rw [inv_mul_cancel]
  · rw [chi, ← law_shift (tr x) (CrN p N 1)]
    refine measure_mono ((CrN_shift_sub p N x 1).trans ?_)
    rw [mul_one]

/-- The bush of `x`, seen from the sheet of `x`. -/
def Bu (x : Gam B) : Set (Gam B) := {v | lab x.left v = cu x.right}

lemma closed_Bu (x : Gam B) : Closed (Ro x) (Bu x) := by
  rintro v hv u (h | ⟨rfl, h, -⟩)
  · exact (lab_fc _ (fc_eq_of_SA h)).symm.trans hv
  · exact (lab_mul_brg h).trans hv

lemma Bu_congr {x u v : Gam B} (h : fc u = fc v) : u ∈ Bu x ↔ v ∈ Bu x := by
  rw [Bu, mem_ofPred, mem_ofPred, lab_fc _ h]

lemma mem_Bu_self (x : Gam B) : x ∈ Bu x := lab_self x

lemma Wk_local {R U : Set (Gam B)} (hU : Closed R U) {ω ω' : Om B} {p : ℝ}
    (h : ∀ e ∈ eIn U, ω e = ω' e) {n : ℕ} {a b : Gam B} (ha : a ∈ U)
    (hw : Wk (hg R ω p) univ n a b) : b ∈ U ∧ Wk (hg R ω' p) univ n a b := by
  induction hw with
  | nil => exact ⟨ha, .nil _ trivial⟩
  | @snoc n a b c _ hbc _ ih =>
    obtain ⟨hb, ih⟩ := ih ha
    have hc := hU b hb c hbc.2
    refine ⟨hc, .snoc ih ⟨(openGraph_congr fun h' ↦ h _ ?_).1 hbc.1, hbc.2⟩ trivial⟩
    intro v hv
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    exacts [hb, hc]

lemma CrN_dependsOn (p : ℝ) (N : ℕ) (x : Gam B) : DependsOn (· ∈ CrN p N x) (eIn (Bu x)) := by
  have hf : ∀ i : ℤ, mv x (gm ^ i) ∈ Bu x := fun i ↦ by
    have := fc_mv_zpow x 1 i
    rw [one_mul, mv_one] at this
    exact (Bu_congr this).2 (mem_Bu_self x)
  have key : ∀ ω ω' : Om B, (∀ e ∈ eIn (Bu x), ω e = ω' e) → ω ∈ CrN p N x → ω' ∈ CrN p N x := by
    rintro ω ω' h ⟨n, m, hn, hm, ⟨k, hk, hw⟩, hj⟩
    refine ⟨n, m, hn, hm, ⟨k, hk, (Wk_local (closed_Bu x) h (hf n) hw).2⟩, fun hj' ↦ hj ?_⟩
    obtain ⟨u, h1, h2, h3⟩ := hj'
    obtain ⟨i, hi⟩ := Wk.exists_of_reachable h3
    refine ⟨u, h1, ?_, (Wk_local (closed_Bu x) (fun e he ↦ (h e he).symm) (hf n) hi).2.reachable⟩
    refine (good_dependsOn p u fun e he ↦ h e (eIn_mono (fun v hv ↦ ?_) he)).to_iff.2 h2
    exact (Bu_congr (hv.trans h1)).2 (hf n)
  exact fun ω ω' h ↦ propext ⟨key ω ω' h, key ω' ω fun e he ↦ (h e he).symm⟩

/-! ## The weak vertices are independent -/

/-- The edges that are used for the vertex `y` apart from the edges of its face. -/
def Ew (y : Gam B) : Set (Gr B).edgeSet := {bE y} ∪ eIn (Bu (y * brg))

/-- The bridge is closed or cannot be used to join the large cluster. -/
def Wb (p : ℝ) (N : ℕ) (y : Gam B) : Set (Om B) :=
  {ω | p < (ω (bE y) : ℝ)} ∪ ({ω | ¬ good ω p (y * brg)} ∪ CrN p N (y * brg))

lemma weak_iff {ω : Om B} {p : ℝ} {N : ℕ} {y : Gam B} :
    Weak ω p N y ↔ ¬ good ω p y ∨ ω ∈ Wb p N y := .rfl

lemma Wb_dependsOn (p : ℝ) (N : ℕ) (y : Gam B) : DependsOn (· ∈ Wb p N y) (Ew y) := by
  intro ω ω' h
  refine propext (or_congr ?_ (or_congr (not_congr ?_) ?_))
  · exact (closed_dependsOn y fun e he ↦ h e (Or.inl he)).to_iff
  · refine (good_dependsOn p (y * brg) fun e he ↦ h e (Or.inr (eIn_mono (fun v hv ↦ ?_) he))).to_iff
    exact (Bu_congr hv).2 (mem_Bu_self _)
  · exact (CrN_dependsOn p N (y * brg) fun e he ↦ h e (Or.inr he)).to_iff

lemma not_mem_Bu_brg {y v : Gam B} (h : fc v = fc y) : v ∉ Bu (y * brg) := by
  rw [Bu, mem_ofPred, lab_fc _ h, brg_left, lab_self]
  exact cu_ne_sg _

lemma Bu_disjoint {y y' : Gam B} (h : fc y = fc y') (hne : y ≠ y') :
    Disjoint (Bu (y * brg)) (Bu (y' * brg)) := by
  refine disjoint_left.2 fun v hv hv' ↦ ?_
  by_cases hl : y.left = y'.left
  · rw [Bu, mem_ofPred, brg_left] at hv hv'
    rw [hl, hv'] at hv
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, y' = mv y (gm ^ k) := by
      obtain ⟨k, hk⟩ := exists_zpow_of_same (fc_eq.1 h) hl
      exact ⟨k, by rw [mv_zpow]; exact hk⟩
    have hv : cu (y.right * (gm ^ k * sg)) = cu (y.right * sg) := by
      rw [← mul_assoc]; exact hv
    rw [cu_mul_left] at hv
    obtain ⟨j, hj⟩ := cu_eq.1 hv.symm
    have := zpow_mul_sg_eq hj
    rw [this, zpow_zero, mv_one] at hne
    exact hne rfl
  · have h1 : lab y.left v ≠ lab y.left y' := by
      rw [lab_fc _ h.symm, lab_self]
      rw [Bu, mem_ofPred, brg_left] at hv
      rw [hv]; exact (cu_ne_sg _).symm
    have := lab_other hl rfl rfl h1
    rw [lab_fc _ h, lab_self] at this
    rw [Bu, mem_ofPred, brg_left, this] at hv'
    exact cu_ne_sg _ hv'

lemma Ew_disjoint {y y' : Gam B} (h : fc y = fc y') (hne : y ≠ y') : Disjoint (Ew y) (Ew y') := by
  have key : ∀ {y y' : Gam B}, fc y = fc y' → Disjoint {bE y} (eIn (Bu (y' * brg))) := by
    intro y y' h
    rw [disjoint_singleton_left]
    exact fun h' ↦ not_mem_Bu_brg h (h' y (Sym2.mem_mk_left _ _))
  refine ((disjoint_singleton.2 fun e ↦ ?_).union_right (key h)).union_left
    ((key h.symm).symm.union_right ?_)
  · have e : s(y, y * brg) = s(y', y' * brg) := congrArg Subtype.val e
    rcases Sym2.eq_iff.1 e with ⟨e, -⟩ | ⟨e, -⟩
    · exact hne e
    · rw [e] at h; exact fc_brg y' h
  · refine disjoint_left.2 fun e he he' ↦ ?_
    obtain ⟨v, hv⟩ := exists_mem e
    exact disjoint_left.1 (Bu_disjoint h hne) (he v hv) (he' v hv)

lemma Ew_disjoint_face {y x : Gam B} (h : fc y = fc x) :
    Disjoint (eIn {v | fc v = fc x}) (Ew y) := by
  refine disjoint_left.2 ?_
  rintro e he (he' | he')
  · rw [mem_singleton_iff.1 he'] at he
    exact fc_brg y ((he (y * brg) (Sym2.mem_mk_right _ _)).trans h.symm)
  · obtain ⟨v, hv⟩ := exists_mem e
    exact not_mem_Bu_brg ((he v hv).trans h.symm) (he' v hv)

section Fin

variable [Finite B] {p : ℝ}

lemma measurableSet_Wb (p : ℝ) (N : ℕ) (y : Gam B) : MeasurableSet (Wb p N y) :=
  (measurableSet_closed _).union ((measurableSet_bad p _).union (measurableSet_CrN p N _))

/-- The bound for the probability that a vertex is weak. -/
noncomputable def rw' (B : Type) [Group B] (p : ℝ) (N : ℕ) : ℝ≥0∞ :=
  qq p + (eps (Nat.card B) + chi B p N)

lemma law_Wb_le (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (N : ℕ) (y : Gam B) :
    law (Gr B) (Wb p N y) ≤ rw' B p N := by
  refine (measure_union_le _ _).trans (add_le_add (law_closed_one h0 h1 _).le ?_)
  refine (measure_union_le _ _).trans (add_le_add (law_bad_one hM h0 h1 _) (law_CrN p N _).le)

/-- The bad vertices and the weak vertices in a face. -/
def BW (p : ℝ) (N : ℕ) (X Y : Finset (Gam B)) : Set (Om B) :=
  {ω | (∀ v ∈ X, ¬ good ω p v) ∧ ∀ v ∈ Y, Weak ω p N v}

lemma law_BW_le (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (N : ℕ) (x : Gam B)
    (X Y : Finset (Gam B)) (hX : ∀ v ∈ X, fc v = fc x) (hY : ∀ v ∈ Y, fc v = fc x)
    (hXY : Disjoint X Y) : law (Gr B) (BW p N X Y) ≤
      eps (Nat.card B) ^ X.card * (eps (Nat.card B) + rw' B p N) ^ Y.card := by
  classical
  have hsub : BW p N X Y ⊆ ⋃ Z ∈ Y.powerset, {ω | ∀ v ∈ X ∪ Z, ¬ good ω p v} ∩
      ⋂ v ∈ Y \ Z, Wb p N v := by
    rintro ω ⟨h2, h3⟩
    refine mem_iUnion₂.2 ⟨Y.filter fun v ↦ ¬ good ω p v,
      Finset.mem_powerset.2 (Finset.filter_subset _ _), fun v hv ↦ ?_, mem_iInter₂.2 fun v hv ↦ ?_⟩
    · rcases Finset.mem_union.1 hv with hv | hv
      · exact h2 v hv
      · exact (Finset.mem_filter.1 hv).2
    · obtain ⟨hv, hv'⟩ := Finset.mem_sdiff.1 hv
      exact (weak_iff.1 (h3 v hv)).resolve_left fun h ↦ hv' (Finset.mem_filter.2 ⟨hv, h⟩)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hterm : ∀ Z ∈ Y.powerset, law (Gr B) ({ω | ∀ v ∈ X ∪ Z, ¬ good ω p v} ∩
      ⋂ v ∈ Y \ Z, Wb p N v) ≤
        eps (Nat.card B) ^ X.card * (eps (Nat.card B) ^ Z.card * rw' B p N ^ (Y.card - Z.card)) := by
    intro Z hZ
    have hZ := Finset.mem_powerset.1 hZ
    have m1 : MeasurableSet {ω : Om B | ∀ v ∈ X ∪ Z, ¬ good ω p v} := by
      have : {ω : Om B | ∀ v ∈ X ∪ Z, ¬ good ω p v} = ⋂ v ∈ X ∪ Z, {ω | ¬ good ω p v} := by
        ext; simp
      rw [this]; exact Finset.measurableSet_biInter _ fun v _ ↦ measurableSet_bad p v
    have m2 := Finset.measurableSet_biInter (Y \ Z) fun v _ ↦ measurableSet_Wb p N v
    have hYZ : ∀ v ∈ Y \ Z, fc v = fc x := fun v hv ↦ hY v (Finset.mem_sdiff.1 hv).1
    have hd : Disjoint (eIn {v | fc v = fc x}) (⋃ v ∈ Y \ Z, Ew v) :=
      disjoint_iUnion₂_right.2 fun v hv ↦ Ew_disjoint_face (hYZ v hv)
    have := measure_inter_of_disjoint (fun _ : (Gr B).edgeSet ↦ (volume : Measure unitInterval))
      hd m1 m2 ?_ ?_
    · refine this.le.trans ?_
      refine (mul_le_mul' (law_bad_le hM h0 h1 (X ∪ Z)) (measure_biInter_le _ (Y \ Z) Ew _ ?_
        (fun v _ ↦ measurableSet_Wb p N v) (fun v _ ↦ Wb_dependsOn p N v)
        (fun v _ ↦ law_Wb_le hM h0 h1 N v))).trans (le_of_eq ?_)
      · exact fun v hv w hw hne ↦ Ew_disjoint ((hYZ v hv).trans (hYZ w hw).symm) hne
      · rw [Finset.card_union_of_disjoint (hXY.mono_right hZ), pow_add, mul_assoc,
          Finset.card_sdiff_of_subset hZ]
    · intro ω ω' h
      refine propext (forall₂_congr fun v hv ↦ not_congr (good_dependsOn p v fun e he ↦ h e ?_).to_iff)
      have hv : fc v = fc x := (Finset.mem_union.1 hv).elim (hX v) fun h ↦ hY v (hZ h)
      rwa [← hv]
    · intro ω ω' h
      refine propext (mem_iInter₂.trans (Iff.trans ?_ mem_iInter₂.symm))
      exact forall₂_congr fun v hv ↦ (Wb_dependsOn p N v fun e he ↦
        h e (mem_iUnion₂.2 ⟨v, hv, he⟩)).to_iff
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]

end Fin

end MinimalSpanningForests
