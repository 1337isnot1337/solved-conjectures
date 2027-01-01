import Conjectures.UniquenessThresholdSpanningTrees.CutLaw
import Conjectures.MinimalSpanningForests.LowerBound

/-!
# The lower bound for the uniqueness threshold

If `(1 - p)^3 ≥ 3 / (n - 1)`, in particular if `p ≤ 1 / 2`, then there is not almost surely exactly one
infinite cluster. The written proof uses the monotonicity of uniqueness in `p`. Here we use a
sequence of vertices that runs through infinitely many sheets. In each sheet the closed edges
separate the two ends of the sequence with probability at least `1 / 99`, independently.
-/

open MeasureTheory Set
open scoped ENNReal Pointwise
open WiredMinimalSpanningForestEnds (Labels law openGraph)
open MinimalSpanningForests (shift shift_apply law_shift oneInfinite_iff reach_induction ltr len idx
  idx_cons idx_ltr measurableSet_infinite measurableSet_reachable measurableSet_openAdj
  sum_le_one_add dependsOn_mono)

namespace UniquenessThresholdSpanningTrees

variable {R : ℕ} {p : ℝ}

/-! ## The sequence -/

/-- The homomorphism that kills `C` and is injective on `ζ` and on `ω`. -/
noncomputable def kc : G →* L :=
  gLift (aLift 1 (Monoid.CoprodI.lift fun t : Bool ↦ cond t et (et.comp invMonoidHom)) (by
    rw [MonoidHom.one_apply, cc, map_mul]
    refine Eq.symm ((congrArg₂ (· * ·) (Monoid.CoprodI.lift_of _ _)
      (Monoid.CoprodI.lift_of _ _)).trans ?_)
    change et gn * et gn⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]))
  (SemidirectProduct.inr.comp SemidirectProduct.rightHom) fun c ↦ by
    rw [aLift_aC, MonoidHom.one_apply]
    change om (ix (jL c)) = 1
    rw [ix_jL, om_zero]

lemma kc_gL (x : L) : kc (gL x) = om (ix x) := gLift_gL _ _ _ _

/-- The element `ζ η⁻¹`. -/
noncomputable def ze : A := aZ (ltr true gn) * (aC (ltr true gn))⁻¹

lemma kc_ze : kc (gA ze) = et gn := by
  refine (gLift_gA _ _ _ _).trans ?_
  rw [ze, map_mul, map_inv, aLift_aC, aLift_aZ, MonoidHom.one_apply, inv_one, mul_one]
  exact Monoid.CoprodI.lift_of _ _

lemma alt_last {v : Z3} (hv : v ≠ 1) {s : ZMod nn} (hs : s ≠ 0) (m : ℕ) :
    len (et v * (om s * et v) ^ m).left = m + 1 ∧
      idx (et v * (om s * et v) ^ m).left⁻¹ = some (ix (et v * (om s * et v) ^ m)) := by
  induction m with
  | zero =>
    rw [pow_zero, mul_one]
    refine ⟨len_ltr hv, ?_⟩
    change idx (ltr 0 v)⁻¹ = some 0
    rw [← map_inv, idx_ltr (inv_ne_one.2 hv)]
  | succ m ih =>
    have h7 : idx (et v * (om s * et v) ^ m * om s).left⁻¹ ≠
        some (ix (et v * (om s * et v) ^ m * om s)) := by
      rw [mul_om_left, ih.2, ix_mul _ (om s), ix_om]
      intro e
      exact hs (left_eq_add.1 (Option.some.inj e))
    rw [pow_succ, ← mul_assoc, ← mul_assoc, mul_et_left, len_mul_ltr hv h7, mul_om_left, ih.1,
      mul_inv_rev, ← map_inv, idx_cons (inv_ne_one.2 hv) (by rwa [mul_om_left] at h7)]
    refine ⟨rfl, ?_⟩
    rw [ix_mul _ (et v), ix_et, add_zero]

/-- The words `u (ω^{±1} u)^m`, `u = (ζ η⁻¹)^{±1}`, are not in the sheet `Λ`. -/
lemma alt_notMem {a : A} {v : Z3} (ha : kc (gA a) = et v) (hv : v ≠ 1) {s : ZMod nn} (hs : s ≠ 0)
    (m : ℕ) : gA a * (gL (om s) * gA a) ^ m ∉ Sh := by
  intro h
  have h1 : kc (gA a * (gL (om s) * gA a) ^ m) = et v * (om s * et v) ^ m := by
    rw [map_mul, map_pow, map_mul, ha, kc_gL, ix_om]
  have h2 := (alt_last hv hs m).1
  rw [← h1, ← mem_Sh.1 h, kc_gL, om_left, len_one] at h2
  omega

lemma lab_alt {a : A} {v : Z3} (ha : kc (gA a) = et v) (hv : v ≠ 1) {s : ZMod nn} (hs : s ≠ 0)
    (m : ℕ) : lab (gA a * (gL (om s) * gA a) ^ m) = ve 1 := by
  induction m with
  | zero =>
    rw [pow_zero, mul_one]
    have h := lab_mul_gA 1 a
    rwa [one_mul, ← map_one gL, lab_gL] at h
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc, lab_mul_gA, lab_mul_gL (alt_notMem ha hv hs m), ih]

/-- The step of the sequence. -/
noncomputable def hz : G := gL (om 1) * gA ze

lemma lab_hz_pos (m : ℕ) : lab (hz ^ (m + 1)) = ve (om 1) := by
  rw [pow_succ', hz, mul_assoc, lab_gL_mul, lab_alt kc_ze gn_ne_one (by decide), smul_ve, mul_one]

lemma kc_ze_inv : kc (gA ze⁻¹) = et gn⁻¹ := by rw [map_inv, map_inv, kc_ze, map_inv]

lemma hz_inv_pow (m : ℕ) :
    (hz ^ (m + 1))⁻¹ = gA ze⁻¹ * (gL (om (-1)) * gA ze⁻¹) ^ m * gL (om (-1)) := by
  induction m with
  | zero => rw [hz, om_neg, map_inv, map_inv]; group
  | succ m ih =>
    rw [pow_succ', mul_inv_rev, ih, hz, mul_inv_rev, pow_succ, om_neg, map_inv, map_inv]
    simp only [mul_assoc]

lemma lab_hz_neg (m : ℕ) : lab (hz ^ m)⁻¹ = ve 1 := by
  cases m with
  | zero => rw [pow_zero, inv_one, ← map_one gL, lab_gL]
  | succ m =>
    have hg : gn⁻¹ ≠ 1 := inv_ne_one.2 gn_ne_one
    rw [hz_inv_pow, lab_mul_gL (alt_notMem kc_ze_inv hg (by decide) m), lab_alt kc_ze_inv hg
      (by decide)]

lemma hz_notMem (m : ℕ) : hz ^ (m + 1) ∉ Sh := by
  rw [pow_succ']
  nth_rewrite 1 [hz]
  rw [mul_assoc, mem_Sh_mul]
  exact alt_notMem kc_ze gn_ne_one (by decide) m

/-! ## The cuts -/

/-- The closed edges of the sheet of `hz ^ i` separate the two parts of the sequence. -/
def Zc (R : ℕ) (p : ℝ) (i : ℕ) : Set (Om R) := shift (tr R (hz ^ i)) ⁻¹' Nd R p univ 1

lemma openGraph_shift_reachable (g : G) (ω : Om R) (x y : G) :
    (openGraph (shift (tr R g) ω) p).Reachable x y ↔ (openGraph ω p).Reachable (g * x) (g * y) := by
  have := hb_shift_reachable g (S := univ) (S' := univ) (by simp) ω p x y
  rwa [hb_univ, hb_univ] at this

theorem not_reachable_of_Zc {ω : Om R} {i m n : ℕ} (h : ω ∈ Zc R p i) (h1 : m ≤ i) (h2 : i < n) :
    ¬ (openGraph ω p).Reachable (hz ^ m) (hz ^ n) := by
  intro hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt h2
  have h3 := (openGraph_shift_reachable (hz ^ (m + k)) ω (hz ^ k)⁻¹ (hz ^ (l + 1))).2 (by
    rw [pow_add, mul_inv_cancel_right, ← pow_add, ← pow_add, ← add_assoc]; exact hr)
  rw [← hb_univ] at h3
  have h4 := HH_of_hb (E := univ) (fun _ _ ↦ trivial) h3
  rw [lab_hz_neg, lab_hz_pos] at h4
  refine h ?_
  rwa [smul_set_univ, one_mul]

/-- The edges on which a cut depends. -/
def Ze (R i : ℕ) : Set (Gr R).edgeSet := {e | ∃ y, e = bE R (hz ^ i * gL y)}

lemma Zc_dependsOn (i : ℕ) : DependsOn (· ∈ Zc R p i) (Ze R i) := by
  intro ω ω' h
  refine Nd_dependsOn p univ 1 ?_
  rintro _ ⟨y, -, rfl⟩
  rw [shift_apply, shift_apply]
  refine h _ ⟨y, Subtype.ext ?_⟩
  change s(hz ^ i * gL y, hz ^ i * (gL y * wG)) = s(hz ^ i * gL y, hz ^ i * gL y * wG)
  rw [mul_assoc]

lemma Ze_disjoint {i j : ℕ} (h : i < j) : Disjoint (Ze R i) (Ze R j) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨y, rfl⟩ ⟨y', e⟩
  have e := bE_inj e
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [add_assoc, pow_add, mul_assoc, mul_right_inj] at e
  refine hz_notMem k ?_
  have : hz ^ (k + 1) = gL (y * y'⁻¹) := by rw [map_mul, map_inv, e, mul_inv_cancel_right]
  rw [this]; exact gL_mem _

lemma measurableSet_Zc (i : ℕ) : MeasurableSet (Zc R p i) :=
  (shift (tr R (hz ^ i))).measurable (measurableSet_Nd p _ _)

section Bound

variable (h0 : 0 ≤ p) (hp : 3 / 99 ≤ (1 - p) ^ 3) (h1 : p ≤ 1)

include h0 hp h1

lemma Zc_real_ge (i : ℕ) : 1 / 99 ≤ (law (Gr R)).real (Zc R p i) := by
  refine (law_Nd_univ (R := R) h0 hp h1).trans (le_of_eq ?_)
  exact (congrArg ENNReal.toReal (law_shift (tr R (hz ^ i)) (Nd R p univ 1))).symm

lemma reach_le (m n : ℕ) :
    (law (Gr R)).real {ω | (openGraph ω p).Reachable (hz ^ m) (hz ^ (m + n))} ≤ (98 / 99) ^ n := by
  have hsub : {ω : Om R | (openGraph ω p).Reachable (hz ^ m) (hz ^ (m + n))} ⊆
      ⋂ i ∈ Finset.range n, (Zc R p (m + i))ᶜ := fun ω hω ↦ mem_iInter₂.2 fun i hi h ↦
    not_reachable_of_Zc h (Nat.le_add_right _ _) (by have := Finset.mem_range.1 hi; omega) hω
  refine (measureReal_mono hsub).trans ?_
  rw [real_biInter (Finset.range n) (T := fun i ↦ Ze R (m + i)) (fun i ↦ (measurableSet_Zc _).compl)
    (fun i _ ω ω' h ↦ congrArg Not (Zc_dependsOn _ h)) fun i _ j _ hij ↦ ?_]
  · refine (Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun i _ ↦ ?_).trans
      (le_of_eq (by rw [Finset.prod_const, Finset.card_range]))
    rw [probReal_compl_eq_one_sub (measurableSet_Zc _)]
    linarith [Zc_real_ge (R := R) h0 hp h1 (m + i)]
  · rcases lt_or_gt_of_ne hij with h | h
    · exact Ze_disjoint (by omega)
    · exact (Ze_disjoint (by omega)).symm

end Bound

/-- **The lower bound**: if `(1 - p)^3 ≥ 3 / (n - 1)`, then it is not true that there is almost surely
exactly one infinite cluster. -/
theorem not_UIC (h0 : 0 ≤ p) (hp : 3 / 99 ≤ (1 - p) ^ 3) (h1 : p ≤ 1) : ¬ UIC R p := by
  intro hU
  let I : G → Set (Om R) := fun x ↦ {ω | {y | (openGraph ω p).Reachable x y}.Infinite}
  have hinf : ∀ x, MeasurableSet (I x) := fun x ↦
    measurableSet_infinite fun y ↦ measurableSet_reachable (measurableSet_openAdj p) x y
  have hshift : ∀ x : G, law (Gr R) (I x) = law (Gr R) (I 1) := by
    intro x
    rw [← law_shift (tr R x) (I 1)]
    congr 1; ext ω
    have e : {y | (openGraph ω p).Reachable x y} =
        (x * ·) '' {y | (openGraph (shift (tr R x) ω) p).Reachable 1 y} := by
      ext y
      constructor
      · intro hy
        refine ⟨x⁻¹ * y, ?_, mul_inv_cancel_left _ _⟩
        change (openGraph (shift (tr R x) ω) p).Reachable 1 _
        rw [openGraph_shift_reachable, mul_one, mul_inv_cancel_left]; exact hy
      · rintro ⟨y, hy, rfl⟩
        have hy := (openGraph_shift_reachable x ω 1 y).1 hy
        rwa [mul_one] at hy
    change {y | (openGraph ω p).Reachable x y}.Infinite ↔
      {y | (openGraph (shift (tr R x) ω) p).Reachable 1 y}.Infinite
    rw [e, infinite_image_iff (mul_right_injective x).injOn]
  have hpos : 0 < (law (Gr R)).real (I 1) := by
    refine ENNReal.toReal_pos (fun h ↦ ?_) (measure_ne_top _ _)
    have h2 : ∀ᵐ ω ∂law (Gr R), ∀ x, ω ∉ I x := ae_all_iff.2 fun x ↦ by
      rw [ae_iff]; simpa using (hshift x).trans h
    obtain ⟨ω, h3, h4⟩ := (hU.and h2).exists
    obtain ⟨⟨x, hx⟩, -⟩ := oneInfinite_iff.1 h3
    exact h4 x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (law (Gr R)).real (I 1))
  rw [div_lt_iff₀ hpos] at hn
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / ((n : ℝ) ^ 2 + 1) by positivity)
    (show (98 / 99 : ℝ) < 1 by norm_num)
  have key := sum_le_one_add (law (Gr R)) (fun i ↦ I (hz ^ (K * i))) (fun i ↦ hinf _)
    (show (0 : ℝ) ≤ (98 / 99) ^ K by positivity)
    (h := (law (Gr R)).real (I 1)) (fun i ↦ le_of_eq (congrArg ENNReal.toReal (hshift _).symm))
    (fun i j hij ↦ ?_) n
  · have h3 : (law (Gr R)).real (⋃ i ∈ Finset.range n, I (hz ^ (K * i))) ≤ 1 := measureReal_le_one
    have h4 : (n : ℝ) ^ 2 * (98 / 99) ^ K ≤ 1 := by
      have h5 : (0 : ℝ) ≤ (98 / 99) ^ K := by positivity
      rw [lt_div_iff₀ (by positivity)] at hK
      generalize (98 / 99 : ℝ) ^ K = t at hK h5 ⊢
      nlinarith
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, j = i + 1 + k := ⟨j - i - 1, by omega⟩
    have e : K * (i + 1 + k) = K * i + (K + K * k) := by ring
    rw [e]
    refine le_trans ?_ ((reach_le (R := R) h0 hp h1 (K * i) (K + K * k)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)))
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hU] with ω h ⟨h5, h6⟩
    exact (oneInfinite_iff.1 h).2 _ _ h5 h6

end UniquenessThresholdSpanningTrees
