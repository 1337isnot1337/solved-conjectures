import Conjectures.RelayInitialSlope.Strict

/-!
# From the one-coordinate comparison to the strict linear converse

The comparison may use a partition of the input rows which both outputs determine. The general case
uses the components of the relay alphabet; the binary symmetric case uses the trivial partition.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  {W : X → Y → ℝ} {V : X → Z → ℝ} {T : Y → Z → ℝ} {Ps : X → ℝ}

/-- The comparison `D(r ‖ b) ≤ D(PW ‖ q) + P g + L D(r ‖ PV)` for input laws inside one class of the
map `κ`. -/
def Compares {κ : Type*} (W : X → Y → ℝ) (V : X → Z → ℝ) (Ps : X → ℝ) (cl : X → κ) (L : ℝ) : Prop :=
  ∀ k P r, IsLaw P → IsLaw r → (∀ x, P x ≠ 0 → cl x = k) → (∀ z, r z ≠ 0 → out P V z ≠ 0) →
    dv r (out Ps V) ≤ dv (out P W) (out Ps W) + ∑ x, P x * gapAt W Ps x + L * dv r (out P V)

lemma dv_push {Ω S : Type*} [Fintype Ω] [Fintype S] {p : Ω → ℝ} (hp : IsLaw p) (f : Ω → S)
    {b : S → ℝ} (hb : ∀ ω, 0 < p ω → b (f ω) ≠ 0) :
    dv (push p f) b = -H p f - ∑ ω, p ω * Real.logb 2 (b (f ω)) := by
  have h := sum_push p f fun s => Real.logb 2 (push p f s / b s)
  refine h.trans ?_
  unfold H
  rw [neg_neg, ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rcases (hp.nonneg ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · have h1 := mass_pos hp f h0
    rw [mass_eq_push] at h1 ⊢
    rw [Real.logb_div h1.ne' (hb ω h0)]; ring

lemma exists_of_push_ne_zero {Ω S : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsLaw p) {f : Ω → S} {s : S}
    (h : push p f s ≠ 0) : ∃ ω, 0 < p ω ∧ f ω = s := by
  obtain ⟨ω, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  have h2 : f ω = s := by by_contra h; exact h1 (ite_eq_right h)
  rw [ite_eq_left h2] at h1
  exact ⟨ω, (hp.nonneg ω).lt_of_ne h1.symm, h2⟩

section
variable {Ω 𝒰 κ : Type*} [Fintype Ω] [Fintype 𝒰] [Fintype κ] {p : Ω → ℝ} {x : Ω → X} {y : Ω → Y}
  {z : Ω → Z} {u : Ω → 𝒰} {cl : X → κ} {L : ℝ}
  (hW : IsChannel W) (hV : IsChannel V) (hT : DegradedBy W V T) (hPs : CapacityAchieving W Ps)
include hW hV hT hPs

/-- The averaged comparison: `I(U; Z) - I(U; Y) ≤ C - I(X; Y) + L I(U; Z ∣ X)`. -/
lemma Letter.dq_le (h : Letter W V p x y z u) (hc : Compares W V Ps cl L) (L0 : 0 ≤ L) {cY : Y → κ}
    {cZ : Z → κ} (hY : ∀ x y, W x y ≠ 0 → cY y = cl x) (hZ : ∀ x z, V x z ≠ 0 → cZ z = cl x) :
    dq p y z u ≤ mutInfo Ps W - MI p x y + L * MIc p u z x := by
  have hp := h.law
  let v : Ω → 𝒰 × κ := u ⋈ fun ω => cl (x ω)
  have hv : Letter W V p x y z v := ⟨hp, h.joint, by
    rw [← h.markov]; unfold Hc
    have e1 : H p (y ⋈ x ⋈ z ⋈ v) = H p (y ⋈ x ⋈ z ⋈ u) := H_congr p fun ω ω' => by
      simp only [v, pr_apply, Prod.mk.injEq]
      exact ⟨by tauto, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, by rw [h.2.1]⟩⟩
    have e2 : H p (x ⋈ z ⋈ v) = H p (x ⋈ z ⋈ u) := H_congr p fun ω ω' => by
      simp only [v, pr_apply, Prod.mk.injEq]
      exact ⟨by tauto, fun h => ⟨h.1, h.2.1, h.2.2, by rw [h.1]⟩⟩
    rw [e1, e2]⟩
  obtain ⟨ω₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := p)
    (by rw [hp.sum_one]; exact one_ne_zero)
  have hX : Nonempty X := ⟨x ω₀⟩
  have hY' : Nonempty Y := ⟨y ω₀⟩
  have hZ' : Nonempty Z := ⟨z ω₀⟩
  have bp : ∀ ω, 0 < p ω → out Ps V (z ω) ≠ 0 := fun ω hω =>
    (outV_pos hW hV hT hPs (h.pos hω).2).ne'
  have qp : ∀ ω, 0 < p ω → out Ps W (y ω) ≠ 0 := fun ω hω =>
    (out_pos_of_row hW hPs (h.pos hω).1).ne'
  -- average the comparison over the values of the refined auxiliary
  have key : ∑ w, push p v w * dv (given p z v w) (out Ps V) ≤
      ∑ w, push p v w * dv (given p y v w) (out Ps W) +
      ∑ w, push p v w * ∑ x₀, given p x v w x₀ * gapAt W Ps x₀ +
      L * ∑ w, push p v w * dv (given p z v w) (out (given p x v w) V) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    by_cases h0 : push p v w = 0
    · simp [h0]
    have h1 : ∀ x₀, given p x v w x₀ ≠ 0 → cl x₀ = w.2 := fun x₀ h1 => by
      obtain ⟨ω, -, h3⟩ := exists_of_push_ne_zero hp (f := x ⋈ v) (s := (x₀, w))
        (by rw [← push_mul_given hp]; exact mul_ne_zero h0 h1)
      have h4 := Prod.ext_iff.1 h3
      have h5 : cl (x ω) = w.2 := congrArg Prod.snd h4.2
      rw [← h5]; exact congrArg cl h4.1.symm
    have h2 : ∀ z₀, given p z v w z₀ ≠ 0 → out (given p x v w) V z₀ ≠ 0 := fun z₀ h1 => by
      obtain ⟨ω, hω, h3⟩ := exists_of_push_ne_zero hp (f := z ⋈ v) (s := (z₀, w))
        (by rw [← push_mul_given hp]; exact mul_ne_zero h0 h1)
      have h4 : z ω = z₀ := congrArg Prod.fst h3
      have h5 : v ω = w := congrArg Prod.snd h3
      rw [← h4, ← h5]
      refine out_ne_zero (given_isLaw hp x v _) hV (x := x ω) ?_ (h.pos hω).2
      rw [given_apply hp x v hω]
      exact (div_pos (mass_pos hp _ hω) (mass_pos hp _ hω)).ne'
    have h3 := hc w.2 _ _ (given_isLaw hp x v w) (given_isLaw hp z v w) h1 h2
    rw [← hv.given_y hW hV h0] at h3
    have := mul_le_mul_of_nonneg_left h3 ((push_isLaw hp v).nonneg w)
    linarith
  rw [avg_dv hp z v _ bp, avg_dv hp y v _ qp, sum_given hp x v fun x₀ _ => gapAt W Ps x₀] at key
  have h1 := mul_le_mul_of_nonneg_left (hv.avg_relay hW hV) L0
  have h2 := RelayInitialSlope.mutInfo_eq hW hPs (push_isLaw hp x)
  have hYlaw : push p y = out (push p x) W := by
    rw [← push_snd_ioLaw, ← h.xy hW hV]
    funext y₀
    unfold push; rw [Fintype.sum_prod_type_right, sum_eq_single y₀]
    · simp only [ite_true]; rw [sum_comm]
      refine sum_congr rfl fun ω _ => ?_
      by_cases h3 : y ω = y₀ <;> simp [pr, h3]
    · intro b _ hb; simp [hb]
    · simp
  rw [← h.mutInfo_eq hW hV, ← hYlaw, dv_push hp y qp, sum_push p x fun x₀ => gapAt W Ps x₀] at h2
  have h3 := dv_push hp z bp
  have h4 : 0 ≤ dv (push p z) (out Ps V) := dv_nonneg (push_isLaw hp z) (out_isLaw hPs.1 hV)
    fun z₀ hz => by
      obtain ⟨ω, hω, rfl⟩ := exists_of_push_ne_zero hp hz.ne'
      exact ((out_isLaw hPs.1 hV).nonneg _).lt_of_ne (bp ω hω).symm
  have h5 : MIc p v z x = MIc p u z x := by
    unfold MIc Hc
    have e1 : H p (v ⋈ x) = H p (u ⋈ x) := H_congr p fun ω ω' => by
      simp only [v, pr_apply, Prod.mk.injEq]
      exact ⟨by tauto, fun h => ⟨⟨h.1, by rw [h.2]⟩, h.2⟩⟩
    have e2 : H p (v ⋈ z ⋈ x) = H p (u ⋈ z ⋈ x) := H_congr p fun ω ω' => by
      simp only [v, pr_apply, Prod.mk.injEq]
      exact ⟨by tauto, fun h => ⟨⟨h.1, by rw [h.2.2]⟩, h.2⟩⟩
    rw [e1, e2]
  have h6 : H p (z ⋈ v) = H p (u ⋈ z) := by
    rw [← H_of_dec hp (fun ω => cl (x ω)) (u ⋈ z) (fun t => cZ t.2) fun ω hω => hZ _ _ (h.pos hω).2]
    exact H_congr p fun ω ω' => by simp only [v, pr_apply, Prod.mk.injEq]; tauto
  have h7 : H p (y ⋈ v) = H p (u ⋈ y) := by
    rw [← H_of_dec hp (fun ω => cl (x ω)) (u ⋈ y) (fun t => cY t.2) fun ω hω => hY _ _ (h.pos hω).1]
    exact H_congr p fun ω ω' => by simp only [v, pr_apply, Prod.mk.injEq]; tauto
  rw [h5] at h1
  unfold dq MI
  unfold MI at h2
  unfold Hc at key
  rw [h6, h7] at key
  linarith

/-- A comparison bounds the threshold, hence the capacity, by a line of slope `1 - 1 / L`. -/
theorem threshold_le_of_compares [Nonempty X] (hc : Compares W V Ps cl L) (L1 : 1 ≤ L) {cY : Y → κ}
    {cZ : Z → κ} (hY : ∀ x y, W x y ≠ 0 → cY y = cl x) (hZ : ∀ x z, V x z ≠ 0 → cZ z = cl x) (R : ℝ) :
    threshold (prim W V) R ≤ mutInfo Ps W + (1 - 1 / L) * R := by
  refine threshold_le hW hV fun k Q hQ => ?_
  have h1 := hQ.Bq_eq hW hV (a := fun w => w.1.2.1)
  have h2 := hQ.Fq_eq hW hV (a := fun w => w.1.2.1)
  have h3 := hQ.dq_le hW hV hT hPs hc (by linarith) hY hZ
  have h4 := hPs.2 _ (push_isLaw hQ.law fun w => w.1.1)
  rw [← hQ.mutInfo_eq hW hV] at h4
  have L0 : 0 < L := by linarith
  have l0 : 0 < 1 / L := by positivity
  have l1 : 1 / L ≤ 1 := by rw [div_le_one L0]; exact L1
  have h5 : min (lawF Q) (lawB Q + R) ≤ 1 / L * lawF Q + (1 - 1 / L) * (lawB Q + R) := by
    have a1 := mul_le_mul_of_nonneg_left (min_le_left (lawF Q) (lawB Q + R)) l0.le
    have a2 := mul_le_mul_of_nonneg_left (min_le_right (lawF Q) (lawB Q + R)) (sub_nonneg.2 l1)
    linarith
  refine h5.trans ?_
  unfold lawF lawB
  rw [h1, h2]
  have h6 := mul_le_mul_of_nonneg_left h3 l0.le
  rw [mul_add, ← mul_assoc, one_div_mul_cancel L0.ne', one_mul] at h6
  have h8 := mul_le_mul_of_nonneg_right l1 (sub_nonneg.2 h4)
  linarith

/-- When the test fails, the comparison holds with the components of the relay alphabet as classes. -/
lemma exists_compares [Nonempty X] (ht : ¬ UnitSlopeTest W V Ps) :
    ∃ (L : ℝ) (cl : X → Finset Z) (cY : Y → Finset Z) (cZ : Z → Finset Z), 1 ≤ L ∧
      Compares W V Ps cl L ∧ (∀ x y, W x y ≠ 0 → cY y = cl x) ∧ ∀ x z, V x z ≠ 0 → cZ z = cl x := by
  obtain ⟨L, L1, hL⟩ := exists_six hW hV hT hPs ht
  have hZ : Nonempty Z := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨z, -, -⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := V x₀)
      (by rw [(hV x₀).sum_one]; exact one_ne_zero)
    exact ⟨z⟩
  choose! f hf using fun x => exists_ne_zero_of_sum_ne_zero (s := univ) (f := V x)
      (by rw [(hV x).sum_one]; exact one_ne_zero)
  choose! g hg using fun y => exists_ne_zero_of_sum_ne_zero (s := univ) (f := T y)
      (by rw [(hT.1 y).sum_one]; exact one_ne_zero)
  have hrow : ∀ x z, V x z ≠ 0 → comp V Ps z = comp V Ps (f x) := fun x z h =>
    comp_eq (row_subset_comp hW hV hT hPs ht (hf x).2 h)
  refine ⟨L, fun x => comp V Ps (f x), fun y => comp V Ps (g y), fun z => comp V Ps z, L1,
    (fun k P r hP hr hs hrp => by
      obtain ⟨x₀, -, hx₀⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := P)
        (by rw [hP.sum_one]; exact one_ne_zero)
      refine hL (f x₀) P r hP hr (fun x hx z hz => ?_) hrp
      by_contra hne
      refine hz ?_
      have e1 : comp V Ps (f x₀) = comp V Ps z := by
        rw [hrow x z hne]; exact (hs x₀ hx₀).trans (hs x hx).symm
      rw [e1]
      exact self_mem_comp z),
    fun x y h => hrow x _ (by
      rw [hT.2]
      refine ne_of_gt (sum_pos' (fun y _ => mul_nonneg ((hW x).nonneg y) ((hT.1 y).nonneg _))
        ⟨y, mem_univ _, mul_pos (((hW x).nonneg y).lt_of_ne h.symm)
          (((hT.1 y).nonneg _).lt_of_ne (hg y).2.symm)⟩)), hrow⟩
/-- When the test fails, a line of slope below one bounds the one-auxiliary threshold. -/
theorem exists_strict_threshold [Nonempty X] (ht : ¬ UnitSlopeTest W V Ps) :
    ∃ s, 0 ≤ s ∧ s < 1 ∧ ∀ R, threshold (prim W V) R ≤ mutInfo Ps W + s * R := by
  obtain ⟨L, cl, cY, cZ, L1, hc, hY, hZ⟩ := exists_compares hW hV hT hPs ht
  have L0 : 0 < L := by linarith
  have h0 : 0 < 1 / L := by positivity
  exact ⟨1 - 1 / L, sub_nonneg.2 (by rw [div_le_one L0]; exact L1), by linarith,
    threshold_le_of_compares hW hV hT hPs hc L1 hY hZ⟩

/-- **The strict linear converse.** When the unit-slope test fails, a slope below one bounds the
capacity at every pipe rate. -/
theorem exists_strict_capacity [Nonempty X] (ht : ¬ UnitSlopeTest W V Ps) :
    ∃ s, 0 ≤ s ∧ s < 1 ∧ ∀ R, 0 ≤ R → capacity W V R ≤ mutInfo Ps W + s * R := by
  obtain ⟨s, s0, s1, h⟩ := exists_strict_threshold hW hV hT hPs ht
  exact ⟨s, s0, s1, fun R hR => (capacity_le_threshold hW hV hR).trans (h R)⟩

end

end RelayInitialSlope
