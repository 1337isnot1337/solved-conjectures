import Conjectures.RelayInitialSlope.Test

/-!
# Components of the relay alphabet and the one-coordinate comparison

A set of relay letters is closed if every row used by the capacity-achieving input stays inside it or
outside it. Letters which no closed set separates form a component.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- Every row used by `P` stays inside `S` or outside `S`. -/
def ClosedSet (V : X → Z → ℝ) (P : X → ℝ) (S : Finset Z) : Prop :=
  ∀ x, P x ≠ 0 → (∀ z ∈ S, V x z = 0) ∨ ∀ z ∉ S, V x z = 0

/-- The component of a relay letter: the letters which no closed set separates from it. -/
noncomputable def comp (V : X → Z → ℝ) (P : X → ℝ) (z : Z) : Finset Z :=
  univ.filter fun z' => ∀ S, ClosedSet V P S → (z ∈ S ↔ z' ∈ S)

variable {W : X → Y → ℝ} {V : X → Z → ℝ} {T : Y → Z → ℝ} {Ps P : X → ℝ}

lemma mem_comp {z z' : Z} : z' ∈ comp V P z ↔ ∀ S, ClosedSet V P S → (z ∈ S ↔ z' ∈ S) := by
  simp [comp]

lemma self_mem_comp (z : Z) : z ∈ comp V P z := mem_comp.2 fun _ _ => Iff.rfl

lemma comp_eq {z z' : Z} (h : z' ∈ comp V P z) : comp V P z' = comp V P z := by
  ext t
  rw [mem_comp] at h
  rw [mem_comp, mem_comp]
  exact ⟨fun h' S hS => (h S hS).trans (h' S hS), fun h' S hS => (h S hS).symm.trans (h' S hS)⟩

/-- Components are closed. -/
lemma closedSet_comp (z : Z) : ClosedSet V P (comp V P z) := by
  intro x hx
  by_contra h
  push Not at h
  obtain ⟨⟨z₁, h1, h2⟩, z₂, h3, h4⟩ := h
  rw [mem_comp] at h1
  have h5 : ¬ ∀ S, ClosedSet V P S → (z ∈ S ↔ z₂ ∈ S) := fun h => h3 (mem_comp.2 h)
  push Not at h5
  obtain ⟨S, hS, h6⟩ := h5
  have h7 := h1 S hS
  rcases hS x hx with h | h
  · have a1 : z₁ ∉ S := fun h' => h2 (h z₁ h')
    have a2 : z₂ ∉ S := fun h' => h4 (h z₂ h')
    tauto
  · have a1 : z₁ ∈ S := by by_contra h'; exact h2 (h z₁ h')
    have a2 : z₂ ∈ S := by by_contra h'; exact h4 (h z₂ h')
    tauto

section
variable (hW : IsChannel W) (hV : IsChannel V) (hT : DegradedBy W V T)
  (hPs : CapacityAchieving W Ps)
include hW hV hT hPs

/-- **A row which meets a closed set and its complement makes the test hold.** The witness is the
capacity-achieving input conditioned on the closed set. -/
theorem test_of_spanning {S : Finset Z} (hS : ClosedSet V Ps S) {x : X} {z z' : Z} (hz : z ∈ S)
    (hz' : z' ∉ S) (h1 : V x z ≠ 0) (h2 : V x z' ≠ 0) : UnitSlopeTest W V Ps := by
  have hp := hPs.1
  let I : X → Prop := fun x => ∃ z ∈ S, V x z ≠ 0
  set m := ∑ x, if I x then Ps x else 0 with hm
  have hb : ∀ {x z}, V x z ≠ 0 → 0 < out Ps V z := fun h => outV_pos hW hV hT hPs h
  have hin : ∀ x, Ps x ≠ 0 → I x → ∀ z ∉ S, V x z = 0 := fun x hx ⟨z, h3, h4⟩ =>
    (hS x hx).resolve_left fun h => h4 (h z h3)
  have m0 : 0 < m := by
    obtain ⟨x₁, -, h3⟩ := exists_ne_zero_of_sum_ne_zero (hb h1).ne'
    exact sum_pos' (fun x _ => by split_ifs; exacts [hp.nonneg x, le_rfl]) ⟨x₁, mem_univ _, by
      rw [ite_eq_left ⟨z, hz, right_ne_zero_of_mul h3⟩]
      exact (hp.nonneg x₁).lt_of_ne (left_ne_zero_of_mul h3).symm⟩
  let P : X → ℝ := fun x => (if I x then Ps x else 0) / m
  have hP : IsLaw P := ⟨fun x => div_nonneg (by split_ifs; exacts [hp.nonneg x, le_rfl]) m0.le, by
    simp only [P]; rw [← sum_div]; exact div_self m0.ne'⟩
  have rV : ∀ z, 0 < out Ps V z → out P V z / out Ps V z = if z ∈ S then m⁻¹ else 0 := fun z hz => by
    have : out P V z = (if z ∈ S then m⁻¹ else 0) * out Ps V z := by
      unfold out
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : Ps x = 0
      · simp [P, hx]
      by_cases hv : V x z = 0
      · simp [hv]
      by_cases hs : z ∈ S
      · have : I x := ⟨z, hs, hv⟩
        simp only [P, this, hs, ite_true]; field_simp
      · have : ¬ I x := fun h => hv (hin x hx h z hs)
        simp [P, this, hs]
    rw [this]; field_simp
  have rW : ∀ y z, 0 < out Ps W y → 0 < T y z →
      out P W y / out Ps W y = if z ∈ S then m⁻¹ else 0 := fun y z hy hz => by
    have : out P W y = (if z ∈ S then m⁻¹ else 0) * out Ps W y := by
      unfold out
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : Ps x = 0
      · simp [P, hx]
      by_cases hw : W x y = 0
      · simp [hw]
      have hv : V x z ≠ 0 := by
        rw [hT.2]
        refine ne_of_gt (sum_pos' (fun y _ => mul_nonneg ((hW x).nonneg y) ((hT.1 y).nonneg z))
          ⟨y, mem_univ _, mul_pos (((hW x).nonneg y).lt_of_ne (Ne.symm hw)) hz⟩)
      by_cases hs : z ∈ S
      · have : I x := ⟨z, hs, hv⟩
        simp only [P, this, hs, ite_true]; field_simp
      · have : ¬ I x := fun h => hv (hin x hx h z hs)
        simp [P, this, hs]
    rw [this]; field_simp
  refine test_of_edges hW hV hT hPs hP (fun x hx => gapAt_eq_zero hW hPs fun h => hx ?_)
    (fun y z hy hz => ?_) (((hV x).nonneg z).lt_of_ne h1.symm) (((hV x).nonneg z').lt_of_ne h2.symm) ?_
  · simp [P, h]
  · rw [rW y z hy hz, rV z]
    rw [out_degraded hT]
    exact sum_pos' (fun y _ => mul_nonneg ((out_isLaw hp hW).nonneg y) ((hT.1 y).nonneg z))
      ⟨y, mem_univ _, mul_pos hy hz⟩
  · rw [rV z (hb h1), rV z' (hb h2)]
    simp [hz, hz', m0.ne']

section fails
variable (ht : ¬ UnitSlopeTest W V Ps)
include ht

/-- When the test fails every row stays inside one component. -/
lemma row_subset_comp {x : X} {z z' : Z} (h : V x z ≠ 0) (h' : V x z' ≠ 0) : z' ∈ comp V Ps z := by
  by_contra hz
  exact ht (test_of_spanning hW hV hT hPs (closedSet_comp z) (self_mem_comp z) hz h h')

/-- When the test fails an active mixture inside a component whose ratios agree on the edges has the
conditioned reference as its relay output. -/
lemma out_eq_of_edges {z₀ : Z} (hP : IsLaw P) (hs : ∀ x, P x ≠ 0 → ∀ z ∉ comp V Ps z₀, V x z = 0)
    (ha : ∀ x, P x ≠ 0 → gapAt W Ps x = 0)
    (he : ∀ y z, 0 < out Ps W y → 0 < T y z → out P W y / out Ps W y = out P V z / out Ps V z) :
    ∀ z ∈ comp V Ps z₀, out P V z * ∑ z ∈ comp V Ps z₀, out Ps V z = out Ps V z := by
  have hrow : ∀ x z z', V x z ≠ 0 → V x z' ≠ 0 →
      out P V z / out Ps V z = out P V z' / out Ps V z' := fun x z z' h h' => by
    by_contra hne
    exact ht (test_of_edges hW hV hT hPs hP ha he (((hV x).nonneg z).lt_of_ne h.symm)
      (((hV x).nonneg z').lt_of_ne h'.symm) hne)
  set t := out P V z₀ / out Ps V z₀
  have hc : ∀ z ∈ comp V Ps z₀, out P V z / out Ps V z = t := by
    intro z hz
    have hcl : ClosedSet V Ps (univ.filter fun z => out P V z / out Ps V z = t) := by
      intro x _
      by_contra h
      push Not at h
      obtain ⟨⟨z₁, h1, h2⟩, z₂, h3, h4⟩ := h
      simp only [mem_filter, mem_univ, true_and] at h1 h3
      exact h3 ((hrow x z₂ z₁ h4 h2).trans h1)
    have := (mem_comp.1 hz _ hcl).1 (by simp [t])
    simpa using this
  have hc' : ∀ z ∈ comp V Ps z₀, out P V z = t * out Ps V z := fun z hz => by
    by_cases h0 : out Ps V z = 0
    · have : out P V z = 0 := by
        by_contra h
        exact (outV_pos_of_out hW hV hT hPs
          (((out_isLaw hP hV).nonneg z).lt_of_ne (Ne.symm h))).ne' h0
      rw [h0, this, mul_zero]
    · rw [← hc z hz]; field_simp
  have h1 : t * ∑ z ∈ comp V Ps z₀, out Ps V z = 1 := by
    rw [mul_sum, ← sum_congr rfl hc', ← (out_isLaw hP hV).sum_one]
    refine sum_subset (subset_univ _) fun z _ hz => sum_eq_zero fun x _ => ?_
    by_cases hx : P x = 0
    · rw [hx, zero_mul]
    · rw [hs x hx z hz, mul_zero]
  intro z hz
  rw [hc' z hz, mul_right_comm, h1, one_mul]

end fails

end

/-! ### Divergences from a conditioned reference -/

section cond
variable {b r p : Z → ℝ} {S : Finset Z} {β : ℝ}

/-- Divergence from `b` conditioned on `S`, as an average of `phi`. -/
lemma sum_phi (hβ : β = ∑ z ∈ S, b z) (h0 : 0 < β) (hr : IsLaw r) (hS : ∀ z ∉ S, r z = 0)
    (hb : ∀ z, r z ≠ 0 → b z ≠ 0) :
    ∑ z ∈ S, b z / β * phi (r z * β / b z) = dv r b * Real.log 2 + Real.log β := by
  have h1 : ∀ z, b z / β * phi (r z * β / b z) =
      r z * Real.log (r z / b z) + r z * Real.log β - r z + b z / β := fun z => by
    unfold phi
    by_cases h2 : r z = 0
    · simp [h2]
    · have h3 := hb z h2
      rw [mul_div_right_comm, Real.log_mul (div_ne_zero h2 h3) h0.ne']
      field_simp
  have h2 : ∑ z ∈ S, r z = 1 := by
    rw [← hr.sum_one]; exact sum_subset (subset_univ _) fun z _ hz => hS z hz
  have h3 : ∑ z ∈ S, r z * Real.log (r z / b z) = dv r b * Real.log 2 := by
    rw [dv_mul_log]
    exact sum_subset (subset_univ _) fun z _ hz => by rw [hS z hz, zero_mul]
  simp only [h1, sum_add_distrib, sum_sub_distrib, ← sum_mul]
  rw [h2, h3, ← sum_div, ← hβ, div_self h0.ne']; ring

lemma sum_breg (h0 : 0 < β) (hr : IsLaw r) (hp : IsLaw p)
    (hS : ∀ z ∉ S, r z = 0) (hS' : ∀ z ∉ S, p z = 0) (hb : ∀ z, p z ≠ 0 → b z ≠ 0)
    (hrp : ∀ z, r z ≠ 0 → p z ≠ 0) :
    ∑ z ∈ S, b z / β * breg (r z * β / b z) (p z * β / b z) = dv r p * Real.log 2 := by
  have h1 : ∀ z, b z / β * breg (r z * β / b z) (p z * β / b z) =
      r z * Real.log (r z / p z) - r z + p z := fun z => by
    unfold breg
    by_cases h2 : p z = 0
    · have : r z = 0 := by by_contra h; exact hrp z h h2
      simp [h2, this]
    · have h3 := hb z h2
      have : r z * β / b z / (p z * β / b z) = r z / p z := by field_simp
      rw [this]; field_simp
  have h2 : ∑ z ∈ S, r z = 1 := by
    rw [← hr.sum_one]; exact sum_subset (subset_univ _) fun z _ hz => hS z hz
  have h3 : ∑ z ∈ S, p z = 1 := by
    rw [← hp.sum_one]; exact sum_subset (subset_univ _) fun z _ hz => hS' z hz
  have h4 : ∑ z ∈ S, r z * Real.log (r z / p z) = dv r p * Real.log 2 := by
    rw [dv_mul_log]
    exact sum_subset (subset_univ _) fun z _ hz => by rw [hS z hz, zero_mul]
  simp only [h1, sum_add_distrib, sum_sub_distrib]
  rw [h2, h3, h4]; ring

lemma phi_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ phi t := by
  have := breg_nonneg h one_pos
  unfold breg at this; unfold phi; simpa using this

lemma phi_le_sq {t : ℝ} (h : 0 ≤ t) : phi t ≤ (t - 1) ^ 2 := by
  unfold phi
  rcases h.eq_or_lt with rfl | h
  · simp
  · have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) h.le
    nlinarith

/-- The weak triangle inequality, pointwise. -/
lemma phi_le {u w M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 < δ) (hu : 0 ≤ u) (hw : 0 ≤ w) (hwM : w ≤ M)
    (h : w = 0 → u = 0) :
    phi u ≤ (1 + δ) * phi w + (2 + 2 * M ^ 2 / δ) * breg u w := by
  rcases hw.eq_or_lt with h0 | h0
  · rw [← h0, h h0.symm]; simp [phi, breg, hδ.le]
  set κ := 1 + 2 * M ^ 2 / δ with hκ
  have k0 : 0 ≤ 2 * M ^ 2 / δ := by positivity
  have k1 : 1 ≤ κ := by linarith
  set s := Real.log w / κ with hs
  have e1 : phi u = breg u w + phi w + (u - w) * Real.log w := by
    unfold phi breg
    rcases hu.eq_or_lt with rfl | hu
    · simp; ring
    · rw [Real.log_div hu.ne' h0.ne']; ring
  have e2 : (u - w) * Real.log w = κ * ((u - w) * s) := by rw [hs]; field_simp
  have hE : Real.exp s ≤ M := by
    rcases le_total (Real.log w) 0 with h1 | h1
    · refine le_trans (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg h1 (by linarith))) hM
    · refine le_trans (Real.exp_le_exp.2 (div_le_self h1 k1)) ?_
      rw [Real.exp_log h0]; exact hwM
  have h1 := mul_le_breg (s := s) hu h0
  have h2 := exp_sub_le hM hE
  have h3 := le_phi h0 hM hwM
  have p0 := phi_nonneg hw
  have h4 : κ * (w * (Real.exp s - 1 - s)) ≤ δ * phi w := by
    calc κ * (w * (Real.exp s - 1 - s)) ≤ κ * (w * (s ^ 2 * M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 h0.le) (by linarith)
      _ = w * Real.log w ^ 2 * M / κ := by rw [hs]; field_simp
      _ ≤ 2 * M * phi w * M / κ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right h3 (by linarith)) (by linarith)
      _ ≤ δ * phi w := by
          rw [div_le_iff₀ (by linarith)]
          have : 2 * M ^ 2 ≤ δ * κ := by
            rw [hκ, mul_add, mul_div_cancel₀ _ hδ.ne']; linarith
          nlinarith
  have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ κ by linarith)
  have : 2 + 2 * M ^ 2 / δ = 1 + κ := by rw [hκ]; ring
  rw [e1, e2, this]
  nlinarith

/-- The weak triangle inequality for relative entropy from a conditioned reference. -/
lemma dv_triangle {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 < δ) (hβ : β = ∑ z ∈ S, b z) (h0 : 0 < β)
    (hb0 : ∀ z, 0 ≤ b z) (hr : IsLaw r) (hp : IsLaw p) (hS : ∀ z ∉ S, p z = 0)
    (hb : ∀ z, p z ≠ 0 → b z ≠ 0) (hrp : ∀ z, r z ≠ 0 → p z ≠ 0) (hpM : ∀ z, p z * β / b z ≤ M) :
    dv r b * Real.log 2 + Real.log β ≤ (1 + δ) * (dv p b * Real.log 2 + Real.log β) +
      (2 + 2 * M ^ 2 / δ) * (dv r p * Real.log 2) := by
  have hS' : ∀ z ∉ S, r z = 0 := fun z hz => by by_contra h; exact hrp z h (hS z hz)
  rw [← sum_phi hβ h0 hr hS' fun z h => hb z (hrp z h), ← sum_phi hβ h0 hp hS hb,
    ← sum_breg h0 hr hp hS' hS hb hrp, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have h1 : phi (r z * β / b z) ≤ (1 + δ) * phi (p z * β / b z) +
      (2 + 2 * M ^ 2 / δ) * breg (r z * β / b z) (p z * β / b z) := by
    refine phi_le hM hδ (div_nonneg (mul_nonneg (hr.nonneg z) h0.le) (hb0 z))
      (div_nonneg (mul_nonneg (hp.nonneg z) h0.le) (hb0 z)) (hpM z) fun h => ?_
    have : r z = 0 := by
      by_contra hne
      have h2 := hrp z hne
      have h3 := hb z h2
      have := div_ne_zero (mul_ne_zero h2 h0.ne') h3
      exact this h
    simp [this]
  calc _ ≤ b z / β * ((1 + δ) * phi (p z * β / b z) +
      (2 + 2 * M ^ 2 / δ) * breg (r z * β / b z) (p z * β / b z)) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg (hb0 z) h0.le)
    _ = _ := by ring

end cond

end RelayInitialSlope
