import Conjectures.ConstantinescuSewing.Chart
import Conjectures.ConstantinescuSewing.CombTopology
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Contractible

/-!
# The cut strip is simply connected

`Dom c p q p' q' J` is the slit strip with the cells `k ∈ J` of an upper and of a lower comb added.
We contract it: first we push the upper cells through their gaps, then the lower cells, and then we
contract the slit strip, which is convex in suitable coordinates.
-/

open Set Filter Topology Complex

namespace ConstantinescuSewing

local notation "π" => Real.pi

/-- Reversal of the depth. -/
def fl (x : ℝ × ℝ) : ℝ × ℝ := (x.1, 1 - x.2)

@[simp] lemma fl_fl (x : ℝ × ℝ) : fl (fl x) = x := by simp [fl]

lemma fl_cont : Continuous fl := by unfold fl; fun_prop

/-- The slit strip with the cells `k ∈ J` of the two combs added. The upper comb is given in the
collar above the slit strip, and the lower comb in the same collar shifted by `-2 π i`, with
reversed depth. -/
def Dom (c : ℝ) (p q p' q' : ℤ → ℝ) (J : Set ℤ) : Set ℂ :=
  {w | w ∈ Om c ∧ MM c w ∈ Reg p q J ∧ fl (MM c (w + 2 * π * I)) ∈ Reg p' q' J}

section Push

variable {p q : ℤ → ℝ} {J : Set ℤ}

/-- Pushing the points of the cell `k` towards its gap. -/
noncomputable def pushAt (p q : ℤ → ℝ) (k : ℤ) (s : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  let e := max 0 x.2
  let m := (x.1 - ln p q (2 * k) e) / (ln p q (2 * k + 1) e - ln p q (2 * k) e)
  (x.1 + (1 - m) * (ln p q (2 * k) ((1 - s) * e) - ln p q (2 * k) e) +
    m * (ln p q (2 * k + 1) ((1 - s) * e) - ln p q (2 * k + 1) e), x.2 - s * e)

lemma pushAt_neg {k : ℤ} {s : ℝ} {x : ℝ × ℝ} (h : x.2 ≤ 0) : pushAt p q k s x = x := by
  simp [pushAt, max_eq_left h]

lemma pushAt_zero {k : ℤ} {x : ℝ × ℝ} : pushAt p q k 0 x = x := by simp [pushAt]

lemma pushAt_contAt (hp : Exh p) (hq : Exh q) {k : ℤ} {s : ℝ} {x : ℝ × ℝ} (h : x.2 ≤ 1) :
    ContinuousAt (fun y : ℝ × (ℝ × ℝ) => pushAt p q k y.1 y.2) (s, x) := by
  have h1 : ∀ j, Continuous fun y : ℝ × (ℝ × ℝ) => ln p q j (max 0 y.2.2) := fun j =>
    (ln_cont j).comp (by fun_prop)
  have h2 : ∀ j, Continuous fun y : ℝ × (ℝ × ℝ) => ln p q j ((1 - y.1) * max 0 y.2.2) := fun j =>
    (ln_cont j).comp (by fun_prop)
  have h3 : ln p q (2 * k + 1) (max 0 x.2) - ln p q (2 * k) (max 0 x.2) ≠ 0 :=
    (sub_pos.2 (ln_strictMono hp hq (le_max_left _ _) (max_le zero_le_one h)
      (by omega : 2 * k < 2 * k + 1))).ne'
  have h4 : ContinuousAt (fun y : ℝ × (ℝ × ℝ) => (y.2.1 - ln p q (2 * k) (max 0 y.2.2)) /
      (ln p q (2 * k + 1) (max 0 y.2.2) - ln p q (2 * k) (max 0 y.2.2))) (s, x) :=
    ContinuousAt.div₀ ((by fun_prop : Continuous fun y : ℝ × (ℝ × ℝ) => y.2.1).sub
      (h1 _)).continuousAt ((h1 _).sub (h1 _)).continuousAt h3
  have h5 := (h1 (2 * k)).continuousAt (x := (s, x))
  have h6 := (h1 (2 * k + 1)).continuousAt (x := (s, x))
  have h7 := (h2 (2 * k)).continuousAt (x := (s, x))
  have h8 := (h2 (2 * k + 1)).continuousAt (x := (s, x))
  refine ContinuousAt.prodMk ?_ (by fun_prop)
  exact ((by fun_prop : ContinuousAt (fun y : ℝ × (ℝ × ℝ) => y.2.1) (s, x)).add
    ((continuousAt_const.sub h4).mul (h7.sub h5))).add (h4.mul (h8.sub h6))

open Classical in
/-- Pushing all cells of the comb towards their gaps. -/
noncomputable def push (p q : ℤ → ℝ) (J : Set ℤ) (s : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  if h : 0 ≤ x.2 ∧ ∃ k ∈ J, x ∈ one p q k then pushAt p q h.2.choose s x else x

lemma push_of_neg {s : ℝ} {x : ℝ × ℝ} (h : x.2 ≤ 0) : push p q J s x = x := by
  unfold push; split_ifs
  · exact pushAt_neg h
  · rfl

lemma one_unique (hp : Exh p) (hq : Exh q) {x : ℝ × ℝ} (h0 : 0 ≤ x.2) {k i : ℤ}
    (h1 : x ∈ one p q k) (h2 : x ∈ one p q i) : i = k := by
  rcases h1 with h1 | ⟨h1, h3, h4⟩
  · exact absurd h1 (not_lt.2 h0)
  rcases h2 with h2 | ⟨h2, h5, h6⟩
  · exact absurd h2 (not_lt.2 h0)
  have hm := ln_strictMono hp hq (le_max_left 0 x.2) (max_le zero_le_one h1.le)
  have e1 := hm.lt_iff_lt.1 (h3.trans h6)
  have e2 := hm.lt_iff_lt.1 (h5.trans h4)
  omega

lemma push_eq (hp : Exh p) (hq : Exh q) {k : ℤ} (hk : k ∈ J) {s : ℝ} {x : ℝ × ℝ}
    (hx : x ∈ one p q k) : push p q J s x = pushAt p q k s x := by
  rcases le_total x.2 0 with h | h
  · rw [push_of_neg h, pushAt_neg h]
  · have h1 : 0 ≤ x.2 ∧ ∃ k ∈ J, x ∈ one p q k := ⟨h, k, hk, hx⟩
    rw [push, dite_eq_left h1, one_unique hp hq h hx h1.2.choose_spec.2]

lemma push_zero {x : ℝ × ℝ} : push p q J 0 x = x := by
  unfold push; split_ifs
  · exact pushAt_zero
  · rfl

lemma push_contAt (hp : Exh p) (hq : Exh q) {s : ℝ} {x : ℝ × ℝ} (hx : x ∈ Reg p q J) :
    ContinuousAt (fun y : ℝ × (ℝ × ℝ) => push p q J y.1 y.2) (s, x) := by
  rcases lt_or_ge x.2 0 with h | h
  · refine ContinuousAt.congr (f := fun y : ℝ × (ℝ × ℝ) => y.2) continuousAt_snd ?_
    have : ∀ᶠ y : ℝ × (ℝ × ℝ) in 𝓝 (s, x), y.2.2 < 0 :=
      (by fun_prop : ContinuousAt (fun y : ℝ × (ℝ × ℝ) => y.2.2) (s, x)).eventually
        (gt_mem_nhds h)
    filter_upwards [this] with y hy using (push_of_neg hy.le).symm
  · obtain ⟨k, hk, h1⟩ := mem_one hx h
    have h2 : x.2 ≤ 1 := by
      rcases hx with h' | h'
      · exact (h'.trans one_pos).le
      · exact h'.2.1.le
    refine (pushAt_contAt hp hq (k := k) h2).congr ?_
    filter_upwards [continuousAt_snd.eventually_mem ((isOpen_one k).mem_nhds h1)] with y hy
      using (push_eq hp hq hk hy).symm

lemma push_snd {s : ℝ} (hp : Exh p) (hq : Exh q) {x : ℝ × ℝ} (hx : x ∈ Reg p q J) :
    (push p q J s x).2 = x.2 - s * max 0 x.2 := by
  rcases le_total x.2 0 with h | h
  · rw [push_of_neg h, max_eq_left h]; ring
  · obtain ⟨k, hk, h1⟩ := mem_one hx h
    rw [push_eq hp hq hk h1]; rfl

lemma push_mem (hp : Exh p) (hq : Exh q) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) {x : ℝ × ℝ}
    (hx : x ∈ Reg p q J) (h0 : 0 < x.1) : push p q J s x ∈ Reg p q J ∧ 0 < (push p q J s x).1 := by
  rcases lt_or_ge x.2 0 with h | h
  · rw [push_of_neg h.le]; exact ⟨hx, h0⟩
  · obtain ⟨k, hk, h1⟩ := mem_one hx h
    rw [push_eq hp hq hk h1]
    rcases h1 with h1 | ⟨h1, h2, h3⟩
    · exact absurd h1 (not_lt.2 h)
    rw [max_eq_right h] at h2 h3
    have g0 : 0 ≤ (1 - s) * x.2 := mul_nonneg (by linarith) h
    have g1 : (1 - s) * x.2 < 1 := by nlinarith
    have g2 := ln_strictMono hp hq g0 g1.le (by omega : 2 * k < 2 * k + 1)
    have g3 := ln_pos hp hq g0 g1.le (2 * k)
    simp only at g2
    set A := ln p q (2 * k) x.2
    set B := ln p q (2 * k + 1) x.2
    set A' := ln p q (2 * k) ((1 - s) * x.2) with hA'
    set B' := ln p q (2 * k + 1) ((1 - s) * x.2) with hB'
    have hAB : 0 < B - A := by linarith
    have hm0 : 0 < (x.1 - A) / (B - A) := div_pos (by linarith) hAB
    have hm1 : (x.1 - A) / (B - A) < 1 := by rw [div_lt_one hAB]; linarith
    have e1 : (pushAt p q k s x).1 = A' + (x.1 - A) / (B - A) * (B' - A') := by
      simp only [pushAt, max_eq_right h]
      change x.1 + (1 - (x.1 - A) / (B - A)) * (A' - A) + (x.1 - A) / (B - A) * (B' - B) = _
      field_simp; ring
    have e2 : (pushAt p q k s x).2 = (1 - s) * x.2 := by
      simp only [pushAt, max_eq_right h]; ring
    have e3 : A' < (pushAt p q k s x).1 := by
      rw [e1]; nlinarith [mul_pos hm0 (sub_pos.2 g2)]
    have e4 : (pushAt p q k s x).1 < B' := by
      rw [e1]; nlinarith [mul_pos (sub_pos.2 hm1) (sub_pos.2 g2)]
    exact ⟨Or.inr ⟨by rw [e2]; exact g0, by rw [e2]; exact g1, k, hk, by rw [e2]; exact e3,
      by rw [e2]; exact e4⟩, g3.trans e3⟩

end Push

variable {c : ℝ} {p q p' q' : ℤ → ℝ} {J : Set ℤ}

lemma isOpen_Dom : IsOpen (Dom c p q p' q' J) := by
  have h1 : IsOpen (Om c ∩ MM c ⁻¹' Reg p q J) := MM_contOn.isOpen_inter_preimage isOpen_Om isOpen_Reg
  have h2 : ContinuousOn (fun w => fl (MM c (w + 2 * π * I))) (Om c) :=
    fl_cont.comp_continuousOn (MM_contOn.comp (by fun_prop) fun w hw => add_mem_Om.2 hw)
  have h3 := h2.isOpen_inter_preimage isOpen_Om (isOpen_Reg (p := p') (q := q') (J := J))
  convert h1.inter h3 using 1
  ext w
  simp only [Dom, mem_ofPred_eq, mem_inter_iff, mem_preimage]
  tauto

/-- At most one of the two depths is nonnegative. -/
lemma depth_add {w : ℂ} (hw : w ∈ Om c) :
    (fl (MM c (w + 2 * π * I))).2 + (MM c w).2 < 0 := by
  have h1 := one_lt_turn (tt_pos hw)
  rw [MM_add hw]
  simp only [fl]
  change _ < 2 * π * (1 + (MM c w).1) / (MM c w).1 at h1
  linarith

lemma Reg_of_neg {x : ℝ × ℝ} (h : x.2 < 0) : x ∈ Reg p q J := Or.inl h

/-- A homotopy between two self-maps of a subset of the plane. -/
lemma homotopic_of {D : Set ℂ} (f g : C(D, D)) (K : ℝ → ℂ → ℂ)
    (hK : ContinuousOn (fun y : ℝ × ℂ => K y.1 y.2) (Icc 0 1 ×ˢ D))
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ D, K s z ∈ D) (h0 : ∀ z : D, K 0 z = f z)
    (h1 : ∀ z : D, K 1 z = g z) : f.Homotopic g := by
  refine ⟨⟨⟨fun y => ⟨K y.1 y.2, hm _ y.1.2 _ y.2.2⟩, ?_⟩, ?_, ?_⟩⟩
  · refine Continuous.subtype_mk ?_ _
    exact hK.comp_continuous (f := fun y : unitInterval × D => ((y.1 : ℝ), (y.2 : ℂ)))
      (by fun_prop) fun y => ⟨y.1.2, y.2.2⟩
  · intro z; exact Subtype.ext (h0 z)
  · intro z; exact Subtype.ext (h1 z)

private noncomputable def K₁ (c : ℝ) (p q : ℤ → ℝ) (J : Set ℤ) (s : ℝ) (w : ℂ) : ℂ :=
  hh c (push p q J s (MM c w))

private noncomputable def K₂ (c : ℝ) (p q : ℤ → ℝ) (J : Set ℤ) (s : ℝ) (w : ℂ) : ℂ :=
  hh c (fl (push p q J s (fl (MM c (w + 2 * π * I))))) - 2 * π * I

private lemma hh_contAt (hc : 0 ≤ c) {x : ℝ × ℝ} (hx : 0 < x.1) : ContinuousAt (hh c) x :=
  (hh_contOn hc).continuousAt (mem_of_superset
    ((isOpen_lt continuous_const continuous_fst).mem_nhds hx) fun _ hy => le_of_lt (mem_ofPred.1 hy))

private lemma K₁_cont (hc : 0 ≤ c) (hp : Exh p) (hq : Exh q) :
    ContinuousOn (fun y : ℝ × ℂ => K₁ c p q J y.1 y.2) (Icc 0 1 ×ˢ Dom c p q p' q' J) := by
  rintro ⟨s, w⟩ ⟨hs, hw⟩
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : ContinuousAt (fun y : ℝ × ℂ => (y.1, MM c y.2)) (s, w) :=
    continuousAt_fst.prodMk ((MM_contOn.continuousAt (isOpen_Om.mem_nhds hw.1)).comp
      (f := fun y : ℝ × ℂ => y.2) continuousAt_snd)
  exact (hh_contAt hc (push_mem hp hq hs.1 hs.2 hw.2.1 (tt_pos hw.1)).2).comp
    (f := fun y : ℝ × ℂ => push p q J y.1 (MM c y.2))
    ((push_contAt hp hq hw.2.1).comp (f := fun y : ℝ × ℂ => (y.1, MM c y.2)) h1)

private lemma K₂_cont (hc : 0 ≤ c) (hp : Exh p') (hq : Exh q') :
    ContinuousOn (fun y : ℝ × ℂ => K₂ c p' q' J y.1 y.2) (Icc 0 1 ×ˢ Dom c p q p' q' J) := by
  rintro ⟨s, w⟩ ⟨hs, hw⟩
  refine ContinuousAt.continuousWithinAt ?_
  have hw1 := add_mem_Om.2 hw.1
  have h1 : ContinuousAt (fun y : ℝ × ℂ => (y.1, fl (MM c (y.2 + 2 * π * I)))) (s, w) :=
    continuousAt_fst.prodMk (fl_cont.continuousAt.comp (f := fun y : ℝ × ℂ => MM c (y.2 + 2 * π * I))
      (ContinuousAt.comp (f := fun y : ℝ × ℂ => y.2 + 2 * π * I)
        (MM_contOn.continuousAt (isOpen_Om.mem_nhds hw1)) (by fun_prop)))
  have h2 : ContinuousAt (fun y : ℝ × ℂ => push p' q' J y.1 (fl (MM c (y.2 + 2 * π * I)))) (s, w) :=
    (push_contAt hp hq hw.2.2).comp (f := fun y : ℝ × ℂ => (y.1, fl (MM c (y.2 + 2 * π * I)))) h1
  have h3 := fl_cont.continuousAt.comp h2
  exact (ContinuousAt.comp (f := fun y : ℝ × ℂ =>
      fl (push p' q' J y.1 (fl (MM c (y.2 + 2 * π * I)))))
    (hh_contAt hc (push_mem hp hq hs.1 hs.2 hw.2.2 (tt_pos hw1)).2) h3).sub continuousAt_const

private lemma K₁_mem (hc : 0 ≤ c) (hp : Exh p) (hq : Exh q) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {w : ℂ}
    (hw : w ∈ Dom c p q p' q' J) : K₁ c p q J s w ∈ Dom c p q p' q' J ∧
      MM c (K₁ c p q J s w) = push p q J s (MM c w) := by
  have h1 := push_mem hp hq hs.1 hs.2 hw.2.1 (tt_pos hw.1)
  have h2 : K₁ c p q J s w ∈ Om c := hh_mem hc h1.2
  have h3 : MM c (K₁ c p q J s w) = push p q J s (MM c w) := MM_hh hc h1.2
  refine ⟨⟨h2, by rw [h3]; exact h1.1, ?_⟩, h3⟩
  rcases lt_or_ge (MM c w).2 0 with h | h
  · have : K₁ c p q J s w = w := by rw [K₁, push_of_neg h.le, hh_MM hw.1]
    rw [this]; exact hw.2.2
  · refine Reg_of_neg ?_
    have h4 := depth_add h2
    rw [h3, push_snd hp hq hw.2.1, max_eq_right h] at h4
    nlinarith [hs.1, hs.2, mul_nonneg (sub_nonneg.2 hs.2) h]

private lemma K₂_mem (hc : 0 ≤ c) (hp : Exh p') (hq : Exh q') {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {w : ℂ} (hw : w ∈ Dom c p q p' q' J) : K₂ c p' q' J s w ∈ Dom c p q p' q' J ∧
      fl (MM c (K₂ c p' q' J s w + 2 * π * I)) = push p' q' J s (fl (MM c (w + 2 * π * I))) ∧
      ((MM c w).2 ≤ 0 → (MM c (K₂ c p' q' J s w)).2 ≤ 0) := by
  have hw1 := add_mem_Om.2 hw.1
  have h1 := push_mem hp hq hs.1 hs.2 hw.2.2 (tt_pos hw1)
  have h2 : K₂ c p' q' J s w + 2 * π * I ∈ Om c := by
    rw [K₂, sub_add_cancel]; exact hh_mem hc h1.2
  have h3 : fl (MM c (K₂ c p' q' J s w + 2 * π * I)) =
      push p' q' J s (fl (MM c (w + 2 * π * I))) := by
    rw [K₂, sub_add_cancel, MM_hh hc (by exact h1.2), fl_fl]
  rcases lt_or_ge (fl (MM c (w + 2 * π * I))).2 0 with h | h
  · have : K₂ c p' q' J s w = w := by
      rw [K₂, push_of_neg h.le, fl_fl, hh_MM hw1, add_sub_cancel_right]
    exact ⟨by rw [this]; exact hw, h3, by rw [this]; exact id⟩
  · have h4 := depth_add (add_mem_Om.1 h2)
    rw [h3, push_snd hp hq hw.2.2, max_eq_right h] at h4
    have h5 : (MM c (K₂ c p' q' J s w)).2 < 0 := by
      nlinarith [hs.1, hs.2, mul_nonneg (sub_nonneg.2 hs.2) h]
    exact ⟨⟨add_mem_Om.1 h2, Reg_of_neg h5, by rw [h3]; exact h1.1⟩, h3, fun _ => h5.le⟩

/-- The relative height in the slit strip. -/
private noncomputable def et (c : ℝ) (w : ℂ) : ℝ :=
  (w.im - tt c w) / (2 * π - tt c w / (1 + tt c w))

private noncomputable def K₃ (c : ℝ) (s : ℝ) (w : ℂ) : ℂ :=
  let t := (1 - s) * tt c w + s
  let e := (1 - s) * et c w + s * (1 / 2)
  ⟨t / (1 + c * t), t + e * (2 * π - t / (1 + t))⟩

private lemma width_pos {t : ℝ} (ht : 0 < t) : 0 < 2 * π - t / (1 + t) := by
  have : t / (1 + t) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith [Real.pi_gt_three]

lemma Dom_of_et (hc : 0 ≤ c) {t e : ℝ} (ht : 0 < t) (h0 : 0 < e) (h1 : e < 1) :
    (⟨t / (1 + c * t), t + e * (2 * π - t / (1 + t))⟩ : ℂ) ∈ Dom c p q p' q' J := by
  have hw := width_pos ht
  have ht' : 0 < 1 + t := by linarith
  have e1 : (⟨t / (1 + c * t), t + e * (2 * π - t / (1 + t))⟩ : ℂ) =
      hh c (t, 1 + (e * (2 * π - t / (1 + t)) - 2 * π) * (1 + t) / t) := by
    apply Complex.ext
    · rfl
    · simp only [hh]; field_simp; ring
  have h2 : 1 + (e * (2 * π - t / (1 + t)) - 2 * π) * (1 + t) / t =
      -((1 - e) * (2 * π - t / (1 + t)) * (1 + t) / t) := by field_simp; ring
  have h3 : 0 < (1 - e) * (2 * π - t / (1 + t)) * (1 + t) / t := by
    have : 0 < 1 - e := by linarith
    positivity
  have h4 : hh c (t, 1 + (e * (2 * π - t / (1 + t)) - 2 * π) * (1 + t) / t) ∈ Om c := hh_mem hc ht
  rw [e1]
  refine ⟨h4, Reg_of_neg ?_, Reg_of_neg ?_⟩
  · rw [MM_hh hc ht]; simp only; rw [h2]; linarith
  · rw [MM_add h4, MM_hh hc ht]
    simp only [fl]
    have h5 : 1 - (1 + (e * (2 * π - t / (1 + t)) - 2 * π) * (1 + t) / t + 2 * π * (1 + t) / t) =
      -(e * (2 * π - t / (1 + t)) * (1 + t) / t) := by field_simp; ring
    rw [h5]
    have : 0 < e * (2 * π - t / (1 + t)) * (1 + t) / t := by positivity
    linarith

private lemma et_mem {w : ℂ} (hw : w ∈ Om c) (h1 : (MM c w).2 ≤ 0)
    (h2 : (fl (MM c (w + 2 * π * I))).2 ≤ 0) : 0 ≤ et c w ∧ et c w ≤ 1 := by
  have ht := tt_pos hw
  have hwp := width_pos ht
  have ht' : 0 < 1 + tt c w := by linarith
  rw [MM_add hw] at h2
  simp only [MM, fl] at h1 h2
  constructor
  · refine div_nonneg ?_ hwp.le
    have e : 1 - (1 + (w.im - tt c w - 2 * π) * (1 + tt c w) / tt c w +
        2 * π * (1 + tt c w) / tt c w) = -(w.im - tt c w) * ((1 + tt c w) / tt c w) := by
      field_simp; ring
    rw [e] at h2
    by_contra hcon
    have := mul_pos (by linarith : 0 < -(w.im - tt c w)) (div_pos ht' ht)
    linarith
  · rw [et, div_le_one hwp]
    have e : 1 + (w.im - tt c w - 2 * π) * (1 + tt c w) / tt c w =
      (w.im - tt c w - (2 * π - tt c w / (1 + tt c w))) * ((1 + tt c w) / tt c w) := by
      field_simp; ring
    rw [e] at h1
    by_contra hcon
    have := mul_pos (by linarith : 0 < w.im - tt c w - (2 * π - tt c w / (1 + tt c w)))
      (div_pos ht' ht)
    linarith

private lemma K₃_zero {w : ℂ} (hw : w ∈ Om c) : K₃ c 0 w = w := by
  have ht := tt_pos hw
  have h3 : 0 < 1 - c * w.re := by linarith [hw.2]
  have hwp := width_pos ht
  apply Complex.ext
  · simp only [K₃, sub_zero, one_mul, add_zero]
    have : 1 + c * tt c w = 1 / (1 - c * w.re) := by rw [tt]; field_simp; ring
    rw [this, tt, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ h3.ne']
  · simp only [K₃, sub_zero, one_mul, add_zero, zero_mul, et]
    rw [div_mul_cancel₀ _ hwp.ne']; ring

theorem isSimplyConnected_Dom (hc : 0 ≤ c) (hp : Exh p) (hq : Exh q) (hp' : Exh p')
    (hq' : Exh q') : IsSimplyConnected (Dom c p q p' q' J) := by
  set D := Dom c p q p' q' J with hD
  have cont1 : ∀ {K : ℝ → ℂ → ℂ}, ContinuousOn (fun y : ℝ × ℂ => K y.1 y.2) (Icc 0 1 ×ˢ D) →
      Continuous fun z : D => K 1 z := fun h =>
    h.comp_continuous (f := fun z : D => ((1 : ℝ), (z : ℂ))) (by fun_prop)
      fun z => ⟨⟨zero_le_one, le_rfl⟩, z.2⟩
  have hc1 := K₁_cont (p' := p') (q' := q') (J := J) hc hp hq
  have hc2 := K₂_cont (p := p) (q := q) (J := J) hc hp' hq'
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set r₁ : C(D, D) := ⟨fun z => ⟨K₁ c p q J 1 z, (K₁_mem hc hp hq one z.2).1⟩,
    (cont1 hc1).subtype_mk _⟩
  set r₂ : C(D, D) := ⟨fun z => ⟨K₂ c p' q' J 1 z, (K₂_mem hc hp' hq' one z.2).1⟩,
    (cont1 hc2).subtype_mk _⟩
  have e1 : (ContinuousMap.id D).Homotopic r₁ := by
    refine homotopic_of _ _ (K₁ c p q J) hc1 (fun s hs z hz => (K₁_mem hc hp hq hs hz).1) ?_
      fun z => rfl
    intro z
    simp only [K₁, push_zero, hh_MM z.2.1, ContinuousMap.id_apply]
  have e2 : (ContinuousMap.id D).Homotopic r₂ := by
    refine homotopic_of _ _ (K₂ c p' q' J) hc2 (fun s hs z hz => (K₂_mem hc hp' hq' hs hz).1) ?_
      fun z => rfl
    intro z
    simp only [K₂, push_zero, fl_fl, hh_MM (add_mem_Om.2 z.2.1), ContinuousMap.id_apply,
      add_sub_cancel_right]
  have e3 : r₁.Homotopic (r₂.comp r₁) := by
    simpa using ContinuousMap.Homotopic.comp e2 (ContinuousMap.Homotopic.refl r₁)
  -- the image lies in the closed slit strip
  have hr : ∀ z : D, 0 ≤ et c (r₂ (r₁ z)) ∧ et c (r₂ (r₁ z)) ≤ 1 := by
    intro z
    have h1 := K₁_mem hc hp hq one z.2
    have h2 : (MM c (r₁ z)).2 ≤ 0 := by
      change (MM c (K₁ c p q J 1 z)).2 ≤ 0
      rw [h1.2, push_snd hp hq z.2.2.1]
      have := le_max_right 0 (MM c z).2
      linarith
    have h3 := K₂_mem hc hp' hq' one (r₁ z).2
    refine et_mem h3.1.1 (h3.2.2 h2) ?_
    change (fl (MM c (K₂ c p' q' J 1 (r₁ z) + 2 * π * I))).2 ≤ 0
    rw [h3.2.1, push_snd hp' hq' (r₁ z).2.2.2]
    have := le_max_right 0 (fl (MM c ((r₁ z : ℂ) + 2 * π * I))).2
    linarith
  have hw₀ : K₃ c 1 0 ∈ D := by
    have := Dom_of_et (p := p) (q := q) (p' := p') (q' := q') (J := J) hc one_pos
      (one_half_pos (α := ℝ)) one_half_lt_one
    simpa [K₃] using this
  have e4 : (r₂.comp r₁).Homotopic (ContinuousMap.const D ⟨K₃ c 1 0, hw₀⟩) := by
    have hcr : ContinuousOn (tt c) D := fun w hw =>
      (continuous_fst.continuousAt.comp (f := MM c)
        (MM_contOn.continuousAt (isOpen_Om.mem_nhds hw.1))).continuousWithinAt
    have ct : Continuous fun z : D => tt c (r₂ (r₁ z)) :=
      hcr.comp_continuous (f := fun z : D => ((r₂ (r₁ z) : D) : ℂ)) (by fun_prop) fun z => (r₂ (r₁ z)).2
    have tp : ∀ z : D, 0 < tt c (r₂ (r₁ z)) := fun z => tt_pos (r₂ (r₁ z)).2.1
    have ce : Continuous fun z : D => et c (r₂ (r₁ z)) := by
      refine Continuous.div (by fun_prop) ?_ fun z => (width_pos (tp z)).ne'
      exact continuous_const.sub (ct.div (by fun_prop) fun z => by linarith [tp z])
    have tpos : ∀ y : unitInterval × D, 0 < (1 - (y.1 : ℝ)) * tt c (r₂ (r₁ y.2)) + y.1 := by
      rintro ⟨s, z⟩
      have h1 := tp z
      rcases s.2.1.eq_or_lt with h | h
      · simp only [← h]; linarith
      · have := mul_nonneg (sub_nonneg.2 s.2.2) h1.le
        simp only; linarith
    have cT : Continuous fun y : unitInterval × D => (1 - (y.1 : ℝ)) * tt c (r₂ (r₁ y.2)) + y.1 := by
      have := ct.comp (continuous_snd (X := unitInterval) (Y := D))
      simp only [Function.comp_def] at this
      fun_prop
    have cE : Continuous fun y : unitInterval × D =>
        (1 - (y.1 : ℝ)) * et c (r₂ (r₁ y.2)) + y.1 * (1 / 2) := by
      have := ce.comp (continuous_snd (X := unitInterval) (Y := D))
      simp only [Function.comp_def] at this
      fun_prop
    have cK : Continuous fun y : unitInterval × D => K₃ c y.1 (r₂ (r₁ y.2)) := by
      have h1 := cT.div (continuous_const.add (continuous_const.mul cT)) fun y =>
        (one_add_pos hc (tpos y).le).ne'
      have h2 := cT.add (cE.mul ((continuous_const (y := 2 * π)).sub
        (cT.div ((continuous_const (y := (1 : ℝ))).add cT) fun y => (add_pos one_pos (tpos y)).ne')))
      have h3 := (continuous_ofReal.comp h1).add ((continuous_ofReal.comp h2).mul
        (continuous_const (y := I)))
      refine h3.congr fun y => ?_
      exact (mk_eq_add_mul_I _ _).symm
    have mK : ∀ y : unitInterval × D, K₃ c y.1 (r₂ (r₁ y.2)) ∈ D := by
      rintro ⟨s, z⟩
      rcases s.2.1.eq_or_lt with h | h
      · simp only [← h]; rw [K₃_zero (r₂ (r₁ z)).2.1]; exact (r₂ (r₁ z)).2
      · have h1 := hr z
        refine Dom_of_et hc (tpos (s, z)) ?_ ?_
        · have := mul_nonneg (sub_nonneg.2 s.2.2) h1.1
          simp only; linarith
        · have := mul_nonneg (sub_nonneg.2 s.2.2) (sub_nonneg.2 h1.2)
          simp only; nlinarith
    refine ⟨⟨⟨fun y => ⟨K₃ c y.1 (r₂ (r₁ y.2)), mK y⟩, cK.subtype_mk _⟩, ?_, ?_⟩⟩
    · intro z
      exact Subtype.ext (K₃_zero (r₂ (r₁ z)).2.1)
    · intro z
      refine Subtype.ext ?_
      simp [K₃]
  have : ContractibleSpace D :=
    (contractible_iff_id_nullhomotopic D).2 ⟨_, (e1.trans e3).trans e4⟩
  exact (inferInstance : SimplyConnectedSpace D)

end ConstantinescuSewing
