import Conjectures.CillerueloQuasiSidon.StageLines
import Mathlib.Tactic

/-!
# The first boundary of the stage with two labels, with an old plane line below

Step 3 of the schedule of positions.md, on top of the four positions left by a change of plane
(`LineStart`). The lower layout has five positions, in the order of the unexchanged stages:

| position | `0` | `1` | `2` | `3` | `4` |
|---|---|---|---|---|---|
| radix | `(2p)²` | `(2P)²` | `1` | `(2Q)²` | `(2L)²` |
| older stage | label point | active plane | `0` | line of the old plane `𝔽_Q²` | line of slope the label, of `𝔽_L²` |
| two-label stage | label point | active plane | `0` | line of the old plane `𝔽_Q²` | secondary label point of `𝔽_L²` |

`TwoLineLayout` describes the first, `TwoLabelLayout` the second. The position `4` of the older
stage is a line of `𝔽_L²` (`Stage.lineDigit`) whose slope is its principal label, that of the
two-label stage holds the point `(e, e²)` of its secondary label `e = cs + σ`. The same radix and
the same lower modulus on both sides, so the boundary is an ordinary one (`F₂ = 1`, no inserted
digit). `crs_inj_two_label`: the sum of the values is injective on the retained pairs. The old
plane line (position `3`) is read by `hd` because the principal labels of the two stages are in
different classes; the position `4` by the line and parabola rule (`line_label_decode`) once the
slope is known, as in `exists_two_label_boundaries`.

Only the injectivity is proved here, for stages given with these layouts. Stages with these
layouts are not constructed.
-/

open Finset

namespace CillerueloQuasiSidon

/-- The radices of the layout with two lines: label, plane, `1`, line of `𝔽_Q²`, line of `𝔽_L²`. -/
def twoLineRad (p P Q L : ℕ) (k : ℕ) : ℕ :=
  if k = 3 then 4 * Q ^ 2 else if k = 4 then 4 * L ^ 2 else simpleRad p P k

/-- The layout of the older stage: a line of `𝔽_Q²` with digits `dig` at position `3` and the line
of slope the global label of `𝔽_L²` at position `4`. -/
structure TwoLineLayout (p P M : ℕ) (d : ℕ → ℤ × ℤ) (c Q L : ℕ) (dig : ℕ → ℕ → ℕ)
    (u : Stage) : Prop where
  hP : u.P = P
  hM : u.M = M
  hS : u.S = 1
  hT : u.T = 5
  hU : u.U₂ = 16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2)
  hrad : u.rad = twoLineRad p P Q L
  hdir : ∀ i, u.dir i = dirZ u.P d (c + i)
  hlab : ∀ i, u.labDig i = ptPack p (labelPt (((c + i : ℕ)) : ZMod p))
  hjL : u.jL = 0
  hjA : u.jA = 1
  hjS : u.jS = 2
  hsec : ∀ i, u.secDig i = 0
  hb : ∀ k, u.b k = if k = 3 then Q else if k = 4 then L else 1
  hdg3 : ∀ i x, u.dg 3 i x = dig (c + i) x
  hdg4 : ∀ i x, u.dg 4 i x = Stage.lineDigit L (c + i) x
  hinj : ∀ i < u.n, ∀ x < Q, ∀ y < Q, dig (c + i) x = dig (c + i) y → x = y
  hρ : u.ρ = stageDelta / (2 * M * 2 ^ u.W)

/-- The layout of the two-label stage: the same line of `𝔽_Q²` at position `3` and the secondary
label point `sd σ` at position `4`. -/
structure TwoLabelLayout (p P M : ℕ) (d : ℕ → ℤ × ℤ) (c Q L : ℕ) (dig : ℕ → ℕ → ℕ)
    (sd : ℕ → ℕ) (u : Stage) : Prop where
  hP : u.P = P
  hM : u.M = M
  hT : u.T = 5
  hU : u.U₂ = 16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2)
  hrad : u.rad = twoLineRad p P Q L
  hdir : ∀ i, u.dir i = dirZ u.P d (c + i)
  hlab : ∀ i, u.labDig i = ptPack p (labelPt (((c + i : ℕ)) : ZMod p))
  hjL : u.jL = 0
  hjA : u.jA = 1
  hjS : u.jS = 4
  hsec : ∀ σ, u.secDig σ = sd σ
  hb : ∀ k, u.b k = if k = 3 then Q else 1
  hdg3 : ∀ i x, u.dg 3 i x = dig (c + i) x
  hinj : ∀ i < u.n, ∀ x < Q, ∀ y < Q, dig (c + i) x = dig (c + i) y → x = y
  hρ : u.ρ = stageDelta / (2 * M * 2 ^ u.W)

namespace Stage

/-- The choice of a valid mark in a position is below the number of choices there. -/
lemma choice_lt {u : Stage} {m : u.Mk} (hm : u.Valid m) (k : Fin u.T) : m.2.2.2.2 k < u.b k := by
  obtain ⟨a, -, hm⟩ := hm
  exact (u.mem_marks.1 hm).2.2.2.2.2 k

/-- The packed lower part of a stage with five positions. -/
lemma lower_eq_five (u : Stage) (hT : u.T = 5) (rad : ℕ → ℕ) (hr : u.rad = rad) (p c : ℕ)
    (m : u.Mk) (h0 : u.digit m 0 = ptPack p (labelPt (((c + m.1.1 : ℕ)) : ZMod p)))
    (h1 : u.digit m 1 = ptPack u.P (u.pt m)) :
    u.lower m = lowerOf rad 5 p u.P (((c + m.1.1 : ℕ)) : ZMod p) (u.pt m) (u.digit m) := by
  unfold lower lowerOf
  rw [hr]
  refine Eq.trans (congrArg (pack rad (u.digit m)) hT) ?_
  simp [pack, lowerDigits, h0, h1]

/-- A mark is determined by its label, secondary label, code input, word, index, travel parameter
and its choices in the positions `3` and `4`, when the other positions have one choice. -/
lemma mk_ext_two {s : Stage} (hb : ∀ k, k ≠ 3 → k ≠ 4 → s.b k = 1) {a a' : ℕ} {μ μ' : s.Mk}
    (hμ : μ ∈ s.marks a) (hμ' : μ' ∈ s.marks a') (h1 : μ.1.1 = μ'.1.1)
    (hσ : μ.1.2.1 = μ'.1.2.1) (hz : μ.1.2.2.val = μ'.1.2.2.val) (hw : μ.2.1 = μ'.2.1)
    (hx : μ.2.2.1 = μ'.2.2.1) (hr : μ.2.2.2.1 = μ'.2.2.2.1)
    (hc3 : ∀ h : 3 < s.T, μ.2.2.2.2 ⟨3, h⟩ = μ'.2.2.2.2 ⟨3, h⟩)
    (hc4 : ∀ h : 4 < s.T, μ.2.2.2.2 ⟨4, h⟩ = μ'.2.2.2.2 ⟨4, h⟩) : μ = μ' := by
  rw [s.mem_marks] at hμ hμ'
  have hch : μ.2.2.2.2 = μ'.2.2.2.2 := by
    funext k
    by_cases k3 : k.val = 3
    · have e : k = ⟨3, k3 ▸ k.isLt⟩ := Fin.ext k3
      rw [e]
      exact hc3 _
    by_cases k4 : k.val = 4
    · have e : k = ⟨4, k4 ▸ k.isLt⟩ := Fin.ext k4
      rw [e]
      exact hc4 _
    · have q1 := hμ.2.2.2.2.2 k
      have q2 := hμ'.2.2.2.2.2 k
      rw [hb _ k3 k4] at q1 q2
      omega
  exact Prod.ext (Prod.ext h1 (Prod.ext hσ (Fin.ext hz))) (Prod.ext hw (Prod.ext hx
    (Prod.ext hr hch)))

end Stage

lemma twoLineRad_pos {p P Q L : ℕ} (hp : 0 < p) (hP : 0 < P) (hQ : 0 < Q) (hL : 0 < L) (k : ℕ) :
    0 < twoLineRad p P Q L k := by
  unfold twoLineRad simpleRad
  split_ifs <;> positivity

lemma lineOth_double_lt_five {p P Q L : ℕ} {u : Stage} (hT : u.T = 5)
    (hrad : u.rad = twoLineRad p P Q L) (hp : 0 < p) (hP : 0 < P) (hQ : 0 < Q) (hL : 0 < L)
    (m : u.Mk) (k : ℕ) (_h2 : 2 ≤ k) (h5 : k < 5) :
    2 * Stage.lineOth u m k < twoLineRad p P Q L k := by
  by_cases hm : u.Valid m
  · rw [Stage.lineOth_of_valid hm]
    have := u.digit_double_lt hm k (by rw [hT]; exact h5)
    rwa [hrad] at this
  · simp only [Stage.lineOth, hm, ite_false]
    have := twoLineRad_pos hp hP hQ hL k
    omega

namespace TwoLineLayout

variable {p P M : ℕ} {d : ℕ → ℤ × ℤ} {c Q L : ℕ} {dig : ℕ → ℕ → ℕ} {u : Stage}

lemma digit0 (h : TwoLineLayout p P M d c Q L dig u) (m : u.Mk) :
    u.digit m 0 = ptPack p (labelPt (((c + m.1.1 : ℕ)) : ZMod p)) := by
  have := u.digit_jL m
  rw [h.hjL] at this
  rw [this, h.hlab]

lemma digit1 (h : TwoLineLayout p P M d c Q L dig u) (m : u.Mk) :
    u.digit m 1 = ptPack u.P (u.pt m) := by
  have := u.digit_jA m
  rwa [h.hjA] at this

lemma digit3 (h : TwoLineLayout p P M d c Q L dig u) (m : u.Mk) :
    u.digit m 3 = dig (c + m.1.1) (m.2.2.2.2 ⟨3, by rw [h.hT]; omega⟩) := by
  have h3 : 3 < u.T := by rw [h.hT]; omega
  rw [u.digit_other m h3 (by rw [h.hjL]; omega) (by rw [h.hjA]; omega) (by rw [h.hjS]; omega),
    h.hdg3]

lemma digit4 (h : TwoLineLayout p P M d c Q L dig u) (m : u.Mk) :
    u.digit m 4 = Stage.lineDigit L (c + m.1.1) (m.2.2.2.2 ⟨4, by rw [h.hT]; omega⟩) := by
  have h4 : 4 < u.T := by rw [h.hT]; omega
  rw [u.digit_other m h4 (by rw [h.hjL]; omega) (by rw [h.hjA]; omega) (by rw [h.hjS]; omega),
    h.hdg4]

lemma digit2 (h : TwoLineLayout p P M d c Q L dig u) (m : u.Mk) : u.digit m 2 = 0 := by
  have := u.digit_jS m
  rw [h.hjS] at this
  rw [this, h.hsec]

lemma choice3_lt (h : TwoLineLayout p P M d c Q L dig u) {m : u.Mk} (hm : u.Valid m) :
    m.2.2.2.2 ⟨3, by rw [h.hT]; omega⟩ < Q := by
  have := Stage.choice_lt hm ⟨3, by rw [h.hT]; omega⟩
  simpa [h.hb] using this

lemma choice4_lt (h : TwoLineLayout p P M d c Q L dig u) {m : u.Mk} (hm : u.Valid m) :
    m.2.2.2.2 ⟨4, by rw [h.hT]; omega⟩ < L := by
  have := Stage.choice_lt hm ⟨4, by rw [h.hT]; omega⟩
  simpa [h.hb] using this

lemma mk_eq [Fact L.Prime] (h : TwoLineLayout p P M d c Q L dig u) {a a' : ℕ} {m m' : u.Mk}
    (ha : a < u.W) (ha' : a' < u.W) (hm : m ∈ u.marks a) (hm' : m' ∈ u.marks a')
    (h1 : m.1.1 = m'.1.1) (h2 : m.1.2.2.val = m'.1.2.2.val) (h3 : m.2.1 = m'.2.1)
    (h4 : m.2.2.1 = m'.2.2.1) (h5 : m.2.2.2.1 = m'.2.2.2.1) (h6 : u.digit m 3 = u.digit m' 3)
    (h7 : u.digit m 4 = u.digit m' 4) : m = m' := by
  have : NeZero L := ⟨(Fact.out : L.Prime).ne_zero⟩
  have q := u.mem_marks.1 hm
  have q' := u.mem_marks.1 hm'
  have hσ : m.1.2.1 = m'.1.2.1 := by
    have := q.2.1; have := q'.2.1; rw [h.hS] at *; omega
  have e3 := h.digit3 m
  have e3' := h.digit3 m'
  have e4 := h.digit4 m
  have e4' := h.digit4 m'
  rw [← h1] at e3' e4'
  refine Stage.mk_ext_two (s := u) ?_ hm hm' h1 hσ h2 h3 h4 h5 ?_ ?_
  · intro k k3 k4
    rw [h.hb]
    simp [k3, k4]
  · intro hk
    exact h.hinj _ q.1 _ (h.choice3_lt ⟨a, ha, hm⟩) _ (h.choice3_lt ⟨a', ha', hm'⟩)
      (e3.symm.trans (h6.trans e3'))
  · intro hk
    exact Stage.lineDigit_inj (h.choice4_lt ⟨a, ha, hm⟩) (h.choice4_lt ⟨a', ha', hm'⟩)
      (e4.symm.trans (h7.trans e4'))

lemma lower_eq (h : TwoLineLayout p P M d c Q L dig u) (m : u.Mk) :
    u.lower m = lowerOf (twoLineRad p P Q L) 5 p u.P (((c + m.1.1 : ℕ)) : ZMod p) (u.pt m)
      (u.digit m) :=
  Stage.lower_eq_five u h.hT _ h.hrad p c m (h.digit0 m) (h.digit1 m)

/-- The older stage of the boundary. -/
lemma older [Fact L.Prime] (h : TwoLineLayout p P M d c Q L dig u) (hp : 0 < p) (hP : 0 < P)
    (hQ : 0 < Q) (hL : 0 < L) :
    OlderStage p P M d c (twoLineRad p P Q L) 5 u (Stage.lineOth u) where
  hP := h.hP
  hM := h.hM
  hS := h.hS
  hdir := h.hdir
  hρ := h.hρ
  hrad0 := by simp [twoLineRad, simpleRad]
  hrad1 := by simp [twoLineRad, simpleRad]
  hT := by norm_num
  hoth μ k h2 h5 := lineOth_double_lt_five h.hT h.hrad hp hP hQ hL μ k h2 h5
  hlower μ hμ := by
    rw [h.lower_eq μ, Stage.lineOth_of_valid hμ]
  hmk a a' μ μ' ha ha' hμ hμ' h1 h2 h3 h4 h5 h6 := by
    refine h.mk_eq ha ha' hμ hμ' h1 h2 h3 h4 h5 ?_ ?_
    · have := h6 3 (by norm_num) (by norm_num)
      rwa [Stage.lineOth_of_valid ⟨a, ha, hμ⟩, Stage.lineOth_of_valid ⟨a', ha', hμ'⟩] at this
    · have := h6 4 (by norm_num) (by norm_num)
      rwa [Stage.lineOth_of_valid ⟨a, ha, hμ⟩, Stage.lineOth_of_valid ⟨a', ha', hμ'⟩] at this

end TwoLineLayout

namespace TwoLabelLayout

variable {p P M : ℕ} {d : ℕ → ℤ × ℤ} {c Q L : ℕ} {dig : ℕ → ℕ → ℕ} {sd : ℕ → ℕ} {u : Stage}

lemma digit0 (h : TwoLabelLayout p P M d c Q L dig sd u) (m : u.Mk) :
    u.digit m 0 = ptPack p (labelPt (((c + m.1.1 : ℕ)) : ZMod p)) := by
  have := u.digit_jL m
  rw [h.hjL] at this
  rw [this, h.hlab]

lemma digit1 (h : TwoLabelLayout p P M d c Q L dig sd u) (m : u.Mk) :
    u.digit m 1 = ptPack u.P (u.pt m) := by
  have := u.digit_jA m
  rwa [h.hjA] at this

lemma digit3 (h : TwoLabelLayout p P M d c Q L dig sd u) (m : u.Mk) :
    u.digit m 3 = dig (c + m.1.1) (m.2.2.2.2 ⟨3, by rw [h.hT]; omega⟩) := by
  have h3 : 3 < u.T := by rw [h.hT]; omega
  rw [u.digit_other m h3 (by rw [h.hjL]; omega) (by rw [h.hjA]; omega) (by rw [h.hjS]; omega),
    h.hdg3]

lemma digit4 (h : TwoLabelLayout p P M d c Q L dig sd u) (m : u.Mk) :
    u.digit m 4 = sd m.1.2.1 := by
  have := u.digit_jS m
  rw [h.hjS] at this
  rw [this, h.hsec]

lemma digit2 (h : TwoLabelLayout p P M d c Q L dig sd u) {m : u.Mk} (hm : u.Valid m) :
    u.digit m 2 = 0 := by
  have := u.digit_double_lt hm 2 (by rw [h.hT]; omega)
  rw [h.hrad] at this
  have e : twoLineRad p P Q L 2 = 1 := by simp [twoLineRad, simpleRad]
  omega

lemma choice3_lt (h : TwoLabelLayout p P M d c Q L dig sd u) {m : u.Mk} (hm : u.Valid m) :
    m.2.2.2.2 ⟨3, by rw [h.hT]; omega⟩ < Q := by
  have := Stage.choice_lt hm ⟨3, by rw [h.hT]; omega⟩
  simpa [h.hb] using this

lemma mk_eq (h : TwoLabelLayout p P M d c Q L dig sd u) {a a' : ℕ} {m m' : u.Mk}
    (ha : a < u.W) (ha' : a' < u.W) (hm : m ∈ u.marks a) (hm' : m' ∈ u.marks a')
    (h1 : m.1.1 = m'.1.1) (hσ : m.1.2.1 = m'.1.2.1) (h2 : m.1.2.2.val = m'.1.2.2.val)
    (h3 : m.2.1 = m'.2.1) (h4 : m.2.2.1 = m'.2.2.1) (h5 : m.2.2.2.1 = m'.2.2.2.1)
    (h6 : u.digit m 3 = u.digit m' 3) : m = m' := by
  have q := u.mem_marks.1 hm
  have e3 := h.digit3 m
  have e3' := h.digit3 m'
  rw [← h1] at e3'
  refine Stage.mk_ext_two (s := u) ?_ hm hm' h1 hσ h2 h3 h4 h5 ?_ ?_
  · intro k k3 k4
    rw [h.hb]
    simp [k3]
  · intro hk
    exact h.hinj _ q.1 _ (h.choice3_lt ⟨a, ha, hm⟩) _ (h.choice3_lt ⟨a', ha', hm'⟩)
      (e3.symm.trans (h6.trans e3'))
  · intro hk
    have h1 := Stage.choice_lt (⟨a, ha, hm⟩ : u.Valid m) ⟨4, hk⟩
    have h2 := Stage.choice_lt (⟨a', ha', hm'⟩ : u.Valid m') ⟨4, hk⟩
    rw [h.hb] at h1 h2
    simp at h1 h2
    omega

lemma lower_eq (h : TwoLabelLayout p P M d c Q L dig sd u) (m : u.Mk) :
    u.lower m = lowerOf (twoLineRad p P Q L) 5 p u.P (((c + m.1.1 : ℕ)) : ZMod p) (u.pt m)
      (u.digit m) :=
  Stage.lower_eq_five u h.hT _ h.hrad p c m (h.digit0 m) (h.digit1 m)

/-- The younger stage of the boundary. `hsdinj`: the secondary label is read in position `4`. -/
lemma younger (h : TwoLabelLayout p P M d c Q L dig sd u) (hp : 0 < p) (hP : 0 < P)
    (hQ : 0 < Q) (hL : 0 < L) {U : ℕ} (hU : u.U₂ = U)
    (hsdinj : ∀ i < u.S, ∀ j < u.S, sd i = sd j → i = j) :
    YoungerStage p P M d c 1 U (twoLineRad p P Q L) 5 u (fun _ => 0) (Stage.lineOth u) where
  hP := h.hP
  hM := h.hM
  hsec ν ν' hν hν' _ hoth := by
    have h4 := hoth 4 (by norm_num) (by norm_num)
    rw [Stage.lineOth_of_valid hν, Stage.lineOth_of_valid hν', h.digit4, h.digit4] at h4
    obtain ⟨a, -, hm⟩ := hν
    obtain ⟨a', -, hm'⟩ := hν'
    exact hsdinj _ (u.mem_marks.1 hm).2.1 _ (u.mem_marks.1 hm').2.1 h4
  hdir := h.hdir
  hρ := h.hρ
  hU := by
    rw [← hU, h.hU]
    simp [twoLineRad, simpleRad, Finset.prod_range_succ]
    left; left; ring
  hoth ν k h2 h5 := lineOth_double_lt_five h.hT h.hrad hp hP hQ hL ν k h2 h5
  hval ν hν := by
    rw [Stage.val_eq_newVal u c ν, h.lower_eq ν, Stage.lineOth_of_valid hν, hU]
  hmk a a' ν ν' ha ha' hν hν' h1 h2 h3 h4 h5 _ h6 := by
    have h4' := h6 4 (by norm_num) (by norm_num)
    have h3' := h6 3 (by norm_num) (by norm_num)
    rw [Stage.lineOth_of_valid ⟨a, ha, hν⟩, Stage.lineOth_of_valid ⟨a', ha', hν'⟩] at h4' h3'
    rw [h.digit4, h.digit4] at h4'
    have hσ : ν.1.2.1 = ν'.1.2.1 :=
      hsdinj _ (u.mem_marks.1 hν).2.1 _ (u.mem_marks.1 hν').2.1 h4'
    exact h.mk_eq ha ha' hν hν' h1 hσ h2 h3 h4 h5 h3'

end TwoLabelLayout

open scoped Classical in
/-- **Injectivity on the retained pairs of the first boundary of the stage with two labels.**
`s` has the layout `TwoLineLayout` (labels `c + i`), `t` the layout `TwoLabelLayout` (principal
labels `c' + j` of the other class, secondary labels `cs + σ` of `𝔽_L²`); `hd` decodes the line of
the old plane for two different labels, `hsl` says that the sum of two different secondary labels
is never the slope of an older label. The younger steps are primes in `(X1, 4 X1]` and
`X1 · 128 p P Q L ≤ 2^{h+W}`. -/
theorem crs_inj_two_label (s t : Stage) (p c c' Q L cs : ℕ) [Fact p.Prime] [Fact s.P.Prime]
    [Fact Q.Prime] [Fact L.Prime] (hp3 : 3 ≤ p) (d : ℕ → ℤ × ℤ) (dig : ℕ → ℕ → ℕ) (sd : ℕ → ℕ)
    (hs : TwoLineLayout p s.P s.M d c Q L dig s)
    (ht : TwoLabelLayout p s.P s.M d c' Q L dig sd t)
    (hd : ∀ i < p, ∀ j < p, i ≠ j → ∀ x < Q, ∀ y < Q, ∀ x' < Q, ∀ y' < Q,
      dig i x + dig j y = dig i x' + dig j y' → x = x' ∧ y = y')
    (hsd : ∀ σ, sd σ = ptPack L (labelPt (((cs + σ : ℕ)) : ZMod L)))
    (hcsL : (cs + t.S) + (cs + t.S) ≤ L) (hcL : c + s.n ≤ L)
    (hsl : ∀ i < s.n, ∀ σ < t.S, ∀ σ' < t.S, σ ≠ σ' → c + i ≠ (cs + σ) + (cs + σ'))
    (hW : t.W = s.W) (hn : t.n = s.n) (hh : t.h = s.h + s.W)
    (hcp : c + s.n ≤ p) (hcp' : c' + s.n ≤ p)
    (hdisj : Disjoint (Set.Ico c (c + s.n)) (Set.Ico c' (c' + s.n)))
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ s.P d i) (dirZ s.P d j) ≠ 0)
    (Xs : ℕ) (hXs : s.X0 ≤ Xs)
    (X1 : ℕ) (hX1 : X1 * (128 * p * s.P * Q * L) ≤ 2 ^ (s.h + s.W)) (hgap : 4 * Xs < X1)
    (hst : ∀ i < s.n, 0 < s.step i ∧ s.step i ≤ 4 * Xs)
    (hst' : ∀ j < s.n, (t.step j).Prime ∧ X1 < t.step j ∧ t.step j ≤ 4 * X1)
    (hsh : ∀ i < s.n, ∀ w, s.shift i w ≤ s.X0 ^ 2)
    (hsh' : ∀ j < s.n, ∀ w, t.shift j w ≤ X1 ^ 2) (hXt : t.X0 ≤ X1)
    (m : ℕ) (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
    (hlev : ∀ k < m, (s.W + 1) / 2 ≤ levE k ∧ levE k < s.W ∧ IsLevel (levE k) (wordE k))
    (hidx : ∀ k < m, idxE k < s.X0)
    (hdist : ∀ k < m, ∀ k' < m, wordE k = wordE k' → idxE k = idxE k' → k = k')
    (hcomp : ∀ l, (s.W + 1) / 2 ≤ l → l < s.W → ∀ w, IsLevel l w → ∀ x < s.X0,
      ∃ k < m, wordE k = w ∧ idxE k = x)
    (hτr : ∀ i < s.n, ∀ j < s.n, ∀ k < m, 1 / 4 ≤ τ i j k ∧ τ i j k ≤ 1 / 2)
    (hτsep : ∀ i < s.n, ∀ j < s.n, ∀ k < m, ∀ k' < m, k ≠ k' →
        (∃ u ∈ ({0} : Finset ℤ), ∃ u' ∈ ({0} : Finset ℤ),
          obs (1 * t.step j) (s.step i) (fun w => ((s.Aq * w : ℕ) : ℤ)) (s.shift i) (wordE k)
            (idxE k) u =
          obs (1 * t.step j) (s.step i) (fun w => ((s.Aq * w : ℕ) : ℤ)) (s.shift i) (wordE k')
            (idxE k') u') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i j k - τ i j k'|)
    (hoffs : ∀ i < s.n, ∀ j < s.n, ∀ k < m, ∀ (z : Fin s.Z),
      Near (((crd (s.dir i) (dirZ s.P d (c' + j)) (s.off i 0 (wordE k) (idxE k) z)).1.val : ℝ) /
        s.P - (((z.val : ℕ) : ℝ) + τ i j k) / s.M) s.ρ ∧
      Near (((crd (s.dir i) (dirZ s.P d (c' + j)) (s.off i 0 (wordE k) (idxE k) z)).2.val : ℝ) /
        s.P) s.ρ)
    (hofft : ∀ j < t.n, ∀ σ < t.S, ∀ i < s.n, ∀ w x (z : Fin t.Z),
      Near (((crd (dirZ t.P d (c + i)) (t.dir j) (t.off j σ w x z)).1.val : ℝ) / t.P) t.ρ ∧
      Near (((crd (dirZ t.P d (c + i)) (t.dir j) (t.off j σ w x z)).2.val : ℝ) / t.P -
        ((z.val : ℕ) : ℝ) / t.M) t.ρ)
    {μ μ' : s.Mk} {ν ν' : t.Mk} (hc : Stage.Crs s t μ ν) (hc' : Stage.Crs s t μ' ν')
    (hsum : s.val μ + t.val ν = s.val μ' + t.val ν') : μ = μ' ∧ ν = ν' := by
  have hLp : L.Prime := Fact.out
  have : NeZero L := ⟨hLp.ne_zero⟩
  have hppos : 0 < p := by omega
  have hPpos := (Fact.out : s.P.Prime).pos
  have hQpos := (Fact.out : Q.Prime).pos
  have hLpos := hLp.pos
  have hU : s.U₂ = t.U₂ := by rw [hs.hU, ht.hU]
  have hsdinj : ∀ i < t.S, ∀ j < t.S, sd i = sd j → i = j := by
    intro i hi j hj h
    rw [hsd, hsd] at h
    have h' : ptPack L (labelPt (((cs + i : ℕ)) : ZMod L)) + ptPack L (0 : ZMod L × ZMod L) =
        ptPack L (labelPt (((cs + j : ℕ)) : ZMod L)) + ptPack L (0 : ZMod L × ZMod L) := by
      rw [h]
    have := congrArg Prod.fst (ptPack_add_decode h')
    simp only [labelPt, add_zero] at this
    have := congrArg ZMod.val this
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
    omega
  have hdec : ∀ (μ μ' : s.Mk) (ν ν' : t.Mk), s.Valid μ → s.Valid μ' → t.Valid ν → t.Valid ν' →
      μ.1.1 = μ'.1.1 → ν.1.1 = ν'.1.1 →
      (∀ k, 2 ≤ k → k < 5 → Stage.lineOth s μ k + Stage.lineOth t ν k =
        Stage.lineOth s μ' k + Stage.lineOth t ν' k) →
      ∀ k, 2 ≤ k → k < 5 → Stage.lineOth s μ k = Stage.lineOth s μ' k ∧
        Stage.lineOth t ν k = Stage.lineOth t ν' k := by
    intro μ μ' ν ν' hμ hμ' hν hν' e1 e2 hsum' k h2 h5
    have h3 := hsum' 3 (by norm_num) (by norm_num)
    have h4 := hsum' 4 (by norm_num) (by norm_num)
    simp only [Stage.lineOth_of_valid hμ, Stage.lineOth_of_valid hμ', Stage.lineOth_of_valid hν,
      Stage.lineOth_of_valid hν'] at h3 h4 ⊢
    have hi : μ.1.1 < s.n := by
      obtain ⟨a, -, hm⟩ := hμ
      exact (s.mem_marks.1 hm).1
    have hj : ν.1.1 < s.n := by
      obtain ⟨a, -, hm⟩ := hν
      exact hn ▸ (t.mem_marks.1 hm).1
    have hσ : ν.1.2.1 < t.S := by
      obtain ⟨a, -, hm⟩ := hν
      exact (t.mem_marks.1 hm).2.1
    have hσ' : ν'.1.2.1 < t.S := by
      obtain ⟨a, -, hm⟩ := hν'
      exact (t.mem_marks.1 hm).2.1
    rw [hs.digit3, hs.digit3, ht.digit3, ht.digit3] at h3
    rw [hs.digit4, ht.digit4, hs.digit4, ht.digit4, hsd, hsd] at h4
    rw [← e1, ← e2] at h3
    rw [← e1] at h4
    have hne : c + μ.1.1 ≠ c' + ν.1.1 := fun e =>
      Set.disjoint_left.1 hdisj (show c + μ.1.1 ∈ Set.Ico c (c + s.n) from ⟨by omega, by omega⟩)
        (show c + μ.1.1 ∈ Set.Ico c' (c' + s.n) from ⟨by omega, by omega⟩)
    obtain ⟨q1, q2⟩ := hd _ (by omega) _ (by omega) hne _ (hs.choice3_lt hμ) _
      (ht.choice3_lt hν) _ (hs.choice3_lt hμ') _ (ht.choice3_lt hν') h3
    have key := ptPack_add_decode (p := L) h4
    have k1 := congrArg Prod.fst key
    have k2 := congrArg Prod.snd key
    simp only [labelPt, Prod.fst_add, Prod.snd_add] at k1 k2
    have hm : (((cs + ν.1.2.1 : ℕ)) : ZMod L) ≠ (((cs + ν'.1.2.1 : ℕ)) : ZMod L) →
        (((cs + ν.1.2.1 : ℕ)) : ZMod L) + (((cs + ν'.1.2.1 : ℕ)) : ZMod L) ≠
          (((c + μ.1.1 : ℕ)) : ZMod L) := by
      intro hne' h
      have hσσ : ν.1.2.1 ≠ ν'.1.2.1 := fun e => hne' (by rw [e])
      rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h
      exact hsl _ hi _ hσ _ hσ' hσσ h.symm
    obtain ⟨e3, e4⟩ := line_label_decode k1 k2 hm
    have hxx : μ.2.2.2.2 ⟨4, by rw [hs.hT]; omega⟩ = μ'.2.2.2.2 ⟨4, by rw [hs.hT]; omega⟩ := by
      have := congrArg ZMod.val e4
      rwa [ZMod.val_natCast_of_lt (hs.choice4_lt hμ),
        ZMod.val_natCast_of_lt (hs.choice4_lt hμ')] at this
    have hσσ : ν.1.2.1 = ν'.1.2.1 := by
      have := congrArg ZMod.val e3
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
      omega
    have hk : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk with rfl | rfl | rfl
    · rw [hs.digit2, hs.digit2, ht.digit2 hν, ht.digit2 hν']
      exact ⟨rfl, rfl⟩
    · rw [hs.digit3, hs.digit3, ht.digit3, ht.digit3, ← e1, ← e2, q1, q2]
      exact ⟨rfl, rfl⟩
    · rw [hs.digit4, ht.digit4, hs.digit4, ht.digit4, ← e1, hxx, hσσ]
      exact ⟨rfl, rfl⟩
  refine Stage.crs_inj_prime s t p c c' hp3 d (twoLineRad p s.P Q L) 5 (Stage.lineOth s)
    (Stage.lineOth t) (hs.older hppos hPpos hQpos hLpos)
    (ht.younger hppos hPpos hQpos hLpos hU.symm hsdinj) hdec hW hn hcp hcp' hdisj hdet
    Xs hXs (128 * p * s.P * Q * L) X1 ?_ ?_ hX1 hgap hst hst' hsh hsh' hXt m wordE idxE levE τ hlev hidx
    hdist hcomp hτr hτsep hoffs hofft hc hc' hsum
  · rw [hs.hU]
    apply le_of_eq
    ring
  · have := t.hAq_ge
    rwa [hh, ← hU] at this

end CillerueloQuasiSidon
