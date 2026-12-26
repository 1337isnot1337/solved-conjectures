import Conjectures.CillerueloQuasiSidon.StageTwoLines
import Conjectures.CillerueloQuasiSidon.StageLineOpt
import Conjectures.CillerueloQuasiSidon.StageSameOpt
import Mathlib.Tactic

/-!
# The first boundary of the stage with two labels, with an options position `2`

`crs_inj_two_label` for stages with six lower positions: label point, active plane, options of
radix `2 q` (`R` choices, the option of the label `i` being the one of the step `A (i % k)`), line
of the old plane `𝔽_Q²`, line of slope the label of `𝔽_L²` (older stage `TwoLineOptLayout`) or
secondary label point of `𝔽_L²` (two-label stage `TwoLabelOptLayout`), and a trivial position `5`
(the secondary position of the older stage). The options of the two stages are decoded by coprime
steps `Aa`, `Ab` as in `crs_inj_extra_opt`.
-/

open Finset

namespace CillerueloQuasiSidon

/-- The radices of the layout with two lines and an options position `2`. -/
def twoLineOptRad (p P Rd Q L : ℕ) (k : ℕ) : ℕ :=
  if k = 2 then Rd else if k = 3 then 4 * Q ^ 2 else if k = 4 then 4 * L ^ 2
  else if k = 5 then 1 else simpleRad p P k

lemma twoLineOptRad_pos {p P Rd Q L : ℕ} (hp : 0 < p) (hP : 0 < P) (hRd : 0 < Rd) (hQ : 0 < Q)
    (hL : 0 < L) (k : ℕ) : 0 < twoLineOptRad p P Rd Q L k := by
  unfold twoLineOptRad simpleRad
  split_ifs <;> positivity

lemma prod_twoLineOptRad (p P Rd Q L : ℕ) :
    ∏ k ∈ range 6, twoLineOptRad p P Rd Q L k =
      16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd := by
  simp [Finset.prod_range_succ, twoLineOptRad, simpleRad]
  ring

/-- The layout of the older stage: options at `2`, a line of `𝔽_Q²` with digits `dig` at position
`3`, the line of slope the global label of `𝔽_L²` at position `4`, the trivial secondary position
`5`. -/
structure TwoLineOptLayout (p P M : ℕ) (d : ℕ → ℤ × ℤ) (c Q L : ℕ) (dig : ℕ → ℕ → ℕ) (q Rd : ℕ)
    [Fact q.Prime] (lam : ZMod q) (k R : ℕ) (A : ℕ → ℕ) (u : Stage) : Prop where
  hP : u.P = P
  hM : u.M = M
  hS : u.S = 1
  hT : u.T = 6
  hU : u.U₂ = 16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd
  hrad : u.rad = twoLineOptRad p P Rd Q L
  hdir : ∀ i, u.dir i = dirZ u.P d (c + i)
  hlab : ∀ i, u.labDig i = ptPack p (labelPt (((c + i : ℕ)) : ZMod p))
  hjL : u.jL = 0
  hjA : u.jA = 1
  hjS : u.jS = 5
  hsec : ∀ i, u.secDig i = 0
  hb2 : u.b 2 = R
  hb3 : u.b 3 = Q
  hb4 : u.b 4 = L
  hb : ∀ kk, kk ≠ 2 → kk ≠ 3 → kk ≠ 4 → u.b kk = 1
  hdg2 : ∀ i x, u.dg 2 i x = optDigit q lam (A (i % k)) x
  hdg3 : ∀ i x, u.dg 3 i x = dig (c + i) x
  hdg4 : ∀ i x, u.dg 4 i x = Stage.lineDigit L (c + i) x
  hinj : ∀ i < u.n, ∀ x < Q, ∀ y < Q, dig (c + i) x = dig (c + i) y → x = y
  hρ : u.ρ = stageDelta / (2 * M * 2 ^ u.W)
  hRd : 2 * q ≤ Rd

/-- The layout of the two-label stage: the same options and line at positions `2`, `3`, the
secondary label point `sd σ` at position `4`, and a trivial position `5`. -/
structure TwoLabelOptLayout (p P M : ℕ) (d : ℕ → ℤ × ℤ) (c Q L : ℕ) (dig : ℕ → ℕ → ℕ)
    (sd : ℕ → ℕ) (q Rd : ℕ) [Fact q.Prime] (lam : ZMod q) (k R : ℕ) (A : ℕ → ℕ) (u : Stage) :
    Prop where
  hP : u.P = P
  hM : u.M = M
  hT : u.T = 6
  hU : u.U₂ = 16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd
  hrad : u.rad = twoLineOptRad p P Rd Q L
  hdir : ∀ i, u.dir i = dirZ u.P d (c + i)
  hlab : ∀ i, u.labDig i = ptPack p (labelPt (((c + i : ℕ)) : ZMod p))
  hjL : u.jL = 0
  hjA : u.jA = 1
  hjS : u.jS = 4
  hsec : ∀ σ, u.secDig σ = sd σ
  hb2 : u.b 2 = R
  hb3 : u.b 3 = Q
  hb : ∀ kk, kk ≠ 2 → kk ≠ 3 → u.b kk = 1
  hdg2 : ∀ i x, u.dg 2 i x = optDigit q lam (A (i % k)) x
  hdg3 : ∀ i x, u.dg 3 i x = dig (c + i) x
  hinj : ∀ i < u.n, ∀ x < Q, ∀ y < Q, dig (c + i) x = dig (c + i) y → x = y
  hρ : u.ρ = stageDelta / (2 * M * 2 ^ u.W)
  hRd : 2 * q ≤ Rd

namespace Stage

/-- The packed lower part of a stage with six positions, from its digits. -/
lemma lower_eq_six' (s : Stage) (hT : s.T = 6) (rad : ℕ → ℕ) (hr : ∀ k < 6, rad k = s.rad k)
    (p Q : ℕ) (x : ZMod p) (pt : ZMod Q × ZMod Q) (other : ℕ → ℕ) (m : s.Mk)
    (hd : ∀ k < 6, s.digit m k = lowerDigits p Q x pt other k) :
    s.lower m = lowerOf rad 6 p Q x pt other := by
  unfold lower lowerOf
  refine Eq.trans (congrArg (pack s.rad (s.digit m)) hT) ?_
  simp [pack, Finset.prod_range_succ, hd, hr]

end Stage

lemma lineOth_double_lt_six {p P Rd Q L : ℕ} {u : Stage} (hT : u.T = 6)
    (hrad : u.rad = twoLineOptRad p P Rd Q L) (hp : 0 < p) (hP : 0 < P) (hRd : 0 < Rd) (hQ : 0 < Q)
    (hL : 0 < L) (m : u.Mk) (k : ℕ) (_h2 : 2 ≤ k) (h6 : k < 6) :
    2 * Stage.lineOth u m k < twoLineOptRad p P Rd Q L k := by
  by_cases hm : u.Valid m
  · rw [Stage.lineOth_of_valid hm]
    have := u.digit_double_lt hm k (by rw [hT]; exact h6)
    rwa [hrad] at this
  · simp only [Stage.lineOth, hm, ite_false]
    have := twoLineOptRad_pos hp hP hRd hQ hL k
    omega

namespace TwoLineOptLayout

variable {p P M : ℕ} {d : ℕ → ℤ × ℤ} {c Q L : ℕ} {dig : ℕ → ℕ → ℕ} {q Rd : ℕ} [Fact q.Prime]
  {lam : ZMod q} {k R : ℕ} {A : ℕ → ℕ} {u : Stage}

lemma digit0 (h : TwoLineOptLayout p P M d c Q L dig q Rd lam k R A u) (m : u.Mk) :
    u.digit m 0 = ptPack p (labelPt (((c + m.1.1 : ℕ)) : ZMod p)) := by
  have := u.digit_jL m
  rw [h.hjL] at this
  rw [this, h.hlab]

lemma digit1 (h : TwoLineOptLayout p P M d c Q L dig q Rd lam k R A u) (m : u.Mk) :
    u.digit m 1 = ptPack u.P (u.pt m) := by
  have := u.digit_jA m
  rwa [h.hjA] at this

lemma digit5 (h : TwoLineOptLayout p P M d c Q L dig q Rd lam k R A u) (m : u.Mk) :
    u.digit m 5 = 0 := by
  have := u.digit_jS m
  rw [h.hjS] at this
  rw [this, h.hsec]

lemma digit2 (h : TwoLineOptLayout p P M d c Q L dig q Rd lam k R A u) (m : u.Mk) :
    u.digit m 2 = optDigit q lam (A (m.1.1 % k)) (m.2.2.2.2 ⟨2, by rw [h.hT]; omega⟩) := by
  rw [u.digit_other m (by rw [h.hT]; omega) (by rw [h.hjL]; omega) (by rw [h.hjA]; omega)
    (by rw [h.hjS]; omega), h.hdg2]

lemma digit3 (h : TwoLineOptLayout p P M d c Q L dig q Rd lam k R A u) (m : u.Mk) :
    u.digit m 3 = dig (c + m.1.1) (m.2.2.2.2 ⟨3, by rw [h.hT]; omega⟩) := by
  rw [u.digit_other m (by rw [h.hT]; omega) (by rw [h.hjL]; omega) (by rw [h.hjA]; omega)
    (by rw [h.hjS]; omega), h.hdg3]

lemma digit4 (h : TwoLineOptLayout p P M d c Q L dig q Rd lam k R A u) (m : u.Mk) :
    u.digit m 4 = Stage.lineDigit L (c + m.1.1) (m.2.2.2.2 ⟨4, by rw [h.hT]; omega⟩) := by
  rw [u.digit_other m (by rw [h.hT]; omega) (by rw [h.hjL]; omega) (by rw [h.hjA]; omega)
    (by rw [h.hjS]; omega), h.hdg4]

lemma choice2_lt (h : TwoLineOptLayout p P M d c Q L dig q Rd lam k R A u) {m : u.Mk}
    (hm : u.Valid m) : m.2.2.2.2 ⟨2, by rw [h.hT]; omega⟩ < R := by
  have := Stage.choice_lt hm ⟨2, by rw [h.hT]; omega⟩
  rwa [h.hb2] at this

lemma choice3_lt (h : TwoLineOptLayout p P M d c Q L dig q Rd lam k R A u) {m : u.Mk}
    (hm : u.Valid m) : m.2.2.2.2 ⟨3, by rw [h.hT]; omega⟩ < Q := by
  have := Stage.choice_lt hm ⟨3, by rw [h.hT]; omega⟩
  rwa [h.hb3] at this

lemma choice4_lt (h : TwoLineOptLayout p P M d c Q L dig q Rd lam k R A u) {m : u.Mk}
    (hm : u.Valid m) : m.2.2.2.2 ⟨4, by rw [h.hT]; omega⟩ < L := by
  have := Stage.choice_lt hm ⟨4, by rw [h.hT]; omega⟩
  rwa [h.hb4] at this

lemma mk_eq [Fact L.Prime] (h : TwoLineOptLayout p P M d c Q L dig q Rd lam k R A u) (hlam : lam ≠ 0)
    (hk : 0 < k) (hAc : ∀ r < k, 0 < A r ∧ A r < q) (hRq : R ≤ q) {a a' : ℕ} {m m' : u.Mk}
    (ha : a < u.W) (ha' : a' < u.W) (hm : m ∈ u.marks a) (hm' : m' ∈ u.marks a')
    (h1 : m.1.1 = m'.1.1) (h2 : m.1.2.2.val = m'.1.2.2.val) (h3 : m.2.1 = m'.2.1)
    (h4 : m.2.2.1 = m'.2.2.1) (h5 : m.2.2.2.1 = m'.2.2.2.1) (h6 : u.digit m 2 = u.digit m' 2)
    (h7 : u.digit m 3 = u.digit m' 3) (h8 : u.digit m 4 = u.digit m' 4) : m = m' := by
  have : NeZero L := ⟨(Fact.out : L.Prime).ne_zero⟩
  have q0 := u.mem_marks.1 hm
  have q0' := u.mem_marks.1 hm'
  have hσ : m.1.2.1 = m'.1.2.1 := by
    have := q0.2.1; have := q0'.2.1; rw [h.hS] at *; omega
  have hc2 : m.2.2.2.2 ⟨2, by rw [h.hT]; omega⟩ = m'.2.2.2.2 ⟨2, by rw [h.hT]; omega⟩ := by
    rw [h.digit2, h.digit2, ← h1] at h6
    have hA := hAc _ (Nat.mod_lt m.1.1 hk)
    have hx := h.choice2_lt ⟨a, ha, hm⟩
    have hx' := h.choice2_lt ⟨a', ha', hm'⟩
    exact Stage.optDigit_inj hlam hA.1 hA.2 (by omega) (by omega) h6
  have hc3 : m.2.2.2.2 ⟨3, by rw [h.hT]; omega⟩ = m'.2.2.2.2 ⟨3, by rw [h.hT]; omega⟩ := by
    rw [h.digit3, h.digit3, ← h1] at h7
    exact h.hinj _ q0.1 _ (h.choice3_lt ⟨a, ha, hm⟩) _ (h.choice3_lt ⟨a', ha', hm'⟩) h7
  have hc4 : m.2.2.2.2 ⟨4, by rw [h.hT]; omega⟩ = m'.2.2.2.2 ⟨4, by rw [h.hT]; omega⟩ := by
    rw [h.digit4, h.digit4, ← h1] at h8
    exact Stage.lineDigit_inj (h.choice4_lt ⟨a, ha, hm⟩) (h.choice4_lt ⟨a', ha', hm'⟩) h8
  exact Stage.mk_ext_triple 2 3 4 (fun kk e1 e2 e3 => h.hb kk e1 e2 e3) hm hm' h1 hσ h2 h3 h4 h5
    (fun _ => hc2) (fun _ => hc3) (fun _ => hc4)

lemma lower_eq (h : TwoLineOptLayout p P M d c Q L dig q Rd lam k R A u) (m : u.Mk) :
    u.lower m = lowerOf (twoLineOptRad p P Rd Q L) 6 p u.P (((c + m.1.1 : ℕ)) : ZMod p) (u.pt m)
      (u.digit m) := by
  refine u.lower_eq_six' h.hT _ (fun kk _ => by rw [h.hrad]) p u.P _ _ _ m fun kk hkk => ?_
  interval_cases kk
  · simpa [lowerDigits] using h.digit0 m
  · simpa [lowerDigits] using h.digit1 m
  all_goals simp [lowerDigits]

/-- The older stage of the boundary. -/
lemma older [Fact L.Prime] (h : TwoLineOptLayout p P M d c Q L dig q Rd lam k R A u) (hlam : lam ≠ 0)
    (hk : 0 < k) (hAc : ∀ r < k, 0 < A r ∧ A r < q) (hRq : R ≤ q) (hp : 0 < p) (hP : 0 < P)
    (hQ : 0 < Q) (hL : 0 < L) :
    OlderStage p P M d c (twoLineOptRad p P Rd Q L) 6 u (Stage.lineOth u) where
  hP := h.hP
  hM := h.hM
  hS := h.hS
  hdir := h.hdir
  hρ := h.hρ
  hrad0 := by simp [twoLineOptRad, simpleRad]
  hrad1 := by simp [twoLineOptRad, simpleRad]
  hT := by norm_num
  hoth μ kk h2 h6 := lineOth_double_lt_six h.hT h.hrad hp hP (by have := h.hRd; have := (Fact.out : q.Prime).pos; omega) hQ hL μ kk h2 h6
  hlower μ hμ := by
    rw [h.lower_eq μ, Stage.lineOth_of_valid hμ]
  hmk a a' μ μ' ha ha' hμ hμ' h1 h2 h3 h4 h5 h6 := by
    refine h.mk_eq hlam hk hAc hRq ha ha' hμ hμ' h1 h2 h3 h4 h5 ?_ ?_ ?_
    · have := h6 2 le_rfl (by norm_num)
      rwa [Stage.lineOth_of_valid ⟨a, ha, hμ⟩, Stage.lineOth_of_valid ⟨a', ha', hμ'⟩] at this
    · have := h6 3 (by norm_num) (by norm_num)
      rwa [Stage.lineOth_of_valid ⟨a, ha, hμ⟩, Stage.lineOth_of_valid ⟨a', ha', hμ'⟩] at this
    · have := h6 4 (by norm_num) (by norm_num)
      rwa [Stage.lineOth_of_valid ⟨a, ha, hμ⟩, Stage.lineOth_of_valid ⟨a', ha', hμ'⟩] at this

end TwoLineOptLayout

namespace TwoLabelOptLayout

variable {p P M : ℕ} {d : ℕ → ℤ × ℤ} {c Q L : ℕ} {dig : ℕ → ℕ → ℕ} {sd : ℕ → ℕ} {q Rd : ℕ}
  [Fact q.Prime] {lam : ZMod q} {k R : ℕ} {A : ℕ → ℕ} {u : Stage}

lemma digit0 (h : TwoLabelOptLayout p P M d c Q L dig sd q Rd lam k R A u) (m : u.Mk) :
    u.digit m 0 = ptPack p (labelPt (((c + m.1.1 : ℕ)) : ZMod p)) := by
  have := u.digit_jL m
  rw [h.hjL] at this
  rw [this, h.hlab]

lemma digit1 (h : TwoLabelOptLayout p P M d c Q L dig sd q Rd lam k R A u) (m : u.Mk) :
    u.digit m 1 = ptPack u.P (u.pt m) := by
  have := u.digit_jA m
  rwa [h.hjA] at this

lemma digit2 (h : TwoLabelOptLayout p P M d c Q L dig sd q Rd lam k R A u) (m : u.Mk) :
    u.digit m 2 = optDigit q lam (A (m.1.1 % k)) (m.2.2.2.2 ⟨2, by rw [h.hT]; omega⟩) := by
  rw [u.digit_other m (by rw [h.hT]; omega) (by rw [h.hjL]; omega) (by rw [h.hjA]; omega)
    (by rw [h.hjS]; omega), h.hdg2]

lemma digit3 (h : TwoLabelOptLayout p P M d c Q L dig sd q Rd lam k R A u) (m : u.Mk) :
    u.digit m 3 = dig (c + m.1.1) (m.2.2.2.2 ⟨3, by rw [h.hT]; omega⟩) := by
  rw [u.digit_other m (by rw [h.hT]; omega) (by rw [h.hjL]; omega) (by rw [h.hjA]; omega)
    (by rw [h.hjS]; omega), h.hdg3]

lemma digit4 (h : TwoLabelOptLayout p P M d c Q L dig sd q Rd lam k R A u) (m : u.Mk) :
    u.digit m 4 = sd m.1.2.1 := by
  have := u.digit_jS m
  rw [h.hjS] at this
  rw [this, h.hsec]

lemma digit5 (h : TwoLabelOptLayout p P M d c Q L dig sd q Rd lam k R A u) {m : u.Mk}
    (hm : u.Valid m) : u.digit m 5 = 0 := by
  have := u.digit_double_lt hm 5 (by rw [h.hT]; omega)
  rw [h.hrad] at this
  have e : twoLineOptRad p P Rd Q L 5 = 1 := by simp [twoLineOptRad]
  omega

lemma choice2_lt (h : TwoLabelOptLayout p P M d c Q L dig sd q Rd lam k R A u) {m : u.Mk}
    (hm : u.Valid m) : m.2.2.2.2 ⟨2, by rw [h.hT]; omega⟩ < R := by
  have := Stage.choice_lt hm ⟨2, by rw [h.hT]; omega⟩
  rwa [h.hb2] at this

lemma choice3_lt (h : TwoLabelOptLayout p P M d c Q L dig sd q Rd lam k R A u) {m : u.Mk}
    (hm : u.Valid m) : m.2.2.2.2 ⟨3, by rw [h.hT]; omega⟩ < Q := by
  have := Stage.choice_lt hm ⟨3, by rw [h.hT]; omega⟩
  rwa [h.hb3] at this

lemma mk_eq (h : TwoLabelOptLayout p P M d c Q L dig sd q Rd lam k R A u) (hlam : lam ≠ 0)
    (hk : 0 < k) (hAc : ∀ r < k, 0 < A r ∧ A r < q) (hRq : R ≤ q) {a a' : ℕ} {m m' : u.Mk}
    (ha : a < u.W) (ha' : a' < u.W) (hm : m ∈ u.marks a) (hm' : m' ∈ u.marks a')
    (h1 : m.1.1 = m'.1.1) (hσ : m.1.2.1 = m'.1.2.1) (h2 : m.1.2.2.val = m'.1.2.2.val)
    (h3 : m.2.1 = m'.2.1) (h4 : m.2.2.1 = m'.2.2.1) (h5 : m.2.2.2.1 = m'.2.2.2.1)
    (h6 : u.digit m 2 = u.digit m' 2) (h7 : u.digit m 3 = u.digit m' 3) : m = m' := by
  have q0 := u.mem_marks.1 hm
  have hc2 : m.2.2.2.2 ⟨2, by rw [h.hT]; omega⟩ = m'.2.2.2.2 ⟨2, by rw [h.hT]; omega⟩ := by
    rw [h.digit2, h.digit2, ← h1] at h6
    have hA := hAc _ (Nat.mod_lt m.1.1 hk)
    have hx := h.choice2_lt ⟨a, ha, hm⟩
    have hx' := h.choice2_lt ⟨a', ha', hm'⟩
    exact Stage.optDigit_inj hlam hA.1 hA.2 (by omega) (by omega) h6
  have hc3 : m.2.2.2.2 ⟨3, by rw [h.hT]; omega⟩ = m'.2.2.2.2 ⟨3, by rw [h.hT]; omega⟩ := by
    rw [h.digit3, h.digit3, ← h1] at h7
    exact h.hinj _ q0.1 _ (h.choice3_lt ⟨a, ha, hm⟩) _ (h.choice3_lt ⟨a', ha', hm'⟩) h7
  exact Stage.mk_ext_triple 2 3 3 (fun kk e1 e2 _ => h.hb kk e1 e2) hm hm' h1 hσ h2 h3 h4 h5
    (fun _ => hc2) (fun _ => hc3) (fun _ => hc3)

lemma lower_eq (h : TwoLabelOptLayout p P M d c Q L dig sd q Rd lam k R A u) (m : u.Mk) :
    u.lower m = lowerOf (twoLineOptRad p P Rd Q L) 6 p u.P (((c + m.1.1 : ℕ)) : ZMod p) (u.pt m)
      (u.digit m) := by
  refine u.lower_eq_six' h.hT _ (fun kk _ => by rw [h.hrad]) p u.P _ _ _ m fun kk hkk => ?_
  interval_cases kk
  · simpa [lowerDigits] using h.digit0 m
  · simpa [lowerDigits] using h.digit1 m
  all_goals simp [lowerDigits]

/-- The younger stage of the boundary. `hsdinj`: the secondary label is read in position `4`. -/
lemma younger (h : TwoLabelOptLayout p P M d c Q L dig sd q Rd lam k R A u) (hlam : lam ≠ 0)
    (hk : 0 < k) (hAc : ∀ r < k, 0 < A r ∧ A r < q) (hRq : R ≤ q) (hp : 0 < p) (hP : 0 < P)
    (hQ : 0 < Q) (hL : 0 < L) {U : ℕ} (hU : u.U₂ = U)
    (hsdinj : ∀ i < u.S, ∀ j < u.S, sd i = sd j → i = j) :
    YoungerStage p P M d c 1 U (twoLineOptRad p P Rd Q L) 6 u (fun _ => 0) (Stage.lineOth u) where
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
    rw [← hU, h.hU, prod_twoLineOptRad]
  hoth ν kk h2 h6 := lineOth_double_lt_six h.hT h.hrad hp hP (by have := h.hRd; have := (Fact.out : q.Prime).pos; omega) hQ hL ν kk h2 h6
  hval ν hν := by
    rw [Stage.val_eq_newVal u c ν, h.lower_eq ν, Stage.lineOth_of_valid hν, hU]
  hmk a a' ν ν' ha ha' hν hν' h1 h2 h3 h4 h5 _ h6 := by
    have h4' := h6 4 (by norm_num) (by norm_num)
    have h3' := h6 3 (by norm_num) (by norm_num)
    have h2' := h6 2 le_rfl (by norm_num)
    rw [Stage.lineOth_of_valid ⟨a, ha, hν⟩, Stage.lineOth_of_valid ⟨a', ha', hν'⟩] at h4' h3' h2'
    rw [h.digit4, h.digit4] at h4'
    have hσ : ν.1.2.1 = ν'.1.2.1 :=
      hsdinj _ (u.mem_marks.1 hν).2.1 _ (u.mem_marks.1 hν').2.1 h4'
    exact h.mk_eq hlam hk hAc hRq ha ha' hν hν' h1 hσ h2 h3 h4 h5 h2' h3'

end TwoLabelOptLayout


open scoped Classical in
/-- **Injectivity on the retained pairs of the first boundary of the stage with two labels.**
`s` has the layout `TwoLineLayout` (labels `c + i`), `t` the layout `TwoLabelLayout` (principal
labels `c' + j` of the other class, secondary labels `cs + σ` of `𝔽_L²`); `hd` decodes the line of
the old plane for two different labels, `hsl` says that the sum of two different secondary labels
is never the slope of an older label. The younger steps are primes in `(X1, 4 X1]` and
`X1 · 128 p P Q L ≤ 2^{h+W}`. -/
theorem crs_inj_two_label_opt (s t : Stage) (p c c' Q L cs q Rd k R : ℕ) [Fact p.Prime] [Fact s.P.Prime]
    [Fact Q.Prime] [Fact L.Prime] [Fact q.Prime] (hp3 : 3 ≤ p) (d : ℕ → ℤ × ℤ) (dig : ℕ → ℕ → ℕ)
    (sd : ℕ → ℕ) (lam : ZMod q) (hlam : lam ≠ 0) (hk : 0 < k) (Aa Ab : ℕ → ℕ)
    (hAc : ∀ r < k, 0 < Aa r ∧ Aa r < q) (hAc' : ∀ r < k, 0 < Ab r ∧ Ab r < q) (hRq : R ≤ q)
    (hAco : ∀ r < k, ∀ r' < k, Nat.Coprime (Aa r) (Ab r'))
    (hAaR : ∀ r < k, R ≤ Aa r) (hAbR : ∀ r < k, R ≤ Ab r)
    (hAq : ∀ r < k, ∀ r' < k, (Aa r + Ab r') * R < q)
    (hs : TwoLineOptLayout p s.P s.M d c Q L dig q Rd lam k R Aa s)
    (ht : TwoLabelOptLayout p s.P s.M d c' Q L dig sd q Rd lam k R Ab t)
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
    (D X1 : ℕ) (hDD : 64 * s.U₂ ≤ D * D) (hX1 : X1 * D ≤ 2 ^ (s.h + s.W)) (hgap : 4 * Xs < X1)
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
  have hqpos := (Fact.out : q.Prime).pos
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
      (∀ k, 2 ≤ k → k < 6 → Stage.lineOth s μ k + Stage.lineOth t ν k =
        Stage.lineOth s μ' k + Stage.lineOth t ν' k) →
      ∀ k, 2 ≤ k → k < 6 → Stage.lineOth s μ k = Stage.lineOth s μ' k ∧
        Stage.lineOth t ν k = Stage.lineOth t ν' k := by
    intro μ μ' ν ν' hμ hμ' hν hν' e1 e2 hsum' kk h2 h5
    have h2s := hsum' 2 le_rfl (by norm_num)
    have h3 := hsum' 3 (by norm_num) (by norm_num)
    have h4 := hsum' 4 (by norm_num) (by norm_num)
    simp only [Stage.lineOth_of_valid hμ, Stage.lineOth_of_valid hμ', Stage.lineOth_of_valid hν,
      Stage.lineOth_of_valid hν'] at h2s h3 h4 ⊢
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
    rw [hs.digit2, hs.digit2, ht.digit2, ht.digit2] at h2s
    rw [hs.digit4, ht.digit4, hs.digit4, ht.digit4, hsd, hsd] at h4
    rw [← e1, ← e2] at h3 h2s
    rw [← e1] at h4
    have hne : c + μ.1.1 ≠ c' + ν.1.1 := fun e =>
      Set.disjoint_left.1 hdisj (show c + μ.1.1 ∈ Set.Ico c (c + s.n) from ⟨by omega, by omega⟩)
        (show c + μ.1.1 ∈ Set.Ico c' (c' + s.n) from ⟨by omega, by omega⟩)
    obtain ⟨q1, q2⟩ := hd _ (by omega) _ (by omega) hne _ (hs.choice3_lt hμ) _
      (ht.choice3_lt hν) _ (hs.choice3_lt hμ') _ (ht.choice3_lt hν') h3
    have hmk := Nat.mod_lt μ.1.1 hk
    have hnk := Nat.mod_lt ν.1.1 hk
    obtain ⟨o1, o2⟩ := option_pair_decode_coprime q hlam (hAco _ hmk _ hnk) (hAaR _ hmk)
      (hAbR _ hnk) (hAq _ hmk _ hnk) (hs.choice2_lt hμ) (hs.choice2_lt hμ') (ht.choice2_lt hν)
      (ht.choice2_lt hν') h2s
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
    have hkk : kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 := by omega
    rcases hkk with rfl | rfl | rfl | rfl
    · rw [hs.digit2, hs.digit2, ht.digit2, ht.digit2, ← e1, ← e2, o1, o2]
      exact ⟨rfl, rfl⟩
    · rw [hs.digit3, hs.digit3, ht.digit3, ht.digit3, ← e1, ← e2, q1, q2]
      exact ⟨rfl, rfl⟩
    · rw [hs.digit4, ht.digit4, hs.digit4, ht.digit4, ← e1, hxx, hσσ]
      exact ⟨rfl, rfl⟩
    · rw [hs.digit5, hs.digit5, ht.digit5 hν, ht.digit5 hν']
      exact ⟨rfl, rfl⟩
  refine Stage.crs_inj_prime s t p c c' hp3 d (twoLineOptRad p s.P Rd Q L) 6 (Stage.lineOth s)
    (Stage.lineOth t) (hs.older hlam hk hAc hRq hppos hPpos hQpos hLpos)
    (ht.younger hlam hk hAc' hRq hppos hPpos hQpos hLpos hU.symm hsdinj) hdec hW hn hcp hcp' hdisj hdet
    Xs hXs D X1 hDD ?_ hX1 hgap hst hst' hsh hsh' hXt m wordE idxE levE τ hlev hidx
    hdist hcomp hτr hτsep hoffs hofft hc hc' hsum
  have := t.hAq_ge
  rwa [hh, ← hU] at this


end CillerueloQuasiSidon
