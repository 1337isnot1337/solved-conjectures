import Conjectures.CillerueloQuasiSidon.StageInsertion
import Mathlib.Tactic

/-!
# Ordinary boundaries between stages that both carry a line position

`LineLayout p P M d c L u`: the stage `u` has the layout of `Stage.addLine`: four lower positions
(label point, active plane, secondary label of radix `1`, and the line point `(x, (c + i) x)`,
`x < L`, of the line of slope the global label `c + i`, packed in radix `(2L)^2`). Such a stage is
an older stage (`LineLayout.older`) and a younger stage (`LineLayout.younger`) of a change of stage
with `T = 4` common lower positions, and the further digits `digit μ 2`, `digit μ 3` of the two
sides are decoded by `lineDigit_add_decode`, because the labels of the two stages are in disjoint
classes (different slopes). `Stage.crs_inj_lines` is the injectivity on `Stage.Crs`.
-/

open Finset

namespace CillerueloQuasiSidon

/-- The radices of the layout with a line position. -/
def lineRad (p P L : ℕ) (k : ℕ) : ℕ := if k = 3 then 4 * L ^ 2 else simpleRad p P k

/-- The lower layout of a stage with a fourth position of size `(2L)^2` with `L` choices, the digit
of choice `x` for the global label `l` being `dig l x`. -/
structure ExtraLayout (p P M : ℕ) (d : ℕ → ℤ × ℤ) (c L : ℕ) (dig : ℕ → ℕ → ℕ) (u : Stage) :
    Prop where
  hP : u.P = P
  hM : u.M = M
  hS : u.S = 1
  hT : u.T = 4
  hU : u.U₂ = 16 * p ^ 2 * P ^ 2 * (4 * L ^ 2)
  hrad : u.rad = lineRad p P L
  hdir : ∀ i, u.dir i = dirZ u.P d (c + i)
  hlab : ∀ i, u.labDig i = ptPack p (labelPt (((c + i : ℕ)) : ZMod p))
  hjL : u.jL = 0
  hjA : u.jA = 1
  hjS : u.jS = 2
  hsec : ∀ i, u.secDig i = 0
  hb : ∀ k, u.b k = if k = 3 then L else 1
  hdg : ∀ k i c', u.dg k i c' = dig (c + i) c'
  hsmall : ∀ l x, 2 * dig l x < 4 * L ^ 2
  hinj : ∀ i < u.n, ∀ x < L, ∀ y < L, dig (c + i) x = dig (c + i) y → x = y
  hρ : u.ρ = stageDelta / (2 * M * 2 ^ u.W)

/-- The lower layout of a stage with a line position: the digits of `Stage.lineDigit`. -/
abbrev LineLayout (p P M : ℕ) (d : ℕ → ℤ × ℤ) (c L : ℕ) (u : Stage) : Prop :=
  ExtraLayout p P M d c L (Stage.lineDigit L) u

namespace Stage

section

variable {p P M : ℕ} {d : ℕ → ℤ × ℤ} {c L : ℕ} {dig : ℕ → ℕ → ℕ} {u : Stage}

lemma LineLayout_digit3 (h : ExtraLayout p P M d c L dig u) (m : u.Mk) :
    u.digit m 3 = dig (c + m.1.1) (m.2.2.2.2 ⟨3, by rw [h.hT]; omega⟩) := by
  have h3 : 3 < u.T := by rw [h.hT]; omega
  rw [u.digit_other m h3 (by rw [h.hjL]; omega) (by rw [h.hjA]; omega) (by rw [h.hjS]; omega),
    h.hdg]

lemma LineLayout_digit_lt (h : ExtraLayout p P M d c L dig u) {m : u.Mk} (hm : u.Valid m) :
    m.2.2.2.2 ⟨3, by rw [h.hT]; omega⟩ < L := by
  obtain ⟨a, -, hm⟩ := hm
  have := (u.mem_marks.1 hm).2.2.2.2.2 ⟨3, by rw [h.hT]; omega⟩
  simpa [h.hb] using this

lemma LineLayout_lower (h : ExtraLayout p P M d c L dig u) (m : u.Mk) :
    u.lower m = lowerOf (lineRad p P L) 4 p u.P (((c + m.1.1 : ℕ)) : ZMod p) (u.pt m)
      (u.digit m) := by
  have h0 : u.digit m 0 = ptPack p (labelPt (((c + m.1.1 : ℕ)) : ZMod p)) := by
    have := u.digit_jL m; rw [h.hjL] at this; rw [this, h.hlab]
  have h1 : u.digit m 1 = ptPack u.P (u.pt m) := by
    have := u.digit_jA m; rwa [h.hjA] at this
  unfold lower lowerOf
  rw [h.hrad]
  refine Eq.trans (congrArg (pack (lineRad p P L) (u.digit m)) h.hT) ?_
  simp [pack, lowerDigits, h0, h1]

lemma LineLayout_hoth (h : ExtraLayout p P M d c L dig u) {m : u.Mk} (hm : u.Valid m) (k : ℕ)
    (h4 : k < 4) : 2 * u.digit m k < lineRad p P L k := by
  have hd := u.digit_double_lt hm k (by rw [h.hT]; exact h4)
  rwa [h.hrad] at hd

open scoped Classical in
/-- The further digits of a line stage: those of the positions `2` and `3` of a valid mark. -/
noncomputable def lineOth (u : Stage) (m : u.Mk) : ℕ → ℕ := if u.Valid m then u.digit m else 0

lemma lineOth_of_valid {u : Stage} {m : u.Mk} (hm : u.Valid m) : lineOth u m = u.digit m := by
  simp [lineOth, hm]

lemma lineOth_double_lt [Fact p.Prime] [Fact P.Prime] [Fact L.Prime] (h : ExtraLayout p P M d c L dig u) (m : u.Mk) (k : ℕ) (_h2 : 2 ≤ k)
    (h4 : k < 4) : 2 * lineOth u m k < lineRad p P L k := by
  by_cases hm : u.Valid m
  · rw [lineOth_of_valid hm]
    exact LineLayout_hoth h hm k h4
  · simp only [lineOth, hm, ite_false]
    have : 0 < lineRad p P L k := by
      unfold lineRad simpleRad
      have hp : 0 < p := (Fact.out : p.Prime).pos
      have hP : 0 < P := (Fact.out : P.Prime).pos
      have hL : 0 < L := (Fact.out : L.Prime).pos
      split_ifs <;> positivity
    omega

lemma LineLayout_mk (h : ExtraLayout p P M d c L dig u) {a a' : ℕ} {m m' : u.Mk}
    (hm : m ∈ u.marks a) (hm' : m' ∈ u.marks a') (h1 : m.1.1 = m'.1.1)
    (h2 : m.1.2.2.val = m'.1.2.2.val) (h3 : m.2.1 = m'.2.1) (h4 : m.2.2.1 = m'.2.2.1)
    (h5 : m.2.2.2.1 = m'.2.2.2.1) (h6 : u.digit m 3 = u.digit m' 3) : m = m' := by
  have hT3 : 3 < u.T := by rw [h.hT]; omega
  have q := u.mem_marks.1 hm
  have q' := u.mem_marks.1 hm'
  have hσ : m.1.2.1 = m'.1.2.1 := by
    have := q.2.1; have := q'.2.1; rw [h.hS] at *; omega
  have hch : m.2.2.2.2 = m'.2.2.2.2 := by
    funext k
    have e1 := q.2.2.2.2.2 k
    have e2 := q'.2.2.2.2.2 k
    rw [h.hb] at e1 e2
    by_cases hk : k.val = 3
    · have ek : k = ⟨3, hT3⟩ := Fin.ext hk
      rw [ek]
      rw [ek] at e1 e2
      simp only [ite_true] at e1 e2
      refine h.hinj _ q.1 _ e1 _ e2 ?_
      have e3 := LineLayout_digit3 h m
      have e4 := LineLayout_digit3 h m'
      rw [← h1] at e4
      rw [← e3, ← e4]
      exact h6
    · simp only [hk, ite_false] at e1 e2
      omega
  exact Prod.ext (Prod.ext h1 (Prod.ext hσ (Fin.ext h2))) (Prod.ext h3 (Prod.ext h4
    (Prod.ext h5 hch)))

lemma LineLayout_digit2 (h : ExtraLayout p P M d c L dig u) (m : u.Mk) : u.digit m 2 = 0 := by
  have := u.digit_jS m
  rw [h.hjS] at this
  rw [this, h.hsec]

/-- A line stage as the older stage of a change of stage. -/
lemma _root_.CillerueloQuasiSidon.ExtraLayout.older [Fact p.Prime] [Fact P.Prime] [Fact L.Prime] (h : ExtraLayout p P M d c L dig u) :
    OlderStage p P M d c (lineRad p P L) 4 u (lineOth u) where
  hP := h.hP
  hM := h.hM
  hS := h.hS
  hdir := h.hdir
  hρ := h.hρ
  hrad0 := by simp [lineRad, simpleRad]
  hrad1 := by simp [lineRad, simpleRad]
  hT := by norm_num
  hoth μ k h2 h4 := lineOth_double_lt h μ k h2 h4
  hlower μ hμ := by
    rw [LineLayout_lower h μ, lineOth_of_valid hμ]
  hmk a a' μ μ' ha ha' hμ hμ' h1 h2 h3 h4 h5 h6 := by
    refine LineLayout_mk h hμ hμ' h1 h2 h3 h4 h5 ?_
    have := h6 3 (by norm_num) (by norm_num)
    rwa [lineOth_of_valid ⟨a, ha, hμ⟩, lineOth_of_valid ⟨a', ha', hμ'⟩] at this

/-- A line stage as the younger stage of an ordinary boundary (`F₂ = 1`, no inserted digit). -/
lemma _root_.CillerueloQuasiSidon.ExtraLayout.younger [Fact p.Prime] [Fact P.Prime] [Fact L.Prime] {U : ℕ} (h : ExtraLayout p P M d c L dig u)
    (hU : u.U₂ = U) :
    YoungerStage p P M d c 1 U (lineRad p P L) 4 u (fun _ => 0) (lineOth u) where
  hP := h.hP
  hM := h.hM
  hsec _ _ hν hν' _ _ := Stage.sec_eq_of_one h.hS hν hν'
  hdir := h.hdir
  hρ := h.hρ
  hU := by
    rw [← hU, h.hU]
    simp [lineRad, simpleRad, Finset.prod_range_succ]
    left; ring
  hoth ν k h2 h4 := lineOth_double_lt h ν k h2 h4
  hval ν hν := by
    rw [val_eq_newVal u c ν, LineLayout_lower h ν, lineOth_of_valid hν, hU]
  hmk a a' ν ν' ha ha' hν hν' h1 h2 h3 h4 h5 _ h6 := by
    refine LineLayout_mk h hν hν' h1 h2 h3 h4 h5 ?_
    have := h6 3 (by norm_num) (by norm_num)
    rwa [lineOth_of_valid ⟨a, ha, hν⟩, lineOth_of_valid ⟨a', ha', hν'⟩] at this

/-- The line digit of a valid mark lies in the line set of its label and below `4 L²`. -/
lemma LineLayout_digit3_mem [Fact L.Prime] (h : LineLayout p P M d c L u) {m : u.Mk}
    (hm : u.Valid m) :
    (((u.digit m 3 : ℕ)) : ℤ) ∈ lineSet L ((c + m.1.1 : ℕ) : ZMod L) ∧ u.digit m 3 < 4 * L ^ 2 := by
  have : NeZero L := ⟨(Fact.out : L.Prime).ne_zero⟩
  have hc := LineLayout_digit_lt h hm
  rw [LineLayout_digit3 h m]
  refine ⟨?_, ?_⟩
  · refine Finset.mem_image.2 ⟨_, Finset.mem_range.2 hc, ?_⟩
    simp only [lineDigit, ptPack, ZMod.val_natCast_of_lt hc]
    push_cast
    ring
  · have := ptPack_double_lt (p := L) (((m.2.2.2.2 ⟨3, by rw [h.hT]; omega⟩ : ℕ) : ZMod L),
      ((c + m.1.1 : ℕ) : ZMod L) * ((m.2.2.2.2 ⟨3, by rw [h.hT]; omega⟩ : ℕ) : ZMod L))
    unfold lineDigit
    omega

/-- A line stage as the younger stage of an insertion boundary: factor `F₂ = 4 L²`, the line
digit inserted above the two lower positions. The same holds for any digits `dig`. -/
lemma _root_.CillerueloQuasiSidon.ExtraLayout.youngerIns [Fact L.Prime]
    (h : ExtraLayout p P M d c L dig u) {U : ℕ} (hU : U = 16 * p ^ 2 * P ^ 2) :
    YoungerStage p P M d c (4 * L ^ 2) U (simpleRad p P) 2 u (fun ν => u.digit ν 3)
      (fun _ _ => 0) where
  hP := h.hP
  hM := h.hM
  hsec _ _ hν hν' _ _ := Stage.sec_eq_of_one h.hS hν hν'
  hdir := h.hdir
  hρ := h.hρ
  hU := by
    rw [hU]
    simp [simpleRad, Finset.prod_range_succ]; ring
  hoth _ k h1 h2 := by omega
  hval ν _ := by
    have h3 : u.lower ν = lowerOf (simpleRad p P) 2 p u.P (((c + ν.1.1 : ℕ)) : ZMod p) (u.pt ν)
        (fun _ => 0) + U * u.digit ν 3 := by
      rw [LineLayout_lower h ν, hU]
      unfold lowerOf
      simp [pack, lowerDigits, LineLayout_digit2 h, lineRad, simpleRad, Finset.prod_range_succ]
      left; ring
    have eU : u.U₂ = U * (4 * L ^ 2) := by rw [h.hU, hU]
    unfold val newVal
    rw [h3, eU]
    simp only [markVal, Nat.add_sub_cancel_left]
    ring
  hmk a a' ν ν' _ _ hν hν' e1 e2 e3 e4 e5 e6 _ := LineLayout_mk h hν hν' e1 e2 e3 e4 e5 e6

/-- The further digits of two line stages on a change of stage are decoded by
`lineDigit_add_decode`: the slopes are different labels of disjoint classes. -/
lemma LineLayout_hdec [Fact p.Prime] [Fact P.Prime] [Fact L.Prime] {c' : ℕ} {s t : Stage}
    (hs : ExtraLayout p P M d c L dig s) (ht : ExtraLayout p P M d c' L dig t) (hn : t.n = s.n)
    (hcp : c + s.n ≤ p) (hcp' : c' + s.n ≤ p)
    (hd : ∀ i < p, ∀ j < p, i ≠ j → ∀ x < L, ∀ y < L, ∀ x' < L, ∀ y' < L,
      dig i x + dig j y = dig i x' + dig j y' → x = x' ∧ y = y')
    (hdisj : Disjoint (Set.Ico c (c + s.n)) (Set.Ico c' (c' + s.n)))
    (μ μ' : s.Mk) (ν ν' : t.Mk) (hμ : s.Valid μ) (hμ' : s.Valid μ') (hν : t.Valid ν)
    (hν' : t.Valid ν') (e1 : μ.1.1 = μ'.1.1) (e2 : ν.1.1 = ν'.1.1)
    (hsum : ∀ k, 2 ≤ k → k < 4 → lineOth s μ k + lineOth t ν k = lineOth s μ' k + lineOth t ν' k) :
    ∀ k, 2 ≤ k → k < 4 → lineOth s μ k = lineOth s μ' k ∧ lineOth t ν k = lineOth t ν' k := by
  have h3 := hsum 3 (by norm_num) (by norm_num)
  rw [lineOth_of_valid hμ, lineOth_of_valid hμ', lineOth_of_valid hν, lineOth_of_valid hν',
    LineLayout_digit3 hs, LineLayout_digit3 hs, LineLayout_digit3 ht, LineLayout_digit3 ht] at h3
  have hi : μ.1.1 < s.n := by
    obtain ⟨a, -, hm⟩ := hμ; exact (s.mem_marks.1 hm).1
  have hj : ν.1.1 < s.n := by
    obtain ⟨a, -, hm⟩ := hν; exact hn ▸ (t.mem_marks.1 hm).1
  rw [← e1, ← e2] at h3
  have hne : c + μ.1.1 ≠ c' + ν.1.1 := fun e =>
    Set.disjoint_left.1 hdisj (show c + μ.1.1 ∈ Set.Ico c (c + s.n) from ⟨by omega, by omega⟩)
      (show c + μ.1.1 ∈ Set.Ico c' (c' + s.n) from ⟨by omega, by omega⟩)
  obtain ⟨q1, q2⟩ := hd _ (by omega) _ (by omega) hne _
    (LineLayout_digit_lt hs hμ) _ (LineLayout_digit_lt ht hν) _ (LineLayout_digit_lt hs hμ')
    _ (LineLayout_digit_lt ht hν') h3
  intro k hk2 hk4
  have hk : k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl
  · rw [lineOth_of_valid hμ, lineOth_of_valid hμ', lineOth_of_valid hν, lineOth_of_valid hν',
      LineLayout_digit2 hs, LineLayout_digit2 hs, LineLayout_digit2 ht, LineLayout_digit2 ht]
    exact ⟨rfl, rfl⟩
  · rw [lineOth_of_valid hμ, lineOth_of_valid hμ', lineOth_of_valid hν, lineOth_of_valid hν',
      LineLayout_digit3 hs, LineLayout_digit3 hs, LineLayout_digit3 ht, LineLayout_digit3 ht,
      ← e1, ← e2, q1, q2]
    exact ⟨rfl, rfl⟩

end

open scoped Classical in
/-- **Injectivity on the retained pairs of an ordinary boundary between two stages with a fourth
position.** Both stages are `ExtraLayout` stages with the same digits `dig`, which `hd` decodes for
two different global labels; the younger steps are primes in `(X1, 4 X1]` and
`X1 · 64 p P L ≤ 2^{h+W}`. -/
theorem crs_inj_extra (s t : Stage) (p c c' L : ℕ) [Fact p.Prime] [Fact s.P.Prime] [Fact L.Prime]
    (hp3 : 3 ≤ p) (d : ℕ → ℤ × ℤ)
    (dig : ℕ → ℕ → ℕ) (hs : ExtraLayout p s.P s.M d c L dig s)
    (ht : ExtraLayout p s.P s.M d c' L dig t)
    (hd : ∀ i < p, ∀ j < p, i ≠ j → ∀ x < L, ∀ y < L, ∀ x' < L, ∀ y' < L,
      dig i x + dig j y = dig i x' + dig j y' → x = x' ∧ y = y')
    (hW : t.W = s.W) (hn : t.n = s.n) (hh : t.h = s.h + s.W)
    (hcp : c + s.n ≤ p) (hcp' : c' + s.n ≤ p)
    (hdisj : Disjoint (Set.Ico c (c + s.n)) (Set.Ico c' (c' + s.n)))
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ s.P d i) (dirZ s.P d j) ≠ 0)
    (X1 : ℕ) (hX1 : X1 * (64 * p * s.P * L) ≤ 2 ^ (s.h + s.W)) (hgap : 4 * s.X0 < X1)
    (hst : ∀ i < s.n, 0 < s.step i ∧ s.step i ≤ 4 * s.X0)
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
      Near (((crd (s.dir i) (dirZ s.P d (c' + j)) (s.off i 0 (wordE k) (idxE k) z)).1.val : ℝ) / s.P -
        (((z.val : ℕ) : ℝ) + τ i j k) / s.M) s.ρ ∧
      Near (((crd (s.dir i) (dirZ s.P d (c' + j)) (s.off i 0 (wordE k) (idxE k) z)).2.val : ℝ) /
        s.P) s.ρ)
    (hofft : ∀ j < t.n, ∀ i < s.n, ∀ w x (z : Fin t.Z),
      Near (((crd (dirZ t.P d (c + i)) (t.dir j) (t.off j 0 w x z)).1.val : ℝ) / t.P) t.ρ ∧
      Near (((crd (dirZ t.P d (c + i)) (t.dir j) (t.off j 0 w x z)).2.val : ℝ) / t.P -
        ((z.val : ℕ) : ℝ) / t.M) t.ρ)
    {μ μ' : s.Mk} {ν ν' : t.Mk} (hc : Crs s t μ ν) (hc' : Crs s t μ' ν')
    (hsum : s.val μ + t.val ν = s.val μ' + t.val ν') : μ = μ' ∧ ν = ν' := by
  have hU : s.U₂ = t.U₂ := by rw [hs.hU, ht.hU]
  refine crs_inj_prime s t p c c' hp3 d (lineRad p s.P L) 4 (lineOth s) (lineOth t)
    hs.older (ht.younger hU.symm)
    (fun μ μ' ν ν' hμ hμ' hν hν' e1 e2 hsum => LineLayout_hdec hs ht hn
      hcp hcp' hd hdisj μ μ' ν ν' hμ hμ' hν hν' e1 e2 hsum)
    hW hn hcp hcp' hdisj hdet s.X0 le_rfl (64 * p * s.P * L) X1 ?_ ?_ hX1 hgap hst hst' hsh hsh' hXt
    m wordE idxE levE τ hlev hidx hdist hcomp hτr hτsep hoffs (fun j hj σ hσ => by
      obtain rfl : σ = 0 := by
        have := ht.hS
        omega
      exact hofft j hj) hc hc' hsum
  · rw [hs.hU]; apply le_of_eq; ring
  · have := t.hAq_ge
    rwa [hh, ← hU] at this


open scoped Classical in
/-- **Injectivity on the retained pairs of an ordinary boundary between two stages with a line
position.** Both stages are `LineLayout` stages; the younger steps are primes in `(X1, 4 X1]` and
`X1 · 64 p P L ≤ 2^{h+W}`. -/
theorem crs_inj_lines (s t : Stage) (p c c' L : ℕ) [Fact p.Prime] [Fact s.P.Prime] [Fact L.Prime]
    (hp3 : 3 ≤ p) (d : ℕ → ℤ × ℤ)
    (hs : LineLayout p s.P s.M d c L s) (ht : LineLayout p s.P s.M d c' L t)
    (hW : t.W = s.W) (hn : t.n = s.n) (hh : t.h = s.h + s.W)
    (hcp : c + s.n ≤ p) (hcp' : c' + s.n ≤ p) (hpL : p ≤ L)
    (hdisj : Disjoint (Set.Ico c (c + s.n)) (Set.Ico c' (c' + s.n)))
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ s.P d i) (dirZ s.P d j) ≠ 0)
    (X1 : ℕ) (hX1 : X1 * (64 * p * s.P * L) ≤ 2 ^ (s.h + s.W)) (hgap : 4 * s.X0 < X1)
    (hst : ∀ i < s.n, 0 < s.step i ∧ s.step i ≤ 4 * s.X0)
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
      Near (((crd (s.dir i) (dirZ s.P d (c' + j)) (s.off i 0 (wordE k) (idxE k) z)).1.val : ℝ) / s.P -
        (((z.val : ℕ) : ℝ) + τ i j k) / s.M) s.ρ ∧
      Near (((crd (s.dir i) (dirZ s.P d (c' + j)) (s.off i 0 (wordE k) (idxE k) z)).2.val : ℝ) /
        s.P) s.ρ)
    (hofft : ∀ j < t.n, ∀ i < s.n, ∀ w x (z : Fin t.Z),
      Near (((crd (dirZ t.P d (c + i)) (t.dir j) (t.off j 0 w x z)).1.val : ℝ) / t.P) t.ρ ∧
      Near (((crd (dirZ t.P d (c + i)) (t.dir j) (t.off j 0 w x z)).2.val : ℝ) / t.P -
        ((z.val : ℕ) : ℝ) / t.M) t.ρ)
    {μ μ' : s.Mk} {ν ν' : t.Mk} (hc : Crs s t μ ν) (hc' : Crs s t μ' ν')
    (hsum : s.val μ + t.val ν = s.val μ' + t.val ν') : μ = μ' ∧ ν = ν' := by
  exact crs_inj_extra s t p c c' L hp3 d (lineDigit L) hs ht
    (fun i hi j hj hij x hx y hy x' hx' y' hy' h => lineDigit_add_decode (by omega) (by omega)
      hij hx hy hx' hy' h) hW hn hh hcp hcp' hdisj hdet X1 hX1 hgap hst hst' hsh hsh' hXt
    m wordE idxE levE τ hlev hidx hdist hcomp hτr hτsep hoffs hofft hc hc' hsum

section addLine

variable (s : Stage) (hT : s.T = 3) (hL : s.jL = 0) (hA : s.jA = 1) (hS : s.jS = 2)
  (c : ℕ) (L : ℕ) [Fact L.Prime] (hnL : c + s.n ≤ L) (X0 : ℕ) (step : ℕ → ℕ)
  (shift : ℕ → ℕ → ℕ) (Cv : ℝ)
  (hCv : 0 < Cv) (hX0 : 0 < X0) (hX0le : X0 ≤ s.X0) (hXstep : ∀ i < s.n, X0 ≤ step i)
  (hcop : ∀ i < s.n, ∀ j < s.n, i ≠ j → Nat.Coprime (step i) (step j))
  (hU : s.U₂ * (4 * L ^ 2) ≤ 4 ^ s.h)
  (hup : ∀ i < s.n, ∀ w, ∀ x < X0,
    2 * (step i * x + shift i w) < 4 ^ s.h / (s.U₂ * (4 * L ^ 2)) + 1)
  (hvol_ge : (2 : ℝ) ^ s.h ≤ Cv * ((s.n : ℝ) * s.S * X0 * s.P * L))
  (hvol_le : (s.n : ℝ) * s.S * X0 * s.P * L ≤ Cv * 2 ^ s.h)

/-- The stage obtained by appending a line position has the layout `LineLayout`. -/
lemma addLine_lineLayout {p P M : ℕ} {d : ℕ → ℤ × ℤ}
    (h : LayoutCore p P M d c s) :
    LineLayout p P M d c L
      (s.addLine hT hL hA hS c L hnL X0 step shift Cv hCv hX0 hX0le hXstep hcop hU hup
        hvol_ge hvol_le) where
  hP := h.hP
  hM := h.hM
  hS := h.hS
  hT := rfl
  hU := by
    show s.U₂ * (4 * L ^ 2) = _
    rw [h.hU]
  hrad := by
    funext k
    show (if k = 3 then 4 * L ^ 2 else s.rad k) = lineRad p P L k
    rw [h.hrad]
    rfl
  hdir := h.hdir
  hlab := h.hlab
  hjL := h.hjL
  hjA := h.hjA
  hjS := h.hjS
  hsec := h.hsec
  hb := fun k => rfl
  hdg := fun k i c' => rfl
  hsmall := fun l x => by
    have : NeZero L := ⟨(Fact.out : L.Prime).ne_zero⟩
    exact ptPack_double_lt _
  hinj := fun i _ x hx y hy h => by
    have : NeZero L := ⟨(Fact.out : L.Prime).ne_zero⟩
    exact lineDigit_inj hx hy h
  hρ := h.hρ

end addLine

end Stage

end CillerueloQuasiSidon
