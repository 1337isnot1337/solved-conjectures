import Conjectures.CillerueloQuasiSidon.StagePlaneInsertionOpt
import Conjectures.CillerueloQuasiSidon.StageLines
import Mathlib.Tactic

/-!
# Ordinary boundaries between stages with a line position and an options position `2`

`OptLineLayout`: the lower layout of the `Stage.optify` of an `ExtraLayout` stage: five positions
(label, plane, options of radix `2 q`, line of radix `4 L²`, trivial secondary position). Such a
stage is an older stage (`OptLineLayout.older`) and a younger stage (`OptLineLayout.younger`) of an
ordinary boundary, and `crs_inj_extra_opt` is `crs_inj_extra` for it: the options of two stages
with coprime option steps and the line digits of two stages with disjoint label classes are
decoded from the sum.
-/

open Finset

namespace CillerueloQuasiSidon

/-- The radices of the stage with a line position and an options position `2`. -/
def lineOptRad (p P Rd L : ℕ) (k : ℕ) : ℕ :=
  if k = 2 then Rd else if k = 3 then 4 * L ^ 2 else if k = 4 then 1 else simpleRad p P k

lemma prod_lineOptRad (p P Rd L : ℕ) :
    ∏ k ∈ range 5, lineOptRad p P Rd L k = 16 * p ^ 2 * P ^ 2 * Rd * (4 * L ^ 2) := by
  simp [Finset.prod_range_succ, lineOptRad, simpleRad]
  ring_nf
  simp

/-- The lower layout of the `Stage.optify` of an `ExtraLayout` stage. -/
structure OptLineLayout (p P M : ℕ) (d : ℕ → ℤ × ℤ) (c L : ℕ) (dig : ℕ → ℕ → ℕ) (q Rd : ℕ)
    [Fact q.Prime] (lam : ZMod q) (k R : ℕ) (A : ℕ → ℕ) (u : Stage) : Prop where
  hP : u.P = P
  hM : u.M = M
  hS : u.S = 1
  hT : u.T = 5
  hU : u.U₂ = 16 * p ^ 2 * P ^ 2 * (4 * L ^ 2) * Rd
  hrad : u.rad = lineOptRad p P Rd L
  hdir : ∀ i, u.dir i = dirZ u.P d (c + i)
  hlab : ∀ i, u.labDig i = ptPack p (labelPt (((c + i : ℕ)) : ZMod p))
  hjL : u.jL = 0
  hjA : u.jA = 1
  hjS : u.jS = 4
  hsec : ∀ i, u.secDig i = 0
  hb2 : u.b 2 = R
  hb3 : u.b 3 = L
  hb : ∀ kk, kk ≠ 2 → kk ≠ 3 → u.b kk = 1
  hdg2 : ∀ i x, u.dg 2 i x = optDigit q lam (A (i % k)) x
  hdg3 : ∀ i x, u.dg 3 i x = dig (c + i) x
  hinj : ∀ i < u.n, ∀ x < L, ∀ y < L, dig (c + i) x = dig (c + i) y → x = y
  hρ : u.ρ = stageDelta / (2 * M * 2 ^ u.W)
  hRd : 2 * q ≤ Rd

namespace Stage

/-- The `OptLineLayout` of the `Stage.optify` of an `ExtraLayout` stage. -/
lemma OptLineLayout.of_optData {p P M c L : ℕ} {d : ℕ → ℤ × ℤ} {dig : ℕ → ℕ → ℕ} {b u : Stage}
    {q Rd : ℕ} [Fact q.Prime] {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hb : ExtraLayout p P M d c L dig b)
    (hu : OptData b q Rd lam R k A cA shift u) : OptLineLayout p P M d c L dig q Rd lam k R A u := by
  obtain ⟨hT', hjL', hjA', hjS', hh, hW, hn, hS', hP, hM, hZ, hε, hρ, hU', hX0, hstep, hsh, hCv,
    hfr, hAq, hrad, hbb, hdg, hdg2, hlab, hsec, -, -, hdir, hRd⟩ := hu
  have hTu : u.T = 5 := by rw [hT', hb.hT]
  have hPu : u.P = P := hP.trans hb.hP
  refine
    { hP := hPu
      hM := hM.trans hb.hM
      hS := by rw [hS', hb.hS]
      hT := hTu
      hU := by rw [hU', hb.hU]
      hrad := ?_
      hdir := fun i => hdir d (fun i => c + i) i (hb.hdir i)
      hlab := fun i => by rw [hlab]; exact hb.hlab i
      hjL := by rw [hjL', hb.hjL]
      hjA := by rw [hjA', hb.hjA]
      hjS := by rw [hjS', hb.hT]
      hsec := fun i => by rw [hsec]; exact hb.hsec i
      hb2 := by rw [hbb 2]; simp
      hb3 := by rw [hbb 3, hb.hT]; simp [hb.hb]
      hb := fun kk h2 h3 => by
        rw [hbb kk, hb.hT]
        by_cases h4 : kk = 4
        · simp [h4]
        · simp [h2, h4, hb.hb, h3]
      hdg2 := hdg2
      hdg3 := fun i x => by rw [hdg 3 (by omega) (by omega), hb.hdg]
      hinj := fun i hi x hx y hy e => hb.hinj i (by rw [← hn]; exact hi) x hx y hy e
      hρ := by rw [hρ, hb.hρ, hW]
      hRd := hRd }
  funext kk
  rw [hrad kk, hb.hT, hb.hrad]
  by_cases h2 : kk = 2
  · simp [h2, lineOptRad]
  by_cases h4 : kk = 4
  · simp [h4, lineOptRad]
  by_cases h3 : kk = 3
  · simp [h3, lineOptRad, lineRad]
  · simp [h2, h3, h4, lineOptRad, lineRad]

end Stage

namespace OptLineLayout

variable {p P M c L : ℕ} {d : ℕ → ℤ × ℤ} {dig : ℕ → ℕ → ℕ} {q Rd : ℕ} [Fact q.Prime]
  {lam : ZMod q} {k R : ℕ} {A : ℕ → ℕ} {u : Stage}

lemma digit0 (h : OptLineLayout p P M d c L dig q Rd lam k R A u) (m : u.Mk) :
    u.digit m 0 = ptPack p (labelPt (((c + m.1.1 : ℕ)) : ZMod p)) := by
  have := u.digit_jL m
  rw [h.hjL] at this
  rw [this, h.hlab]

lemma digit1 (h : OptLineLayout p P M d c L dig q Rd lam k R A u) (m : u.Mk) :
    u.digit m 1 = ptPack u.P (u.pt m) := by
  have := u.digit_jA m
  rwa [h.hjA] at this

lemma digit4 (h : OptLineLayout p P M d c L dig q Rd lam k R A u) (m : u.Mk) :
    u.digit m 4 = 0 := by
  have := u.digit_jS m
  rw [h.hjS] at this
  rw [this, h.hsec]

lemma digit2 (h : OptLineLayout p P M d c L dig q Rd lam k R A u) (m : u.Mk) :
    u.digit m 2 = optDigit q lam (A (m.1.1 % k)) (m.2.2.2.2 ⟨2, by rw [h.hT]; omega⟩) := by
  rw [u.digit_other m (by rw [h.hT]; omega) (by rw [h.hjL]; omega) (by rw [h.hjA]; omega)
    (by rw [h.hjS]; omega), h.hdg2]

lemma digit3 (h : OptLineLayout p P M d c L dig q Rd lam k R A u) (m : u.Mk) :
    u.digit m 3 = dig (c + m.1.1) (m.2.2.2.2 ⟨3, by rw [h.hT]; omega⟩) := by
  rw [u.digit_other m (by rw [h.hT]; omega) (by rw [h.hjL]; omega) (by rw [h.hjA]; omega)
    (by rw [h.hjS]; omega), h.hdg3]

lemma choice2_lt (h : OptLineLayout p P M d c L dig q Rd lam k R A u) {m : u.Mk}
    (hm : u.Valid m) : m.2.2.2.2 ⟨2, by rw [h.hT]; omega⟩ < R := by
  obtain ⟨a, -, hm⟩ := hm
  have := (u.mem_marks.1 hm).2.2.2.2.2 ⟨2, by rw [h.hT]; omega⟩
  rwa [h.hb2] at this

lemma choice3_lt (h : OptLineLayout p P M d c L dig q Rd lam k R A u) {m : u.Mk}
    (hm : u.Valid m) : m.2.2.2.2 ⟨3, by rw [h.hT]; omega⟩ < L := by
  obtain ⟨a, -, hm⟩ := hm
  have := (u.mem_marks.1 hm).2.2.2.2.2 ⟨3, by rw [h.hT]; omega⟩
  rwa [h.hb3] at this

lemma lower_eq (h : OptLineLayout p P M d c L dig q Rd lam k R A u) (m : u.Mk) :
    u.lower m = lowerOf (lineOptRad p P Rd L) 5 p u.P (((c + m.1.1 : ℕ)) : ZMod p) (u.pt m)
      (u.digit m) := by
  refine u.lower_eq_five' h.hT _ (fun kk _ => by rw [h.hrad]) p u.P _ _ _ m fun kk hkk => ?_
  interval_cases kk
  · simpa [lowerDigits] using h.digit0 m
  · simpa [lowerDigits] using h.digit1 m
  · simp [lowerDigits]
  · simp [lowerDigits]
  · simp [lowerDigits]

lemma hoth [Fact p.Prime] [Fact P.Prime] [Fact L.Prime] (h : OptLineLayout p P M d c L dig q Rd lam k R A u)
    (m : u.Mk) (kk : ℕ) (_h2 : 2 ≤ kk) (h5 : kk < 5) :
    2 * Stage.lineOth u m kk < lineOptRad p P Rd L kk := by
  by_cases hm : u.Valid m
  · rw [Stage.lineOth_of_valid hm]
    have := u.digit_double_lt hm kk (by rw [h.hT]; exact h5)
    rwa [h.hrad] at this
  · simp only [Stage.lineOth, hm, ite_false]
    have hq := (Fact.out : q.Prime).pos
    have hL := (Fact.out : L.Prime).pos
    have : 0 < lineOptRad p P Rd L kk := by
      unfold lineOptRad simpleRad
      have hp : 0 < p := (Fact.out : p.Prime).pos
      have hP : 0 < P := (Fact.out : P.Prime).pos
      have := h.hRd
      split_ifs <;> first | positivity | omega
    omega

lemma mk_eq (h : OptLineLayout p P M d c L dig q Rd lam k R A u) (hlam : lam ≠ 0) (hk : 0 < k)
    (hAc : ∀ r < k, 0 < A r ∧ A r < q) (hRq : R ≤ q) {a a' : ℕ} {m m' : u.Mk} (ha : a < u.W) (ha' : a' < u.W)
    (hm : m ∈ u.marks a) (hm' : m' ∈ u.marks a') (h1 : m.1.1 = m'.1.1)
    (h2 : m.1.2.2.val = m'.1.2.2.val) (h3 : m.2.1 = m'.2.1) (h4 : m.2.2.1 = m'.2.2.1)
    (h5 : m.2.2.2.1 = m'.2.2.2.1) (h6 : u.digit m 2 = u.digit m' 2)
    (h7 : u.digit m 3 = u.digit m' 3) : m = m' := by
  have h2T : 2 < u.T := by rw [h.hT]; omega
  have h3T : 3 < u.T := by rw [h.hT]; omega
  have hc2 : m.2.2.2.2 ⟨2, h2T⟩ = m'.2.2.2.2 ⟨2, h2T⟩ := by
    rw [h.digit2, h.digit2, ← h1] at h6
    have hA := hAc _ (Nat.mod_lt m.1.1 hk)
    have hx := h.choice2_lt ⟨a, ha, hm⟩
    have hx' := h.choice2_lt ⟨a', ha', hm'⟩
    exact Stage.optDigit_inj hlam hA.1 hA.2 (by omega) (by omega) h6
  have hc3 : m.2.2.2.2 ⟨3, h3T⟩ = m'.2.2.2.2 ⟨3, h3T⟩ := by
    rw [h.digit3, h.digit3, ← h1] at h7
    have hx := h.choice3_lt ⟨a, ha, hm⟩
    have hx' := h.choice3_lt ⟨a', ha', hm'⟩
    exact h.hinj _ (by have := (u.mem_marks.1 hm).1; exact this) _ hx _ hx' h7
  exact Stage.mk_ext_triple 2 3 3 (fun kk e1 e2 _ => h.hb kk e1 e2) hm hm' h1
    (by have := (u.mem_marks.1 hm).2.1; have := (u.mem_marks.1 hm').2.1; rw [h.hS] at *; omega)
    h2 h3 h4 h5 (fun _ => hc2) (fun _ => hc3) (fun _ => hc3)


/-- A stage with a line position and an options position as the older stage of an ordinary
boundary. -/
lemma older [Fact p.Prime] [Fact P.Prime] [Fact L.Prime]
    (h : OptLineLayout p P M d c L dig q Rd lam k R A u) (hlam : lam ≠ 0) (hk : 0 < k)
    (hAc : ∀ r < k, 0 < A r ∧ A r < q) (hRq : R ≤ q) :
    OlderStage p P M d c (lineOptRad p P Rd L) 5 u (Stage.lineOth u) where
  hP := h.hP
  hM := h.hM
  hS := h.hS
  hdir := h.hdir
  hρ := h.hρ
  hrad0 := by simp [lineOptRad, simpleRad]
  hrad1 := by simp [lineOptRad, simpleRad]
  hT := by norm_num
  hoth μ kk h2 h5 := h.hoth μ kk h2 h5
  hlower μ hμ := by
    rw [h.lower_eq μ, Stage.lineOth_of_valid hμ]
  hmk a a' μ μ' ha ha' hμ hμ' h1 h2 h3 h4 h5 h6 := by
    refine h.mk_eq hlam hk hAc hRq ha ha' hμ hμ' h1 h2 h3 h4 h5 ?_ ?_
    · have := h6 2 le_rfl (by norm_num)
      rwa [Stage.lineOth_of_valid ⟨a, ha, hμ⟩, Stage.lineOth_of_valid ⟨a', ha', hμ'⟩] at this
    · have := h6 3 (by norm_num) (by norm_num)
      rwa [Stage.lineOth_of_valid ⟨a, ha, hμ⟩, Stage.lineOth_of_valid ⟨a', ha', hμ'⟩] at this


/-- A stage with a line position and an options position as the younger stage of an ordinary
boundary (`F₂ = 1`). -/
lemma younger [Fact p.Prime] [Fact P.Prime] [Fact L.Prime]
    (h : OptLineLayout p P M d c L dig q Rd lam k R A u) (hlam : lam ≠ 0) (hk : 0 < k)
    (hAc : ∀ r < k, 0 < A r ∧ A r < q) (hRq : R ≤ q) {U : ℕ} (hU : u.U₂ = U) :
    YoungerStage p P M d c 1 U (lineOptRad p P Rd L) 5 u (fun _ => 0) (Stage.lineOth u) where
  hP := h.hP
  hM := h.hM
  hsec _ _ hν hν' _ _ := Stage.sec_eq_of_one h.hS hν hν'
  hdir := h.hdir
  hρ := h.hρ
  hU := by
    rw [← hU, h.hU, prod_lineOptRad]
    ring
  hoth ν kk h2 h5 := h.hoth ν kk h2 h5
  hval ν hν := by
    rw [Stage.val_eq_newVal u c ν, h.lower_eq ν, Stage.lineOth_of_valid hν, hU]
  hmk a a' ν ν' ha ha' hν hν' h1 h2 h3 h4 h5 _ h6 := by
    refine h.mk_eq hlam hk hAc hRq ha ha' hν hν' h1 h2 h3 h4 h5 ?_ ?_
    · have := h6 2 le_rfl (by norm_num)
      rwa [Stage.lineOth_of_valid ⟨a, ha, hν⟩, Stage.lineOth_of_valid ⟨a', ha', hν'⟩] at this
    · have := h6 3 (by norm_num) (by norm_num)
      rwa [Stage.lineOth_of_valid ⟨a, ha, hν⟩, Stage.lineOth_of_valid ⟨a', ha', hν'⟩] at this


/-- The options and line digits of two such stages on a boundary are decoded from the sum: the
options by coprime steps, the lines because the labels are in disjoint classes. -/
lemma hdec [Fact p.Prime] [Fact P.Prime] [Fact L.Prime] {c' : ℕ} {Aa Ab : ℕ → ℕ} {s t : Stage}
    (hs : OptLineLayout p P M d c L dig q Rd lam k R Aa s)
    (ht : OptLineLayout p P M d c' L dig q Rd lam k R Ab t) (hlam : lam ≠ 0) (hk : 0 < k)
    (hAco : ∀ r < k, ∀ r' < k, Nat.Coprime (Aa r) (Ab r'))
    (hAaR : ∀ r < k, R ≤ Aa r) (hAbR : ∀ r < k, R ≤ Ab r)
    (hAq : ∀ r < k, ∀ r' < k, (Aa r + Ab r') * R < q) (hn : t.n = s.n)
    (hcp : c + s.n ≤ p) (hcp' : c' + s.n ≤ p)
    (hd : ∀ i < p, ∀ j < p, i ≠ j → ∀ x < L, ∀ y < L, ∀ x' < L, ∀ y' < L,
      dig i x + dig j y = dig i x' + dig j y' → x = x' ∧ y = y')
    (hdisj : Disjoint (Set.Ico c (c + s.n)) (Set.Ico c' (c' + s.n)))
    (μ μ' : s.Mk) (ν ν' : t.Mk) (hμ : s.Valid μ) (hμ' : s.Valid μ') (hν : t.Valid ν)
    (hν' : t.Valid ν') (e1 : μ.1.1 = μ'.1.1) (e2 : ν.1.1 = ν'.1.1)
    (hsum : ∀ kk, 2 ≤ kk → kk < 5 →
      Stage.lineOth s μ kk + Stage.lineOth t ν kk = Stage.lineOth s μ' kk + Stage.lineOth t ν' kk) :
    ∀ kk, 2 ≤ kk → kk < 5 → Stage.lineOth s μ kk = Stage.lineOth s μ' kk ∧
      Stage.lineOth t ν kk = Stage.lineOth t ν' kk := by
  have h2 := hsum 2 le_rfl (by norm_num)
  have h3 := hsum 3 (by norm_num) (by norm_num)
  rw [Stage.lineOth_of_valid hμ, Stage.lineOth_of_valid hμ', Stage.lineOth_of_valid hν,
    Stage.lineOth_of_valid hν', hs.digit2, hs.digit2, ht.digit2, ht.digit2, ← e1, ← e2] at h2
  rw [Stage.lineOth_of_valid hμ, Stage.lineOth_of_valid hμ', Stage.lineOth_of_valid hν,
    Stage.lineOth_of_valid hν', hs.digit3, hs.digit3, ht.digit3, ht.digit3, ← e1, ← e2] at h3
  have hi : μ.1.1 < s.n := by
    obtain ⟨a, -, hm⟩ := hμ; exact (s.mem_marks.1 hm).1
  have hj : ν.1.1 < s.n := by
    obtain ⟨a, -, hm⟩ := hν; exact hn ▸ (t.mem_marks.1 hm).1
  have hne : c + μ.1.1 ≠ c' + ν.1.1 := fun e =>
    Set.disjoint_left.1 hdisj (show c + μ.1.1 ∈ Set.Ico c (c + s.n) from ⟨by omega, by omega⟩)
      (show c + μ.1.1 ∈ Set.Ico c' (c' + s.n) from ⟨by omega, by omega⟩)
  obtain ⟨q1, q2⟩ := hd _ (by omega) _ (by omega) hne _ (hs.choice3_lt hμ) _ (ht.choice3_lt hν) _
    (hs.choice3_lt hμ') _ (ht.choice3_lt hν') h3
  have hmk := Nat.mod_lt μ.1.1 hk
  have hnk := Nat.mod_lt ν.1.1 hk
  obtain ⟨o1, o2⟩ := option_pair_decode_coprime q hlam (hAco _ hmk _ hnk) (hAaR _ hmk)
    (hAbR _ hnk) (hAq _ hmk _ hnk) (hs.choice2_lt hμ) (hs.choice2_lt hμ') (ht.choice2_lt hν)
    (ht.choice2_lt hν') h2
  intro kk hk2 hk5
  have hk' : kk = 2 ∨ kk = 3 ∨ kk = 4 := by omega
  rcases hk' with rfl | rfl | rfl
  · rw [Stage.lineOth_of_valid hμ, Stage.lineOth_of_valid hμ', Stage.lineOth_of_valid hν,
      Stage.lineOth_of_valid hν', hs.digit2, hs.digit2, ht.digit2, ht.digit2, ← e1, ← e2, o1, o2]
    exact ⟨rfl, rfl⟩
  · rw [Stage.lineOth_of_valid hμ, Stage.lineOth_of_valid hμ', Stage.lineOth_of_valid hν,
      Stage.lineOth_of_valid hν', hs.digit3, hs.digit3, ht.digit3, ht.digit3, ← e1, ← e2, q1, q2]
    exact ⟨rfl, rfl⟩
  · rw [Stage.lineOth_of_valid hμ, Stage.lineOth_of_valid hμ', Stage.lineOth_of_valid hν,
      Stage.lineOth_of_valid hν', hs.digit4, hs.digit4, ht.digit4, ht.digit4]
    exact ⟨rfl, rfl⟩

end OptLineLayout


open scoped Classical in
/-- **Injectivity on the retained pairs of an ordinary boundary between two stages with a line
position and an options position `2`.** `crs_inj_extra` for `OptLineLayout` stages with the option
steps `Aa`, `Ab`; the younger steps are primes in `(X1, 4 X1]`, `64 U₂ ≤ D²` and
`X1 · D ≤ 2^{h+W}`. -/
theorem crs_inj_extra_opt (s t : Stage) (p c c' L q Rd k R : ℕ) [Fact p.Prime] [Fact s.P.Prime]
    [Fact L.Prime] [Fact q.Prime] (hp3 : 3 ≤ p) (d : ℕ → ℤ × ℤ) (dig : ℕ → ℕ → ℕ)
    (lam : ZMod q) (hlam : lam ≠ 0) (hk : 0 < k) (Aa Ab : ℕ → ℕ)
    (hAc : ∀ r < k, 0 < Aa r ∧ Aa r < q) (hAc' : ∀ r < k, 0 < Ab r ∧ Ab r < q) (hRq : R ≤ q)
    (hAco : ∀ r < k, ∀ r' < k, Nat.Coprime (Aa r) (Ab r'))
    (hAaR : ∀ r < k, R ≤ Aa r) (hAbR : ∀ r < k, R ≤ Ab r)
    (hAq : ∀ r < k, ∀ r' < k, (Aa r + Ab r') * R < q)
    (hs : OptLineLayout p s.P s.M d c L dig q Rd lam k R Aa s)
    (ht : OptLineLayout p s.P s.M d c' L dig q Rd lam k R Ab t)
    (hd : ∀ i < p, ∀ j < p, i ≠ j → ∀ x < L, ∀ y < L, ∀ x' < L, ∀ y' < L,
      dig i x + dig j y = dig i x' + dig j y' → x = x' ∧ y = y')
    (hW : t.W = s.W) (hn : t.n = s.n) (hh : t.h = s.h + s.W)
    (hcp : c + s.n ≤ p) (hcp' : c' + s.n ≤ p)
    (hdisj : Disjoint (Set.Ico c (c + s.n)) (Set.Ico c' (c' + s.n)))
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ s.P d i) (dirZ s.P d j) ≠ 0)
    (D X1 : ℕ) (hDD : 64 * s.U₂ ≤ D * D) (hX1 : X1 * D ≤ 2 ^ (s.h + s.W)) (hgap : 4 * s.X0 < X1)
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
    {μ μ' : s.Mk} {ν ν' : t.Mk} (hc : Stage.Crs s t μ ν) (hc' : Stage.Crs s t μ' ν')
    (hsum : s.val μ + t.val ν = s.val μ' + t.val ν') : μ = μ' ∧ ν = ν' := by
  have hU : s.U₂ = t.U₂ := by rw [hs.hU, ht.hU]
  refine Stage.crs_inj_prime s t p c c' hp3 d (lineOptRad p s.P Rd L) 5 (Stage.lineOth s)
    (Stage.lineOth t) (hs.older hlam hk hAc hRq) (ht.younger hlam hk hAc' hRq hU.symm)
    (fun μ μ' ν ν' hμ hμ' hν hν' e1 e2 hsum =>
      OptLineLayout.hdec hs ht hlam hk hAco hAaR hAbR hAq hn hcp hcp' hd hdisj μ μ' ν ν' hμ hμ'
        hν hν' e1 e2 hsum)
    hW hn hcp hcp' hdisj hdet s.X0 le_rfl D X1 hDD ?_ hX1 hgap hst hst' hsh hsh' hXt
    m wordE idxE levE τ hlev hidx hdist hcomp hτr hτsep hoffs (fun j hj σ hσ => by
      obtain rfl : σ = 0 := by
        have := ht.hS
        omega
      exact hofft j hj) hc hc' hsum
  have := t.hAq_ge
  rwa [hh, ← hU] at this

end CillerueloQuasiSidon
