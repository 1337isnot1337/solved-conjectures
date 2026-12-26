import Conjectures.CillerueloQuasiSidon.StageTwoLinesOpt
import Conjectures.CillerueloQuasiSidon.StageLineOpt
import Conjectures.CillerueloQuasiSidon.StageOptLayout
import Conjectures.CillerueloQuasiSidon.StageTwoLabelStage
import Mathlib.Tactic

/-!
# The layouts at the insertion of a line over a stage with options

At the insertion of the line of `𝔽_L²` (position `4`) over a stage with the positions label, plane,
options (`2`), line of `𝔽_Q²` (`3`) and the trivial secondary position `4`, the older stage is an
`OptLineLayout` stage and the younger a `TwoLineOptLayout` stage. This file shows that they are an
`OlderStage` and a `YoungerStage` of the boundary with `T = 4`, `F₂ = 4 L²`, inserted digit
`digit 4` and further digits the positions `2`, `3`, and that these digits are decoded from the
sum when the option steps are coprime and the labels are in disjoint classes.
-/

open Finset

namespace CillerueloQuasiSidon

lemma lineOptRad_pos {p P Rd L : ℕ} (hp : 0 < p) (hP : 0 < P) (hRd : 0 < Rd) (hL : 0 < L) (k : ℕ) :
    0 < lineOptRad p P Rd L k := by
  unfold lineOptRad simpleRad
  split_ifs <;> positivity

lemma prod_lineOptRad_four (p P Rd L : ℕ) :
    ∏ k ∈ range 4, lineOptRad p P Rd L k = 16 * p ^ 2 * P ^ 2 * Rd * (4 * L ^ 2) := by
  simp [Finset.prod_range_succ, lineOptRad, simpleRad]
  ring_nf
  simp

lemma twoLineOptRad_lt {p P Rd Q L : ℕ} {k : ℕ} (hk : k < 4) :
    twoLineOptRad p P Rd Q L k = lineOptRad p P Rd Q k := by
  unfold twoLineOptRad lineOptRad
  have : k ≠ 4 := by omega
  have : k ≠ 5 := by omega
  simp [*]

lemma pack_twoLineOpt (p P Rd Q L : ℕ) (f : ℕ → ℕ) : ∀ j ≤ 4,
    pack (twoLineOptRad p P Rd Q L) f j = pack (lineOptRad p P Rd Q) f j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    simp only [pack]
    rw [ih (by omega)]
    congr 2
    exact Finset.prod_congr rfl fun i hi => twoLineOptRad_lt (by simp at hi; omega)

namespace OptLineLayout

variable {p P M c L : ℕ} {d : ℕ → ℤ × ℤ} {dig : ℕ → ℕ → ℕ} {q Rd : ℕ} [Fact q.Prime]
  {lam : ZMod q} {k R : ℕ} {A : ℕ → ℕ} {u : Stage}

/-- A stage with a line position and an options position as the older stage of an insertion
(`T = 4`: the trivial position `4` is replaced by the inserted digit). -/
lemma older4 [Fact p.Prime] [Fact P.Prime] [Fact L.Prime]
    (h : OptLineLayout p P M d c L dig q Rd lam k R A u) (hlam : lam ≠ 0) (hk : 0 < k)
    (hAc : ∀ r < k, 0 < A r ∧ A r < q) (hRq : R ≤ q) :
    OlderStage p P M d c (lineOptRad p P Rd L) 4 u (Stage.lineOth u) where
  hP := h.hP
  hM := h.hM
  hS := h.hS
  hdir := h.hdir
  hρ := h.hρ
  hrad0 := by simp [lineOptRad, simpleRad]
  hrad1 := by simp [lineOptRad, simpleRad]
  hT := by norm_num
  hoth μ kk h2 h4 := h.hoth μ kk h2 (by omega)
  hlower μ hμ := by
    rw [h.lower_eq μ, Stage.lineOth_of_valid hμ]
    unfold lowerOf
    have e : lowerDigits p u.P (((c + μ.1.1 : ℕ)) : ZMod p) (u.pt μ) (u.digit μ) 4 = 0 := by
      simp [lowerDigits, h.digit4]
    have e5 : pack (lineOptRad p P Rd L) (lowerDigits p u.P (((c + μ.1.1 : ℕ)) : ZMod p)
        (u.pt μ) (u.digit μ)) 5 = pack (lineOptRad p P Rd L) (lowerDigits p u.P
        (((c + μ.1.1 : ℕ)) : ZMod p) (u.pt μ) (u.digit μ)) 4 + (∏ j ∈ range 4,
        lineOptRad p P Rd L j) * lowerDigits p u.P (((c + μ.1.1 : ℕ)) : ZMod p) (u.pt μ)
        (u.digit μ) 4 := rfl
    rw [e5, e]
    simp
  hmk a a' μ μ' ha ha' hμ hμ' h1 h2 h3 h4 h5 h6 := by
    refine h.mk_eq hlam hk hAc hRq ha ha' hμ hμ' h1 h2 h3 h4 h5 ?_ ?_
    · have := h6 2 le_rfl (by norm_num)
      rwa [Stage.lineOth_of_valid ⟨a, ha, hμ⟩, Stage.lineOth_of_valid ⟨a', ha', hμ'⟩] at this
    · have := h6 3 (by norm_num) (by norm_num)
      rwa [Stage.lineOth_of_valid ⟨a, ha, hμ⟩, Stage.lineOth_of_valid ⟨a', ha', hμ'⟩] at this

end OptLineLayout

namespace TwoLineOptLayout

variable {p P M : ℕ} {d : ℕ → ℤ × ℤ} {c Q L : ℕ} {dig : ℕ → ℕ → ℕ} {q Rd : ℕ} [Fact q.Prime]
  {lam : ZMod q} {k R : ℕ} {A : ℕ → ℕ} {u : Stage}

lemma lower_eq4 (h : TwoLineOptLayout p P M d c Q L dig q Rd lam k R A u) (m : u.Mk) :
    u.lower m = lowerOf (lineOptRad p P Rd Q) 4 p u.P (((c + m.1.1 : ℕ)) : ZMod p) (u.pt m)
      (u.digit m) + (16 * p ^ 2 * P ^ 2 * Rd * (4 * Q ^ 2)) * u.digit m 4 := by
  rw [h.lower_eq m]
  unfold lowerOf
  have e4 : lowerDigits p u.P (((c + m.1.1 : ℕ)) : ZMod p) (u.pt m) (u.digit m) 4 =
      u.digit m 4 := by
    simp [lowerDigits]
  have e5' : lowerDigits p u.P (((c + m.1.1 : ℕ)) : ZMod p) (u.pt m) (u.digit m) 5 = 0 := by
    simp [lowerDigits, h.digit5]
  have e6 : pack (twoLineOptRad p P Rd Q L) (lowerDigits p u.P (((c + m.1.1 : ℕ)) : ZMod p)
      (u.pt m) (u.digit m)) 6 = pack (twoLineOptRad p P Rd Q L) (lowerDigits p u.P
      (((c + m.1.1 : ℕ)) : ZMod p) (u.pt m) (u.digit m)) 5 + (∏ j ∈ range 5,
      twoLineOptRad p P Rd Q L j) * lowerDigits p u.P (((c + m.1.1 : ℕ)) : ZMod p) (u.pt m)
      (u.digit m) 5 := rfl
  have e5 : pack (twoLineOptRad p P Rd Q L) (lowerDigits p u.P (((c + m.1.1 : ℕ)) : ZMod p)
      (u.pt m) (u.digit m)) 5 = pack (twoLineOptRad p P Rd Q L) (lowerDigits p u.P
      (((c + m.1.1 : ℕ)) : ZMod p) (u.pt m) (u.digit m)) 4 + (∏ j ∈ range 4,
      twoLineOptRad p P Rd Q L j) * lowerDigits p u.P (((c + m.1.1 : ℕ)) : ZMod p) (u.pt m)
      (u.digit m) 4 := rfl
  rw [e6, e5', mul_zero, add_zero, e5, pack_twoLineOpt p P Rd Q L _ 4 le_rfl, e4]
  have : ∏ j ∈ range 4, twoLineOptRad p P Rd Q L j = 16 * p ^ 2 * P ^ 2 * Rd * (4 * Q ^ 2) := by
    rw [← prod_lineOptRad_four p P Rd Q]
    exact Finset.prod_congr rfl fun i hi => twoLineOptRad_lt (by simp at hi; omega)
  rw [this]

/-- The two-line stage with options as the younger stage of the insertion of the position `4`:
factor `F₂ = 4 L²`, inserted digit `digit 4`, further digits those of the positions `2`, `3`. -/
lemma youngerIns [Fact p.Prime] [Fact P.Prime] [Fact Q.Prime] [Fact L.Prime]
    (h : TwoLineOptLayout p P M d c Q L dig q Rd lam k R A u) (hlam : lam ≠ 0) (hk : 0 < k)
    (hAc : ∀ r < k, 0 < A r ∧ A r < q) (hRq : R ≤ q) :
    YoungerStage p P M d c (4 * L ^ 2) (16 * p ^ 2 * P ^ 2 * Rd * (4 * Q ^ 2))
      (lineOptRad p P Rd Q) 4 u (fun ν => u.digit ν 4) (Stage.lineOth u) where
  hP := h.hP
  hM := h.hM
  hsec _ _ hν hν' _ _ := Stage.sec_eq_of_one h.hS hν hν'
  hdir := h.hdir
  hρ := h.hρ
  hU := (prod_lineOptRad_four p P Rd Q).symm
  hoth ν kk h2 h4 := by
    by_cases hν : u.Valid ν
    · rw [Stage.lineOth_of_valid hν]
      have hd := u.digit_double_lt hν kk (by rw [h.hT]; omega)
      rw [h.hrad, twoLineOptRad_lt h4] at hd
      exact hd
    · simp only [Stage.lineOth, hν, ite_false]
      have := lineOptRad_pos (Rd := Rd) (Fact.out : p.Prime).pos (Fact.out : P.Prime).pos
        (by have := h.hRd; have := (Fact.out : q.Prime).pos; omega) (Fact.out : Q.Prime).pos kk
      omega
  hval ν hν := by
    have h3 := h.lower_eq4 ν
    have e : u.digit ν = Stage.lineOth u ν := (Stage.lineOth_of_valid hν).symm
    rw [← e]
    have eU : u.U₂ = (16 * p ^ 2 * P ^ 2 * Rd * (4 * Q ^ 2)) * (4 * L ^ 2) := by
      rw [h.hU]; ring
    unfold Stage.val newVal
    rw [h3, eU]
    simp only [markVal, Nat.add_sub_cancel_left]
    ring
  hmk a a' ν ν' ha ha' hν hν' e1 e2 e3 e4 e5 e6 e7 := by
    refine h.mk_eq hlam hk hAc hRq ha ha' hν hν' e1 e2 e3 e4 e5 ?_ ?_ e6
    · have := e7 2 le_rfl (by norm_num)
      rwa [Stage.lineOth_of_valid ⟨a, ha, hν⟩, Stage.lineOth_of_valid ⟨a', ha', hν'⟩] at this
    · have := e7 3 (by norm_num) (by norm_num)
      rwa [Stage.lineOth_of_valid ⟨a, ha, hν⟩, Stage.lineOth_of_valid ⟨a', ha', hν'⟩] at this

/-- The digit of the position `4` lies in the line set of its label, below `4 L²`. -/
lemma digit4_mem [Fact L.Prime] (h : TwoLineOptLayout p P M d c Q L dig q Rd lam k R A u)
    {m : u.Mk} (hm : u.Valid m) :
    (((u.digit m 4 : ℕ)) : ℤ) ∈ lineSet L ((c + m.1.1 : ℕ) : ZMod L) ∧ u.digit m 4 < 4 * L ^ 2 := by
  have : NeZero L := ⟨(Fact.out : L.Prime).ne_zero⟩
  have hc := h.choice4_lt hm
  rw [h.digit4 m]
  refine ⟨?_, ?_⟩
  · refine Finset.mem_image.2 ⟨_, Finset.mem_range.2 hc, ?_⟩
    simp only [Stage.lineDigit, ptPack, ZMod.val_natCast_of_lt hc]
    push_cast
    ring
  · have := ptPack_double_lt (p := L) (((m.2.2.2.2 ⟨4, by rw [h.hT]; omega⟩ : ℕ) : ZMod L),
      ((c + m.1.1 : ℕ) : ZMod L) * ((m.2.2.2.2 ⟨4, by rw [h.hT]; omega⟩ : ℕ) : ZMod L))
    unfold Stage.lineDigit
    omega

end TwoLineOptLayout

/-- Replacing the steps and shifts of a stage does not change its layout. -/
lemma OptLineLayout.restep' {p P M c L : ℕ} {d : ℕ → ℤ × ℤ} {dig : ℕ → ℕ → ℕ} {q Rd : ℕ}
    [Fact q.Prime] {lam : ZMod q} {k R : ℕ} {A : ℕ → ℕ} {s : Stage}
    (h : OptLineLayout p P M d c L dig q Rd lam k R A s) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ)
    (h1 : ∀ i < s.n, s.X0 ≤ step i)
    (h2 : ∀ i < s.n, ∀ j < s.n, i ≠ j → Nat.Coprime (step i) (step j))
    (h3 : ∀ i < s.n, ∀ w, ∀ x < s.X0, 2 * (step i * x + shift i w) < s.Aq) :
    OptLineLayout p P M d c L dig q Rd lam k R A (s.restep step shift h1 h2 h3) :=
  { hP := h.hP, hM := h.hM, hS := h.hS, hT := h.hT, hU := h.hU, hrad := h.hrad, hdir := h.hdir,
    hlab := h.hlab, hjL := h.hjL, hjA := h.hjA, hjS := h.hjS, hsec := h.hsec, hb2 := h.hb2,
    hb3 := h.hb3, hb := h.hb, hdg2 := h.hdg2, hdg3 := h.hdg3, hinj := h.hinj, hρ := h.hρ, hRd := h.hRd }

/-- **The digits of the positions `2` and `3` at the insertion.** The older stage is an
`OptLineLayout` stage, the younger a `TwoLineOptLayout` stage; the option digits are decoded from
the sum because the option steps are coprime, the line digits because the labels are in different
classes. -/
lemma TwoLineOptLayout.hdec_ins {p P M Q L c c' q Rd k R : ℕ} {d : ℕ → ℤ × ℤ} {dig : ℕ → ℕ → ℕ}
    {s t : Stage} [Fact q.Prime] {lam : ZMod q} {Aa Ab : ℕ → ℕ}
    (hs : OptLineLayout p P M d c Q dig q Rd lam k R Aa s)
    (ht : TwoLineOptLayout p P M d c' Q L dig q Rd lam k R Ab t) (hlam : lam ≠ 0) (hk : 0 < k)
    (hAco : ∀ r < k, ∀ r' < k, Nat.Coprime (Aa r) (Ab r'))
    (hAaR : ∀ r < k, R ≤ Aa r) (hAbR : ∀ r < k, R ≤ Ab r)
    (hAq : ∀ r < k, ∀ r' < k, (Aa r + Ab r') * R < q) (hn : t.n = s.n)
    (hcp : c + s.n ≤ p) (hcp' : c' + s.n ≤ p)
    (hd : ∀ i < p, ∀ j < p, i ≠ j → ∀ x < Q, ∀ y < Q, ∀ x' < Q, ∀ y' < Q,
      dig i x + dig j y = dig i x' + dig j y' → x = x' ∧ y = y')
    (hdisj : Disjoint (Set.Ico c (c + s.n)) (Set.Ico c' (c' + s.n)))
    (μ μ' : s.Mk) (ν ν' : t.Mk) (hμ : s.Valid μ) (hμ' : s.Valid μ') (hν : t.Valid ν)
    (hν' : t.Valid ν') (e1 : μ.1.1 = μ'.1.1) (e2 : ν.1.1 = ν'.1.1)
    (hsum : ∀ kk, 2 ≤ kk → kk < 4 →
      Stage.lineOth s μ kk + Stage.lineOth t ν kk = Stage.lineOth s μ' kk + Stage.lineOth t ν' kk) :
    ∀ kk, 2 ≤ kk → kk < 4 → Stage.lineOth s μ kk = Stage.lineOth s μ' kk ∧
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
  intro kk hk2 hk4
  have hk' : kk = 2 ∨ kk = 3 := by omega
  rcases hk' with rfl | rfl
  · rw [Stage.lineOth_of_valid hμ, Stage.lineOth_of_valid hμ', Stage.lineOth_of_valid hν,
      Stage.lineOth_of_valid hν', hs.digit2, hs.digit2, ht.digit2, ht.digit2, ← e1, ← e2, o1, o2]
    exact ⟨rfl, rfl⟩
  · rw [Stage.lineOth_of_valid hμ, Stage.lineOth_of_valid hμ', Stage.lineOth_of_valid hν,
      Stage.lineOth_of_valid hν', hs.digit3, hs.digit3, ht.digit3, ht.digit3, ← e1, ← e2, q1, q2]
    exact ⟨rfl, rfl⟩

end CillerueloQuasiSidon

