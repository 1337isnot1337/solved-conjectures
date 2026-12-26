import Conjectures.CillerueloQuasiSidon.StageTwoLines
import Conjectures.CillerueloQuasiSidon.StageInsertion
import Conjectures.CillerueloQuasiSidon.StagePlaneLine
import Mathlib.Tactic

/-!
# The layout of the younger stage of the insertion of a line over four positions

At the insertion of the line of `𝔽_L²` (position `4`) above a stage with the four positions of
`lineRad p P Q` (label, plane, `1`, a line of `𝔽_Q²`), the younger stage is a `TwoLineLayout`
stage. This file shows that it is a `YoungerStage` of the boundary with `F₂ = (2L)²`, `T = 4`,
inserted digit `digit 4` and further digits the positions `2` and `3`, and that the digits of
positions `2`, `3` are decoded as in `LineLayout_hdec`.
-/

open Finset

namespace CillerueloQuasiSidon

namespace TwoLineLayout

variable {p P M : ℕ} {d : ℕ → ℤ × ℤ} {c Q L : ℕ} {dig : ℕ → ℕ → ℕ} {u : Stage}

lemma hoth (h : TwoLineLayout p P M d c Q L dig u) {m : u.Mk} (hm : u.Valid m) (k : ℕ)
    (h4 : k < 4) : 2 * u.digit m k < lineRad p P Q k := by
  have hd := u.digit_double_lt hm k (by rw [h.hT]; omega)
  rw [h.hrad] at hd
  have e : twoLineRad p P Q L k = lineRad p P Q k := by
    unfold twoLineRad lineRad
    have : k ≠ 4 := by omega
    simp [this]
  rwa [e] at hd

/-- The digit of the position `4` lies in the line set of its label, below `4 L²`. -/
lemma digit4_mem [Fact L.Prime] (h : TwoLineLayout p P M d c Q L dig u) {m : u.Mk}
    (hm : u.Valid m) :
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

lemma twoLineRad_lt {p P Q L : ℕ} {k : ℕ} (hk : k < 4) : twoLineRad p P Q L k = lineRad p P Q k := by
  unfold twoLineRad lineRad
  have : k ≠ 4 := by omega
  simp [this]

lemma pack_twoLine (p P Q L : ℕ) (f : ℕ → ℕ) : ∀ j ≤ 4,
    pack (twoLineRad p P Q L) f j = pack (lineRad p P Q) f j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    simp only [pack]
    rw [ih (by omega)]
    congr 2
    exact Finset.prod_congr rfl fun i hi => twoLineRad_lt (by simp at hi; omega)

lemma lower_eq4 (h : TwoLineLayout p P M d c Q L dig u) (m : u.Mk) :
    u.lower m = lowerOf (lineRad p P Q) 4 p u.P (((c + m.1.1 : ℕ)) : ZMod p) (u.pt m)
      (u.digit m) + (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2)) * u.digit m 4 := by
  rw [h.lower_eq m]
  unfold lowerOf
  have e : lowerDigits p u.P (((c + m.1.1 : ℕ)) : ZMod p) (u.pt m) (u.digit m) 4 = u.digit m 4 := by
    simp [lowerDigits]
  have e5 : pack (twoLineRad p P Q L) (lowerDigits p u.P (((c + m.1.1 : ℕ)) : ZMod p) (u.pt m)
      (u.digit m)) 5 = pack (twoLineRad p P Q L) (lowerDigits p u.P (((c + m.1.1 : ℕ)) : ZMod p)
      (u.pt m) (u.digit m)) 4 + (∏ j ∈ range 4, twoLineRad p P Q L j) *
        lowerDigits p u.P (((c + m.1.1 : ℕ)) : ZMod p) (u.pt m) (u.digit m) 4 := rfl
  rw [e5, pack_twoLine p P Q L _ 4 le_rfl, e]
  congr 1
  have : ∏ j ∈ range 4, twoLineRad p P Q L j = 16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) := by
    simp [twoLineRad, simpleRad, Finset.prod_range_succ]
    left; ring
  rw [this]

lemma lineRad_pos {p P Q : ℕ} (hp : 0 < p) (hP : 0 < P) (hQ : 0 < Q) (k : ℕ) :
    0 < lineRad p P Q k := by
  unfold lineRad simpleRad
  split_ifs <;> positivity

/-- The two-line layout as the younger stage of the insertion of the position `4`: factor
`F₂ = 4 L²`, inserted digit `digit 4`, further digits those of the positions `2`, `3`. -/
lemma youngerIns [Fact p.Prime] [Fact P.Prime] [Fact Q.Prime] [Fact L.Prime]
    (h : TwoLineLayout p P M d c Q L dig u) :
    YoungerStage p P M d c (4 * L ^ 2) (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2)) (lineRad p P Q) 4 u
      (fun ν => u.digit ν 4) (Stage.lineOth u) where
  hP := h.hP
  hM := h.hM
  hsec _ _ hν hν' _ _ := Stage.sec_eq_of_one h.hS hν hν'
  hdir := h.hdir
  hρ := h.hρ
  hU := by
    simp [lineRad, simpleRad, Finset.prod_range_succ]
    left; ring
  hoth ν k h2 h4 := by
    by_cases hν : u.Valid ν
    · rw [Stage.lineOth_of_valid hν]
      exact h.hoth hν k h4
    · simp only [Stage.lineOth, hν, ite_false]
      have := lineRad_pos (Fact.out : p.Prime).pos (Fact.out : P.Prime).pos
        (Fact.out : Q.Prime).pos k
      omega
  hval ν hν := by
    have h3 := h.lower_eq4 ν
    have e : u.digit ν = Stage.lineOth u ν := (Stage.lineOth_of_valid hν).symm
    rw [← e]
    have eU : u.U₂ = (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2)) * (4 * L ^ 2) := h.hU
    unfold Stage.val newVal
    rw [h3, eU]
    simp only [markVal, Nat.add_sub_cancel_left]
    ring
  hmk a a' ν ν' ha ha' hν hν' e1 e2 e3 e4 e5 e6 e7 := by
    refine h.mk_eq ha ha' hν hν' e1 e2 e3 e4 e5 ?_ e6
    have := e7 3 (by norm_num) (by norm_num)
    rwa [Stage.lineOth_of_valid ⟨a, ha, hν⟩, Stage.lineOth_of_valid ⟨a', ha', hν'⟩] at this

end TwoLineLayout

end CillerueloQuasiSidon
