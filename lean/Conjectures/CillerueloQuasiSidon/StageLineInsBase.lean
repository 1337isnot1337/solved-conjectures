import Conjectures.CillerueloQuasiSidon.StageLineInsLayout
import Conjectures.CillerueloQuasiSidon.StageBase
import Mathlib.Tactic

/-!
# Data of the insertion of a line over four positions

* `LineBase`: what the insertion needs of the four-position older stage before its steps are replaced
  (the analogue of `BaseStage` for the layout of `Stage.addPlaneLine`).
* `LineTarget`: what the stage before the older stage needs of it (the analogue of
  `InsertionTarget`), after its steps and shifts are replaced.
* `ExtraLayout.restep`: replacing steps and shifts does not change the lower layout.
* `TwoLineLayout.hdec_ins`: the digits of positions `2` and `3` of an `ExtraLayout` stage and a
  `TwoLineLayout` stage are decoded from their sum.
-/

open Finset

namespace CillerueloQuasiSidon

/-- A four-position stage (a `LineClass` stage) with prescribed offset data, as the base of the
insertion of a line. The offsets towards the class `c₁` are those of `τ`. -/
def LineBase (p P M Z Q : ℕ) [Fact Q.Prime] (d dQ : ℕ → ℤ × ℤ) (W : ℕ) (ε : ℝ)
    (n K c c₁ c₂ h : ℕ) (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ) (st : Stage) : Prop :=
  st.h = h ∧ st.W = W ∧ st.n = n ∧ st.Z = Z ∧ st.ε = ε ∧
    st.X0 = 2 ^ h / (32 * p * (4 * Q * P)) ∧
    ExtraLayout p P M d c Q (Stage.planeDigit Q dQ) st ∧
    (∀ i < n, ∀ j, c₁ ≤ j → j < c₁ + n → ∀ w x (z : Fin st.Z),
      Near (((crd (st.dir i) (dirZ st.P d j) (st.off i 0 w x z)).1.val : ℝ) / st.P -
        (((z.val : ℕ) : ℝ) + τ (c + i) j (ordOf w x)) / st.M) st.ρ ∧
      Near (((crd (st.dir i) (dirZ st.P d j) (st.off i 0 w x z)).2.val : ℝ) / st.P) st.ρ) ∧
    (∀ i < n, ∀ j, c₂ ≤ j → j < c₂ + n → ∀ w x (z : Fin st.Z),
      Near (((crd (dirZ st.P d j) (st.dir i) (st.off i 0 w x z)).1.val : ℝ) / st.P) st.ρ ∧
      Near (((crd (dirZ st.P d j) (st.dir i) (st.off i 0 w x z)).2.val : ℝ) / st.P -
        ((z.val : ℕ) : ℝ) / st.M) st.ρ) ∧
    st.Aq = 4 ^ h / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2)) + 1 ∧ st.Cv = 512 * (K : ℝ) ∧
    st.frac = 1 / n + 1 / n + 2 * ε

/-- What the stage before the older stage of a line insertion needs of it: its layout, the steps
of the size of its index bound which no `cc l` divides, small shifts, the accuracy of its offsets
towards the class `c₂` of that stage, and its progression bound. -/
structure LineTarget (p P M Z Q : ℕ) [Fact Q.Prime] (d dQ : ℕ → ℤ × ℤ) (n c c₂ : ℕ)
    (cc : ℕ → ℕ) (r : Stage) : Prop where
  lay : ExtraLayout p P M d c Q (Stage.planeDigit Q dQ) r
  hZ : r.Z = Z
  hX : r.X0 = 2 ^ r.h / (32 * p * (4 * Q * P))
  hstep : ∀ i < n, r.X0 ≤ r.step i ∧ r.step i ≤ 4 * r.X0
  havoid : ∀ l < n, ∀ i < n, ¬ cc l ∣ r.step i
  hshift : ∀ i < n, ∀ w, r.shift i w ≤ r.X0 ^ 2
  hAq : r.Aq = 4 ^ r.h / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2)) + 1
  younger : ∀ i < n, ∀ j, c₂ ≤ j → j < c₂ + n → ∀ w x (z : Fin r.Z),
    Near (((crd (dirZ r.P d j) (r.dir i) (r.off i 0 w x z)).1.val : ℝ) / r.P) r.ρ ∧
    Near (((crd (dirZ r.P d j) (r.dir i) (r.off i 0 w x z)).2.val : ℝ) / r.P -
      ((z.val : ℕ) : ℝ) / r.M) r.ρ

/-- Replacing the steps and shifts of a stage does not change its lower layout. -/
lemma ExtraLayout.restep {p P M c L : ℕ} {d : ℕ → ℤ × ℤ} {dig : ℕ → ℕ → ℕ} {s : Stage}
    (h : ExtraLayout p P M d c L dig s) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ)
    (h1 : ∀ i < s.n, s.X0 ≤ step i)
    (h2 : ∀ i < s.n, ∀ j < s.n, i ≠ j → Nat.Coprime (step i) (step j))
    (h3 : ∀ i < s.n, ∀ w, ∀ x < s.X0, 2 * (step i * x + shift i w) < s.Aq) :
    ExtraLayout p P M d c L dig (s.restep step shift h1 h2 h3) :=
  { hP := h.hP, hM := h.hM, hS := h.hS, hT := h.hT, hU := h.hU, hrad := h.hrad, hdir := h.hdir,
    hlab := h.hlab, hjL := h.hjL, hjA := h.hjA, hjS := h.hjS, hsec := h.hsec, hb := h.hb,
    hdg := h.hdg, hsmall := h.hsmall, hinj := h.hinj, hρ := h.hρ }

namespace TwoLineLayout

/-- **The digits of the positions `2` and `3` at the insertion.** The older stage is an
`ExtraLayout` stage with the digits `dig` at position `3`, the younger a `TwoLineLayout` stage with
the same digits there; they are decoded from the sum when the labels are in different classes. -/
lemma hdec_ins {p P M Q L c c' : ℕ} {d : ℕ → ℤ × ℤ} {dig : ℕ → ℕ → ℕ} {s t : Stage}
    [Fact Q.Prime] [Fact L.Prime]
    (hs : ExtraLayout p P M d c Q dig s) (ht : TwoLineLayout p P M d c' Q L dig t)
    (hn : t.n = s.n) (hcp : c + s.n ≤ p) (hcp' : c' + s.n ≤ p)
    (hd : ∀ i < p, ∀ j < p, i ≠ j → ∀ x < Q, ∀ y < Q, ∀ x' < Q, ∀ y' < Q,
      dig i x + dig j y = dig i x' + dig j y' → x = x' ∧ y = y')
    (hdisj : Disjoint (Set.Ico c (c + s.n)) (Set.Ico c' (c' + s.n)))
    (μ μ' : s.Mk) (ν ν' : t.Mk) (hμ : s.Valid μ) (hμ' : s.Valid μ') (hν : t.Valid ν)
    (hν' : t.Valid ν') (e1 : μ.1.1 = μ'.1.1) (e2 : ν.1.1 = ν'.1.1)
    (hsum : ∀ k, 2 ≤ k → k < 4 → Stage.lineOth s μ k + Stage.lineOth t ν k =
      Stage.lineOth s μ' k + Stage.lineOth t ν' k) :
    ∀ k, 2 ≤ k → k < 4 → Stage.lineOth s μ k = Stage.lineOth s μ' k ∧
      Stage.lineOth t ν k = Stage.lineOth t ν' k := by
  have h3 := hsum 3 (by norm_num) (by norm_num)
  rw [Stage.lineOth_of_valid hμ, Stage.lineOth_of_valid hμ', Stage.lineOth_of_valid hν,
    Stage.lineOth_of_valid hν', Stage.LineLayout_digit3 hs, Stage.LineLayout_digit3 hs,
    ht.digit3, ht.digit3] at h3
  have hi : μ.1.1 < s.n := by
    obtain ⟨a, -, hm⟩ := hμ; exact (s.mem_marks.1 hm).1
  have hj : ν.1.1 < s.n := by
    obtain ⟨a, -, hm⟩ := hν; exact hn ▸ (t.mem_marks.1 hm).1
  rw [← e1, ← e2] at h3
  have hne : c + μ.1.1 ≠ c' + ν.1.1 := fun e =>
    Set.disjoint_left.1 hdisj (show c + μ.1.1 ∈ Set.Ico c (c + s.n) from ⟨by omega, by omega⟩)
      (show c + μ.1.1 ∈ Set.Ico c' (c' + s.n) from ⟨by omega, by omega⟩)
  obtain ⟨q1, q2⟩ := hd _ (by omega) _ (by omega) hne _
    (Stage.LineLayout_digit_lt hs hμ) _ (ht.choice3_lt hν) _ (Stage.LineLayout_digit_lt hs hμ')
    _ (ht.choice3_lt hν') h3
  intro k hk2 hk4
  have hk : k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl
  · rw [Stage.lineOth_of_valid hμ, Stage.lineOth_of_valid hμ', Stage.lineOth_of_valid hν,
      Stage.lineOth_of_valid hν', Stage.LineLayout_digit2 hs, Stage.LineLayout_digit2 hs,
      ht.digit2, ht.digit2]
    exact ⟨rfl, rfl⟩
  · rw [Stage.lineOth_of_valid hμ, Stage.lineOth_of_valid hμ', Stage.lineOth_of_valid hν,
      Stage.lineOth_of_valid hν', Stage.LineLayout_digit3 hs, Stage.LineLayout_digit3 hs,
      ht.digit3, ht.digit3, ← e1, ← e2, q1, q2]
    exact ⟨rfl, rfl⟩

end TwoLineLayout

end CillerueloQuasiSidon
