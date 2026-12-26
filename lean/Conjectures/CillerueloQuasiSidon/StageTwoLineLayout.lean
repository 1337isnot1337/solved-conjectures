import Conjectures.CillerueloQuasiSidon.StageTwoLines
import Conjectures.CillerueloQuasiSidon.StageLineInsBase
import Conjectures.CillerueloQuasiSidon.StageAppend
import Mathlib.Tactic

/-!
# The line of `𝔽_L²` appended to a four-position stage is a `TwoLineLayout` stage

`Stage.appendLine_twoLineLayout`: appending the line of slope the global label (`Stage.appendLine`)
to an `ExtraLayout` stage with the digits `dig` gives a `TwoLineLayout` stage.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

lemma appendLine_twoLineLayout (v : Stage) {p P M c Q L : ℕ} [Fact L.Prime] {d : ℕ → ℤ × ℤ}
    {dig : ℕ → ℕ → ℕ} (h : ExtraLayout p P M d c Q dig v) (hcL : c + v.n ≤ L)
    (X0 : ℕ) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) (Cv : ℝ)
    (hCv : 0 < Cv) (hX0 : 0 < X0) (hX0le : X0 ≤ v.X0) (hXstep : ∀ i < v.n, X0 ≤ step i)
    (hcop : ∀ i < v.n, ∀ j < v.n, i ≠ j → Nat.Coprime (step i) (step j))
    (hU : v.U₂ * (4 * L ^ 2) ≤ 4 ^ v.h)
    (hup : ∀ i < v.n, ∀ w, ∀ x < X0,
      2 * (step i * x + shift i w) < 4 ^ v.h / (v.U₂ * (4 * L ^ 2)) + 1)
    (hvol_ge : (2 : ℝ) ^ v.h ≤
      Cv * ((v.n : ℝ) * v.S * X0 * v.P * ((∏ k ∈ range v.T, (v.b k : ℝ)) * L)))
    (hvol_le : (v.n : ℝ) * v.S * X0 * v.P * ((∏ k ∈ range v.T, (v.b k : ℝ)) * L) ≤
      Cv * 2 ^ v.h) :
    TwoLineLayout p P M d c Q L dig
      (v.appendLine c L hcL X0 step shift Cv hCv hX0 hX0le hXstep hcop hU hup hvol_ge hvol_le) where
  hP := h.hP
  hM := h.hM
  hS := h.hS
  hT := by
    show v.T + 1 = 5
    rw [h.hT]
  hU := by
    show v.U₂ * (4 * L ^ 2) = _
    rw [h.hU]
  hrad := by
    funext k
    show (if k = v.T then 4 * L ^ 2 else v.rad k) = twoLineRad p P Q L k
    rw [h.hrad, h.hT]
    unfold twoLineRad lineRad
    by_cases h3 : k = 3
    · simp [h3]
    · by_cases h4 : k = 4
      · simp [h4]
      · simp [h3, h4]
  hdir := h.hdir
  hlab := h.hlab
  hjL := h.hjL
  hjA := h.hjA
  hjS := h.hjS
  hsec := h.hsec
  hb := fun k => by
    show (if k = v.T then L else v.b k) = _
    rw [h.hb, h.hT]
    by_cases h3 : k = 3
    · simp [h3]
    · by_cases h4 : k = 4
      · simp [h4]
      · simp [h3, h4]
  hdg3 := fun i x => by
    show (if 3 = v.T then _ else v.dg 3) i x = _
    rw [h.hT]
    simpa using h.hdg 3 i x
  hdg4 := fun i x => by
    show (if 4 = v.T then _ else v.dg 4) i x = _
    rw [h.hT]
    simp
  hinj := fun i hi x hx y hy e => h.hinj i hi x hx y hy e
  hρ := h.hρ

end Stage

end CillerueloQuasiSidon
