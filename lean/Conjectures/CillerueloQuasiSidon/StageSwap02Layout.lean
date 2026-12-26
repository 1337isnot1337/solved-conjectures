import Conjectures.CillerueloQuasiSidon.StageSwap02Path
import Conjectures.CillerueloQuasiSidon.StageOptLayout
import Mathlib.Tactic

/-!
# The layout of `Stage.swap02` of an options stage

A stage of the layout of `Stage.optify` (`ReadyStageOpt`) has four lower positions: the principal
label at `0` (radix `4 p²`), the active plane at `1` (radix `4 P²`), the options at `2` (radix
`Rd`) and a trivial secondary position `3`. Its `Stage.swap02` has the radices
`[Rd, 4 P², 4 p², 1]`, the options at `0`, the plane at `1`, the label at `2` and the trivial
position at `3`: the layout of the consolidated stage of
`Stage.consolidation_dec_leave` (`urad0 .. urad3`, `ujL = 2`, `ujA = 1`, `ujS = 3`, digits of the
options in `dg 0`).
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

@[simp] lemma swap02_T (s : Stage) : s.swap02.T = s.T := rfl
@[simp] lemma swap02_jL (s : Stage) : s.swap02.jL = sw s.jL := rfl
@[simp] lemma swap02_jA (s : Stage) : s.swap02.jA = sw s.jA := rfl
@[simp] lemma swap02_jS (s : Stage) : s.swap02.jS = sw s.jS := rfl
@[simp] lemma swap02_rad (s : Stage) (k : ℕ) : s.swap02.rad k = s.rad (sw k) := rfl
@[simp] lemma swap02_b (s : Stage) (k : ℕ) : s.swap02.b k = s.b (sw k) := rfl
@[simp] lemma swap02_dg (s : Stage) (k : ℕ) : s.swap02.dg k = s.dg (sw k) := rfl
@[simp] lemma swap02_labDig (s : Stage) : s.swap02.labDig = s.labDig := rfl
@[simp] lemma swap02_secDig (s : Stage) : s.swap02.secDig = s.secDig := rfl
@[simp] lemma swap02_U₂ (s : Stage) : s.swap02.U₂ = s.U₂ := rfl
@[simp] lemma swap02_P (s : Stage) : s.swap02.P = s.P := rfl
@[simp] lemma swap02_n (s : Stage) : s.swap02.n = s.n := rfl
@[simp] lemma swap02_h (s : Stage) : s.swap02.h = s.h := rfl
@[simp] lemma swap02_W (s : Stage) : s.swap02.W = s.W := rfl

/-- **Recognition (options layout to consolidated layout).** A stage with four lower positions, the
label at `0`, the plane at `1`, the trivial secondary position at `3` and the radices
`optRad p P Rd = [4 p², 4 P², Rd, 1]` (the layout of `ReadyStageOpt`, `CoreClassOpt.rad_opt`) has
`swap02` with the consolidated layout `[Rd, 4 P², 4 p², 1]`: the label at `2`, the plane at `1`,
the trivial position at `3` and the options (digits `dg 0`, `b 0`) at `0`. -/
theorem swap02_opt_layout (v : Stage) (p P Rd : ℕ) (hT : v.T = 4) (hL : v.jL = 0)
    (hA : v.jA = 1) (hS : v.jS = 3) (hrad : v.rad = optRad p P Rd) :
    v.swap02.T = 4 ∧ v.swap02.jL = 2 ∧ v.swap02.jA = 1 ∧ v.swap02.jS = 3 ∧
      v.swap02.rad 0 = Rd ∧ v.swap02.rad 1 = 4 * P ^ 2 ∧ v.swap02.rad 2 = 4 * p ^ 2 ∧
      v.swap02.rad 3 = 1 ∧ v.swap02.U₂ = 16 * p ^ 2 * P ^ 2 * Rd ∧
      (∀ i, v.swap02.labDig i = v.labDig i) ∧ (∀ i, v.swap02.dg 0 i = v.dg 2 i) ∧
      v.swap02.b 0 = v.b 2 := by
  have hU : v.U₂ = 16 * p ^ 2 * P ^ 2 * Rd := by
    rw [v.hU, hT, hrad]
    exact prod_optRad p P Rd
  refine ⟨hT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hU, fun _ => rfl, fun _ => by rw [swap02_dg, sw_zero],
    by rw [swap02_b, sw_zero]⟩
  · rw [swap02_jL, hL, sw_zero]
  · rw [swap02_jA, hA, sw_one]
  · rw [swap02_jS, hS, sw_three]
  · rw [swap02_rad, sw_zero, hrad]; simp [optRad]
  · rw [swap02_rad, sw_one, hrad]; simp [optRad, simpleRad]
  · rw [swap02_rad, sw_two, hrad]; simp [optRad, simpleRad]
  · rw [swap02_rad, sw_three, hrad]; simp [optRad]

/-- **Recognition (consolidated layout to options layout).** A stage with the consolidated layout
(label at `2`, plane at `1`, trivial position at `3`, radices `[B, 4 P², 4 p², 1]`, four positions)
has `swap02` with the layout of `ReadyStageOpt`: label at `0`, plane at `1`, trivial position at
`3`, radices `optRad p P B` on the four positions, and the options (digits `dg 2`) at `2`. -/
theorem swap02_consolidated_layout (u : Stage) (p P B : ℕ) (hT : u.T = 4) (hL : u.jL = 2)
    (hA : u.jA = 1) (hS : u.jS = 3) (r0 : u.rad 0 = B) (r1 : u.rad 1 = 4 * P ^ 2)
    (r2 : u.rad 2 = 4 * p ^ 2) (r3 : u.rad 3 = 1) :
    u.swap02.T = 4 ∧ u.swap02.jL = 0 ∧ u.swap02.jA = 1 ∧ u.swap02.jS = 3 ∧
      (∀ k < 4, u.swap02.rad k = optRad p P B k) ∧ u.swap02.U₂ = 16 * p ^ 2 * P ^ 2 * B ∧
      (∀ i, u.swap02.dg 2 i = u.dg 0 i) ∧ u.swap02.b 2 = u.b 0 := by
  have hU : u.U₂ = 16 * p ^ 2 * P ^ 2 * B := by
    rw [u.hU, hT]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, r0, r1, r2, r3]
    ring
  refine ⟨hT, ?_, ?_, ?_, ?_, hU, fun _ => by rw [swap02_dg, sw_two],
    by rw [swap02_b, sw_two]⟩
  · rw [swap02_jL, hL, sw_two]
  · rw [swap02_jA, hA, sw_one]
  · rw [swap02_jS, hS, sw_three]
  · intro k hk
    interval_cases k
    · rw [swap02_rad, sw_zero, r2]; simp [optRad, simpleRad]
    · rw [swap02_rad, sw_one, r1]; simp [optRad, simpleRad]
    · rw [swap02_rad, sw_two, r0]; simp [optRad]
    · rw [swap02_rad, sw_three, r3]; simp [optRad]

end Stage

end CillerueloQuasiSidon
