import Conjectures.CillerueloQuasiSidon.StageSwapGen
import Mathlib.Tactic

/-!
# Exchanging the positions `0` and `2` of a stage

`Stage.swap02` exchanges the lower positions `0` and `2` of any stage (every stage has at least
three lower positions, `Stage.three_le_T`); the roles `jL`, `jA`, `jS` and the digit sets move with
the positions. For the layout `[4 p², 4 P², Rd, 1]` of `Stage.optify` (label at `0`, plane at `1`,
options at `2`, trivial `3`) the result has the radices `[Rd, 4 P², 4 p², 1]`, label at `2`, plane
at `1`, options at `0`: the layout of the consolidated stage (`swap02_opt_layout`).
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

/-- Every stage has at least three lower positions. -/
lemma three_le_T (s : Stage) : 3 ≤ s.T := by
  have := s.hjL; have := s.hjA; have := s.hjS; have := s.hLA; have := s.hLS; have := s.hAS
  omega

/-- The exchange of the positions `0` and `2`. -/
abbrev sw : ℕ → ℕ := Equiv.swap (0 : ℕ) 2

lemma sw_lt {T k : ℕ} (hT : 3 ≤ T) (hk : k < T) : sw k < T := by
  rw [sw, Equiv.swap_apply_def]
  split_ifs <;> omega

lemma sw_sw (k : ℕ) : sw (sw k) = k := Equiv.swap_apply_self _ _ _

lemma sw_ge {k : ℕ} (hk : 3 ≤ k) : sw k = k :=
  Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

lemma sw_eq_iff {a b : ℕ} : sw a = b ↔ a = sw b := Equiv.swap_apply_eq_iff

lemma sw_zero : sw 0 = 2 := Equiv.swap_apply_left _ _
lemma sw_two : sw 2 = 0 := Equiv.swap_apply_right _ _
lemma sw_one : sw 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
lemma sw_three : sw 3 = 3 := sw_ge le_rfl

lemma prod_sw_nat (T : ℕ) (hT : 3 ≤ T) (f : ℕ → ℕ) :
    ∏ k ∈ range T, f (sw k) = ∏ k ∈ range T, f k := by
  refine Finset.prod_nbij' sw sw ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_range] at hk ⊢; exact sw_lt hT hk
  · intro k hk; rw [mem_range] at hk ⊢; exact sw_lt hT hk
  · intro k _; exact sw_sw _
  · intro k _; exact sw_sw _
  · intro k _; rfl

lemma prod_sw_real (T : ℕ) (hT : 3 ≤ T) (f : ℕ → ℝ) :
    ∏ k ∈ range T, f (sw k) = ∏ k ∈ range T, f k := by
  refine Finset.prod_nbij' sw sw ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_range] at hk ⊢; exact sw_lt hT hk
  · intro k hk; rw [mem_range] at hk ⊢; exact sw_lt hT hk
  · intro k _; exact sw_sw _
  · intro k _; exact sw_sw _
  · intro k _; rfl

/-- **The exchange of the positions `0` and `2`.** -/
def swap02 (s : Stage) : Stage :=
  have hT := s.three_le_T
  { s with
    jL := sw s.jL
    jA := sw s.jA
    jS := sw s.jS
    rad := fun k => s.rad (sw k)
    b := fun k => s.b (sw k)
    dg := fun k => s.dg (sw k)
    hjL := sw_lt hT s.hjL
    hjA := sw_lt hT s.hjA
    hjS := sw_lt hT s.hjS
    hLA := fun h => s.hLA (Equiv.injective _ h)
    hLS := fun h => s.hLS (Equiv.injective _ h)
    hAS := fun h => s.hAS (Equiv.injective _ h)
    hU := by rw [s.hU]; exact (prod_sw_nat s.T hT s.rad).symm
    hlab := fun i hi => by rw [sw_sw]; exact s.hlab i hi
    hsec := fun i hi => by rw [sw_sw]; exact s.hsec i hi
    hradA := by rw [sw_sw]; exact s.hradA
    hb := fun k => s.hb _
    hb_spec := by
      refine ⟨?_, ?_, ?_⟩
      · rw [sw_sw]; exact s.hb_spec.1
      · rw [sw_sw]; exact s.hb_spec.2.1
      · rw [sw_sw]; exact s.hb_spec.2.2
    hdg := fun k hk h1 h2 h3 i hi c hc =>
      s.hdg (sw k) (sw_lt hT hk) (fun h => h1 (sw_eq_iff.1 h)) (fun h => h2 (sw_eq_iff.1 h))
        (fun h => h3 (sw_eq_iff.1 h)) i hi c hc
    hdg_inj := fun k hk h1 h2 h3 i hi c hc c' hc' h =>
      s.hdg_inj (sw k) (sw_lt hT hk) (fun h => h1 (sw_eq_iff.1 h)) (fun h => h2 (sw_eq_iff.1 h))
        (fun h => h3 (sw_eq_iff.1 h)) i hi c hc c' hc' h
    hincompat := fun i hi => by
      refine le_trans (le_of_eq ?_) (s.hincompat i hi)
      refine congrArg (fun q : ℕ → Prop => (Nat.card {j : ℕ // j < s.n ∧ q j} : ℝ)) ?_
      funext j
      refine congrArg Not (propext ⟨fun h k hk h1 h2 h3 => ?_, fun h k hk h1 h2 h3 => ?_⟩)
      · have := h (sw k) (sw_lt hT hk) (fun e => h1 (Equiv.injective _ e))
          (fun e => h2 (Equiv.injective _ e)) (fun e => h3 (Equiv.injective _ e))
        simpa only [sw_sw] using this
      · exact h (sw k) (sw_lt hT hk) (fun e => h1 (sw_eq_iff.1 e)) (fun e => h2 (sw_eq_iff.1 e))
          (fun e => h3 (sw_eq_iff.1 e))
    hvol_ge := by
      rw [prod_sw_real s.T hT fun k => (s.b k : ℝ)]
      exact s.hvol_ge
    hvol_le := by
      rw [prod_sw_real s.T hT fun k => (s.b k : ℝ)]
      exact s.hvol_le }

end Stage

end CillerueloQuasiSidon
