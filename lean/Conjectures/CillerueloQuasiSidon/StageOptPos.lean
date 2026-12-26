import Conjectures.CillerueloQuasiSidon.StageInj
import Conjectures.CillerueloQuasiSidon.Options
import Mathlib.Tactic

/-!
# Appending an options position

`Stage.addOptPos` is `Stage.addPos` with a position of an arbitrary radix `Rd` and `R` choices whose
digits `dg i c` are given (for a consolidation they are `optDigit q λ (step (g i)) c`,
`optDigit_lt`, `optDigit_inj`), and with the proportion `η` of undecodable pairs as a hypothesis in
place of the decoding of `Stage.addPos`.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

/-- **Appending an options position** of radix `Rd` with `R` choices: `dg i c'` is the digit of
choice `c'` for label `i`, with `2 dg < Rd` (`hdg`), determining the choice (`hinj`). The proportion
of labels `j` whose digits cannot be decoded against those of `i` is at most `η` (`hinc`). -/
noncomputable def addOptPos (s : Stage) (hT : s.T = 3) (hL : s.jL = 0) (hA : s.jA = 1) (hS : s.jS = 2)
    (R Rd : ℕ) (hRpos : 0 < R) (hRdpos : 0 < Rd) (η : ℝ) (hη0 : 0 ≤ η)
    (dg : ℕ → ℕ → ℕ) (hdg : ∀ i < s.n, ∀ c' < R, 2 * dg i c' < Rd)
    (hinj : ∀ i < s.n, ∀ c₁ < R, ∀ c₂ < R, dg i c₁ = dg i c₂ → c₁ = c₂)
    (hinc : ∀ i < s.n, (Nat.card {j : ℕ // j < s.n ∧ ¬ ∀ c₁ < R, ∀ c₂ < R, ∀ c₁' < R, ∀ c₂' < R,
      dg i c₁ + dg j c₂ = dg i c₁' + dg j c₂' → dg i c₁ = dg i c₁' ∧ dg j c₂ = dg j c₂'} : ℝ) ≤
        η * s.n)
    (X0 : ℕ) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) (Cv : ℝ)
    (hCv : 0 < Cv) (hX0 : 0 < X0) (hX0le : X0 ≤ s.X0) (hXstep : ∀ i < s.n, X0 ≤ step i)
    (hcop : ∀ i < s.n, ∀ j < s.n, i ≠ j → Nat.Coprime (step i) (step j))
    (hU : s.U₂ * (Rd) ≤ 4 ^ s.h)
    (hup : ∀ i < s.n, ∀ w, ∀ x < X0,
      2 * (step i * x + shift i w) < 4 ^ s.h / (s.U₂ * (Rd)) + 1)
    (hvol_ge : (2 : ℝ) ^ s.h ≤ Cv * ((s.n : ℝ) * s.S * X0 * s.P * R))
    (hvol_le : (s.n : ℝ) * s.S * X0 * s.P * R ≤ Cv * 2 ^ s.h) : Stage :=
  have hUpos : 0 < s.U₂ * (Rd) := by
    have h0 : 0 < s.U₂ := by
      rcases Nat.eq_zero_or_pos s.U₂ with h | h
      · have := s.hAq_ge
        rw [h, zero_mul] at this
        exact absurd this (not_le.2 (by positivity))
      · exact h
    positivity
  have hrad : ∀ k < 3, (if k = 3 then Rd else s.rad k) = s.rad k := by
    intro k hk
    rw [ite_eq_right (by omega)]
  have hprod : (∏ k ∈ range 4, (if k = 3 then Rd else s.rad k)) =
      s.U₂ * (Rd) := by
    rw [Finset.prod_range_succ, s.hU, hT]
    congr 1
  have hb4 : (∏ k ∈ range 4, ((if k = 3 then R else 1 : ℕ) : ℝ)) = R := by
    simp
  { s with
    T := 4
    U₂ := s.U₂ * (Rd)
    Aq := 4 ^ s.h / (s.U₂ * (Rd)) + 1
    X0 := X0
    rad := fun k => if k = 3 then Rd else s.rad k
    step := step
    shift := shift
    b := fun k => if k = 3 then R else 1
    dg := fun _ => dg
    η := η
    Cv := Cv
    hη := hη0
    hCv := hCv
    hjL := by omega
    hjA := by omega
    hjS := by omega
    hU := hprod.symm
    hAq_ge := by
      have h1 := Nat.div_add_mod (4 ^ s.h) (s.U₂ * (Rd))
      have h2 := Nat.mod_lt (4 ^ s.h) hUpos
      rw [Nat.mul_add, mul_one]
      omega
    hAq_le := by
      have h1 := Nat.mul_div_le (4 ^ s.h) (s.U₂ * (Rd))
      rw [Nat.mul_add, mul_one]
      omega
    hX0 := hX0
    hXstep := hXstep
    hcop := hcop
    hup := hup
    hlab := fun i hi => by
      simp only [ite_eq_right (show s.jL ≠ 3 by omega)]
      exact s.hlab i hi
    hsec := fun i hi => by
      simp only [ite_eq_right (show s.jS ≠ 3 by omega)]
      exact s.hsec i hi
    hradA := by
      simp only [ite_eq_right (show s.jA ≠ 3 by omega)]
      exact s.hradA
    hb := fun k => by
      split_ifs
      · exact hRpos
      · exact one_pos
    hb_spec := by
      refine ⟨?_, ?_, ?_⟩
      · exact ite_eq_right (by omega)
      · exact ite_eq_right (by omega)
      · exact ite_eq_right (by omega)
    hdg := fun k hk h1 h2 h3 i hi c' hc => by
      have hk3 : k = 3 := by omega
      simp only [ite_eq_left hk3] at hc ⊢
      exact hdg i hi c' hc
    hdg_inj := fun k hk h1 h2 h3 i hi c₁ hc₁ c₂ hc₂ h => by
      have hk3 : k = 3 := by omega
      simp only [ite_eq_left hk3] at hc₁ hc₂
      exact hinj i hi c₁ hc₁ c₂ hc₂ h
    hincompat := fun i hi => by
      refine le_trans ?_ (hinc i hi)
      have hfin : Finite {j : ℕ // j < s.n ∧ ¬ ∀ k < 4, k ≠ s.jL → k ≠ s.jA → k ≠ s.jS →
          ∀ c₁ < (if k = 3 then R else 1), ∀ c₂ < (if k = 3 then R else 1),
          ∀ c₁' < (if k = 3 then R else 1), ∀ c₂' < (if k = 3 then R else 1),
          dg i c₁ + dg j c₂ = dg i c₁' + dg j c₂' →
            dg i c₁ = dg i c₁' ∧ dg j c₂ = dg j c₂'} :=
        Finite.of_injective (fun a => (⟨a.1, a.2.1⟩ : Fin s.n)) fun a b h =>
          Subtype.ext (by simpa using congrArg Fin.val h)
      have hfin' : Finite {j : ℕ // j < s.n ∧ ¬ ∀ c₁ < R, ∀ c₂ < R, ∀ c₁' < R, ∀ c₂' < R,
          dg i c₁ + dg j c₂ = dg i c₁' + dg j c₂' → dg i c₁ = dg i c₁' ∧ dg j c₂ = dg j c₂'} :=
        Finite.of_injective (fun a => (⟨a.1, a.2.1⟩ : Fin s.n)) fun a b h =>
          Subtype.ext (by simpa using congrArg Fin.val h)
      have := Nat.card_le_card_of_injective
        (fun a : {j : ℕ // j < s.n ∧ ¬ ∀ k < 4, k ≠ s.jL → k ≠ s.jA → k ≠ s.jS →
          ∀ c₁ < (if k = 3 then R else 1), ∀ c₂ < (if k = 3 then R else 1),
          ∀ c₁' < (if k = 3 then R else 1), ∀ c₂' < (if k = 3 then R else 1),
          dg i c₁ + dg j c₂ = dg i c₁' + dg j c₂' →
            dg i c₁ = dg i c₁' ∧ dg j c₂ = dg j c₂'} =>
          (⟨a.1, a.2.1, fun hall => a.2.2 (fun k hk h1 h2 h3 c₁ hc₁ c₂ hc₂ c₁' hc₁' c₂' hc₂' h => by
            have hk3 : k = 3 := by omega
            rw [ite_eq_left hk3] at hc₁ hc₂ hc₁' hc₂'
            exact hall c₁ hc₁ c₂ hc₂ c₁' hc₁' c₂' hc₂' h)⟩ :
            {j : ℕ // j < s.n ∧ ¬ ∀ c₁ < R, ∀ c₂ < R, ∀ c₁' < R, ∀ c₂' < R,
              dg i c₁ + dg j c₂ = dg i c₁' + dg j c₂' → dg i c₁ = dg i c₁' ∧ dg j c₂ = dg j c₂'}))
        (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
      exact_mod_cast this
    hoffX := fun i hi j hj hij σ hσ a w hw x hx z =>
      s.hoffX i hi j hj hij σ hσ a w hw x (lt_of_lt_of_le hx hX0le) z
    hoffY := fun i hi j hj hij σ τ hσ hτ a w hw x hx z =>
      s.hoffY i hi j hj hij σ τ hσ hτ a w hw x (lt_of_lt_of_le hx hX0le) z
    hvol_ge := by rw [hb4]; exact hvol_ge
    hvol_le := by rw [hb4]; exact hvol_le }


end Stage

end CillerueloQuasiSidon
