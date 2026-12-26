import Conjectures.CillerueloQuasiSidon.StageOptions2
import Conjectures.CillerueloQuasiSidon.StageLine
import Mathlib.Tactic

/-!
# Appending a position to a stage with any number of positions

`Stage.addOptPos` and `Stage.addLine` need a stage with three lower positions. `Stage.appendPos`
appends a position of radix `Rd` with `R` choices and digits `dg i c` to a stage with any number
of positions, so that it can be applied repeatedly: the discarded proportion grows by the
proportion `η` of the new position. It gives the old stage of a consolidation, which carries an
option position and two line positions above the label, plane and secondary positions.
`Stage.appendOptions` and `Stage.appendLine` are its two cases, with the digit conditions
discharged (`option_hinc`, `lineDigit_add_decode`).
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

/-- **Appending a position** to a stage. See the module docstring. -/
noncomputable def appendPos (s : Stage) (R Rd : ℕ) (hRpos : 0 < R) (hRdpos : 0 < Rd) (η : ℝ)
    (hη0 : 0 ≤ η) (dg : ℕ → ℕ → ℕ) (hdg : ∀ i < s.n, ∀ c' < R, 2 * dg i c' < Rd)
    (hinj : ∀ i < s.n, ∀ c₁ < R, ∀ c₂ < R, dg i c₁ = dg i c₂ → c₁ = c₂)
    (hinc : ∀ i < s.n, (Nat.card {j : ℕ // j < s.n ∧ ¬ ∀ c₁ < R, ∀ c₂ < R, ∀ c₁' < R, ∀ c₂' < R,
      dg i c₁ + dg j c₂ = dg i c₁' + dg j c₂' → dg i c₁ = dg i c₁' ∧ dg j c₂ = dg j c₂'} : ℝ) ≤
        η * s.n)
    (X0 : ℕ) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) (Cv : ℝ)
    (hCv : 0 < Cv) (hX0 : 0 < X0) (hX0le : X0 ≤ s.X0) (hXstep : ∀ i < s.n, X0 ≤ step i)
    (hcop : ∀ i < s.n, ∀ j < s.n, i ≠ j → Nat.Coprime (step i) (step j))
    (hU : s.U₂ * Rd ≤ 4 ^ s.h)
    (hup : ∀ i < s.n, ∀ w, ∀ x < X0,
      2 * (step i * x + shift i w) < 4 ^ s.h / (s.U₂ * Rd) + 1)
    (hvol_ge : (2 : ℝ) ^ s.h ≤
      Cv * ((s.n : ℝ) * s.S * X0 * s.P * ((∏ k ∈ range s.T, (s.b k : ℝ)) * R)))
    (hvol_le : (s.n : ℝ) * s.S * X0 * s.P * ((∏ k ∈ range s.T, (s.b k : ℝ)) * R) ≤
      Cv * 2 ^ s.h) : Stage :=
  have hUpos : 0 < s.U₂ * Rd := by
    have h0 : 0 < s.U₂ := by
      rcases Nat.eq_zero_or_pos s.U₂ with h | h
      · have := s.hAq_ge
        rw [h, zero_mul] at this
        exact absurd this (not_le.2 (by positivity))
      · exact h
    positivity
  have hprod : (∏ k ∈ range (s.T + 1), (if k = s.T then Rd else s.rad k)) = s.U₂ * Rd := by
    rw [Finset.prod_range_succ, s.hU, ite_eq_left rfl]
    congr 1
    exact Finset.prod_congr rfl fun k hk => ite_eq_right (by rw [mem_range] at hk; omega)
  have hbprod : (∏ k ∈ range (s.T + 1), (((if k = s.T then R else s.b k) : ℕ) : ℝ)) =
      (∏ k ∈ range s.T, (s.b k : ℝ)) * R := by
    rw [Finset.prod_range_succ, ite_eq_left rfl]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by
      rw [ite_eq_right (by rw [mem_range] at hk; omega)]
  have hjL := s.hjL
  have hjA := s.hjA
  have hjS := s.hjS
  { s with
    T := s.T + 1
    U₂ := s.U₂ * Rd
    Aq := 4 ^ s.h / (s.U₂ * Rd) + 1
    X0 := X0
    rad := fun k => if k = s.T then Rd else s.rad k
    step := step
    shift := shift
    b := fun k => if k = s.T then R else s.b k
    dg := fun k => if k = s.T then dg else s.dg k
    η := s.η + η
    Cv := Cv
    hη := add_nonneg s.hη hη0
    hCv := hCv
    hjL := by omega
    hjA := by omega
    hjS := by omega
    hU := hprod.symm
    hAq_ge := by
      have h1 := Nat.div_add_mod (4 ^ s.h) (s.U₂ * Rd)
      have h2 := Nat.mod_lt (4 ^ s.h) hUpos
      rw [Nat.mul_add, mul_one]
      omega
    hAq_le := by
      have h1 := Nat.mul_div_le (4 ^ s.h) (s.U₂ * Rd)
      rw [Nat.mul_add, mul_one]
      omega
    hX0 := hX0
    hXstep := hXstep
    hcop := hcop
    hup := hup
    hlab := fun i hi => by
      simp only [ite_eq_right (show s.jL ≠ s.T by omega)]
      exact s.hlab i hi
    hsec := fun i hi => by
      simp only [ite_eq_right (show s.jS ≠ s.T by omega)]
      exact s.hsec i hi
    hradA := by
      simp only [ite_eq_right (show s.jA ≠ s.T by omega)]
      exact s.hradA
    hb := fun k => by
      split_ifs
      · exact hRpos
      · exact s.hb k
    hb_spec := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [ite_eq_right (show s.jL ≠ s.T by omega)]
        exact s.hb_spec.1
      · simp only [ite_eq_right (show s.jA ≠ s.T by omega)]
        exact s.hb_spec.2.1
      · simp only [ite_eq_right (show s.jS ≠ s.T by omega)]
        exact s.hb_spec.2.2
    hdg := fun k hk h1 h2 h3 i hi c' hc => by
      by_cases hk3 : k = s.T
      · simp only [ite_eq_left hk3] at hc ⊢
        exact hdg i hi c' hc
      · simp only [ite_eq_right hk3] at hc ⊢
        exact s.hdg k (by omega) h1 h2 h3 i hi c' hc
    hdg_inj := fun k hk h1 h2 h3 i hi c₁ hc₁ c₂ hc₂ h => by
      by_cases hk3 : k = s.T
      · simp only [ite_eq_left hk3] at hc₁ hc₂ h
        exact hinj i hi c₁ hc₁ c₂ hc₂ h
      · simp only [ite_eq_right hk3] at hc₁ hc₂ h
        exact s.hdg_inj k (by omega) h1 h2 h3 i hi c₁ hc₁ c₂ hc₂ h
    hincompat := fun i hi => by
      classical
      have old := s.hincompat i hi
      have new := hinc i hi
      rw [card_subtype_lt] at old new ⊢
      rw [add_mul]
      refine le_trans (Nat.cast_le.2 (le_trans (card_le_card ?_) (card_union_le _ _)))
        (by rw [Nat.cast_add]; exact add_le_add old new)
      intro j hj
      rw [mem_union, mem_filter, mem_filter]
      rw [mem_filter] at hj
      by_contra hcon
      rw [not_or, not_and, not_and, not_not, not_not] at hcon
      refine hj.2 fun k hk h1 h2 h3 c₁ hc₁ c₂ hc₂ c₁' hc₁' c₂' hc₂' h => ?_
      by_cases hk3 : k = s.T
      · simp only [ite_eq_left hk3] at hc₁ hc₂ hc₁' hc₂' h ⊢
        exact hcon.2 hj.1 c₁ hc₁ c₂ hc₂ c₁' hc₁' c₂' hc₂' h
      · simp only [ite_eq_right hk3] at hc₁ hc₂ hc₁' hc₂' h ⊢
        exact hcon.1 hj.1 k (by omega) h1 h2 h3 c₁ hc₁ c₂ hc₂ c₁' hc₁' c₂' hc₂' h
    hoffX := fun i hi j hj hij σ hσ a w hw x hx z =>
      s.hoffX i hi j hj hij σ hσ a w hw x (lt_of_lt_of_le hx hX0le) z
    hoffY := fun i hi j hj hij σ τ hσ hτ a w hw x hx z =>
      s.hoffY i hi j hj hij σ τ hσ hτ a w hw x (lt_of_lt_of_le hx hX0le) z
    hvol_ge := by rw [hbprod]; exact hvol_ge
    hvol_le := by rw [hbprod]; exact hvol_le }

/-- An options position appended to any stage (`Stage.addOptions` without the three positions). -/
noncomputable def appendOptions (s : Stage) (q : ℕ) [hq : Fact q.Prime] (lam : ZMod q)
    (hlam : lam ≠ 0) (R : ℕ) (hR : R ≤ q) (hRpos : 0 < R) (a : ℕ → ℕ)
    (hunit : ∀ j < s.n, (a j : ZMod q) ≠ 0)
    (hinj : ∀ i < s.n, ∀ j < s.n, (a i : ZMod q) = (a j : ZMod q) → i = j)
    (X0 : ℕ) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) (Cv : ℝ)
    (hCv : 0 < Cv) (hX0 : 0 < X0) (hX0le : X0 ≤ s.X0) (hXstep : ∀ i < s.n, X0 ≤ step i)
    (hcop : ∀ i < s.n, ∀ j < s.n, i ≠ j → Nat.Coprime (step i) (step j))
    (hU : s.U₂ * (2 * q) ≤ 4 ^ s.h)
    (hup : ∀ i < s.n, ∀ w, ∀ x < X0,
      2 * (step i * x + shift i w) < 4 ^ s.h / (s.U₂ * (2 * q)) + 1)
    (hvol_ge : (2 : ℝ) ^ s.h ≤
      Cv * ((s.n : ℝ) * s.S * X0 * s.P * ((∏ k ∈ range s.T, (s.b k : ℝ)) * R)))
    (hvol_le : (s.n : ℝ) * s.S * X0 * s.P * ((∏ k ∈ range s.T, (s.b k : ℝ)) * R) ≤
      Cv * 2 ^ s.h) : Stage :=
  have : NeZero q := ⟨hq.out.ne_zero⟩
  s.appendPos R (2 * q) hRpos (by have := hq.out.pos; omega)
    ((2 * R) ^ 2 / s.n) (by positivity) (fun i c => optDigit q lam (a i) c)
    (fun i _ c _ => by have := optDigit_lt q lam (a i) c; omega)
    (fun i hi c₁ hc₁ c₂ hc₂ h => optDigit_inj q hlam (hunit i hi) hR hc₁ hc₂ h)
    (option_hinc q hlam R s.n hR (by have := s.hn; omega) a hunit hinj)
    X0 step shift Cv hCv hX0 hX0le hXstep hcop hU hup hvol_ge hvol_le

/-- A line position of slopes `c + i` appended to any stage. The only label whose line cannot be
decoded against that of `i` is `i` itself, so `η = 1 / n`. -/
noncomputable def appendLine (s : Stage) (c L : ℕ) [Fact L.Prime] (hcL : c + s.n ≤ L)
    (X0 : ℕ) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) (Cv : ℝ)
    (hCv : 0 < Cv) (hX0 : 0 < X0) (hX0le : X0 ≤ s.X0) (hXstep : ∀ i < s.n, X0 ≤ step i)
    (hcop : ∀ i < s.n, ∀ j < s.n, i ≠ j → Nat.Coprime (step i) (step j))
    (hU : s.U₂ * (4 * L ^ 2) ≤ 4 ^ s.h)
    (hup : ∀ i < s.n, ∀ w, ∀ x < X0,
      2 * (step i * x + shift i w) < 4 ^ s.h / (s.U₂ * (4 * L ^ 2)) + 1)
    (hvol_ge : (2 : ℝ) ^ s.h ≤
      Cv * ((s.n : ℝ) * s.S * X0 * s.P * ((∏ k ∈ range s.T, (s.b k : ℝ)) * L)))
    (hvol_le : (s.n : ℝ) * s.S * X0 * s.P * ((∏ k ∈ range s.T, (s.b k : ℝ)) * L) ≤
      Cv * 2 ^ s.h) : Stage :=
  have : NeZero L := ⟨(Fact.out : L.Prime).ne_zero⟩
  s.appendPos L (4 * L ^ 2) (Fact.out : L.Prime).pos (by have := (Fact.out : L.Prime).pos; positivity)
    (1 / s.n) (by positivity) (fun i c' => lineDigit L (c + i) c')
    (fun i _ c' _ => ptPack_double_lt _)
    (fun i _ c₁ h₁ c₂ h₂ h => lineDigit_inj h₁ h₂ h)
    (fun i hi => by
      have hsub : Nat.card {j : ℕ // j < s.n ∧ ¬ ∀ c₁ < L, ∀ c₂ < L, ∀ c₁' < L, ∀ c₂' < L,
          lineDigit L (c + i) c₁ + lineDigit L (c + j) c₂ =
            lineDigit L (c + i) c₁' + lineDigit L (c + j) c₂' →
          lineDigit L (c + i) c₁ = lineDigit L (c + i) c₁' ∧
            lineDigit L (c + j) c₂ = lineDigit L (c + j) c₂'} ≤ 1 := by
        have : ∀ Q : ℕ → Prop, Finite {j : ℕ // j < s.n ∧ Q j} := fun Q =>
          Finite.of_injective (fun a => (⟨a.1, a.2.1⟩ : Fin s.n)) fun a b h =>
            Subtype.ext (by simpa using congrArg Fin.val h)
        refine Finite.card_le_one_iff_subsingleton.2 ⟨fun a b => ?_⟩
        have key : ∀ j, (j < s.n ∧ ¬ ∀ c₁ < L, ∀ c₂ < L, ∀ c₁' < L, ∀ c₂' < L,
            lineDigit L (c + i) c₁ + lineDigit L (c + j) c₂ =
              lineDigit L (c + i) c₁' + lineDigit L (c + j) c₂' →
            lineDigit L (c + i) c₁ = lineDigit L (c + i) c₁' ∧
              lineDigit L (c + j) c₂ = lineDigit L (c + j) c₂') → j = i := by
          rintro j ⟨hj, hbad⟩
          by_contra hne
          refine hbad fun c₁ hc₁ c₂ hc₂ c₁' hc₁' c₂' hc₂' h => ?_
          obtain ⟨e1, e2⟩ := lineDigit_add_decode (L := L) (i := c + i) (j := c + j) (by omega)
            (by omega) (by omega) hc₁ hc₂ hc₁' hc₂' h
          rw [e1, e2]
          exact ⟨rfl, rfl⟩
        exact Subtype.ext ((key a.1 a.2).trans (key b.1 b.2).symm)
      have hn0 : (s.n : ℝ) ≠ 0 := by
        have := s.hn
        positivity
      rw [one_div, inv_mul_cancel₀ hn0]
      exact_mod_cast hsub)
    X0 step shift Cv hCv hX0 hX0le hXstep hcop hU hup hvol_ge hvol_le

/-- **Options assigned evenly to labels** (positions.md, "Assigning options"): label `i` gets the
option of the step `A (i % k)`, the `A r`, `r < k`, being pairwise coprime with no carries
(`(A r + A r') R < q`). The proportion `(n / k + 1) / n` of labels sharing an option is the `η` of
the new position. -/
noncomputable def appendOptionsAssigned (s : Stage) (q : ℕ) [hq : Fact q.Prime] (lam : ZMod q)
    (hlam : lam ≠ 0) (R k : ℕ) (hk : 0 < k) (hRpos : 0 < R) (hR : R ≤ q) (A : ℕ → ℕ)
    (hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r'))
    (hAR : ∀ r < k, R ≤ A r) (hAq : ∀ r < k, ∀ r' < k, (A r + A r') * R < q)
    (X0 : ℕ) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) (Cv : ℝ)
    (hCv : 0 < Cv) (hX0 : 0 < X0) (hX0le : X0 ≤ s.X0) (hXstep : ∀ i < s.n, X0 ≤ step i)
    (hcop : ∀ i < s.n, ∀ j < s.n, i ≠ j → Nat.Coprime (step i) (step j))
    (hU : s.U₂ * (2 * q) ≤ 4 ^ s.h)
    (hup : ∀ i < s.n, ∀ w, ∀ x < X0,
      2 * (step i * x + shift i w) < 4 ^ s.h / (s.U₂ * (2 * q)) + 1)
    (hvol_ge : (2 : ℝ) ^ s.h ≤
      Cv * ((s.n : ℝ) * s.S * X0 * s.P * ((∏ k ∈ range s.T, (s.b k : ℝ)) * R)))
    (hvol_le : (s.n : ℝ) * s.S * X0 * s.P * ((∏ k ∈ range s.T, (s.b k : ℝ)) * R) ≤
      Cv * 2 ^ s.h) : Stage :=
  have : NeZero q := ⟨hq.out.ne_zero⟩
  have hnpos : (0 : ℝ) < s.n := by have := s.hn; positivity
  s.appendPos R (2 * q) hRpos (by have := hq.out.pos; omega)
    (((s.n / k + 1 : ℕ) : ℝ) / s.n) (by positivity)
    (fun i c => optDigit q lam (A (i % k)) c)
    (fun i _ c _ => by have := optDigit_lt q lam (A (i % k)) c; omega)
    (fun i hi c₁ hc₁ c₂ hc₂ h => by
      have hu : (A (i % k) : ZMod q) ≠ 0 := by
        have hi' : i % k < k := Nat.mod_lt _ hk
        intro h0
        rw [ZMod.natCast_eq_zero_iff] at h0
        have h1 := Nat.le_of_dvd (by have := hAR _ hi'; omega) h0
        have := hAq _ hi' _ hi'
        nlinarith [hAR _ hi']
      exact optDigit_inj q hlam hu hR hc₁ hc₂ h)
    (fun i hi => by
      rw [div_mul_cancel₀ _ hnpos.ne']
      exact option_hinc_assigned q hlam R s.n k hk A hco hAR hAq i hi)
    X0 step shift Cv hCv hX0 hX0le hXstep hcop hU hup hvol_ge hvol_le

end Stage

end CillerueloQuasiSidon
