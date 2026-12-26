import Conjectures.CillerueloQuasiSidon.StageAppendAuto
import Mathlib.Tactic

/-!
# Filling a trivial position of a stage

`Stage.fillPos` is `Stage.appendPos` for a position `m < T` that is trivial (radix `1`, one choice)
and is not the label, plane or secondary position: it turns the position into one of radix `Rd` with
`R` choices and digits `dg i c`, so that the radices of the positions above are multiplied by `Rd`.
The discarded proportion grows by the proportion `η` of the new position.
`Stage.addTrivSec` appends a trivial position at the top and makes it the secondary position (when
the old secondary position is trivial), which frees the old one for `fillPos`.
-/

open Finset

namespace CillerueloQuasiSidon

lemma prod_ite_fill {M : Type*} [CommMonoid M] (T m : ℕ) (hm : m < T) (f : ℕ → M) (R : M)
    (hf : f m = 1) :
    ∏ k ∈ range T, (if k = m then R else f k) = (∏ k ∈ range T, f k) * R := by
  rw [← Finset.mul_prod_erase (range T) (fun k => if k = m then R else f k) (mem_range.2 hm),
    ← Finset.mul_prod_erase (range T) f (mem_range.2 hm)]
  have : ∏ k ∈ (range T).erase m, (if k = m then R else f k) = ∏ k ∈ (range T).erase m, f k :=
    Finset.prod_congr rfl fun k hk => ite_eq_right (Finset.ne_of_mem_erase hk)
  rw [this, hf]
  simp [mul_comm]

namespace Stage

/-- **Filling a trivial position** of a stage. See the module docstring. -/
noncomputable def fillPos (s : Stage) (m : ℕ) (hm : m < s.T) (hmL : m ≠ s.jL) (hmA : m ≠ s.jA)
    (hmS : m ≠ s.jS) (hrm : s.rad m = 1) (hbm : s.b m = 1)
    (R Rd : ℕ) (hRpos : 0 < R) (hRdpos : 0 < Rd) (η : ℝ)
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
  have hprod : (∏ k ∈ range s.T, (if k = m then Rd else s.rad k)) = s.U₂ * Rd := by
    rw [prod_ite_fill s.T m hm s.rad Rd hrm, s.hU]
  have hbprod : (∏ k ∈ range s.T, (((if k = m then R else s.b k : ℕ)) : ℝ)) =
      (∏ k ∈ range s.T, (s.b k : ℝ)) * R := by
    have : ∀ k, (((if k = m then R else s.b k : ℕ)) : ℝ) = if k = m then (R : ℝ) else (s.b k : ℝ) :=
      fun k => by split_ifs <;> rfl
    simp only [this]
    exact prod_ite_fill s.T m hm (fun k => (s.b k : ℝ)) (R : ℝ) (by rw [hbm]; simp)
  have hjL := s.hjL
  have hjA := s.hjA
  have hjS := s.hjS
  { s with
    U₂ := s.U₂ * Rd
    Aq := 4 ^ s.h / (s.U₂ * Rd) + 1
    X0 := X0
    rad := fun k => if k = m then Rd else s.rad k
    step := step
    shift := shift
    b := fun k => if k = m then R else s.b k
    dg := fun k => if k = m then dg else s.dg k
    η := s.η + η
    Cv := Cv
    hη := add_nonneg s.hη hη0
    hCv := hCv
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
      simp only [ite_eq_right (show s.jL ≠ m from hmL.symm)]
      exact s.hlab i hi
    hsec := fun i hi => by
      simp only [ite_eq_right (show s.jS ≠ m from hmS.symm)]
      exact s.hsec i hi
    hradA := by
      simp only [ite_eq_right (show s.jA ≠ m from hmA.symm)]
      exact s.hradA
    hb := fun k => by
      split_ifs
      · exact hRpos
      · exact s.hb k
    hb_spec := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [ite_eq_right (show s.jL ≠ m from hmL.symm)]
        exact s.hb_spec.1
      · simp only [ite_eq_right (show s.jA ≠ m from hmA.symm)]
        exact s.hb_spec.2.1
      · simp only [ite_eq_right (show s.jS ≠ m from hmS.symm)]
        exact s.hb_spec.2.2
    hdg := fun k hk h1 h2 h3 i hi c' hc => by
      by_cases hk3 : k = m
      · simp only [ite_eq_left hk3] at hc ⊢
        exact hdg i hi c' hc
      · simp only [ite_eq_right hk3] at hc ⊢
        exact s.hdg k hk h1 h2 h3 i hi c' hc
    hdg_inj := fun k hk h1 h2 h3 i hi c₁ hc₁ c₂ hc₂ h => by
      by_cases hk3 : k = m
      · simp only [ite_eq_left hk3] at hc₁ hc₂ h
        exact hinj i hi c₁ hc₁ c₂ hc₂ h
      · simp only [ite_eq_right hk3] at hc₁ hc₂ h
        exact s.hdg_inj k hk h1 h2 h3 i hi c₁ hc₁ c₂ hc₂ h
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
      by_cases hk3 : k = m
      · simp only [ite_eq_left hk3] at hc₁ hc₂ hc₁' hc₂' h ⊢
        exact hcon.2 hj.1 c₁ hc₁ c₂ hc₂ c₁' hc₁' c₂' hc₂' h
      · simp only [ite_eq_right hk3] at hc₁ hc₂ hc₁' hc₂' h ⊢
        exact hcon.1 hj.1 k hk h1 h2 h3 c₁ hc₁ c₂ hc₂ c₁' hc₁' c₂' hc₂' h
    hoffX := fun i hi j hj hij σ hσ a w hw x hx z =>
      s.hoffX i hi j hj hij σ hσ a w hw x (lt_of_lt_of_le hx hX0le) z
    hoffY := fun i hi j hj hij σ τ hσ hτ a w hw x hx z =>
      s.hoffY i hi j hj hij σ τ hσ hτ a w hw x (lt_of_lt_of_le hx hX0le) z
    hvol_ge := by rw [hbprod]; exact hvol_ge
    hvol_le := by rw [hbprod]; exact hvol_le }

/-- **Filling a trivial position** with `X' = autoX`, steps `stepFun n X'`, shifts at most `X'^2` and volume
constant `2 c`. See the module docstring. -/
noncomputable def fillAuto (s : Stage) (m : ℕ) (hm : m < s.T) (hmL : m ≠ s.jL) (hmA : m ≠ s.jA)
    (hmS : m ≠ s.jS) (hrm : s.rad m = 1) (hbm : s.b m = 1) (c R Rd : ℕ) (hc : 0 < c) (hRpos : 0 < R)
    (hRdpos : 0 < Rd) (η : ℝ) (hη0 : 0 ≤ η) (dg : ℕ → ℕ → ℕ)
    (hdg : ∀ i < s.n, ∀ c' < R, 2 * dg i c' < Rd)
    (hinj : ∀ i < s.n, ∀ c₁ < R, ∀ c₂ < R, dg i c₁ = dg i c₂ → c₁ = c₂)
    (hinc : ∀ i < s.n, (Nat.card {j : ℕ // j < s.n ∧ ¬ ∀ c₁ < R, ∀ c₂ < R, ∀ c₁' < R, ∀ c₂' < R,
      dg i c₁ + dg j c₂ = dg i c₁' + dg j c₂' → dg i c₁ = dg i c₁' ∧ dg j c₂ = dg j c₂'} : ℝ) ≤
        η * s.n)
    (hX : c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R) ≤ 2 ^ s.h)
    (hDD : 10 * (s.U₂ * Rd) ≤ (c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R)) ^ 2)
    (hX0le : autoX s c R ≤ s.X0)
    (hpr : s.n ≤ ((Ioc (autoX s c R) (4 * autoX s c R)).filter Nat.Prime).card)
    (shift : ℕ → ℕ → ℕ) (hshift : ∀ i w, shift i w ≤ autoX s c R ^ 2) : Stage :=
  have spec := autoX_spec s c R hc hRpos hX
  have steps := stepFun_spec hpr
  have hcast : (∏ k ∈ range s.T, (s.b k : ℝ)) = ((∏ k ∈ range s.T, s.b k : ℕ) : ℝ) := by
    push_cast; rfl
  have hUle : s.U₂ * Rd ≤ 4 ^ s.h := by
    have h1 : (c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R)) ^ 2 ≤ 4 ^ s.h := by
      rw [sq, show (4 : ℕ) ^ s.h = 2 ^ s.h * 2 ^ s.h by rw [← mul_pow]; norm_num]
      exact Nat.mul_le_mul hX hX
    omega
  s.fillPos m hm hmL hmA hmS hrm hbm R Rd hRpos hRdpos η hη0 dg hdg hinj hinc (autoX s c R) (stepFun s.n (autoX s c R))
    shift (2 * c) (by positivity) spec.1 hX0le (fun i hi => (steps.1 i hi).2.1.le)
    (fun i hi j hj hij => (Nat.coprime_primes (steps.1 i hi).1 (steps.1 j hj).1).2
      (fun e => hij (steps.2 i hi j hj e)))
    hUle
    (fun i hi w x hx => by
      refine Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by
        have := s.hAq_ge
        have h0 : 0 < s.U₂ := by
          rcases Nat.eq_zero_or_pos s.U₂ with h | h
          · rw [h, zero_mul] at this
            exact absurd this (not_le.2 (by positivity))
          · exact h
        positivity)).2 ?_)
      have h1 := (steps.1 i hi).2.2
      have h2 : (stepFun s.n (autoX s c R) i * x) ≤ 4 * (autoX s c R * autoX s c R) := by
        rw [← mul_assoc]; exact Nat.mul_le_mul h1 hx.le
      have h3 : (autoX s c R * (c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R))) *
          (autoX s c R * (c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R))) ≤ 4 ^ s.h := by
        rw [show (4 : ℕ) ^ s.h = 2 ^ s.h * 2 ^ s.h by rw [← mul_pow]; norm_num]
        exact Nat.mul_le_mul spec.2.1 spec.2.1
      set Dn := c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R)
      set X := autoX s c R
      have h5 : shift i w ≤ X * X := (hshift i w).trans (le_of_eq (sq X))
      have h4 : 2 * (stepFun s.n X i * x + shift i w) * (s.U₂ * Rd) ≤ (X * Dn) * (X * Dn) := by
        have : 2 * (stepFun s.n X i * x + shift i w) ≤ 10 * (X * X) := by omega
        calc 2 * (stepFun s.n X i * x + shift i w) * (s.U₂ * Rd) ≤ 10 * (X * X) * (s.U₂ * Rd) :=
            Nat.mul_le_mul_right _ this
          _ = (X * X) * (10 * (s.U₂ * Rd)) := by ring
          _ ≤ (X * X) * (Dn ^ 2) := Nat.mul_le_mul_left _ (by omega)
          _ = (X * Dn) * (X * Dn) := by ring
      exact le_trans h4 h3)
    (by
      rw [hcast]
      have h := spec.2.2
      have : (2 : ℝ) ^ s.h ≤ 2 * (autoX s c R : ℝ) * (c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R)) := by
        exact_mod_cast (by rw [mul_assoc]; exact h : 2 ^ s.h ≤ 2 * autoX s c R * (c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R)))
      push_cast at this ⊢
      linarith)
    (by
      rw [hcast]
      have h := spec.2.1
      have hn : (autoX s c R * (c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R)) : ℕ) ≤ 2 ^ s.h := h
      have : ((s.n : ℝ) * s.S * autoX s c R * s.P * (((∏ k ∈ range s.T, s.b k : ℕ) : ℝ) * R)) ≤
          2 * c * 2 ^ s.h := by
        have h1 : s.n * s.S * autoX s c R * s.P * ((∏ k ∈ range s.T, s.b k) * R) ≤ 2 ^ s.h := by
          refine le_trans ?_ hn
          have : s.n * s.S * autoX s c R * s.P * ((∏ k ∈ range s.T, s.b k) * R) =
              autoX s c R * (s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R)) := by ring
          rw [this]
          exact Nat.mul_le_mul_left _ (by
            have : c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R) =
              c * (s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R)) := by ring
            rw [this]
            exact Nat.le_mul_of_pos_left _ hc)
        have h2 : (s.n : ℝ) * s.S * autoX s c R * s.P * (((∏ k ∈ range s.T, s.b k : ℕ) : ℝ) * R) ≤
            2 ^ s.h := by exact_mod_cast h1
        have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
        nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) s.h]
      push_cast at this ⊢
      linarith)


/-- An evenly assigned options position filled in with `fillAuto`, in a position of any radix
`Rd ≥ 2 q`. -/
noncomputable def fillOptionsAssignedAuto (s : Stage) (m : ℕ) (hm : m < s.T) (hmL : m ≠ s.jL) (hmA : m ≠ s.jA)
    (hmS : m ≠ s.jS) (hrm : s.rad m = 1) (hbm : s.b m = 1) (q : ℕ) [hq : Fact q.Prime] (lam : ZMod q)
    (hlam : lam ≠ 0) (R k Rd : ℕ) (hk : 0 < k) (hRpos : 0 < R) (hR : R ≤ q) (hRd : 2 * q ≤ Rd)
    (A : ℕ → ℕ) (hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r'))
    (hAR : ∀ r < k, R ≤ A r) (hAq : ∀ r < k, ∀ r' < k, (A r + A r') * R < q)
    (c : ℕ) (hc : 0 < c)
    (hX : c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R) ≤ 2 ^ s.h)
    (hDD : 10 * (s.U₂ * Rd) ≤ (c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R)) ^ 2)
    (hX0le : autoX s c R ≤ s.X0)
    (hpr : s.n ≤ ((Ioc (autoX s c R) (4 * autoX s c R)).filter Nat.Prime).card)
    (shift : ℕ → ℕ → ℕ) (hshift : ∀ i w, shift i w ≤ autoX s c R ^ 2) : Stage :=
  have : NeZero q := ⟨hq.out.ne_zero⟩
  have hnpos : (0 : ℝ) < s.n := by have := s.hn; positivity
  s.fillAuto m hm hmL hmA hmS hrm hbm c R Rd hc hRpos (by have := hq.out.pos; omega)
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
    hX hDD hX0le hpr shift hshift


/-- **A new trivial secondary position.** If the secondary position has radix `1`, a trivial
position is appended at the top and becomes the secondary position; the old one is a trivial
ordinary position (one choice, digit `0`), free for `fillPos`. -/
noncomputable def addTrivSec (s : Stage) (h1 : s.rad s.jS = 1) : Stage :=
  have hjL := s.hjL
  have hjA := s.hjA
  have hjS := s.hjS
  have hprod : (∏ k ∈ range (s.T + 1), (if k = s.T then 1 else s.rad k)) = s.U₂ := by
    rw [Finset.prod_range_succ, ite_eq_left rfl, mul_one, s.hU]
    exact Finset.prod_congr rfl fun k hk => ite_eq_right (by rw [mem_range] at hk; omega)
  have hbprod : (∏ k ∈ range (s.T + 1), (((if k = s.T then 1 else s.b k : ℕ)) : ℝ)) =
      ∏ k ∈ range s.T, (s.b k : ℝ) := by
    rw [Finset.prod_range_succ]
    have e : (((if s.T = s.T then 1 else s.b s.T : ℕ)) : ℝ) = 1 := by simp
    rw [e, mul_one]
    exact Finset.prod_congr rfl fun k hk => by
      rw [ite_eq_right (by rw [mem_range] at hk; omega)]
  { s with
    T := s.T + 1
    jS := s.T
    rad := fun k => if k = s.T then 1 else s.rad k
    b := fun k => if k = s.T then 1 else s.b k
    dg := fun k => if k = s.T ∨ k = s.jS then fun _ _ => 0 else s.dg k
    hjL := by omega
    hjA := by omega
    hjS := by omega
    hLS := by omega
    hAS := by omega
    hU := hprod.symm
    hlab := fun i hi => by
      simp only [ite_eq_right (show s.jL ≠ s.T by omega)]
      exact s.hlab i hi
    hsec := fun i hi => by
      have := s.hsec i hi
      rw [h1] at this
      simp only [ite_true]
      omega
    hradA := by
      simp only [ite_eq_right (show s.jA ≠ s.T by omega)]
      exact s.hradA
    hb := fun k => by
      split_ifs
      · exact one_pos
      · exact s.hb k
    hb_spec := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [ite_eq_right (show s.jL ≠ s.T by omega)]
        exact s.hb_spec.1
      · simp only [ite_eq_right (show s.jA ≠ s.T by omega)]
        exact s.hb_spec.2.1
      · simp
    hdg := fun k hk h1' h2' h3' i hi c hc => by
      by_cases hk3 : k = s.jS
      · simp only [hk3, ite_true, or_true]
        have : s.rad s.jS = 1 := h1
        simp only [ite_eq_right (show s.jS ≠ s.T by omega), this]
        omega
      · have hkT : k ≠ s.T := h3'
        simp only [hk3, hkT, or_self, ite_false] at hc ⊢
        exact s.hdg k (by omega) h1' h2' hk3 i hi c hc
    hdg_inj := fun k hk h1' h2' h3' i hi c₁ hc₁ c₂ hc₂ h => by
      by_cases hk3 : k = s.jS
      · have : s.b s.jS = 1 := s.hb_spec.2.2
        simp only [hk3, ite_eq_right (show s.jS ≠ s.T by omega), this] at hc₁ hc₂
        omega
      · have hkT : k ≠ s.T := h3'
        simp only [hk3, hkT, or_self, ite_false] at hc₁ hc₂ h
        exact s.hdg_inj k (by omega) h1' h2' hk3 i hi c₁ hc₁ c₂ hc₂ h
    hincompat := fun i hi => by
      classical
      have old := s.hincompat i hi
      rw [card_subtype_lt] at old ⊢
      refine le_trans (Nat.cast_le.2 (card_le_card ?_)) old
      intro j hj
      rw [mem_filter] at hj ⊢
      refine ⟨hj.1, fun hold => hj.2 ?_⟩
      intro k hk h1' h2' h3' c₁ hc₁ c₂ hc₂ c₁' hc₁' c₂' hc₂' h
      by_cases hk3 : k = s.jS
      · subst hk3
        simp
      · have hkT : k ≠ s.T := h3'
        simp only [hk3, hkT, or_self, ite_false] at hc₁ hc₂ hc₁' hc₂' h ⊢
        exact hold k (by omega) h1' h2' hk3 c₁ hc₁ c₂ hc₂ c₁' hc₁' c₂' hc₂' h
    hvol_ge := by rw [hbprod]; exact s.hvol_ge
    hvol_le := by rw [hbprod]; exact s.hvol_le }

end Stage

end CillerueloQuasiSidon
