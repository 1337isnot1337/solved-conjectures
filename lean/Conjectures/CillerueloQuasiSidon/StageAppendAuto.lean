import Conjectures.CillerueloQuasiSidon.StageAppend
import Conjectures.CillerueloQuasiSidon.OptionAssignment
import Mathlib.Tactic

/-!
# Appending a position with the arithmetic discharged

`Stage.appendAuto` is `Stage.appendPos` with the progression data fixed in terms of one constant
`c`: the number of progression indices is `X' = ⌊2^h / (c n S P B')⌋` where `B'` is the product of
the numbers of choices including the new position, the steps are `stepFun n X'`, the shifts are any
`shift i w ≤ X'^2` and the volume constant is `2 c`. The conditions of `appendPos` on the steps, `hup`, `hU` and
the two volume bounds then follow from three arithmetic hypotheses that do not involve the choice of `h`
beyond `c n S P B' ≤ 2^h`:

* `hDD`: `10 U₂ Rd ≤ (c n S P B')^2` (the new radix is small against the number of marks),
* `hX0le`: the new `X'` is at most the old `X0`,
* `hpr`: `n` primes in `(X', 4X']`.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

/-- The number of progression indices of `appendAuto`. -/
def autoX (s : Stage) (c R : ℕ) : ℕ :=
  2 ^ s.h / (c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R))

lemma autoX_spec (s : Stage) (c R : ℕ) (hc : 0 < c) (hR : 0 < R)
    (hX : c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R) ≤ 2 ^ s.h) :
    0 < autoX s c R ∧
    autoX s c R * (c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R)) ≤ 2 ^ s.h ∧
    2 ^ s.h ≤ 2 * (autoX s c R * (c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R))) := by
  have hb : 0 < ∏ k ∈ range s.T, s.b k := Finset.prod_pos fun k _ => s.hb k
  have hD : 0 < c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R) := by
    have := s.hn
    have := s.hS
    have := s.hP.pos
    positivity
  set D := c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R) with hDdef
  have h1 : autoX s c R * D ≤ 2 ^ s.h := Nat.div_mul_le_self _ _
  have h2 : 2 ^ s.h < (autoX s c R + 1) * D := by
    have := Nat.div_add_mod (2 ^ s.h) D
    have := Nat.mod_lt (2 ^ s.h) hD
    unfold autoX
    rw [← hDdef]
    nlinarith
  have hpos : 0 < autoX s c R := (Nat.le_div_iff_mul_le hD).2 (by simpa using hX)
  refine ⟨hpos, h1, ?_⟩
  nlinarith

/-- **Appending a position** with `X' = autoX`, steps `stepFun n X'`, shifts at most `X'^2` and volume
constant `2 c`. See the module docstring. -/
noncomputable def appendAuto (s : Stage) (c R Rd : ℕ) (hc : 0 < c) (hRpos : 0 < R)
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
  s.appendPos R Rd hRpos hRdpos η hη0 dg hdg hinj hinc (autoX s c R) (stepFun s.n (autoX s c R))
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


/-- Line positions whose slope depends on the class `i % k` of the label, appended with
`appendAuto`: the labels that cannot be decoded against `i` are those of its class. -/
noncomputable def appendSlopesAuto (s : Stage) (t : ℕ → ℕ) (k L : ℕ) [Fact L.Prime] (hk : 0 < k)
    (htL : ∀ r < k, t r < L) (htinj : ∀ r < k, ∀ r' < k, t r = t r' → r = r')
    (cA : ℕ) (hc : 0 < cA)
    (hX : cA * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * L) ≤ 2 ^ s.h)
    (hDD : 10 * (s.U₂ * (4 * L ^ 2)) ≤ (cA * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * L)) ^ 2)
    (hX0le : autoX s cA L ≤ s.X0)
    (hpr : s.n ≤ ((Ioc (autoX s cA L) (4 * autoX s cA L)).filter Nat.Prime).card)
    (shift : ℕ → ℕ → ℕ) (hshift : ∀ i w, shift i w ≤ autoX s cA L ^ 2) : Stage :=
  have : NeZero L := ⟨(Fact.out : L.Prime).ne_zero⟩
  have hnpos : (0 : ℝ) < s.n := by have := s.hn; positivity
  s.appendAuto cA L (4 * L ^ 2) hc (Fact.out : L.Prime).pos
    (by have := (Fact.out : L.Prime).pos; positivity)
    (((s.n / k + 1 : ℕ) : ℝ) / s.n) (by positivity) (fun i c' => lineDigit L (t (i % k)) c')
    (fun i _ c' _ => ptPack_double_lt _)
    (fun i _ c₁ h₁ c₂ h₂ h => lineDigit_inj h₁ h₂ h)
    (fun i hi => by
      rw [div_mul_cancel₀ _ hnpos.ne']
      have hsub : Nat.card {j : ℕ // j < s.n ∧ ¬ ∀ c₁ < L, ∀ c₂ < L, ∀ c₁' < L, ∀ c₂' < L,
          lineDigit L (t (i % k)) c₁ + lineDigit L (t (j % k)) c₂ =
            lineDigit L (t (i % k)) c₁' + lineDigit L (t (j % k)) c₂' →
          lineDigit L (t (i % k)) c₁ = lineDigit L (t (i % k)) c₁' ∧
            lineDigit L (t (j % k)) c₂ = lineDigit L (t (j % k)) c₂'} ≤ s.n / k + 1 := by
        refine le_trans ?_ (card_assigned_le s.n k (i % k))
        rw [← card_subtype_lt]
        have : Finite {j : ℕ // j < s.n ∧ j % k = i % k} :=
          Finite.of_injective (fun a => (⟨a.1, a.2.1⟩ : Fin s.n)) fun a b h =>
            Subtype.ext (by simpa using congrArg Fin.val h)
        refine Nat.card_le_card_of_injective (fun a => ⟨a.1, a.2.1, ?_⟩) (fun a b h =>
          Subtype.ext (by simpa using congrArg Subtype.val h))
        by_contra hne
        have hi' : i % k < k := Nat.mod_lt _ hk
        have hj' : a.1 % k < k := Nat.mod_lt _ hk
        refine a.2.2 fun c₁ hc₁ c₂ hc₂ c₁' hc₁' c₂' hc₂' h => ?_
        obtain ⟨e1, e2⟩ := lineDigit_add_decode (L := L) (htL _ hi') (htL _ hj')
          (fun e => hne (htinj _ hi' _ hj' e).symm) hc₁ hc₂ hc₁' hc₂' h
        rw [e1, e2]
        exact ⟨rfl, rfl⟩
      exact_mod_cast hsub)
    hX hDD hX0le hpr shift hshift

/-- An evenly assigned options position appended with `appendAuto`, in a position of any radix
`Rd ≥ 2 q`. -/
noncomputable def appendOptionsAssignedAuto (s : Stage) (q : ℕ) [hq : Fact q.Prime] (lam : ZMod q)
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
  s.appendAuto c R Rd hc hRpos (by have := hq.out.pos; omega)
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

end Stage

end CillerueloQuasiSidon
