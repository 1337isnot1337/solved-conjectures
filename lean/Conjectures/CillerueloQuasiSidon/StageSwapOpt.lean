import Conjectures.CillerueloQuasiSidon.StageSwap
import Conjectures.CillerueloQuasiSidon.StageLineOpt
import Mathlib.Tactic

/-!
# Injectivity is unchanged by exchanging two positions, for stages with five positions

`Stage.crs_inj_transport`: let `s'`, `t'` be stages whose marks, digits and upper parts are those of
`s`, `t` up to a bijection of the marks `φ`, `ψ` and a permutation `σ` of the five lower positions.
If the sum is injective on the retained pairs of `s`, `t`, it is injective on those of `s'`, `t'`.
This is `crs_inj_swapPlane` for the exchange of the positions `1` and `3` of stages with an options
position `2` (`Stage.optify` of a stage and of its `swapPlane`), which are not themselves
`swapPlane` of a stage with four positions.
-/

open Finset

namespace CillerueloQuasiSidon

lemma pack_congr_rad (M M' u : ℕ → ℕ) (t : ℕ) (h : ∀ k < t, M k = M' k) :
    pack M u t = pack M' u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [pack]
    rw [ih (fun k hk => h k (by omega))]
    congr 1
    exact congrArg (· * u t) (Finset.prod_congr rfl fun j hj => h j (by rw [mem_range] at hj; omega))

namespace Stage

theorem crs_inj_transport (s t s' t' : Stage) (σ : ℕ → ℕ) (hσ : ∀ k < 5, σ k < 5)
    (hσσ : ∀ k < 5, σ (σ k) = k) (hT : s.T = 5) (hT' : t.T = 5) (hu : s'.T = 5) (hv : t'.T = 5)
    (φ : s'.Mk → s.Mk) (ψ : t'.Mk → t.Mk) (hφi : Function.Injective φ)
    (hψi : Function.Injective ψ) (hWs : s'.W = s.W)
    (hφm : ∀ a μ, μ ∈ s'.marks a → φ μ ∈ s.marks a) (hψv : ∀ ν, t'.Valid ν → t.Valid (ψ ν))
    (hφs : ∀ μ, (φ μ).1.1 = μ.1.1 ∧ (φ μ).2.1 = μ.2.1 ∧ (φ μ).2.2.1 = μ.2.2.1 ∧
      (φ μ).2.2.2.1 = μ.2.2.2.1)
    (hψs : ∀ ν, (ψ ν).1.1 = ν.1.1 ∧ (ψ ν).2.1 = ν.2.1 ∧ (ψ ν).2.2.1 = ν.2.2.1 ∧
      (ψ ν).2.2.2.1 = ν.2.2.2.1)
    (hφd : ∀ μ, ∀ k < 5, s'.digit μ k = s.digit (φ μ) (σ k))
    (hψd : ∀ ν, ∀ k < 5, t'.digit ν k = t.digit (ψ ν) (σ k))
    (hAq : s'.Aq = s.Aq) (hstep : s'.step = s.step) (hshift : s'.shift = s.shift)
    (hU : s'.U₂ = s.U₂) (hAq2 : t'.Aq = t.Aq) (hstep2 : t'.step = t.step)
    (hshift2 : t'.shift = t.shift) (hU2 : t'.U₂ = t.U₂) (hUts : t.U₂ = s.U₂)
    (hrad : t.rad = s.rad) (hrads : ∀ k < 5, s'.rad k = s.rad (σ k))
    (hradt : ∀ k < 5, t'.rad k = t.rad (σ k))
    (h : ∀ (μ μ' : s.Mk) (ν ν' : t.Mk), Crs s t μ ν → Crs s t μ' ν' →
      s.val μ + t.val ν = s.val μ' + t.val ν' → μ = μ' ∧ ν = ν')
    (μ μ' : s'.Mk) (ν ν' : t'.Mk) (hc : Crs s' t' μ ν) (hc' : Crs s' t' μ' ν')
    (hsum : s'.val μ + t'.val ν = s'.val μ' + t'.val ν') : μ = μ' ∧ ν = ν' := by
  have hrv : ∀ k < 5, t'.rad k = s'.rad k := by
    intro k hk
    rw [hradt k hk, hrads k hk, hrad]
  have hvU : t'.U₂ = s'.U₂ := by rw [hU2, hU, hUts]
  have back : ∀ (μ : s'.Mk) (ν : t'.Mk), Crs s' t' μ ν → Crs s t (φ μ) (ψ ν) := by
    rintro μ ν ⟨⟨a, h1, h2, h3⟩, h4⟩
    exact ⟨⟨a, by rw [← hWs]; exact h1, by rw [← hWs]; exact h2, hφm a μ h3⟩, hψv ν h4⟩
  have split : ∀ (μ μ' : s'.Mk) (ν ν' : t'.Mk), s'.Valid μ → s'.Valid μ' → t'.Valid ν →
      t'.Valid ν' → s'.val μ + t'.val ν = s'.val μ' + t'.val ν' →
      (s'.Aq * μ.2.1 + s'.step μ.1.1 * μ.2.2.1 + s'.shift μ.1.1 μ.2.1) +
          (t'.Aq * ν.2.1 + t'.step ν.1.1 * ν.2.2.1 + t'.shift ν.1.1 ν.2.1) =
        (s'.Aq * μ'.2.1 + s'.step μ'.1.1 * μ'.2.2.1 + s'.shift μ'.1.1 μ'.2.1) +
          (t'.Aq * ν'.2.1 + t'.step ν'.1.1 * ν'.2.2.1 + t'.shift ν'.1.1 ν'.2.1) ∧
      s'.lower μ + t'.lower ν = s'.lower μ' + t'.lower ν' := by
    intro μ μ' ν ν' hμ hμ' hν hν' e
    have q1 := s'.two_mul_lower_lt hμ
    have q2 := s'.two_mul_lower_lt hμ'
    have q3 := t'.two_mul_lower_lt hν
    have q4 := t'.two_mul_lower_lt hν'
    rw [hvU] at q3 q4
    refine split_sum (U₂ := s'.U₂) (by omega) (by omega) ?_
    unfold val markVal at e
    rw [hvU] at e
    linear_combination e
  have hv1 := (crs_valid hc).1
  have hv2 := (crs_valid hc).2
  have hv1' := (crs_valid hc').1
  have hv2' := (crs_valid hc').2
  obtain ⟨hup, hlow⟩ := split μ μ' ν ν' hv1 hv1' hv2 hv2' hsum
  have hdig : ∀ k < 5, s'.digit μ k + t'.digit ν k = s'.digit μ' k + t'.digit ν' k := by
    have sm : ∀ (μ : s'.Mk) (ν : t'.Mk), s'.Valid μ → t'.Valid ν →
        ∀ k < 5, s'.digit μ k + t'.digit ν k < s'.rad k := by
      intro μ ν hμ hν k hk
      have h1 := s'.digit_double_lt hμ k (by omega)
      have h2 := t'.digit_double_lt hν k (by omega)
      rw [hrv k hk] at h2
      omega
    refine pack_add_digits s'.rad _ _ _ _ 5 (sm μ ν hv1 hv2) (sm μ' ν' hv1' hv2') ?_
    have e : ∀ (μ : s'.Mk) (ν : t'.Mk),
        pack s'.rad (s'.digit μ) 5 + pack s'.rad (t'.digit ν) 5 = s'.lower μ + t'.lower ν := by
      intro μ ν
      unfold lower
      rw [hu, hv]
      congr 1
      exact (pack_congr_rad _ _ _ 5 hrv).symm
    rw [e, e, hlow]
  have hdig' : ∀ k < 5,
      s.digit (φ μ) k + t.digit (ψ ν) k = s.digit (φ μ') k + t.digit (ψ ν') k := by
    intro k hk
    have := hdig _ (hσ k hk)
    rwa [hφd μ _ (hσ k hk), hφd μ' _ (hσ k hk), hψd ν _ (hσ k hk), hψd ν' _ (hσ k hk),
      hσσ k hk] at this
  have hlow' : ∀ (a : s.Mk) (b : t.Mk),
      s.lower a + t.lower b = pack s.rad (fun k => s.digit a k + t.digit b k) 5 := by
    intro a b
    unfold lower
    rw [hT, hT', hrad, pack_add]
  have hsum' : s.val (φ μ) + t.val (ψ ν) = s.val (φ μ') + t.val (ψ ν') := by
    have el : s.lower (φ μ) + t.lower (ψ ν) = s.lower (φ μ') + t.lower (ψ ν') := by
      rw [hlow', hlow']
      have : ∀ j ≤ 5, pack s.rad (fun k => s.digit (φ μ) k + t.digit (ψ ν) k) j =
          pack s.rad (fun k => s.digit (φ μ') k + t.digit (ψ ν') k) j := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ih =>
          intro hj
          simp only [pack]
          rw [ih (by omega), hdig' j (by omega)]
      exact this 5 le_rfl
    have hup' : (s.Aq * μ.2.1 + s.step μ.1.1 * μ.2.2.1 + s.shift μ.1.1 μ.2.1) +
          (t.Aq * ν.2.1 + t.step ν.1.1 * ν.2.2.1 + t.shift ν.1.1 ν.2.1) =
        (s.Aq * μ'.2.1 + s.step μ'.1.1 * μ'.2.2.1 + s.shift μ'.1.1 μ'.2.1) +
          (t.Aq * ν'.2.1 + t.step ν'.1.1 * ν'.2.2.1 + t.shift ν'.1.1 ν'.2.1) := by
      simpa only [hAq, hstep, hshift, hAq2, hstep2, hshift2] using hup
    obtain ⟨a1, a2, a3, a4⟩ := hφs μ
    obtain ⟨b1, b2, b3, b4⟩ := hφs μ'
    obtain ⟨c1, c2, c3, c4⟩ := hψs ν
    obtain ⟨d1, d2, d3, d4⟩ := hψs ν'
    unfold val markVal
    rw [hUts]
    simp only [a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2, d3]
    linear_combination s.U₂ * hup' + el
  obtain ⟨r1, r2⟩ := h _ _ _ _ (back μ ν hc) (back μ' ν' hc') hsum'
  exact ⟨hφi r1, hψi r2⟩

end Stage

end CillerueloQuasiSidon
