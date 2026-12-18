module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsNear.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsFiniteTail
public import Conjectures.Erdos66DigitsRisk

/-! Simultaneous near-stage concentration at all integer targets.
The cutoff on D may depend on the requested accuracy. The lower
bound on L is fixed as a function of c and D before that choice. -/

@[expose] public section
open Finset Filter Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit
variable {V : Type*} {q D z r κ : ℕ} {N : NearData V q}
    {S : Finset V} {p : V → ℝ} {L P ε W c β η : ℝ}

theorem NearData.Sized.tail (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hD : 2 ≤ D) (hL : threshold c D ≤ L) (hP : P^2 ≤ L)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hη : 20*β ≤ η)
    (hr : Scale.rate c ≤ β*D) (he : 8192 ≤ Scale.exponent c β*D) :
    eventMass S.powerset (bernoulliWeight S p)
      (fun C ↦ ∃ n : ℕ, η*L < N.error c C n) ≤ exp (-Scale.exponent c β * L) := by
  have H : Scale c L P ε W D z κ :=
    ⟨hc,hD,hL,hP,h.data.bound,h.positions,h.tol_nonneg,h.tol,h.step_low,h.step_high,h.start⟩
  have ht := H.valid hβ hβ' hr
  refine le_trans (eventMass_mono (bernoulli_law S p hs.prob).nonneg ?_)
    ((h.simultaneous hs hc H.L_pos.le ht).trans (H.risk_le hβ hβ' he))
  rintro C _ ⟨n,hn⟩
  exact ⟨n,((H.loss_le hr).trans (mul_le_mul_of_nonneg_right hη H.L_pos.le)).trans_lt hn⟩

theorem near_tail (V : Type*) (hc : 0 < c) (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ D : ℕ in atTop,
      ∀ {q : ℕ} {N : NearData V q} {S : Finset V} {p : V → ℝ}
        {L P ε W : ℝ} {z r κ : ℕ},
        N.Sized D L P ε W z r κ → N.Sampling c S p →
        threshold c D ≤ L → P^2 ≤ L →
        eventMass S.powerset (bernoulliWeight S p)
          (fun C ↦ ∃ n : ℕ, η*L < N.error c C n) ≤ exp (-γ * L) := by
  let β := min 1 (η/20)
  have hβ : 0 < β := lt_min zero_lt_one (by positivity)
  have hβ' : β ≤ 1 := min_le_left _ _
  have hβη : 20*β ≤ η := by linarith [show β ≤ η/20 from min_le_right _ _]
  have he := Scale.exponent_pos hc hβ
  obtain ⟨a,ha⟩ := exists_nat_gt (Scale.rate c / β)
  obtain ⟨b,hb⟩ := exists_nat_gt (8192 / Scale.exponent c β)
  refine ⟨_,he,?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop a, eventually_ge_atTop b]
    with D hD ha' hb'
  intro q N S p L P ε W z r κ hd hs hl hp
  refine hd.tail hs hc hD hl hp hβ hβ' hβη ?_ ?_
  · rw [mul_comm]
    exact (div_le_iff₀ hβ).mp (ha.le.trans (Nat.cast_le.mpr ha'))
  · rw [mul_comm]
    exact (div_le_iff₀ he).mp (hb.le.trans (Nat.cast_le.mpr hb'))

end Erdos66.Digit
