import Conjectures.PCFAvailability

/-! Joint failure bound over the first trial and the schedule. -/

namespace PCF
open Finset Real
noncomputable section

def initialCost (Q R : ℕ) (α ε : ℝ) :=
  (Q+1:ℝ)*exp (-(α^2/16)*Q) + exp (-((α^3)^2/16)*Q) +
    2*R*exp (-((ε^2/(2*R))^2/16)*Q)

variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  [Fintype W] [Nonempty W] {N : V → Finset V} {A : V → Finset C}
  {R Q : ℕ} {α a ε : ℝ} {draw : V → W → Option C}

theorem FirstLaw.initial_tail [NeZero R] (h : FirstLaw A Q α draw)
    (he : 0 < ε) (hea : ε ≤ α) (hb : α ≤ 1/8) (hc : α ≤ a^2/32)
    (simple : Simple N) (deg : ∀ i, (N i).card ≤ Q) (x : V) :
    prob (fun z : (V → W) × (V → Fin R) =>
      ¬ Initial N A (keep N (proposals draw z.1)) z.2 Q a α ε x) ≤ initialCost Q R α ε := by
  let B (u : V → W) := 2*α*Q < ((proposers (proposals draw u) (N x)).card:ℝ) ∨
    ¬ Reserve N A (keep N (proposals draw u)) Q a α x
  have ha := he.trans_le hea
  have hB : prob B ≤ (Q+1:ℝ)*exp (-(α^2/16)*Q) + exp (-((α^3)^2/16)*Q) := by
    unfold B
    exact (prob_or _ _).trans ((add_le_add
      (h.proposer_tail ha (by linarith) (N x) Q (deg x))
      (h.reserve_tail ha hb hc simple deg x)).trans (le_of_eq (by ring)))
  refine le_trans (prob_condition _ B (b:=2*R*exp (-((ε^2/(2*R))^2/16)*Q))
    (by positivity) ?_) (add_le_add_left hB _)
  intro u hu
  obtain ⟨count,hr⟩ := not_or.mp hu
  have hs : (N x).card ≤ 2*Q := by have := deg x; omega
  refine (prob_mono ?_).trans
    (scheduled_tail (keep N (proposals draw u)) (N x) Q hs (by positivity : 0 < ε^2)
      (pow_le_one₀ he.le (by linarith)))
  intro σ bad hs
  exact bad ⟨le_trans (Nat.cast_le.mpr (card_le_card (proposers_keep _ _ _)))
    (le_of_not_gt count),not_not.mp hr,hs⟩

theorem Initial.usable [NeZero R] {f : V → Option C} {σ : V → Fin R} {x : V}
    (h : Initial N A f σ Q a α ε x)
    (size : (A x).card = Q) (deg : (N x).card ≤ Q) (he : 0 < ε) (hea : ε ≤ α)
    (ha : α ≤ 1/8) (ω : Tape V C) (i : ℕ) (hi : i ≤ R) (ht : ε ≤ 1 - (i:ℝ)/R) :
    ε/2*Q ≤ (spare N A (stage N A f σ ω i) x).card := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg (α:=ℝ) Q))
    (h.lower size deg he hea ω i hi ht)
  calc
    _ = 1/2*ε := by ring
    _ ≤ _ := mul_le_mul (by linarith) ht he.le (by linarith)

end
end PCF
