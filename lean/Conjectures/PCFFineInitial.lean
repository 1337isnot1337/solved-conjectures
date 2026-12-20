import Conjectures.PCFFineSchedule

/-! Failures on the test, its two subfamilies and its vertices. -/

namespace PCF.Fine
open Finset
noncomputable section

variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  [Fintype W] [Nonempty W] {N : V → Finset V} {A : V → Finset C}
  {R Q s : ℕ} [NeZero R] {α a ε : ℝ} {draw : V → W → Option C}

theorem initial_fail (h : FirstLaw A Q α draw)
    (he : 0 < ε) (hea : ε ≤ α) (hb : α ≤ 1/8) (hc : α ≤ a^2/32)
    (simple : Simple N) (deg : ∀ i, (N i).card ≤ Q) (hs : s ≤ Q) (U : Finset V) :
    prob (fun z : (V → W) × (V → Fin R) =>
      ¬ (∀ x ∈ U, Initial N A (keep N (proposals draw z.1)) z.2 Q a α ε x)) ≤
      U.card * price α ε R Q s :=
  fail_all (b:= price α ε R Q s) U (fun x (z : (V → W) × (V → Fin R)) => Initial N A (keep N (proposals draw z.1)) z.2 Q a α ε x)
    (fun x _ => (h.initial_tail (R:=R) he hea hb hc simple deg x).trans (price_initial h.pos hs))

theorem singles_fail (h : FirstLaw A Q α draw) (ha : 0 < α) (hb : α ≤ 1/8)
    (simple : Simple N) (deg : ∀ i, (N i).card ≤ Q) (T : Finset V) (ht : T.card ≤ Q) :
    prob (fun z : (V → W) × (V → Fin R) =>
      ¬ α/4*T.card ≤ ((PCF.singles (keep N (proposals draw z.1)) T).card:ℝ)) ≤
      price α ε R Q T.card := by
  rw [prob_fst (fun u : V → W => ¬ α/4*T.card ≤
    ((PCF.singles (keep N (proposals draw u)) T).card:ℝ))]
  simp only [not_le]
  exact (h.singles_tail ha hb simple deg T ht).trans (price_singles h.pos ht)

def tested (N : V → Finset V) (A : V → Finset C) (I : Finset V) (B : V → Finset V)
    (f : V → Option C) (σ : V → Fin R) (Q : ℕ) (a α ε : ℝ) (T : Finset V) : Prop :=
  Scheduled f σ T T.card (ε^2) ∧ (∀ x ∈ T, Initial N A f σ Q a α ε x) ∧
  Scheduled f σ (T \ I.biUnion B) T.card (ε^2) ∧
  Scheduled f σ (T ∩ I.biUnion B) T.card (ε^2) ∧
  ((proposers f T).card:ℝ) ≤ 2*α*T.card ∧
    α/4*T.card ≤ ((PCF.singles f T).card:ℝ)

theorem tested_fail (h : FirstLaw A Q α draw)
    (he : 0 < ε) (hea : ε ≤ α) (hb : α ≤ 1/8) (hc : α ≤ a^2/32)
    (simple : Simple N) (deg : ∀ i, (N i).card ≤ Q) (I : Finset V) (B : V → Finset V)
    (T : Finset V) (ht : T.card ≤ Q) :
    prob (fun z : (V → W) × (V → Fin R) =>
      ¬ tested N A I B (keep N (proposals draw z.1)) z.2 Q a α ε T) ≤
      (5+(Q:ℝ)) * price α ε R Q T.card := by
  let F (u : V → W) := keep N (proposals draw u)
  let P := price α ε R Q T.card
  have sched (U : Finset V) (hu : U ⊆ T) :
      prob (fun z : (V → W) × (V → Fin R) => ¬ Scheduled (F z.1) z.2 U T.card (ε^2)) ≤ P :=
    schedule_fail h.pos he (by linarith) le_rfl U (by have := card_le_card hu; omega) F
  have first := proposer_fail (R:=R) (ε:=ε) h (he.trans_le hea) (by linarith)
    N T le_rfl le_rfl (2*α*T.card) le_rfl
  refine (fail_and (sched T Subset.rfl) (fail_and
    (initial_fail (R:=R) h he hea hb hc simple deg ht T)
    (fail_and (sched _ sdiff_subset) (fail_and (sched _ inter_subset_left)
      (fail_and first (singles_fail (ε:=ε) (R:=R) h (he.trans_le hea) hb simple deg T ht)))))).trans ?_
  have hl := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht : (T.card:ℝ) ≤ Q)
    (show 0 ≤ P from price_nonneg)
  unfold P at *
  linarith only [hl]

end
end PCF.Fine
