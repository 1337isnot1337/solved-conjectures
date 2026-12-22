import Conjectures.PCFFineInitial

namespace PCF.Fine
open Finset
noncomputable section

variable {V C W : Type} [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {R Q s : ℕ} [NeZero R] {α a ε : ℝ} {draw : V → W → Option C}

theorem block_size (blocks : Blocks N A Q a I B) (ha : a ≤ 1/100) {j : V} (hj : j ∈ I) :
    (B j).card ≤ 2*Q := by
  have he := (blocks.block j hj).size.trans
    (mul_le_mul_of_nonneg_right (show 1+7*a ≤ 2 by linarith) (Nat.cast_nonneg (α:=ℝ) Q))
  exact_mod_cast he

def grouped (N : V → Finset V) (A : V → Finset C) (U : Finset V)
    (f : V → Option C) (σ : V → Fin R) (Q : ℕ) (a α ε : ℝ) : Prop :=
  Scheduled f σ U Q (ε^2) ∧ ((proposers f U).card:ℝ) ≤ 4*α*Q ∧
    ∀ x ∈ U, Initial N A f σ Q a α ε x

variable [Fintype V] [Fintype C] [Fintype W] [Nonempty W]

theorem group_fail (h : FirstLaw A Q α draw)
    (he : 0 < ε) (hea : ε ≤ α) (hb : α ≤ 1/8) (hc : α ≤ a^2/32)
    (simple : Simple N) (deg : ∀ i, (N i).card ≤ Q) (hs : s ≤ Q)
    (U : Finset V) (hu : U.card ≤ 2*Q) :
    prob (fun z : (V → W) × (V → Fin R) =>
      ¬ grouped N A U (keep N (proposals draw z.1)) z.2 Q a α ε) ≤
      (2+2*(Q:ℝ)) * price α ε R Q s := by
  have hs' : s ≤ 2*Q := by omega
  have sch := schedule_fail (R:=R) (α:=α) h.pos he (by linarith) hs U hu
    (fun u => keep N (proposals draw u))
  have att := proposer_fail (R:=R) (ε:=ε) h (he.trans_le hea) (by linarith)
    N U hu hs' (4*α*Q) (by push_cast; linarith)
  refine (fail_and sch (fail_and att
    (initial_fail (R:=R) h he hea hb hc simple deg hs U))).trans ?_
  have hl : (U.card:ℝ) ≤ 2*Q := by exact_mod_cast hu
  linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ price α ε R Q s from price_nonneg)]

theorem blocks_fail (h : FirstLaw A Q α draw)
    (he : 0 < ε) (hea : ε ≤ α) (hb : α ≤ 1/8) (hc : α ≤ a^2/32) (ha : a ≤ 1/100)
    (simple : Simple N) (deg : ∀ i, (N i).card ≤ Q) (blocks : Blocks N A Q a I B)
    (T : Finset V) (ht : T.card ≤ Q) :
    prob (fun z : (V → W) × (V → Fin R) => ¬ (∀ j ∈ selected I B T,
      grouped N A (B j) (keep N (proposals draw z.1)) z.2 Q a α ε)) ≤
      Q * ((2+2*(Q:ℝ)) * price α ε R Q T.card) := by
  refine le_trans (fail_all (selected I B T) (fun j (z : (V → W) × (V → Fin R)) =>
    grouped N A (B j) (keep N (proposals draw z.1)) z.2 Q a α ε)
    (fun j hj => group_fail (R:=R) h he hea hb hc simple deg ht (B j)
      (block_size blocks ha (mem_filter.mp hj).1))) ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((selected_card blocks T).trans ht))
    (mul_nonneg (by positivity) price_nonneg)

end
end PCF.Fine
