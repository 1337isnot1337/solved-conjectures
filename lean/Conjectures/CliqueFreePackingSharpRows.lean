import Conjectures.CliqueFreePackingSharpLineTail

/-! Restored inverse row survival. Each proposal affects just one row. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

variable {B V S A : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {f : Weights B k V}
    {q : Cell B k V → ℝ} {π : S → ℝ} {a : Rates} {U μ : ℝ}

theorem twice_le (hU : 10 ≤ U) : 2*U ≤ U^20 :=
  le_trans (by nlinarith : 2*U ≤ U^2) (Gap.power hU (by decide))

def rowCharge (D : B → Board k V) (U : ℝ) (b : B) :=
  firstCost (D b).rows (fun r => Sharp.line D b (.inl r)) (fun _ => 1) (2*U/k)

namespace Safety
variable (safe : Safety D f q a U μ)
include safe

theorem k_pos : 0 < (k:ℝ) :=
  pos_of_mul_pos_left (zero_lt_one.trans_le safe.size) safe.tails.light.le

private theorem row_bound (rare : Rare (trimmed G D) q D a.θ) (b : B)
    (ω : Cell B k V → Bool) (r : Fin k) (hr : r ∈ (D b).rows) :
    0 ≤ retain q (Sharp.line D b (.inl r)) ω / (k*f.πr b r) ∧
    retain q (Sharp.line D b (.inl r)) ω / (k*f.πr b r) ≤ 2*U/k := by
  have hp : 0 < f.πr b r := safe.positive (z:=.inl r) (inl_mem_disjSum.mpr hr)
  have hl : 1 ≤ f.πr b r * U := safe.lower b (.inl r) (inl_mem_disjSum.mpr hr)
  obtain ⟨lo,hi⟩ := rare.retain_bound (S:=Sharp.line D b (.inl r)) (rare.rate b (.inl r)) ω
  have hk := safe.k_pos
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [← mul_assoc,div_mul_cancel₀ _ hk.ne']
  linarith

private theorem row_osc (rare : Rare (trimmed G D) q D a.θ) (b : B) :
    Oscillation (rowCharge D U b) (rowFlag q D f b) := by
  intro i ω ω' eq
  have h := Gap.sum_gap (x:=fun _ => 1) (fun _ => zero_le_one)
    (fun r => Sharp.line D b (.inl r)) i (safe.row_bound rare b ω) (safe.row_bound rare b ω')
    (fun _ _ hi => congrArg (· / _) (retain_reads q fun j hj =>
      eq j (by rintro rfl; exact hi hj)))
  simpa only [rowFlag,rowCharge,firstCost,one_mul] using h

variable [Fintype A]
private theorem row_cost (rare : Rare (trimmed G D) q D a.θ) (b : B) :
    Charges q (fun _ : A => 0) (rowCharge D U b) U μ a.θ := by
  have hk := safe.k_pos
  have hu : 0 < U := by linarith only [safe.tails.large]
  have hp : 0 ≤ 2*U/k := by positivity
  refine ⟨fun _ => safe.tails.cap_pos.le,?_,by simp; positivity,?_⟩
  · intro i
    have hd : Set.PairwiseDisjoint (↑(D b).rows) (fun r => Sharp.line D b (.inl r)) := by
      intro r _ s _ ne
      exact disjoint_left.mpr fun _ hr hs => ne ((resource_iff.mp hr).2.symm.trans
        (resource_iff.mp hs).2)
    refine (first_cap (x:=fun _ => 1) hp zero_le_one (fun _ _ => le_rfl)
      (distinct_reads hd i)).trans ?_
    rw [mul_one,mul_one,cap]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (twice_le safe.tails.large) safe.tails.light.le)
    rw [div_le_iff₀ hk,mul_assoc,mul_comm μ]
    exact le_mul_of_one_le_right (by positivity) safe.size
  have sub : ((D b).rows.card:ℝ) ≤ k := by
    exact_mod_cast (card_le_univ (D b).rows).trans_eq (Fintype.card_fin _)
  refine (first_rate (x:=fun _ => 1) (F:=fun r => Sharp.line D b (.inl r)) hp
    (fun _ => zero_le_one) (fun r _ => rare.rate b (.inl r))).trans ?_
  rw [rate,mul_comm _ a.θ]
  refine mul_le_mul_of_nonneg_left ?_ rare.pos
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact (mul_le_mul_of_nonneg_left sub hp).trans
    ((div_mul_cancel₀ _ hk.ne').le.trans (twice_le safe.tails.large))

variable [DecidableEq B] [DecidableEq V] [DecidableEq A] [Fintype S] [Nonempty S]

theorem row_tail (hp : ∀ s, 0 ≤ π s) (hs : ∑ s, π s = 1)
    (rare : Rare (trimmed G D) q D a.θ) (light : ∀ i, mass f.x (trimmed G D i) ≤ a.R)
    (b : B) :
    prob (trialLaw π q) (univ.filter fun u : Trial A (Cell B k V) S => a.E/10 <
      |rowFlag q D f b (kept G D u.2) - mean (law q) (rowFlag q D f b)|) ≤ miss U μ a.E := by
  have hm : mean (trialLaw π q) (fun u : Trial A (Cell B k V) S => rowFlag q D f b u.2) =
      mean (law q) (rowFlag q D f b) := by
    rw [trialLaw_mean]
    exact expect_const (groupLaw π) (groupLaw_sum (A:=A) hs) (mean (law q) (rowFlag q D f b))
  rw [← hm]
  refine restored_tail safe.tails hp hs rare.nonneg (fun i => (rare.lt_one i).le)
    (rivals_bound rare safe.dom light) (safe.row_cost rare b)
    ⟨fun ω _ _ _ _ => by simp,fun _ => safe.row_osc rare b⟩ ?_
  intro u
  have e := removal (safe.row_osc rare b) (rivals G D) u.2
  simpa only [rowFlag,retain_kept] using e

end Safety
end
end CliqueFreePacking.Sharp
