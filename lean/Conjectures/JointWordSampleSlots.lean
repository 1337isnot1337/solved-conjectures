import Conjectures.JointWordIndexCycles

/-! Push forward uniform samples with replacement along the slot
index. Evaluate the resulting countable sum using point masses. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {P J G : Type} {k m N : ℕ}

variable {V : Type} [Fintype V]

theorem chance_fiber (π : V → P) (r : Fin k → P) :
    fraction (fun p : Fin k → V => π ∘ p = r) =
      chance (fun a => fraction (fun i => π i = a)) r := by
  simp only [← mean_event,uniformMean,chance,prod_div_distrib,Fintype.prod_sum]
  rw [Fintype.card_fun,Nat.cast_pow,prod_const,card_univ]
  refine congrArg (· / _) (sum_congr rfl fun p _ => ?_)
  rw [Fintype.prod_boole]
  by_cases he : π ∘ p = r
  · rw [ite_eq_left he,ite_eq_left (show ∀ i, π (p i) = r i from fun i => congrFun he i)]
  · rw [ite_eq_right he,ite_eq_right (show ¬ ∀ i, π (p i) = r i from mt funext he)]

theorem sum_image (π : V → P) (F : P → ℝ) :
    HasSum (fun a => fraction (fun i => π i = a) * F a)
      (uniformMean fun i => F (π i)) := by
  have h := hasSum_sum (s := univ) (fun i _ => hasSum_ite_eq' (π i) (F (π i)))
  have hd := h.div_const (Fintype.card V : ℝ)
  refine hd.congr_fun ?_
  intro a
  rw [← mean_event,uniformMean,div_mul_eq_mul_div,Finset.sum_mul]
  refine congrArg (· / _) (sum_congr rfl fun i _ => ?_)
  by_cases e : π i = a
  · subst a
    simp
  simp [e]

theorem sample_slots (H : Reading (Fin k) m → ℝ) (N : ℕ) :
    markedSample (N := N) H = onTagged (draw H) N := by
  funext W
  obtain ⟨π,hr,hm,hf⟩ := index_cycles W
  have hread (p : Fin k → Fin (N+1)) :
      readSample m W p = recordDraw (tagged m N W) (π ∘ p) := by
    refine Prod.ext ?_ ?_
    · funext i j
      exact propext (hr _ _)
    · funext j
      change (cycleLength W (p j) : ZMod m) =
        (gridParts N (rankedCycles N W (π (p j))) : ZMod m)
      rw [hm,localMass,tag_length]
  have h := sum_image (fun p : Fin k → Fin (N+1) => π ∘ p)
    (fun r => H (recordDraw (tagged m N W) r))
  simp only [chance_fiber, hf, ← hread] at h
  exact h.tsum_eq.symm

theorem sampled_steps [NeZero m] {M : ℝ} {H : Reading (Fin k) m → ℝ}
    (hM : 0 ≤ M) (hH : ∀ r, |H r| ≤ M)
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (W : ∀ n, Perm (Fin (d n+1)))
    {a : SlotState ℕ (ZMod m)} (ha : Matches (fun n => tagged m (d n) (W n)) a) (r : ℕ) :
    Tendsto (fun n => (oneCut^[r] (markedSample H)) (W n))
      atTop (𝓝 ((slotKernel insertFront)^[r] (draw H) a)) := by
  simp_rw [sample_slots]
  exact draw_steps hM hH hd W ha r


end
end FerayNonpower.Joint
