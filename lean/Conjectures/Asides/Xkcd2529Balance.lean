import Conjectures.Asides.Xkcd2529Drift

/-! # Summing the drift over all bridges up to a length cutoff -/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical
noncomputable section

variable {b : Path} {n R : ℕ}

private theorem sum_pair (back d : Bool) (s R n : ℕ) (b : Path) :
    ∑ a ∈ atoms n, W a * spill back d s R (combine back a b) =
      ∑ a ∈ atoms n, W a * pairCost back d s R a b := by
  let F := fun a => W a * spill back d s R (combine back a b)
  have e (a : Path) : W a * pairCost back d s R a b = (F a + F (a.map flipX))/2 := by
    have h : W (a.map flipX) = W a := by rw [W,W,len_map]
    unfold F pairCost
    rw [h]
    ring
  simp_rw [e,div_eq_mul_inv]
  rw [← sum_mul,sum_add_distrib,sum_reflect]
  change ∑ a ∈ atoms n, F a = _
  ring

theorem atom_drift (hb : Valid b) (h : R ≤ n) (back d : Bool) (s : ℕ) :
    ∑ a ∈ atoms n, W a * spill back d s R (combine back a b) ≤
      spill back d s R b + mass (atoms R) * gain back d s R b +
        2 * (moment n - moment R) := by
  let F (a : Path) := W a * pairCost back d s R a b
  have hs : ∑ a ∈ atoms R, F a ≤
      mass (atoms R) * (spill back d s R b + gain back d s R b) := by
    rw [mass,sum_mul]
    exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (short_pair (mem_atoms.mp ha).1 hb
      (mem_atoms.mp ha).2 back d s) (W_pos a).le
  have hl : ∑ a ∈ atoms n, (F a - W a * spill back d s R b - 2 * (W a * len a)) ≤
      ∑ a ∈ atoms R, (F a - W a * spill back d s R b - 2 * (W a * len a)) := by
    apply sum_le_sum_of_subset_of_nonpos (atoms_mono h)
    intro a ha _
    have he := mul_le_mul_of_nonneg_left (long_pair (mem_atoms.mp ha).1.1.1 hb back d s R)
      (W_pos a).le
    unfold F
    linarith
  simp only [sum_sub_distrib,← mul_sum,← sum_mul] at hl
  rw [← mass,← mass,← moment,← moment] at hl
  have he := mul_le_mul_of_nonneg_right (mass_atoms n) (spill_nonneg back d s R b)
  rw [sum_pair]
  change ∑ a ∈ atoms n, F a ≤ _
  linarith

def tailMass (back d : Bool) (n s : ℕ) :=
  ∑ w ∈ pool n, W w * hit back d s w

theorem tail_nonneg (back d : Bool) (n s : ℕ) : 0 ≤ tailMass back d n s :=
  sum_nonneg fun w _ => mul_nonneg (W_pos w).le (bit_nonneg _)

theorem tail_le (back d : Bool) (n s : ℕ) : tailMass back d n s ≤ mass (pool n) :=
  sum_le_sum fun w _ => mul_le_of_le_one_right (W_pos w).le (bit_le _)

theorem balance (h : R ≤ n) (back d : Bool) (s : ℕ) :
    0 ≤ mass (atoms R) * (2*R * (tailMass back d n s - tailMass back d n (s+4*R)) -
      tailMass back d n (s+4*R)) + mass (pool n) * (2*(moment n - moment R)) := by
  let F (w : Path) := W w * spill back d s R w
  have hn (w : Path) : 0 ≤ F w := mul_nonneg (W_pos _).le (spill_nonneg _ _ _ _ _)
  have hh := sum_split back n F hn
  rw [show F [origin] = 0 by simp [F,spill_nil],zero_add,sum_comm] at hh
  have hbig : (∑ w ∈ pool n, F w) ≤ ∑ b ∈ pool n, ∑ a ∈ atoms n, F (combine back a b) :=
    hh.trans (sum_le_sum_of_subset_of_nonneg (pool_mono (Nat.sub_le _ _))
      (fun _ _ _ => sum_nonneg fun _ _ => hn _))
  have e : ∑ w ∈ pool n, F w ≤
      ∑ b ∈ pool n, (F b + mass (atoms R) * (W b * gain back d s R b) +
        W b * (2 * (moment n - moment R))) := by
    apply hbig.trans
    refine sum_le_sum fun b hb => ?_
    have g := (mem_pool.mp hb).1.1
    have e := mul_le_mul_of_nonneg_left (atom_drift g h back d s) (W_pos b).le
    rw [Finset.mul_sum] at e
    refine le_trans (sum_le_sum ?_) (e.trans_eq ?_)
    · intro a ha
      unfold F
      rw [W_combine _ (mem_atoms.mp ha).1.1.1 g]
      exact le_of_eq (by ring)
    · unfold F
      ring
  have hs : (∑ b ∈ pool n, W b * gain back d s R b) =
      2*R * (tailMass back d n s - tailMass back d n (s+4*R)) - tailMass back d n (s+4*R) := by
    rw [tailMass,tailMass,← sum_sub_distrib,Finset.mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold gain; ring
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,hs,← sum_mul,← mass] at e
  linarith

end
end MarbleWalk.Bridges
