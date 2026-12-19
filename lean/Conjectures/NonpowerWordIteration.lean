import Conjectures.NonpowerWordStep

/-! The independent list of switches is exactly a fixed iterate of the
one-cut operator. Refresh the last two coordinates and integrate them first. -/

namespace FerayNonpower

open Finset Equiv Equiv.Perm Filter Topology
open scoped Classical Fin.NatCast
noncomputable section

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I] [Nonempty V]

theorem refresh_pair (i : I) (F : (I → V) → (I → V) → ℝ) :
    pairMean F = pairMean (fun u v : V => pairMean (fun x y : I → V =>
      F (Function.update x i u) (Function.update y i v))) := by
  have right (G : (I → V) → (I → V) → ℝ) :
      pairMean G = uniformMean (fun v : V =>
        pairMean (fun x y => G x (Function.update y i v))) := by
    unfold pairMean
    have e (x : I → V) :
        uniformMean (G x) = uniformMean (fun v : V =>
          uniformMean (fun y => G x (Function.update y i v))) :=
      (refresh_mean i (G x)).trans (mean_comm _)
    simp_rw [e]
    exact mean_comm _
  calc
    pairMean F = uniformMean (fun u : V =>
        pairMean (fun x y => F (Function.update x i u) y)) :=
      (refresh_mean i (fun x => uniformMean (F x))).trans (mean_comm _)
    _ = _ := by
      apply congrArg uniformMean
      funext u
      exact right (fun x y => F (Function.update x i u) y)

variable {n N : ℕ} [NeZero n]

def occurrences (w : Fin n → Bool) (b : Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => if w k = b then occurrences w b k + 1 else occurrences w b k

theorem earlier_switches (w : Fin n → Bool) (b : Bool) (x y : Fin n → Fin N)
    (u v : Fin N) (i : Fin n) {k : ℕ} (hk : k ≤ i.val) :
    switches w b (Function.update x i u) (Function.update y i v) k =
      switches w b x y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hn : (k : Fin n) ≠ i := by
      have h : k < n := lt_of_lt_of_le hk i.isLt.le
      intro e
      have he := congrArg Fin.val e
      rw [Fin.val_natCast, Nat.mod_eq_of_lt h] at he
      omega
    rw [switches, switches, Function.update_of_ne hn, Function.update_of_ne hn,
      ih (Nat.le_of_succ_le hk)]

variable [NeZero N]

theorem iterate_cut (w : Fin n → Bool) (b : Bool) (F : Perm (Fin N) → ℝ)
    (W : Perm (Fin N)) {k : ℕ} (hk : k ≤ n) :
    pairMean (fun x y : Fin n → Fin N => F (W * switches w b x y k)) =
      (oneCut^[occurrences w b k] F) W := by
  induction k generalizing W with
  | zero => simp [occurrences,switches,pairMean,mean_const]
  | succ k ih =>
    have hlt : k ≤ n := Nat.le_of_succ_le hk
    let i := (k : Fin n)
    have hi : i.val = k := by rw [Fin.val_natCast, Nat.mod_eq_of_lt hk]
    rw [occurrences]
    by_cases h : w i = b
    · rw [ite_eq_left h, Function.iterate_succ_apply', refresh_pair i]
      unfold oneCut
      apply congrArg pairMean
      funext u v
      have eq (x y : Fin n → Fin N) :
          W * switches w b (Function.update x i u) (Function.update y i v) (k+1) =
          W * swap u v * switches w b x y k := by
        rw [switches, ite_eq_left h, Function.update_self, Function.update_self,
          earlier_switches w b x y u v i hi.ge, mul_assoc]
      simp only [eq]
      exact ih _ hlt
    · rw [ite_eq_right h]
      have eq (x y : Fin n → Fin N) :
          switches w b x y (k+1) = switches w b x y k := by
        rw [switches, ite_eq_right h, one_mul]
      simp only [eq]
      exact ih W hlt

theorem reference_iterate (w : Fin n → Bool) (b : Bool) (F : Perm (Fin N) → ℝ)
    (g : Bool → Perm (Fin N)) :
    referenceChange w b F g = (oneCut^[occurrences w b n] F) (prefixPerm w g n) -
      F (prefixPerm w g n) := by
  rw [← iterate_cut w b F (prefixPerm w g n) le_rfl]
  unfold referenceChange cutChange pairMean
  simp only [mean_sub, mean_const]
  congr!

theorem drift_iterate (w : Fin n → Bool) (b : Bool) (F : Perm (Fin N) → ℝ) :
    drift w b F = uniformMean (fun g : Bool → Perm (Fin N) =>
      (oneCut^[occurrences w b n] F) (prefixPerm w g n) - F (prefixPerm w g n)) := by
  have h := funext (reference_iterate w b F)
  rw [← h]
  unfold drift
  congr!

theorem cycle_iterate_tendsto_zero {w : Fin n → Bool} (hw : NonPower w) (b : Bool) :
    Tendsto (fun N : ℕ => uniformMean (fun g : Bool → Perm (Fin N) =>
      (oneCut^[occurrences w b n] (cycleStatistic N)) (prefixPerm w g n) -
        cycleStatistic N (prefixPerm w g n))) atTop (𝓝 0) := by
  refine (cycle_drift_tendsto_zero hw b).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have : NeZero m := ⟨hm.ne'⟩
  exact drift_iterate w b (cycleStatistic m)

end
end FerayNonpower
