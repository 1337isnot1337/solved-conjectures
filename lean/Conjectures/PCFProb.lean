import Conjectures.PCFDefs
import Conjectures.CliqueFreePackingSharpFreedman

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {S T : Type} [Fintype S] [Fintype T]

def uni (_s : S) : ℝ := (Fintype.card S : ℝ)⁻¹

def avg (f : S → ℝ) := mean uni f

def prob (E : S → Prop) := avg fun s => if E s then 1 else 0

theorem uni_nonneg (s : S) : 0 ≤ uni s := by unfold uni; positivity

theorem uni_sum [Nonempty S] : ∑ s : S, uni s = 1 := by
  have h : (Fintype.card S : ℝ) ≠ 0 := by positivity
  simp [uni, h]

theorem avg_eq (f : S → ℝ) : avg f = (Fintype.card S : ℝ)⁻¹ * ∑ s, f s := by
  simp only [avg, mean, uni, mul_sum]

theorem avg_const [Nonempty S] (a : ℝ) : avg (fun _ : S => a) = a := by
  unfold avg mean
  rw [← sum_mul, uni_sum, one_mul]

theorem avg_mono {f g : S → ℝ} (h : ∀ s, f s ≤ g s) : avg f ≤ avg g :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (uni_nonneg s)

theorem avg_add (f g : S → ℝ) : avg (fun s => f s + g s) = avg f + avg g := by
  simp only [avg, mean, mul_add, sum_add_distrib]

theorem avg_mul (a : ℝ) (f : S → ℝ) : avg (fun s => a * f s) = a * avg f := by
  simp only [avg, mean, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_neg (f : S → ℝ) : avg (fun s => -f s) = -avg f := by
  simp only [avg, mean, mul_neg, sum_neg_distrib]

theorem avg_sum {ι : Type} (U : Finset ι) (f : ι → S → ℝ) :
    avg (fun s => ∑ i ∈ U, f i s) = ∑ i ∈ U, avg (f i) := by
  simp only [avg, mean, mul_sum]
  rw [sum_comm]

theorem avg_equiv (e : S ≃ T) (f : T → ℝ) : avg (fun s => f (e s)) = avg f := by
  rw [avg_eq, avg_eq, Fintype.card_congr e, Equiv.sum_comp e f]

theorem avg_prod (f : S × T → ℝ) : avg f = avg (fun s => avg (fun t => f (s,t))) := by
  simp only [avg_eq, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← mul_sum]
  rw [mul_inv, mul_assoc]

theorem prob_mono {E F : S → Prop} (h : ∀ s, E s → F s) : prob E ≤ prob F := by
  apply avg_mono
  intro s
  by_cases hs : E s
  · simp [hs, h s hs]
  simp [hs]; split <;> norm_num

theorem prob_nonneg (E : S → Prop) : 0 ≤ prob E := by
  exact sum_nonneg fun s _ => mul_nonneg (uni_nonneg s) (by dsimp; split <;> norm_num)

theorem prob_le_one [Nonempty S] (E : S → Prop) : prob E ≤ 1 := by
  calc
    _ ≤ avg (fun _ : S => 1) := avg_mono fun s => by split <;> norm_num
    _ = _ := avg_const _

theorem prob_bind (E : S × T → Prop) :
    prob E = avg (fun s => prob (fun t => E (s,t))) :=
  avg_prod _

end
end PCF
