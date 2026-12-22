import Conjectures.MooreLimitLarge

/-! When the degree stays bounded along an ultrafilter, the count
vector is constant on a set belonging to that ultrafilter. -/

namespace MooreGap.Limit
open Finset Filter Topology
open scoped Classical
noncomputable section

variable {k : ℕ} {u : Ultrafilter ℕ} {S : ℕ → Finset ℝ} {bin : ℕ → ℝ → Fin k}
  {L ε : ℕ → ℝ}

def vector (S : Finset ℝ) (bin : ℝ → Fin k) (i : Fin k) : ℚ :=
  ((S.filter fun x => bin x = i).card : ℚ)

theorem cast_vector (S : Finset ℝ) (bin : ℝ → Fin k) :
    (fun i => (vector S bin i:ℝ)) = count S bin := by
  ext i
  simp [count,vector]

theorem bounded {B : ℕ} (h : ∀ᶠ n in u, (S n).card < B) :
    ∃ v : Fin k → ℚ, ∀ᶠ n in u, vector (S n) (bin n) = v := by
  have hf : ∀ᶠ n in u, ∃ w : Fin k → Fin B, vector (S n) (bin n) =
      fun i => ((w i).val:ℚ) := by
    filter_upwards [h] with n hn
    exact ⟨fun i => ⟨_,lt_of_le_of_lt (card_filter_le (S n) (fun x => bin n x = i)) hn⟩,rfl⟩
  obtain ⟨w,hw⟩ := Ultrafilter.eventually_exists_iff.mp hf
  exact ⟨_,hw⟩

theorem constant {δ : ℝ} (pos : 0 < δ) {f : Linear k} (one : f 1 = 0)
    (err : Tendsto ε (u : Filter ℕ) (𝓝 0))
    (ok : ∀ᶠ n in u, Factor.Valid (S n) ∧ Clustered (S n) (bin n) (L n) (ε n) ∧
      (S n).card * δ < |f (count (S n) (bin n))|) :
    ∃ v : Fin k → ℚ, ∀ᶠ n in u, vector (S n) (bin n) = v := by
  by_cases large : Tendsto (fun n => (S n).card) (u : Filter ℕ) atTop
  · have a := uniform err (ok.mono (fun _ h => ⟨h.1,h.2.1⟩)) large
    have b := (f.continuous_of_finiteDimensional.tendsto _).comp a
    rw [one] at b
    have d : 0 < (k:ℝ) := by
      obtain ⟨n,hn⟩ := ok.exists
      obtain ⟨x,_⟩ := hn.1.nonempty
      exact Nat.cast_pos.mpr (bin n x).pos
    have e := b.abs
    rw [abs_zero] at e
    obtain ⟨n,⟨valid,_,big⟩,small⟩ :=
      (ok.and ((tendsto_order.mp e).2 (k*δ) (by positivity))).exists
    simp only [Function.comp_apply,map_smul,smul_eq_mul,abs_mul,abs_of_pos d,
      abs_of_nonneg (by positivity : 0 ≤ ((S n).card:ℝ)⁻¹)] at small
    have p : 0 < ((S n).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr valid.nonempty)
    exact False.elim (big.not_ge ((inv_mul_lt_iff₀ p).mp (lt_of_mul_lt_mul_left small d.le)).le)
  rw [tendsto_atTop] at large
  push Not at large
  obtain ⟨B,hB⟩ := large
  apply bounded (B:=B)
  exact hB

end
end MooreGap.Limit
