import Conjectures.YanPengCoreDegree
import Conjectures.YanPengSharpPower

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

theorem cheap_missing {r : ℕ} (hr : 3 ≤ r) {C : ℝ} (hc : 0 < C) :
    ∃ t₀ : ℕ, ∀ {t : ℕ}, t₀ ≤ t → ∀ F : Graph (Fin t), IsUniform r F →
      (F.card:ℝ) ≤ (t:ℝ)^((r:ℝ)/(r-1)) →
      ∃ a b, ({a,b} : Finset _) ∈ missing F ∧ (degree F a:ℝ)*C ≤ ((t-1:ℕ):ℝ) := by
  let B := 2*(r:ℝ)*(C+r)
  obtain ⟨n,hn⟩ := exists_nat_gt (B^2)
  refine ⟨max 2 n,?_⟩
  intro t ht F u h
  obtain ⟨lo,hi⟩ := max_le_iff.mp ht
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast lo
  have hB : B^2 < (t:ℝ) := hn.trans_le (by exact_mod_cast hi)
  have hsq := Sharp.root_square hr (show 1 ≤ t by omega)
  have mul : B * Sharp.root r t < t := by
    nlinarith [sq_nonneg (B - Sharp.root r t)]
  obtain ⟨a,ha⟩ := small_degree u (by omega)
  have da : (degree F a:ℝ) ≤ Sharp.root r t * r := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < t by linarith)
    calc
      _ ≤ (F.card:ℝ)*r := by exact_mod_cast ha
      _ ≤ (Sharp.root r t)^r*r := by rw [Sharp.root_edges]; gcongr
      _ = _ := by
        have hpow : (Sharp.root r t)^r = t * Sharp.root r t := by
          calc
            _ = (Sharp.root r t)^(r-1+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
            _ = _ := by rw [pow_succ,Sharp.root_pow hr]
        rw [hpow]
        ring
  have bound : (degree F a:ℝ)*(C+r) < ((t-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ t by omega),Nat.cast_one]
    unfold B at mul
    linarith [mul_le_mul_of_nonneg_right da (show 0 ≤ C+(r:ℝ) by positivity)]
  have l : degree F a * r < t-1 := by
    have small := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hc.le)
      (Nat.cast_nonneg (α:=ℝ) (degree F a))).trans_lt bound
    exact_mod_cast small
  obtain ⟨b,hb⟩ := missing_of_degree u l
  exact ⟨a,b,hb,(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg r))
    (Nat.cast_nonneg _)).trans bound.le⟩

end
end YanPengSparsePerfection.Turan
