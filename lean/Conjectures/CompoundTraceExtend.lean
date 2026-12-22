import Conjectures.CompoundTraceConcavity

namespace CompoundTrace
open Finset
noncomputable section

variable {n p q m : ℕ} {f : Fin (n+1) → ℝ} {a : ℕ → ℝ} {s B : ℝ}

def pad (f : Fin (n+1) → ℝ) (p : ℕ) := if h : p < n+1 then f ⟨p,h⟩ else 0

theorem pad_val (f : Fin (n+1) → ℝ) (p : Fin (n+1)) : pad f p.val = f p := by
  simp [pad,p.isLt]

theorem pad_nn (hf : ∀ i, 0 ≤ f i) (i : ℕ) : 0 ≤ pad f i := by
  unfold pad
  split
  · exact hf _
  exact le_rfl

theorem padded (h : LogConcave f) (hf : ∀ i, 0 ≤ f i) : Concave (pad f) := by
  intro i j hij
  by_cases hj : j < n
  · have hi : i < n := by omega
    have h' := h ⟨i,hi⟩ ⟨j,hj⟩ hij
    rw [← pad_val f (Fin.succ ⟨j,hj⟩),← pad_val f (Fin.castSucc ⟨i,hi⟩),
      ← pad_val f (Fin.succ ⟨i,hi⟩),← pad_val f (Fin.castSucc ⟨j,hj⟩)] at h'
    exact h'
  have ht : pad f (j+1) = 0 := dite_eq_right (by omega)
  rw [ht,zero_mul]
  exact mul_nonneg (pad_nn hf _) (pad_nn hf _)

/-- Once a nonnegative log-concave sequence falls below the preceding
value, it can never increase again. -/
theorem falling (h : Concave a) (ha : ∀ i, 0 ≤ a i) (hp : a (p+1) < a p) :
    AntitoneOn a (Set.Ici p) := by
  apply antitoneOn_nat_Ici_of_succ_le
  intro i hi
  apply le_of_mul_le_mul_right _ ((ha _).trans_lt hp)
  rw [mul_comm (a i)]
  exact (h p i hi).trans (mul_le_mul_of_nonneg_right hp.le (ha i))

theorem between_lower (h : Concave a) (ha : ∀ i, 0 ≤ a i) (h0 : B ≤ a 0)
    (hm : B ≤ a m) (hp : p ≤ m) : B ≤ a p := by
  induction p with
  | zero => exact h0
  | succ p ih =>
    by_contra! hlt
    have ht := falling h ha (hlt.trans_le (ih (by omega)))
    exact (ht (show p+1 ∈ Set.Ici p from Nat.le_succ _)
      (show m ∈ Set.Ici p from Nat.le_of_succ_le hp) hp).not_gt (hlt.trans_le hm)

end
end CompoundTrace
