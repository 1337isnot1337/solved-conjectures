import Conjectures.PerturbedSquaresEnergy

/-! Discarding low-weight vertices and counting paths of length two. -/

namespace PerturbedSquares
open Finset
noncomputable section

variable {S E U V : Finset ℕ} {a b : ℕ → ℕ} {D : ℕ}

lemma row_bound (hD : Sparse S D) (h : E ⊆ S)
    (hu : ∀ s ∈ E, a s ∈ U) (hv : ∀ s ∈ E, b s ∈ V)
    (he : ∀ s ∈ E, a s + b s = s) :
    (E.card : ℝ)^2 ≤ (U.card : ℝ) * (E.card + (D : ℝ)*V.card^2) := by
  have hw := same_bound E U a hu (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hw
  refine hw.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact_mod_cast same_count hD h hv he

lemma kst_step {e m n D z : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hz : 0 ≤ z)
    (he : z ≤ e - m - n) (hb : e^2 ≤ m*(e+D*n^2)) :
    z^2 ≤ D*m*n^2 := by
  linarith only [hb, mul_nonneg hz hn, mul_nonneg hm hz,
    mul_nonneg (show 0 ≤ e + z by linarith) (show 0 ≤ e-m-z by linarith)]

lemma kst {z : ℝ} (hz : 0 ≤ z) (hD : Sparse S D) (h : E ⊆ S)
    (hu : ∀ s ∈ E, a s ∈ U) (hv : ∀ s ∈ E, b s ∈ V)
    (he : ∀ s ∈ E, a s + b s = s)
    (he' : z ≤ (E.card : ℝ) - U.card - V.card) :
    z^4 ≤ (D : ℝ)^2 * ((U.card : ℝ)*V.card)^3 := by
  have h₁ := kst_step (Nat.cast_nonneg _) (Nat.cast_nonneg _) hz he' (row_bound hD h hu hv he)
  have h₂ := kst_step (Nat.cast_nonneg _) (Nat.cast_nonneg _) hz
    (show z ≤ (E.card : ℝ) - V.card - U.card by linarith only [he'])
    (row_bound hD h hv hu (fun s hs => (add_comm _ _).trans (he s hs)))
  calc
    _ = z^2*z^2 := by ring
    _ ≤ _ := mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)
    _ = _ := by ring

def keep (S U : Finset ℕ) (a : ℕ → ℕ) (h : ℝ) : Finset ℕ :=
  U.filter fun i => h ≤ 4 * mass S U a * wt S a i

lemma mass_nn (S U : Finset ℕ) (a : ℕ → ℕ) : 0 ≤ mass S U a :=
  sum_nonneg fun i _ => wt_nn _ _ i

lemma kept (S U : Finset ℕ) (a : ℕ → ℕ) (h : ℝ) :
    ((keep S U a h).card : ℝ)*h ≤ 4*mass S U a ^ 2 := by
  have h₁ := mass_nn S U a
  calc
    _ = ∑ _i ∈ keep S U a h, h := by simp
    _ ≤ ∑ i ∈ keep S U a h, 4 * mass S U a * wt S a i :=
      sum_le_sum fun _ hi => (mem_filter.mp hi).2
    _ ≤ ∑ i ∈ U, 4 * mass S U a * wt S a i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun i _ _ => mul_nonneg (by positivity) (wt_nn _ _ i)
    _ = _ := by rw [← mul_sum]; unfold mass; ring

lemma loss {h : ℝ} (hs : S.Nonempty) (ha : ∀ s ∈ S, a s ∈ U) (hh : 0 < h) :
    ((S.filter fun s => a s ∉ keep S U a h).card : ℝ) ≤ h/4 := by
  have hf : 0 < mass S U a := by
    obtain ⟨s,h₁⟩ := hs
    have h₂ : 0 < (fiber S a (a s)).card := card_pos.mpr ⟨s,mem_filter.mpr ⟨h₁,rfl⟩⟩
    exact sum_pos' (fun i _ => wt_nn _ _ i)
      ⟨a s,ha _ h₁,Real.sqrt_pos.mpr (by exact_mod_cast h₂)⟩
  let T := S.filter fun s => a s ∉ keep S U a h
  have hfib : (T.card : ℝ) = ∑ i ∈ U, ((fiber T a i).card : ℝ) := by
    have ht : Set.MapsTo a (↑T) (↑U) := fun _ hs => ha _ (mem_filter.mp hs).1
    exact_mod_cast card_eq_sum_card_fiberwise ht
  apply le_of_mul_le_mul_left _ (show 0 < 4 * mass S U a by positivity)
  change 4 * mass S U a * (T.card : ℝ) ≤ _
  calc
    _ = ∑ i ∈ U, 4 * mass S U a * (fiber T a i).card := by rw [hfib, mul_sum]
    _ ≤ ∑ i ∈ U, h * wt S a i := by
      refine sum_le_sum fun i hi => ?_
      by_cases hi' : i ∈ keep S U a h
      · have hh' : fiber T a i = ∅ := by
          ext s
          simp only [fiber, T, mem_filter, notMem_empty, iff_false]
          rintro ⟨⟨_,ht⟩,eq⟩
          exact ht (eq.symm ▸ hi')
        rw [hh',card_empty, Nat.cast_zero,mul_zero]
        exact mul_nonneg hh.le (wt_nn _ _ _)
      · have hu : 4*mass S U a*wt S a i ≤ h :=
          le_of_not_ge fun hhi => hi' (mem_filter.mpr ⟨hi,hhi⟩)
        have ht : fiber T a i ⊆ fiber S a i := by
          intro s hs
          obtain ⟨hs,e⟩ := mem_filter.mp hs
          exact mem_filter.mpr ⟨(mem_filter.mp hs).1,e⟩
        calc
          _ ≤ 4 * mass S U a * ((fiber S a i).card : ℝ) := by
            gcongr
          _ = 4 * mass S U a * wt S a i * wt S a i := by
            rw [mul_assoc (4 * _), ← sq, wt_sq]
          _ ≤ _ := mul_le_mul_of_nonneg_right hu (wt_nn _ _ _)
    _ = _ := by rw [← mul_sum]; unfold mass; ring

end
end PerturbedSquares
