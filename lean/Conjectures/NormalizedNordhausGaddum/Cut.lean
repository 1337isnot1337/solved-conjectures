import Conjectures.NormalizedNordhausGaddum.Basic

/-!
# Test-vector bounds: the cut test, pair tests, and complement identities
-/

namespace NormalizedNordhausGaddum

open Matrix Finset
open scoped BigOperators
open Classical

variable {V : Type*} [Fintype V]

/-- Number of ordered adjacent pairs `(i, j)` with `i ∈ S`, `j ∉ S`. -/
noncomputable def cut (G : SimpleGraph V) (S : Finset V) : ℝ :=
  ∑ i, ∑ j, if G.Adj i j ∧ i ∈ S ∧ j ∉ S then (1:ℝ) else 0

/-- Volume of a vertex set. -/
noncomputable def vol (G : SimpleGraph V) (S : Finset V) : ℝ := ∑ i ∈ S, dg G i

lemma cut_nonneg (G : SimpleGraph V) (S : Finset V) : 0 ≤ cut G S := by
  unfold cut
  apply Finset.sum_nonneg; intro i _
  apply Finset.sum_nonneg; intro j _
  split_ifs <;> norm_num

lemma vol_add_compl (G : SimpleGraph V) (S : Finset V) : vol G S + vol G Sᶜ = sdeg G := by
  unfold vol sdeg
  exact Finset.sum_add_sum_compl S _

lemma sum_split {S : Finset V} (f g : V → ℝ) :
    ∑ i, (if i ∈ S then f i else g i) = ∑ i ∈ S, f i + ∑ i ∈ Sᶜ, g i := by
  rw [← Finset.sum_add_sum_compl S]
  congr 1
  · apply Finset.sum_congr rfl; intro i hi; rw [ite_eq_left hi]
  · apply Finset.sum_congr rfl; intro i hi
    rw [Finset.mem_compl] at hi; rw [ite_eq_right hi]

/-- **Cut test (2).** -/
theorem lambda2_le_cut (G : SimpleGraph V) (h2 : 2 ≤ Fintype.card V) (S : Finset V)
    (hS : 0 < vol G S) (hSc : 0 < vol G Sᶜ) :
    lambda2 G ≤ cut G S * (1 / vol G S + 1 / vol G Sᶜ) := by
  set a := vol G S
  set b := vol G Sᶜ
  set k := 1 / a + 1 / b
  set y : V → ℝ := fun i => if i ∈ S then 1 / a else -(1 / b)
  have hs : 0 < sdeg G := by rw [← vol_add_compl G S]; linarith
  have hdy : ∑ i, dg G i * y i = 0 := by
    have : ∀ i, dg G i * y i = if i ∈ S then dg G i * (1 / a) else dg G i * (-(1/b)) := by
      intro i; simp only [y]; split_ifs <;> rfl
    simp_rw [this]
    rw [sum_split, ← Finset.sum_mul, ← Finset.sum_mul]
    show a * (1/a) + b * (-(1/b)) = 0
    field_simp; ring
  have hyy : ∑ i, dg G i * y i * y i = k := by
    have : ∀ i, dg G i * y i * y i =
        if i ∈ S then dg G i * (1 / a ^ 2) else dg G i * (1 / b ^ 2) := by
      intro i; simp only [y]; split_ifs <;> ring
    simp_rw [this]
    rw [sum_split, ← Finset.sum_mul, ← Finset.sum_mul]
    show a * (1 / a ^ 2) + b * (1 / b ^ 2) = k
    simp only [k]; field_simp
  have hk : 0 < k := by positivity
  apply lambda2_le_of_test G h2 hs y _ (mul_nonneg (cut_nonneg G S) hk.le) hdy (by rw [hyy]; exact hk)
  rw [hyy, lap_quad_sum]
  have hpt : ∀ i j, (if G.Adj i j then (y i - y j) ^ 2 else 0) =
      k ^ 2 * ((if G.Adj i j ∧ i ∈ S ∧ j ∉ S then (1:ℝ) else 0)
        + (if G.Adj j i ∧ j ∈ S ∧ i ∉ S then (1:ℝ) else 0)) := by
    intro i j
    by_cases hij : G.Adj i j
    · have hji : G.Adj j i := hij.symm
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · simp [hij, hji, hi, hj, y, k]
      · simp [hij, hji, hi, hj, y, k]
      · simp [hij, hji, hi, hj, y, k]; ring
      · simp [hij, hji, hi, hj, y, k]
    · have hji : ¬ G.Adj j i := fun h => hij h.symm
      simp [hij, hji]
  simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hswap : (∑ i, ∑ j, if G.Adj j i ∧ j ∈ S ∧ i ∉ S then (1:ℝ) else 0) = cut G S := by
    unfold cut; rw [Finset.sum_comm]
  rw [hswap]
  unfold cut
  apply le_of_eq
  ring

lemma sum_pair {i j : V} (hij : i ≠ j) (f : V → ℝ) (hf : ∀ k, k ≠ i → k ≠ j → f k = 0) :
    ∑ k, f k = f i + f j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
  rw [Finset.sum_eq_zero, add_zero]
  intro k hk
  exact hf k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)

/-- Pair test: for distinct non-isolated `i, j`, `λ₂ ≤ 1 + 2 [i ∼ j] / (d_i + d_j)`. -/
theorem lambda2_le_pair (G : SimpleGraph V) (h2 : 2 ≤ Fintype.card V) {i j : V} (hij : i ≠ j)
    (hi : 0 < dg G i) (hj : 0 < dg G j) :
    lambda2 G ≤ 1 + 2 * (if G.Adj i j then 1 else 0) / (dg G i + dg G j) := by
  set di := dg G i
  set dj := dg G j
  set y : V → ℝ := fun k => if k = i then dj else if k = j then -di else 0
  have hyi : y i = dj := by simp [y]
  have hyj : y j = -di := by simp [y, Ne.symm hij]
  have hy0 : ∀ k, k ≠ i → k ≠ j → y k = 0 := by intro k h1 h2; simp [y, h1, h2]
  have hs : 0 < sdeg G := sdeg_pos_of G hi.ne'
  have hdy : ∑ k, dg G k * y k = 0 := by
    rw [sum_pair hij _ (fun k h1 h2 => by rw [hy0 k h1 h2, mul_zero]), hyi, hyj]
    simp only [di, dj]; ring
  have hyy : ∑ k, dg G k * y k * y k = di * dj * (di + dj) := by
    rw [sum_pair hij _ (fun k h1 h2 => by rw [hy0 k h1 h2]; ring), hyi, hyj]
    simp only [di, dj]; ring
  have haq : aq G y y = -2 * di * dj * (if G.Adj i j then 1 else 0) := by
    unfold aq
    have hrow : ∀ k, (∑ l, if G.Adj k l then y k * y l else 0) =
        (if G.Adj k i then y k * y i else 0) + (if G.Adj k j then y k * y j else 0) := by
      intro k
      apply sum_pair hij
      intro l h1 h2
      rw [hy0 l h1 h2]; simp
    simp_rw [hrow]
    rw [sum_pair hij]
    · simp only [SimpleGraph.irrefl, ite_false, hyi, hyj]
      by_cases hadj : G.Adj i j
      · simp [hadj, hadj.symm]; ring
      · have : ¬ G.Adj j i := fun h => hadj h.symm
        simp [hadj, this]
    · intro k h1 h2
      rw [hy0 k h1 h2]; simp
  have hpos : 0 < di * dj * (di + dj) := by positivity
  apply lambda2_le_of_test G h2 hs y _ _ hdy (by rw [hyy]; exact hpos)
  · rw [lap_bilin, hyy, haq]
    apply le_of_eq
    field_simp
    split_ifs <;> ring
  · positivity

end NormalizedNordhausGaddum
