import Conjectures.CageShiftZero

namespace MooreGap.Cage.Shift
open Finset SimpleGraph
open scoped Classical
noncomputable section

theorem union_bound {I V : Type} [DecidableEq V] (s : Finset I) (E : I → Finset V)
    {w t : ℝ} (hw : 0 ≤ w) (bound : ∀ i ∈ s, w * (E i).card ≤ t) :
    w * (s.biUnion E).card ≤ s.card * t := by
  calc
    _ ≤ w * (↑(∑ i ∈ s, (E i).card) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_biUnion_le) hw
    _ = ∑ i ∈ s, w * (E i).card := by rw [Nat.cast_sum,mul_sum]
    _ ≤ ∑ _i ∈ s, t := sum_le_sum bound
    _ = _ := by rw [sum_const,nsmul_eq_mul]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d r j : ℕ} {x y : V} {D : Matrix V V ℝ}

theorem uniform {I : Type} [Fintype I] {D : I → Matrix V V ℝ}
    (hg : Long G r) (reg : G.IsRegularOfDegree d) (hd : 3 ≤ d)
    (comm : ∀ i, G.adjMatrix ℝ * D i = D i * G.adjMatrix ℝ)
    (integ : ∀ i x y, ∃ n : ℤ, D i x y = n) {M : ℝ} (hm : 0 ≤ M)
    (rows : ∀ i x, ∑ y, |D i x y| ≤ M) (N : V → Finset V) {c : ℕ}
    (size : ∀ x, (N x).card ≤ c) (L k : ℕ) (le : L+1+2*k ≤ r) :
    ∃ Z : Finset V, (↑(d-1:ℕ) : ℝ)^k * Z.card ≤
      c * (Fintype.card I * (((L:ℝ)+1) * (((d:ℝ)+1)^L * (2 * d * Fintype.card V * M)))) ∧
      ∀ y ∉ Z, ∀ x, y ∈ N x → ∀ i j, j ≤ L → Radial G (D i) j x := by
  let T := 2 * (d:ℝ) * Fintype.card V * M
  let w := (↑(d-1:ℕ) : ℝ)^k
  let E (i : I) (j : ℕ) := univ.filter fun x => ¬ Radial G (D i) j x
  let S := univ.biUnion fun i => (range (L+1)).biUnion (E i)
  have hw : 0 ≤ w := by unfold w; positivity
  have at_i (i : I) (_hi : i ∈ univ) :
      w * ((range (L+1)).biUnion (E i)).card ≤ ((L:ℝ)+1) * (((d:ℝ)+1)^L * T) := by
    rw [show (L:ℝ)+1 = ((range (L+1)).card : ℝ) by rw [card_range,Nat.cast_add_one]]
    refine union_bound _ _ hw ?_
    intro j hj
    have h := mem_range.mp hj
    apply (few_nonradial hg reg hd (comm i) (integ i) (rows i) k (j:=j) (by omega)).trans
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by simp : (1:ℝ) ≤ (d:ℝ)+1) (by omega)) (by positivity)
  have small := union_bound univ (fun i => (range (L+1)).biUnion (E i)) hw at_i
  rw [card_univ] at small
  have blow : (S.biUnion N).card ≤ S.card * c := by
    apply card_biUnion_le.trans
    simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=S) (fun x _ => size x)
  refine ⟨S.biUnion N,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr blow) hw).trans
    rw [Nat.cast_mul,← mul_assoc,mul_comm _ (c:ℝ)]
    exact mul_le_mul_of_nonneg_left small (Nat.cast_nonneg c)
  intro y hy x hxy i j hj
  by_contra bad
  have h : x ∈ S := mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
    ⟨j,mem_range.mpr (by omega),mem_filter.mpr ⟨mem_univ _,bad⟩⟩⟩
  exact hy (mem_biUnion.mpr ⟨x,h,hxy⟩)
end
end MooreGap.Cage.Shift
