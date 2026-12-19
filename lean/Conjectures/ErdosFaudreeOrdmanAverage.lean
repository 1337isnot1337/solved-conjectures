import Conjectures.ErdosFaudreeOrdmanScore

/-! Averaging the length-three inequalities over the endpoints and
summing over the labels of a clique cover. -/

namespace ErdosFaudreeOrdmanRectangle
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {x n : I → ℝ} {W N : I → I → ℝ}

def mixture (x : I → ℝ) (h : I → I → ℝ) (i : I) := ∑ l, x l * h l i

theorem mix_left (x : I → ℝ) (h W : I → I → ℝ) (v : I → ℝ) :
    bilinear (mixture x h) W v = ∑ l, x l * bilinear (h l) W v := by
  unfold bilinear mixture
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_assoc _ _ _

theorem mix_right (x : I → ℝ) (h W : I → I → ℝ) (v : I → ℝ) :
    bilinear v W (mixture x h) = ∑ m, x m * bilinear v W (h m) := by
  unfold bilinear mixture
  simp only [sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

theorem mixture_bound (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1)
    (h : I → I → ℝ) {b : ℝ} (hb : ∀ l m, bilinear (h l) W (h m) ≤ b) :
    bilinear (mixture x h) W (mixture x h) ≤ b := by
  have avg {f : I → ℝ} (hf : ∀ i, f i ≤ b) : ∑ i, x i * f i ≤ b := by
    calc
      _ ≤ ∑ i, x i * b := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hx i)
      _ = b := by rw [← sum_mul,sx,one_mul]
  rw [mix_left]
  apply avg
  intro l
  rw [mix_right]
  exact avg (hb l)

def block (W : I → I → ℝ) (S : Finset I) (i j : I) :=
  if i ∈ S ∧ j ∈ S then W i j else 0

def arm (W : I → I → ℝ) (S : Finset I) (l i : I) :=
  if i ∈ S then W i l else 0

def arms (x n : I → ℝ) (W : I → I → ℝ) (S : Finset I) (l : I) :=
  weight x n (arm W S l)

theorem mix_arms (x n : I → ℝ) (W : I → I → ℝ) (S : Finset I) (i : I) :
    mixture x (arms x n W S) i = if i ∈ S then weight x n (mass W x) i else 0 := by
  by_cases hi : i ∈ S
  · simp only [mixture,arms,arm,weight,mass,ite_eq_left hi,div_eq_mul_inv,sum_mul,mul_sum]
    exact sum_congr rfl fun l _ => by ring
  · simp [mixture,arms,arm,weight,hi]

theorem restrict_arms (x n : I → ℝ) (W : I → I → ℝ) (S : Finset I) :
    bilinear (mixture x (arms x n W S)) (block W S) (mixture x (arms x n W S)) =
      bilinear (weight x n (mass W x)) (block W S) (weight x n (mass W x)) := by
  unfold bilinear
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mix_arms,mix_arms]
  unfold block
  split_ifs <;> simp_all

/-- Constraints from profiles of sizes three and four at a label S. -/
structure Constraints (N W : I → I → ℝ) (S : Finset I) : Prop where
  three : ∀ l, ∀ i ∈ S, ∀ j ∈ S, 0 < W i l → 0 < W j l →
    (W i l + W j l)/2 ≤ N i j
  four : ∀ i ∈ S, ∀ a ∈ S, ∀ j ∈ S, ∀ b ∈ S,
    0 < W i j → 0 < W i b → 0 < W a j → 0 < W a b →
      W i j + W i b + W a j + W a b ≤ 2*(N i a + N j b - 1)

theorem block_bound (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1)
    (hn : ∀ i j, 0 ≤ N i j) (sym : ∀ i j, N i j = N j i)
    (major : ∀ i, mass N x i ≤ n i) (hw : ∀ i j, 0 ≤ W i j) (hw' : ∀ i j, W i j ≤ 1)
    (S : Finset I) (c : Constraints N W S) :
    bilinear (weight x n (mass W x)) (block W S) (weight x n (mass W x)) ≤ 1/2 := by
  have he (l i : I) : 0 ≤ arm W S l i := by unfold arm; split <;> simp [hw]
  have he' (l i : I) : arm W S l i ≤ 1 := by unfold arm; split <;> simp [hw']
  have pair (l i j : I) (hi : 0 < arm W S l i) (hj : 0 < arm W S l j) :
      (arm W S l i + arm W S l j)/2 ≤ N i j := by
    by_cases hs : i ∈ S
    · by_cases ht : j ∈ S
      · simp only [arm,ite_eq_left hs,ite_eq_left ht] at hi hj ⊢
        exact c.three l i hs j ht hi hj
      · simp [arm,ht] at hj
    · simp [arm,hs] at hi
  rw [← restrict_arms]
  apply mixture_bound hx sx
  intro l m
  refine paths hx hn sym major (he l) (he' l) (he m) (he' m) ?_ ?_ (pair l) (pair m) ?_
  · intro i j
    unfold block
    split <;> simp [hw]
  · intro i j
    unfold block
    split <;> simp [hw']
  · intro i a j b hij hib haj hab
    have mem (u v : I) (h : 0 < block W S u v) : u ∈ S ∧ v ∈ S := by
      by_contra ht
      simp [block,ht] at h
    obtain ⟨hi,hj⟩ := mem i j hij
    obtain ⟨ha,hb⟩ := mem a b hab
    simp only [block,hi,hj,ha,hb,and_self,ite_true] at hij hib haj hab ⊢
    exact c.four i hi a ha j hj b hb hij hib haj hab


theorem from_blocks {C : Type*} [Fintype C] (S : C → Finset I)
    (cover : ∀ i j, 0 < W i j → ∃ c, i ∈ S c ∧ j ∈ S c)
    (hw : ∀ i j, 0 ≤ W i j) {u : I → ℝ} (hu : ∀ i, 0 ≤ u i)
    {b : ℝ} (cost : ∀ c, bilinear u (block W (S c)) u ≤ b) :
    bilinear u W u ≤ (Fintype.card C : ℝ) * b := by
  have cell (i j : I) : W i j ≤ ∑ c, block W (S c) i j := by
    have low (c : C) : 0 ≤ block W (S c) i j := by unfold block; split <;> simp [hw]
    rcases (hw i j).eq_or_lt with hz|hz
    · exact hz.ge.trans (sum_nonneg fun c _ => low c)
    obtain ⟨c,hc⟩ := cover i j hz
    calc
      _ = block W (S c) i j := (ite_eq_left hc).symm
      _ ≤ _ := single_le_sum (fun c _ => low c) (mem_univ c)
  calc
    _ ≤ bilinear u (fun i j => ∑ c, block W (S c) i j) u := by
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (cell i j) (hu j)) (hu i)
    _ = ∑ c, bilinear u (block W (S c)) u := by
      unfold bilinear
      simp only [mul_sum]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    _ ≤ ∑ _c : C, b := sum_le_sum fun c _ => cost c
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

/-- The profile bound for ten or more covering cliques. -/
theorem ten {C : Type*} [Fintype C] (S : C → Finset I) (hC : 10 ≤ Fintype.card C)
    (cover : ∀ i j, 0 < W i j → ∃ c, i ∈ S c ∧ j ∈ S c)
    (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1)
    (hn : ∀ i j, 0 ≤ N i j) (sym : ∀ i j, N i j = N j i)
    (major : ∀ i, mass N x i ≤ n i) (hw : ∀ i j, 0 ≤ W i j) (hw' : ∀ i j, W i j ≤ 1)
    (ws : ∀ i j, W i j = W j i) (support : ∀ i, 0 < mass W x i → 0 < n i)
    (cert : ∀ c, Constraints N W (S c))
    {F : ℝ} (cap : F ≤ 1/8 + bilinear x W x / 4 - (∑ i, x i * n i)/2) :
    F < (Fintype.card C:ℝ)/56 := by
  have hnn (i : I) : 0 ≤ n i :=
    (sum_nonneg fun j _ => mul_nonneg (hn i j) (hx j)).trans (major i)
  have hd (i : I) : 0 ≤ mass W x i := sum_nonneg fun j _ => mul_nonneg (hw i j) (hx j)
  have hu (i : I) : 0 ≤ weight x n (mass W x) i :=
    mul_nonneg (hx i) (div_nonneg (hd i) (hnn i))
  have ht := from_blocks S cover hw hu
    (fun c => block_bound hx sx hn sym major hw hw' (S c) (cert c))
  rw [mul_one_div] at ht
  exact many_covers (by exact_mod_cast hC) (score_bound hx hnn hw ws support cap) ht

end
end ErdosFaudreeOrdmanRectangle
