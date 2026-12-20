import Conjectures.ErdosFaudreeOrdmanDual

/-! Two endpoints of a three-edge path. Replace each arm score e by
e(1-f), where f is the score at the other endpoint. Independence of
the two neighborhoods preserves every contributing middle edge. -/

namespace ErdosFaudreeOrdmanRectangle
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {x n e f : I → ℝ} {N W : I → I → ℝ}

structure Endpoint (N W : I → I → ℝ) (e : I → ℝ) : Prop where
  lo : ∀ i, 0 ≤ e i
  hi : ∀ i, e i ≤ 1
  pair : ∀ i j, 0 < e i → 0 < e j → (e i + e j)/2 ≤ N i j
  independent : ∀ i j, 0 < e i → 0 < e j → W i j = 0

def trim (e f : I → ℝ) (i : I) := e i * (1-f i)

omit [Fintype I] in
theorem Endpoint.trimmed (he : Endpoint N W e) (hf : Endpoint N W f) :
    Endpoint N W (trim e f) := by
  have sub (i : I) : trim e f i ≤ e i :=
    mul_le_of_le_one_right (he.lo i) (sub_le_self _ (hf.lo i))
  refine ⟨fun i => mul_nonneg (he.lo i) (sub_nonneg.mpr (hf.hi i)),
    fun i => (sub i).trans (he.hi i),?_,?_⟩
  · intro i j hi hj
    linarith [he.pair i j (hi.trans_le (sub i)) (hj.trans_le (sub j)),sub i,sub j]
  · exact fun i j hi hj => he.independent i j (hi.trans_le (sub i)) (hj.trans_le (sub j))

theorem preserved (he : Endpoint N W e) (hf : Endpoint N W f) (x n : I → ℝ) :
    bilinear (weight x n (trim e f)) W (weight x n (trim f e)) =
      bilinear (weight x n e) W (weight x n f) := by
  simp only [bilinear,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hz : W i j = 0
  · simp [hz]
  rcases (he.lo i).eq_or_lt with hi|hi
  · simp [weight,trim,← hi]
  rcases (hf.lo j).eq_or_lt with hj|hj
  · simp [weight,trim,← hj]
  have fi := (hf.lo i).eq_or_lt.resolve_right (fun hp => hz (hf.independent i j hp hj))
  have ej := (he.lo j).eq_or_lt.resolve_right (fun hp => hz (he.independent i j hi hp))
  simp [trim,weight,← fi,← ej]

theorem common_cost (hx : ∀ i, 0 ≤ x i) (hn : ∀ i j, 0 ≤ N i j)
    (sym : ∀ i j, N i j = N j i) (major : ∀ i, mass N x i ≤ n i)
    (he : Endpoint N W e) (f : I → ℝ) :
    (∑ i, weight x n (trim e f) i) + (∑ i, weight x n e i * f i) ≤ 1 := by
  apply le_trans _ (weight_bound hx hn sym major he.lo he.hi he.pair).2.1
  rw [← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by unfold weight trim; ring)

theorem overlap_paths (hx : ∀ i, 0 ≤ x i) (hn : ∀ i j, 0 ≤ N i j)
    (sym : ∀ i j, N i j = N j i) (major : ∀ i, mass N x i ≤ n i)
    (he : Endpoint N W e) (hf : Endpoint N W f)
    (hw : ∀ i j, 0 ≤ W i j) (hw' : ∀ i j, W i j ≤ 1)
    (four : ∀ i a j b, 0 < W i j → 0 < W i b → 0 < W a j → 0 < W a b →
      W i j + W i b + W a j + W a b ≤ 2*(N i a + N j b - 1)) :
    3 * bilinear (weight x n e) W (weight x n f) +
      2 * (∑ i, weight x n e i * f i) ≤ 2 := by
  have h := he.trimmed hf
  have k := hf.trimmed he
  have cost := (path_bounds hx hn sym major h.lo h.hi k.lo k.hi hw hw' h.pair k.pair four).2
  rw [preserved he hf] at cost
  have right := common_cost hx hn sym major hf e
  rw [show (∑ i, weight x n f i * e i) = ∑ i, weight x n e i * f i from
    sum_congr rfl fun i _ => by unfold weight; ring] at right
  linarith [common_cost hx hn sym major he f]

/-- Taking expectations over two independent endpoints preserves the
mixed bound because the interaction term is also bilinear. -/
theorem mixed_cost (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1)
    (h k : I → I → ℝ)
    (bound : ∀ l m, 3 * bilinear (h l) W (h m) +
      2 * (∑ i, h l i * k m i) ≤ 2) :
    3 * bilinear (mixture x h) W (mixture x h) +
      2 * (∑ i, mixture x h i * mixture x k i) ≤ 2 := by
  have aux {a b : I → ℝ} (test : ∀ i, 3 * a i + 2 * b i ≤ 2) :
      3 * (∑ i, x i * a i) + 2 * (∑ i, x i * b i) ≤ 2 := by
    calc
      _ = ∑ i, x i * (3 * a i + 2 * b i) := by
        rw [mul_sum,mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ i, x i * 2 :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (test i) (hx i)
      _ = 2 := by rw [← sum_mul,sx,one_mul]
  rw [mix_left,show (∑ i, mixture x h i * mixture x k i) =
    ∑ l, x l * ∑ i, h l i * mixture x k i from by
      simp only [mixture,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => mul_assoc _ _ _]
  apply aux
  intro l
  rw [mix_right,show (∑ i, h l i * mixture x k i) = ∑ m, x m * ∑ i, h l i * k m i from by
    simp only [mixture,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring]
  exact aux (bound l)

end
end ErdosFaudreeOrdmanRectangle
