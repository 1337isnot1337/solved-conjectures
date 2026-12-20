import Conjectures.ErdosFaudreeOrdmanRectangle
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-! Bound paths of length three with their two middle vertices inside
a single covering clique. The two endpoints may lie outside that clique. -/

namespace ErdosFaudreeOrdmanRectangle
open Finset
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

def bilinear (u : I → ℝ) (W : I → J → ℝ) (v : J → ℝ) :=
  ∑ i, u i * ∑ j, v j * W i j

private theorem normalize (u : I → ℝ) (W : I → J → ℝ) (v : J → ℝ) (U V : ℝ) :
    bilinear (fun i => u i / U) W (fun j => v j / V) = bilinear u W v / U / V := by
  unfold bilinear
  simp only [div_eq_mul_inv,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem sum_positive {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) (h : u ≠ 0) :
    0 < ∑ i, u i := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact lt_of_lt_of_le (lt_of_le_of_ne (hu i) (Ne.symm hi))
    (single_le_sum (fun x _ => hu x) (mem_univ i))

theorem subprobability {u : I → ℝ} {v : J → ℝ} {W : I → J → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (su : ∑ i, u i ≤ 1) (sv : ∑ j, v j ≤ 1)
    (hw : ∀ i j, 0 ≤ W i j) (hw' : ∀ i j, W i j ≤ 1)
    {A : I → I → ℝ} {B : J → J → ℝ} (ha : ∀ i x, 0 ≤ A i x) (hb : ∀ j y, 0 ≤ B j y)
    (rect : ∀ i x j y, 0 < W i j → 0 < W i y → 0 < W x j → 0 < W x y →
      W i j + W i y + W x j + W x y ≤ 2*(1 + A i x + B j y))
    (au : bilinear u A u ≤ (1-∑ i, u i)*(∑ i, u i))
    (bv : bilinear v B v ≤ (1-∑ j, v j)*(∑ j, v j)) :
    bilinear u W v ≤ 1/2 ∧ 3 * bilinear u W v ≤ (∑ i, u i) + (∑ j, v j) := by
  by_cases h : u = 0
  · simp [h,bilinear,sum_nonneg (s:=univ) (fun j _ => hv j)]
  by_cases g : v = 0
  · simp [g,bilinear,sum_nonneg (s:=univ) (fun i _ => hu i)]
  let U := ∑ i, u i
  let V := ∑ j, v j
  have hp : 0 < U := sum_positive hu h
  have hq : 0 < V := sum_positive hv g
  have hn := weighted_rectangle
    (u:=fun i => u i/U) (v:=fun j => v j/V)
    (fun i => div_nonneg (hu i) hp.le) (fun j => div_nonneg (hv j) hq.le)
    (by rw [← sum_div]; exact div_self hp.ne') (by rw [← sum_div]; exact div_self hq.ne')
    hw hw' ha hb rect
  change 2 * bilinear _ W _ ≤ 1 + bilinear _ A _ + bilinear _ B _ at hn
  rw [normalize,normalize,normalize] at hn
  have asmall : bilinear u A u / U ≤ 1-U := (div_le_iff₀ hp).mpr au
  have bsmall : bilinear v B v / V ≤ 1-V := (div_le_iff₀ hq).mpr bv
  have hm : 2 * (bilinear u W v / U / V) ≤ 1 + (1-U)/U + (1-V)/V :=
    hn.trans (add_le_add (add_le_add_right (div_le_div_of_nonneg_right asmall hp.le) _)
      (div_le_div_of_nonneg_right bsmall hq.le))
  field_simp at hm
  have pos := mul_nonneg (sub_nonneg.mpr (show U ≤ 1 from su)) (sub_nonneg.mpr (show V ≤ 1 from sv))
  have prod : bilinear u W v ≤ U*V := by
    unfold bilinear U V
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => mul_le_of_le_one_right (hv j) (hw' i j)) (hu i)
  change _ ∧ 3 * bilinear u W v ≤ U + V
  constructor <;> linarith

def penalty (N : I → I → ℝ) (e : I → ℝ) (i j : I) := max 0 (N i j - (e i + e j)/2)

def mass (N : I → I → ℝ) (x : I → ℝ) (i : I) := ∑ j, N i j * x j

def weight (x n e : I → ℝ) (i : I) := x i * (e i / n i)

theorem energy {x : I → ℝ} {N : I → I → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hn : ∀ i j, 0 ≤ N i j) (sym : ∀ i j, N i j = N j i)
    (f : I → ℝ) :
    bilinear (fun i => x i * f i) N (fun i => x i * f i) ≤
      ∑ i, x i * mass N x i * (f i)^2 := by
  let T := fun i j => x i * x j * N i j * (f i)^2
  have eq : (∑ i, ∑ j, T i j) = ∑ i, x i * mass N x i * (f i)^2 := by
    refine sum_congr rfl fun i _ => ?_
    simp only [mass,mul_sum,sum_mul,T]
    exact sum_congr rfl fun j _ => by ring
  have eq' : (∑ i, ∑ j, T j i) = ∑ i, x i * mass N x i * (f i)^2 :=
    sum_comm.trans eq
  have hm : 2 * bilinear (fun i => x i * f i) N (fun i => x i * f i) ≤
      (∑ i, ∑ j, T i j) + (∑ i, ∑ j, T j i) := by
    unfold bilinear
    simp only [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    unfold T
    rw [sym j i]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (hx i) (hx j)) (hn i j)) (sq_nonneg (f i - f j))]
  rw [eq,eq'] at hm
  linarith

private theorem subtract_mean (u e : I → ℝ) (N : I → I → ℝ)
    (pos : ∀ i, u i ≠ 0 → 0 < e i)
    (pair : ∀ i j, 0 < e i → 0 < e j → (e i + e j)/2 ≤ N i j) :
    bilinear u (penalty N e) u =
      bilinear u N u - (∑ i, u i)*(∑ i, u i * e i) := by
  let T := fun i j => u i * (u j * e j)
  have ht : (∑ i, ∑ j, T i j) = (∑ i, u i)*(∑ i, u i * e i) := by
    rw [sum_mul]
    simp only [mul_sum,T]
  have ht' : (∑ i, ∑ j, T j i) = (∑ i, u i)*(∑ i, u i * e i) :=
    sum_comm.trans ht
  have he : 2 * bilinear u (penalty N e) u =
      2 * bilinear u N u - (∑ i, ∑ j, T i j) - (∑ i, ∑ j, T j i) := by
    unfold bilinear
    simp only [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hi : u i = 0
    · simp [T,hi]
    by_cases hj : u j = 0
    · simp [T,hj]
    unfold penalty T
    rw [max_eq_right (sub_nonneg.mpr (pair i j (pos i hi) (pos j hj)))]
    ring
  rw [ht,ht'] at he
  linarith

theorem weight_bound {N : I → I → ℝ} {x n e : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hn : ∀ i j, 0 ≤ N i j) (sym : ∀ i j, N i j = N j i)
    (major : ∀ i, mass N x i ≤ n i) (he : ∀ i, 0 ≤ e i) (he' : ∀ i, e i ≤ 1)
    (pair : ∀ i j, 0 < e i → 0 < e j → (e i + e j)/2 ≤ N i j) :
    let u := weight x n e
    (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ 1 ∧ bilinear u (penalty N e) u ≤
      (1-∑ i, u i)*(∑ i, u i) := by
  let u := weight x n e
  have nn (i : I) : 0 ≤ n i :=
    le_trans (sum_nonneg fun j _ => mul_nonneg (hn i j) (hx j)) (major i)
  have hu (i : I) : 0 ≤ u i := mul_nonneg (hx i) (div_nonneg (he i) (nn i))
  have pos (i : I) (h : u i ≠ 0) : 0 < e i := by
    refine lt_of_le_of_ne (he i) fun eq => h ?_
    simp [u,weight,← eq]
  refine ⟨hu,?_⟩
  change (∑ i, u i) ≤ 1 ∧ bilinear u (penalty N e) u ≤ (1-∑ i, u i)*(∑ i, u i)
  by_cases hz : u = 0
  · simp [hz,bilinear]
  let T := ∑ i, u i * e i
  have ht : 0 < T := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    exact lt_of_lt_of_le (mul_pos (lt_of_le_of_ne (hu i) (Ne.symm hi)) (pos i hi))
      (single_le_sum (fun j _ => mul_nonneg (hu j) (he j)) (mem_univ i))
  have ha : 0 ≤ bilinear u (penalty N e) u :=
    sum_nonneg fun i _ => mul_nonneg (hu i)
      (sum_nonneg fun j _ => mul_nonneg (hu j) (le_max_left _ _))
  have hb : bilinear u N u ≤ T := by
    refine (energy hx hn sym (fun i => e i / n i)).trans (sum_le_sum fun i _ => ?_)
    calc
      _ ≤ x i * n i * (e i / n i)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (major i) (hx i)) (sq_nonneg _)
      _ = u i * e i := by
        by_cases hi : n i = 0
        · simp [hi,u,weight]
        unfold u weight
        field_simp
  have hc : bilinear u (penalty N e) u ≤ (1-∑ i, u i) * T := by
    rw [subtract_mean u e N pos pair]
    unfold T at *
    linarith
  have hU := nonneg_of_mul_nonneg_left (ha.trans hc) ht
  exact ⟨sub_nonneg.mp hU,hc.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => mul_le_of_le_one_right (hu i) (he' i)) hU)⟩

/-- Inequality (2) with endpoint scores e and f. The masses n may
include contributions from outside the selected covering clique. -/
theorem path_bounds {N W : I → I → ℝ} {x n e f : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hn : ∀ i j, 0 ≤ N i j) (sym : ∀ i j, N i j = N j i)
    (major : ∀ i, mass N x i ≤ n i)
    (he : ∀ i, 0 ≤ e i) (he' : ∀ i, e i ≤ 1)
    (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ 1)
    (hw : ∀ i j, 0 ≤ W i j) (hw' : ∀ i j, W i j ≤ 1)
    (left : ∀ i j, 0 < e i → 0 < e j → (e i + e j)/2 ≤ N i j)
    (right : ∀ i j, 0 < f i → 0 < f j → (f i + f j)/2 ≤ N i j)
    (four : ∀ i a j b, 0 < W i j → 0 < W i b → 0 < W a j → 0 < W a b →
      W i j + W i b + W a j + W a b ≤ 2*(N i a + N j b - 1)) :
    bilinear (weight x n e) W (weight x n f) ≤ 1/2 ∧
      3 * bilinear (weight x n e) W (weight x n f) ≤
        (∑ i, weight x n e i) + (∑ i, weight x n f i) := by
  obtain ⟨hu,su,au⟩ := weight_bound hx hn sym major he he' left
  obtain ⟨hv,sv,bv⟩ := weight_bound hx hn sym major hf hf' right
  refine subprobability hu hv su sv hw hw' (A:=penalty N e) (B:=penalty N f)
    (fun _ _ => le_max_left _ _) (fun _ _ => le_max_left _ _) ?_ au bv
  intro i a j b hij hib haj hab
  have h1 : N i a - (e i + e a)/2 ≤ penalty N e i a := le_max_right _ _
  have h2 : N j b - (f j + f b)/2 ≤ penalty N f j b := le_max_right _ _
  linarith [four i a j b hij hib haj hab,he' i,he' a,hf' j,hf' b]

theorem paths {N W : I → I → ℝ} {x n e f : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hn : ∀ i j, 0 ≤ N i j) (sym : ∀ i j, N i j = N j i)
    (major : ∀ i, mass N x i ≤ n i)
    (he : ∀ i, 0 ≤ e i) (he' : ∀ i, e i ≤ 1)
    (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ 1)
    (hw : ∀ i j, 0 ≤ W i j) (hw' : ∀ i j, W i j ≤ 1)
    (left : ∀ i j, 0 < e i → 0 < e j → (e i + e j)/2 ≤ N i j)
    (right : ∀ i j, 0 < f i → 0 < f j → (f i + f j)/2 ≤ N i j)
    (four : ∀ i a j b, 0 < W i j → 0 < W i b → 0 < W a j → 0 < W a b →
      W i j + W i b + W a j + W a b ≤ 2*(N i a + N j b - 1)) :
    bilinear (weight x n e) W (weight x n f) ≤ 1/2 :=
  (path_bounds hx hn sym major he he' hf hf' hw hw' left right four).1

end
end ErdosFaudreeOrdmanRectangle
