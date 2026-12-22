import Conjectures.ErdosFaudreeOrdmanMatchedExchange

/-! Normalize the nonempty matching and average an inequality over two
independently chosen edges. Each edge contributes both endpoints. -/

namespace ErdosFaudreeOrdmanRectangle.Matching
open Finset
open scoped Classical
noncomputable section

variable {I C : Type} [Fintype I] {S : C → Finset I} {s : Finset I}
  {W Y p : I → I → ℝ} {x r : I → ℝ}

def total (p : I → I → ℝ) := ∑ i, ∑ j, p i j

def sites (p : I → I → ℝ) (i : I) := (∑ j, p i j) + ∑ j, p j i

def mean (p f : I → I → ℝ) := ∑ i, ∑ j, p i j * f i j

structure MatchingLaw (s : Finset I) (W p : I → I → ℝ) (r : I → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ p i j
  one : total p = 1
  edge : ∀ i j, 0 < p i j → i ∈ s ∧ j ∈ s ∧ 0 < W i j
  rest : On s r
  zero : ∀ k l, 0 < r k → 0 < r l → W k l = 0
  swap : ∀ i j k l, 0 < p i j → 0 < p k l → between W i j k l ≤ W i j + W k l
  spare : ∀ i j k l, 0 < p i j → 0 < r k → 0 < r l → W i k + W j l ≤ W i j

theorem off_support (hx : ∀ i, 0 ≤ x i)
    (h : ∀ i j, 0 < x i → 0 < x j → W i j = 0) : bilinear x W x = 0 := by
  refine sum_eq_zero fun i _ => ?_
  rcases (hx i).eq_or_lt with he|hi
  · rw [← he,zero_mul]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun j _ => ?_)
  rcases (hx j).eq_or_lt with he|hj
  · rw [← he,zero_mul]
  rw [h i j hi hj,mul_zero]

theorem normalize_matching (h : Dual S Y) (cl : Clique S s) (hx : Law s x)
    (hv : bilinear x (bonus Y) x ≠ 0) :
    ∃ (p : I → I → ℝ) (r : I → ℝ) (a : ℝ), MatchingLaw s (bonus Y) p r ∧ 0 < a ∧ a • x = sites p + r := by
  obtain ⟨q,t,hq⟩ := split_exists (bonus_nn Y) (bonus_sym h) hx.nn hx.one
  have ht : 0 < total q := by
    have nn (i : I) : 0 ≤ ∑ j, q i j := sum_nonneg fun j _ => hq.nn _ _
    refine lt_of_le_of_ne (sum_nonneg fun i _ => nn i) ?_
    intro eq
    have hr : t = x := by
      funext i
      have hr := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp eq.symm i (mem_univ i)
      simpa only [hr,zero_add] using hq.margin i
    exact hv (hr ▸ off_support hq.rest hq.zero)
  let p (i j : I) := q i j / total q
  let a := 2 / total q
  have ha : 0 < a := by unfold a; positivity
  have hp {i j : I} (hi : 0 < p i j) : 0 < q i j := (div_pos_iff_of_pos_right ht).mp hi
  have hr {i : I} (hi : 0 < (a • t) i) : 0 < t i := pos_of_mul_pos_right hi ha.le
  have hmem {i j : I} (hij : 0 < q i j) := hx.mem i (hq.left hij)
  refine ⟨p,a • t,a,⟨fun i j => div_nonneg (hq.nn _ _) ht.le,?_,?_,?_,?_,?_,?_⟩,ha,?_⟩
  · simp only [total,p,← sum_div]
    exact div_self ht.ne'
  · intro i j hij
    exact ⟨hmem (hp hij),hmem ((hq.sym i j) ▸ hp hij),hq.high i j (hp hij)⟩
  · exact ⟨fun i => mul_nonneg ha.le (hq.rest _),
      fun i hi => hx.mem i (hq.remaining (hr hi))⟩
  · exact fun i j hi hj => hq.zero i j (hr hi) (hr hj)
  · exact fun _ _ _ _ he hf => hq.between_le h cl hx.toOn (hp he) (hp hf)
  · exact fun i j k l he hk hl => hq.spare i j k l (hp he) (hr hk) (hr hl)
  ext i
  have flip : (∑ j, q j i) = ∑ j, q i j := sum_congr rfl fun j _ => hq.sym _ _
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,sites,p,← sum_div,flip,← hq.margin i,a]
  ring

private theorem avg_add (p f g : I → I → ℝ) :
    mean p (fun i j => f i j + g i j) = mean p f + mean p g := by
  simp only [mean,mul_add,sum_add_distrib]

private theorem avg_const (hp : total p = 1) (b : ℝ) :
    mean p (fun _ _ => b) = b := by
  simp only [mean,← sum_mul]
  exact (congrArg (· * b) hp).trans (one_mul _)

private theorem avg_nonpos (hn : ∀ i j, 0 ≤ p i j) {f : I → I → ℝ}
    (h : ∀ i j, 0 < p i j → f i j ≤ 0) : mean p f ≤ 0 := by
  refine sum_nonpos fun i _ => sum_nonpos fun j _ => ?_
  rcases (hn i j).eq_or_lt with hz|hp
  · simp [← hz]
  exact mul_nonpos_of_nonneg_of_nonpos hp.le (h i j hp)

private theorem avg_sites (p : I → I → ℝ) (v : I → ℝ) :
    mean p (fun i j => v i + v j) = ∑ i, sites p i * v i := by
  rw [avg_add]
  have h : mean p (fun _ j => v j) = ∑ j, (∑ i, p i j)*v j := by
    unfold mean
    rw [sum_comm]
    simp only [← sum_mul]
  rw [h]
  simp only [mean,sites,add_mul,sum_add_distrib,← sum_mul]

private theorem avg_row (p W : I → I → ℝ) (r : I → ℝ) :
    mean p (row W r) = bilinear (sites p) W r :=
  (avg_sites p (mass W r)).trans (bmass _ _ _).symm

private theorem avg_between (p W : I → I → ℝ) (i j : I) :
    mean p (between W i j) = row W (sites p) i j := by
  have he : between W i j = fun k l => (W i k + W j k) + (W i l + W j l) := by
    ext k l
    unfold between
    ring
  rw [he,avg_sites p (fun k => W i k + W j k)]
  simp only [row,mass,add_mul,sum_add_distrib,mul_comm (sites p _)]

theorem MatchingLaw.average (hp : MatchingLaw s W p r) {T : I → I → ℝ}
    (hs : ∀ i j, T i j = T j i)
    (h : ∀ i j k l, 0 < p i j → 0 < p k l →
      between T i j k l + row T r i j + row T r k l + bilinear r T r ≤ 0) :
    bilinear (sites p + r) T (sites p + r) ≤ 0 := by
  have he (i j : I) (hij : 0 < p i j) :
      row T (sites p) i j + row T r i j + bilinear (sites p) T r + bilinear r T r ≤ 0 := by
    have hh := avg_nonpos hp.nn (f:=fun k l =>
      between T i j k l + row T r i j + row T r k l + bilinear r T r)
      (fun k l hkl => h i j k l hij hkl)
    rw [avg_add,avg_add,avg_add,avg_between,avg_const hp.one,avg_row,avg_const hp.one] at hh
    exact hh
  have hh := avg_nonpos hp.nn (f:=fun i j =>
    row T (sites p) i j + row T r i j + bilinear (sites p) T r + bilinear r T r) he
  rw [avg_add,avg_add,avg_add,avg_row,avg_row,avg_const hp.one,avg_const hp.one] at hh
  rw [bleft,bright,bright,transpose hs r (sites p)]
  linarith

end
end ErdosFaudreeOrdmanRectangle.Matching
