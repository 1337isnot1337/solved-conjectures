import Conjectures.BbkNonnegativeNumerators.PartialFractions
import Mathlib.Data.List.GetD

/-!
# A checker for explicit numerators

Integer polynomials are represented by lists of coefficients.  `check a b w` verifies that the lists
in `w` have nonnegative entries and that the corresponding polynomials `w_1, …, w_a` satisfy
`∏_{1 ≤ j < a} (1 - q^{2b+1+2j}) = ∑_j w_j ∏_{i ≠ j} (1 - q^{2i+1})`.
-/

namespace BbkNonnegativeNumerators

open Finset Polynomial

/-- The polynomial with the given list of coefficients. -/
noncomputable def ofList : List ℤ → ℤ[X]
  | [] => 0
  | c :: l => C c + X * ofList l

theorem coeff_ofList : ∀ (l : List ℤ) (i : ℕ), (ofList l).coeff i = l.getD i 0
  | [], i => by simp [ofList]
  | c :: l, 0 => by simp [ofList]
  | c :: l, i + 1 => by
    rw [ofList, coeff_add, coeff_X_mul, coeff_ofList l i, coeff_C]
    simp

/-- Sum of coefficient lists. -/
def addL : List ℤ → List ℤ → List ℤ
  | [], l => l
  | l, [] => l
  | c :: l, d :: k => (c + d) :: addL l k

theorem ofList_addL : ∀ l k : List ℤ, ofList (addL l k) = ofList l + ofList k
  | [], l => by simp [addL, ofList]
  | c :: l, [] => by simp [addL, ofList]
  | c :: l, d :: k => by simp only [addL, ofList, ofList_addL l k, C_add]; ring

/-- The product with `-q^n`. -/
def negShift : ℕ → List ℤ → List ℤ
  | 0, l => l.map (- ·)
  | n + 1, l => 0 :: negShift n l

theorem ofList_negShift : ∀ (n : ℕ) (l : List ℤ), ofList (negShift n l) = -(X ^ n * ofList l)
  | 0, l => by
    induction l with
    | nil => simp [negShift, ofList]
    | cons c l ih =>
      simp only [negShift, List.map_cons, ofList, pow_zero, one_mul] at ih ⊢
      rw [ih, C_neg]
      ring
  | n + 1, l => by
    rw [negShift, ofList, ofList_negShift n l, C_0]
    ring

/-- The product with `1 - q^n` for every `n` in the list. -/
def mulFactors (ns : List ℕ) (l : List ℤ) : List ℤ :=
  ns.foldr (fun n k => addL k (negShift n k)) l

theorem ofList_mulFactors (ns : List ℕ) (l : List ℤ) :
    ofList (mulFactors ns l) = (ns.map fun n => (1 - X ^ n : ℤ[X])).prod * ofList l := by
  induction ns with
  | nil => simp [mulFactors]
  | cons n ns ih =>
    simp only [mulFactors, List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [ofList_addL, ofList_negShift, ih]
    ring

/-- The sum of `w_j ∏_{i ≠ j} (1 - q^{2i+1})`, minus the numerator. -/
def defect (a b : ℕ) (w : List (List ℤ)) : List ℤ :=
  (List.range a).foldr (fun j k => addL k
      (mulFactors (((List.range a).filter (· != j)).map fun i => 2 * i + 3) (w.getD j [])))
    (negShift 0 (mulFactors ((List.range (a - 1)).map fun j => 2 * b + 3 + 2 * j) [1]))

/-- The check described at the top of the file. -/
def check (a b : ℕ) (w : List (List ℤ)) : Bool :=
  (w.all fun l => l.all fun c => decide (0 ≤ c)) && (defect a b w).all fun c => c == 0

theorem ofList_eq_zero {l : List ℤ} (h : ∀ c ∈ l, c = 0) : ofList l = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [ofList, h c List.mem_cons_self, ih fun d hd => h d (List.mem_cons_of_mem _ hd)]
    simp

theorem ofList_foldr (f : ℕ → List ℤ) (l : List ℕ) (k : List ℤ) :
    ofList (l.foldr (fun j k => addL k (f j)) k) = ofList k + (l.map fun j => ofList (f j)).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.foldr_cons, ofList_addL, ih, List.map_cons, List.sum_cons]
    ring

theorem list_prod_range (n : ℕ) (f : ℕ → ℤ[X]) :
    ((List.range n).map f).prod = ∏ j ∈ range n, f j := by
  rw [Finset.prod_eq_multiset_prod]; rfl

/-- A polynomial identity for the numerator proves that `P a b` is split. -/
theorem split_of_identity {a b : ℕ} (w : ℕ → ℤ[X]) (hw : ∀ j i, 0 ≤ (w j).coeff i)
    (h : numer a b = ∑ d ∈ Delta a, w (d / 2) * denomErase a d) : Split a (P a b) := by
  refine ⟨w, hw, ?_⟩
  have h0 : numer a b = 0 * denom a + ∑ d ∈ Delta a, w (d / 2) * denomErase a d := by
    rw [zero_mul, zero_add, h]
  have hne : (denom a : PowerSeries ℤ) ≠ 0 := by
    rw [Ne, Polynomial.coe_eq_zero_iff, denom, prod_eq_zero_iff]
    rintro ⟨d, hd, h0⟩
    have h3 := (mem_Delta.1 hd).2.1
    have := congrArg (coeff · 0) h0
    simp [show 0 ≠ d by omega] at this
  apply mul_left_cancel₀ hne
  have hs : ((∑ d ∈ Delta a, w (d / 2) * denomErase a d : ℤ[X]) : PowerSeries ℤ) =
      ∑ d ∈ Delta a, ((w (d / 2) * denomErase a d : ℤ[X]) : PowerSeries ℤ) :=
    map_sum coeToPowerSeries.ringHom _ _
  rw [coe_denom_mul_P, h, hs, mul_sum, Delta, sum_image double_injective.injOn]
  refine sum_congr rfl fun j hj => ?_
  have hd : 2 * j + 1 ∈ Delta a := mem_image_of_mem _ hj
  have h1 := one_sub_mul_geom (m := 2 * j + 1) (by omega)
  rw [show (2 * j + 1) / 2 = j by omega, ← mul_denomErase hd, Polynomial.coe_mul,
    Polynomial.coe_mul]
  simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
  linear_combination (-(w j : PowerSeries ℤ) * (denomErase a (2 * j + 1) : PowerSeries ℤ)) * h1

theorem split_of_check {a b : ℕ} (w : List (List ℤ)) (h : check a b w = true) :
    Split a (P a b) := by
  rw [check, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hnn : ∀ (j i : ℕ), 0 ≤ (ofList (w.getD j [])).coeff i := by
    intro j i
    rw [coeff_ofList]
    by_cases hj : j < w.length
    · have hm : w.getD j [] ∈ w := by
        rw [List.getD_eq_getElem _ _ hj]
        exact List.getElem_mem hj
      have := h1 _ hm
      rw [List.all_eq_true] at this
      by_cases hi : i < (w.getD j []).length
      · have := this _ (List.getElem_mem hi)
        rw [List.getD_eq_getElem _ _ hi]
        exact of_decide_eq_true this
      · rw [List.getD_eq_default (w.getD j []) 0 (by omega)]
    · rw [List.getD_eq_default w [] (by omega)]
      simp
  refine split_of_identity (fun j => ofList (w.getD (j - 1) [])) (fun j i => hnn _ _) ?_
  have h3 := ofList_eq_zero fun c hc => beq_iff_eq.1 (h2 c hc)
  rw [defect, ofList_foldr, ofList_negShift, pow_zero, one_mul, ofList_mulFactors] at h3
  have hA : (((List.range (a - 1)).map fun j => 2 * b + 3 + 2 * j).map
      fun n => (1 - X ^ n : ℤ[X])).prod = numer a b := by
    rw [List.map_map, list_prod_range, numer, range_eq_Ico]
    rw [Finset.prod_Ico_eq_prod_range _ 1 a, range_eq_Ico]
    exact prod_congr rfl fun i _ => by
      simp only [Function.comp_apply]
      rw [show 2 * b + 1 + 2 * (1 + i) = 2 * b + 3 + 2 * i by ring]
  have hB : ∀ j ∈ range a, ofList (mulFactors (((List.range a).filter (· != j)).map
      fun i => 2 * i + 3) (w.getD j [])) =
        ofList (w.getD j []) * denomErase a (2 * (j + 1) + 1) := by
    intro j hj
    rw [ofList_mulFactors, mul_comm, List.map_map]
    congr 1
    have : ∏ i ∈ (range a).erase j, (1 - X ^ (2 * i + 3) : ℤ[X]) =
        denomErase a (2 * (j + 1) + 1) := by
      rw [denomErase]
      refine prod_bij (fun i _ => 2 * (i + 1) + 1) (fun i hi => ?_) (fun i _ k _ h => by omega)
        (fun x hx => ?_) (fun i _ => rfl)
      · rw [mem_erase, mem_range] at hi
        rw [mem_erase, mem_Delta]
        exact ⟨by omega, ⟨_, rfl⟩, by omega, by omega⟩
      · rw [mem_erase, mem_Delta] at hx
        obtain ⟨h1, ⟨t, rfl⟩, h2, h3⟩ := hx
        exact ⟨t - 1, by rw [mem_erase, mem_range]; omega, by omega⟩
    rw [← this, ← filter_ne', Finset.prod_filter, ← list_prod_range]
    clear this hj
    induction List.range a with
    | nil => rfl
    | cons i l ih =>
      by_cases hij : i = j
      · simp [hij, ih]
      · have : (i != j) = true := by simpa using hij
        simp [hij, this, ih]
  have hS : ((List.range a).map fun j => ofList (mulFactors (((List.range a).filter (· != j)).map
      fun i => 2 * i + 3) (w.getD j []))).sum =
        ∑ d ∈ Delta a, ofList (w.getD (d / 2 - 1) []) * denomErase a d := by
    have e : ∀ f : ℕ → ℤ[X], ((List.range a).map f).sum = ∑ j ∈ range a, f j := fun f => by
      rw [Finset.sum_eq_multiset_sum]; rfl
    rw [e, sum_congr rfl hB, Delta, sum_image double_injective.injOn, range_eq_Ico]
    refine (Finset.sum_Ico_add' (fun j => ofList (w.getD (j - 1) []) * denomErase a (2 * j + 1))
      0 a 1).trans (sum_congr (by ext; simp) fun j _ => ?_)
    simp only [show (2 * j + 1) / 2 = j by omega]
  rw [hA, hS] at h3
  have h1' : ofList [1] = 1 := by simp [ofList]
  rw [h1', mul_one] at h3
  linear_combination -h3

end BbkNonnegativeNumerators
