import Conjectures.MubayiInitialInterval.Graph

/-!
# The cubic components

The colors are `(τ, i)` with a type `τ : Fin 3` and an index `i`. The control 3-graphs compare two
types at the index `f i`. The other three components are 3-partite.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open Erdos1075UniformityFour (Pg)

namespace MubayiInitialInterval

theorem t01 : ∀ τ : Fin 3, τ ≠ τ + 1 := by decide
theorem t02 : ∀ τ : Fin 3, τ ≠ τ + 2 := by decide
theorem t12 : ∀ τ : Fin 3, τ + 1 ≠ τ + 2 := by decide

section comp
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Total weight of a type. -/
def cls (X : Fin 3 → I → ℝ) (τ : Fin 3) : ℝ := ∑ i, X τ i

/-- The control polynomial for the pivot type `τ` and the map `f`. -/
def Hval (f : I → I) (τ : Fin 3) (X : Fin 3 → I → ℝ) : ℝ :=
  ∑ i, X τ i * (X (τ + 1) (f i) + (cls X (τ + 2) - X (τ + 2) (f i))) *
    (cls X (τ + 1) - X (τ + 1) (f i) + X (τ + 2) (f i))

/-- One side of the link of the pivot `(τ, i)`. -/
def HP (f : I → I) (τ : Fin 3) (i : I) : Finset (Fin 3 × I) :=
  univ.filter fun v => (v.1 = τ + 1 ∧ v.2 = f i) ∨ (v.1 = τ + 2 ∧ v.2 ≠ f i)
/-- The other side. -/
def HQ (f : I → I) (τ : Fin 3) (i : I) : Finset (Fin 3 × I) :=
  univ.filter fun v => (v.1 = τ + 1 ∧ v.2 ≠ f i) ∨ (v.1 = τ + 2 ∧ v.2 = f i)

/-- The control 3-graph. -/
def HG (f : I → I) (τ : Fin 3) : Finset (Finset (Fin 3 × I)) :=
  pivotG univ (fun i => (τ, i)) (HP f τ) (HQ f τ)

theorem okH (f : I → I) (τ : Fin 3) : PivotOK (fun i : I => (τ, i)) (HP f τ) (HQ f τ) where
  inj := fun a b h => by simpa using h
  disj := fun i => by
    rw [disjoint_left]; rintro ⟨σ, k⟩ hv
    simp only [HP, HQ, mem_filter, mem_univ, true_and] at hv ⊢
    have h12 : τ + 1 ≠ τ + 2 := t12 τ
    rintro (h | h) <;> rcases hv with h' | h'
    · exact h.2 h'.2
    · exact h12 (h.1.symm.trans h'.1)
    · exact h12 (h'.1.symm.trans h.1)
    · exact h'.2 h.2
  notP := fun i j => by
    have h1 : τ ≠ τ + 1 := t01 τ
    have h2 : τ ≠ τ + 2 := t02 τ
    simp [HP]
  notQ := fun i j => by
    have h1 : τ ≠ τ + 1 := t01 τ
    have h2 : τ ≠ τ + 2 := t02 τ
    simp [HQ]

theorem sum_eq' (g : I → ℝ) (i : I) : (∑ k, if k = i then g k else 0) = g i := by simp

theorem Pg_HG (f : I → I) (τ : Fin 3) (y : Fin 3 × I → ℝ) :
    Pg (HG f τ) y = Hval f τ fun τ i => y (τ, i) := by
  unfold HG Hval
  rw [Pg_pivotG (okH f τ)]
  refine sum_congr rfl fun i _ => ?_
  have hs : ∀ g : Fin 3 → ℝ, ∑ σ, g σ = g τ + g (τ + 1) + g (τ + 2) := by
    intro g; rw [Fin.sum_univ_three]; fin_cases τ <;> simp <;> ring
  have h1 : τ ≠ τ + 1 := t01 τ
  have h2 : τ ≠ τ + 2 := t02 τ
  have h12 : τ + 1 ≠ τ + 2 := t12 τ
  congr 1
  · congr 1
    rw [HP, sum_filter, Fintype.sum_prod_type, hs]
    simp only [h1, h2, h12, h12.symm, false_and, or_false, false_or, ite_false, sum_const_zero,
      true_and, ne_eq, ite_not, zero_add, sum_ne, cls, sum_eq']
  · rw [HQ, sum_filter, Fintype.sum_prod_type, hs]
    simp only [h1, h2, h12, h12.symm, false_and, or_false, false_or, ite_false, sum_const_zero,
      true_and, ne_eq, ite_not, zero_add, sum_ne, cls, sum_eq']

/-- The 3-partite 3-graph of a ternary relation. -/
def tri (S : I × I × I → Prop) [DecidablePred S] : Finset (Finset (Fin 3 × I)) :=
  (univ.filter S).image fun x => {(0, x.1), (1, x.2.1), (2, x.2.2)}

theorem tri_unif (S : I × I × I → Prop) [DecidablePred S] : Unif 3 (tri S) := by
  intro e he
  obtain ⟨x, _, rfl⟩ := mem_image.1 he
  exact card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩

theorem Pg_tri (S : I × I × I → Prop) [DecidablePred S] (y : Fin 3 × I → ℝ) :
    Pg (tri S) y = ∑ i, ∑ j, ∑ k, if S (i, j, k) then y (0, i) * y (1, j) * y (2, k) else 0 := by
  unfold Pg tri
  rw [sum_image, sum_filter, Fintype.sum_prod_type]
  · refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [prod_insert (by simp), prod_insert (by simp), prod_singleton, mul_assoc]
    · rfl
  · rintro ⟨i, j, k⟩ _ ⟨i', j', k'⟩ _ e
    simp only at e
    have h0 : ((0 : Fin 3), i) ∈ ({(0, i'), (1, j'), (2, k')} : Finset (Fin 3 × I)) := by
      rw [← e]; simp
    have h1 : ((1 : Fin 3), j) ∈ ({(0, i'), (1, j'), (2, k')} : Finset (Fin 3 × I)) := by
      rw [← e]; simp
    have h2 : ((2 : Fin 3), k) ∈ ({(0, i'), (1, j'), (2, k')} : Finset (Fin 3 × I)) := by
      rw [← e]; simp
    simp at h0 h1 h2
    rw [h0, h1, h2]

/-! ## Each component has maximum one -/

theorem amgm3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ ((a + b + c) / 3) ^ 3 := by
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (a - c)),
    mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg ha (sq_nonneg (a - b)),
    mul_nonneg ha (sq_nonneg (a - c)), mul_nonneg hb (sq_nonneg (b - a)),
    mul_nonneg hb (sq_nonneg (b - c)), mul_nonneg hc (sq_nonneg (c - a)),
    mul_nonneg hc (sq_nonneg (c - b))]

theorem sum_y (y : Fin 3 × I → ℝ) :
    ∑ v, y v = cls (fun τ i => y (τ, i)) 0 + cls (fun τ i => y (τ, i)) 1
      + cls (fun τ i => y (τ, i)) 2 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]; rfl

theorem tri_le (S : I × I × I → Prop) [DecidablePred S] {y : Fin 3 × I → ℝ} (hy : ∀ v, 0 ≤ y v) :
    Pg (tri S) y ≤ ((∑ v, y v) / 3) ^ 3 := by
  have hc : ∀ τ, 0 ≤ cls (fun τ i => y (τ, i)) τ := fun τ => sum_nonneg fun i _ => hy _
  rw [sum_y]
  refine le_trans ?_ (amgm3 (hc 0) (hc 1) (hc 2))
  rw [Pg_tri]
  unfold cls
  rw [sum_mul_sum, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  have := mul_nonneg (mul_nonneg (hy (0, i)) (hy (1, j))) (hy (2, k))
  split_ifs <;> simp [this]

theorem HG_le (f : I → I) (τ : Fin 3) {y : Fin 3 × I → ℝ} (hy : ∀ v, 0 ≤ y v) :
    Pg (HG f τ) y ≤ ((∑ v, y v) / 3) ^ 3 := by
  set X : Fin 3 → I → ℝ := fun τ i => y (τ, i) with hX
  have hc : ∀ τ, 0 ≤ cls X τ := fun τ => sum_nonneg fun i _ => hy _
  have hs : ∑ v, y v = cls X τ + cls X (τ + 1) + cls X (τ + 2) := by
    rw [sum_y]; fin_cases τ <;> simp [hX] <;> ring
  rw [hs, Pg_HG]
  have h1 : Hval f τ X ≤ cls X τ * ((cls X (τ + 1) + cls X (τ + 2)) / 2) ^ 2 := by
    unfold Hval; rw [show cls X τ = ∑ i, X τ i from rfl, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hy _)
    nlinarith [sq_nonneg ((X (τ + 1) (f i) + (cls X (τ + 2) - X (τ + 2) (f i))) -
      (cls X (τ + 1) - X (τ + 1) (f i) + X (τ + 2) (f i)))]
  refine h1.trans ?_
  have := amgm3 (hc τ) (b := (cls X (τ + 1) + cls X (τ + 2)) / 2)
    (c := (cls X (τ + 1) + cls X (τ + 2)) / 2) (by linarith [hc (τ + 1), hc (τ + 2)])
    (by linarith [hc (τ + 1), hc (τ + 2)])
  rw [mul_assoc, ← sq] at this
  refine this.trans (le_of_eq ?_)
  ring

/-! ## The three 3-partite components of a tree -/

variable (par : I → I → Prop) [DecidableRel par] (r0 : I)

/-- Not all three indices are equal. -/
def SM : I × I × I → Prop := fun x => ¬ (x.1 = x.2.1 ∧ x.2.1 = x.2.2)
/-- Two indices are equal and the third one is adjacent to them. -/
def ST : I × I × I → Prop := fun x =>
  (x.1 = x.2.1 ∧ (par x.1 x.2.2 ∨ par x.2.2 x.1)) ∨
  (x.1 = x.2.2 ∧ (par x.1 x.2.1 ∨ par x.2.1 x.1)) ∨
  (x.2.1 = x.2.2 ∧ (par x.2.1 x.1 ∨ par x.1 x.2.1))
/-- Exactly two indices are the root. -/
def SR0 : I × I × I → Prop := fun x =>
  (x.1 = r0 ∧ x.2.1 = r0 ∧ x.2.2 ≠ r0) ∨ (x.1 = r0 ∧ x.2.1 ≠ r0 ∧ x.2.2 = r0) ∨
  (x.1 ≠ r0 ∧ x.2.1 = r0 ∧ x.2.2 = r0)

instance : DecidablePred (SM (I := I)) := fun x => by unfold SM; infer_instance
instance : DecidablePred (ST par) := fun x => by unfold ST; infer_instance
instance : DecidablePred (SR0 r0) := fun x => by unfold SR0; infer_instance

/-- The product of the three types at one index. -/
def mm (X : Fin 3 → I → ℝ) (i : I) : ℝ := X 0 i * X 1 i * X 2 i

/-- The edges with two colors at `i` and one color at `j`. -/
def sy (X : Fin 3 → I → ℝ) (i j : I) : ℝ :=
  X 0 i * X 1 i * X 2 j + X 0 i * X 2 i * X 1 j + X 1 i * X 2 i * X 0 j

theorem Pg_SM (y : Fin 3 × I → ℝ) : Pg (tri (SM (I := I))) y =
    cls (fun τ i => y (τ, i)) 0 * cls (fun τ i => y (τ, i)) 1 * cls (fun τ i => y (τ, i)) 2
      - ∑ i, mm (fun τ i => y (τ, i)) i := by
  rw [Pg_tri]
  have h : ∀ i j k : I, (if SM (i, j, k) then y (0, i) * y (1, j) * y (2, k) else 0)
      = y (0, i) * y (1, j) * y (2, k)
        - if k = j then (if j = i then y (0, i) * y (1, j) * y (2, k) else 0) else 0 := by
    intro i j k; unfold SM; simp only
    by_cases h1 : j = i
    · subst h1
      by_cases h2 : k = j
      · subst h2; simp
      · simp [h2, Ne.symm h2]
    · simp [h1, Ne.symm h1]
  simp only [h, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  congr 1
  unfold cls
  rw [sum_mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun j _ => by rw [mul_sum]

theorem Pg_ST (hpar : ∀ i j, par i j → ¬ par j i) (y : Fin 3 × I → ℝ) :
    Pg (tri (ST par)) y = ∑ i, ∑ j, if par i j then
      sy (fun τ i => y (τ, i)) i j + sy (fun τ i => y (τ, i)) j i else 0 := by
  have hir : ∀ i, ¬ par i i := fun i h => hpar i i h h
  rw [Pg_tri]
  have h : ∀ i j k : I, (if ST par (i, j, k) then y (0, i) * y (1, j) * y (2, k) else 0)
      = (if j = i then (if par i k ∨ par k i then y (0, i) * y (1, i) * y (2, k) else 0) else 0)
      + (if k = i then (if par i j ∨ par j i then y (0, i) * y (2, i) * y (1, j) else 0) else 0)
      + (if k = j then (if par j i ∨ par i j then y (1, j) * y (2, j) * y (0, i) else 0) else 0) := by
    intro i j k; unfold ST; simp only
    by_cases h1 : j = i
    · subst h1
      by_cases h2 : k = j
      · subst h2; simp [hir]
      · simp [h2, Ne.symm h2, hir]
    · by_cases h2 : k = i
      · subst h2; simp [h1, Ne.symm h1, hir]; split_ifs <;> ring
      · by_cases h3 : k = j
        · subst h3; simp [h1, Ne.symm h1, hir]; split_ifs <;> ring
        · simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  have adj : ∀ F : I → I → ℝ, ∑ i, ∑ j, (if par i j ∨ par j i then F i j else 0)
      = ∑ i, ∑ j, if par i j then F i j + F j i else 0 := by
    intro F
    have e1 : ∀ i j, (if par i j ∨ par j i then F i j else 0)
        = (if par i j then F i j else 0) + if par j i then F i j else 0 := by
      intro i j
      by_cases h1 : par i j
      · simp [h1, hpar i j h1]
      · simp [h1]
    have e2 : ∀ i j, (if par i j then F i j + F j i else 0)
        = (if par i j then F i j else 0) + if par i j then F j i else 0 := by
      intro i j; split_ifs <;> simp
    simp only [e1, e2, sum_add_distrib]
    congr 1
    exact sum_comm
  simp only [h, sum_add_distrib]
  have t1 : ∑ i, ∑ j, ∑ k, (if j = i then
      (if par i k ∨ par k i then y (0, i) * y (1, i) * y (2, k) else 0) else 0)
      = ∑ i, ∑ k, if par i k ∨ par k i then y (0, i) * y (1, i) * y (2, k) else 0 := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]; simp
  have t2 : ∑ i, ∑ j, ∑ k, (if k = i then
      (if par i j ∨ par j i then y (0, i) * y (2, i) * y (1, j) else 0) else 0)
      = ∑ i, ∑ k, if par i k ∨ par k i then y (0, i) * y (2, i) * y (1, k) else 0 := by
    simp
  have t3 : ∑ i, ∑ j, ∑ k, (if k = j then
      (if par j i ∨ par i j then y (1, j) * y (2, j) * y (0, i) else 0) else 0)
      = ∑ i, ∑ k, if par i k ∨ par k i then y (1, i) * y (2, i) * y (0, k) else 0 := by
    simp only [sum_ite_eq', mem_univ, ite_true]
    exact sum_comm
  rw [t1, t2, t3, adj, adj, adj, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold sy
  split_ifs <;> ring

theorem Pg_SR0 (y : Fin 3 × I → ℝ) :
    let X : Fin 3 → I → ℝ := fun τ i => y (τ, i)
    Pg (tri (SR0 r0)) y = X 0 r0 * X 1 r0 * (cls X 2 - X 2 r0)
      + X 0 r0 * X 2 r0 * (cls X 1 - X 1 r0) + X 1 r0 * X 2 r0 * (cls X 0 - X 0 r0) := by
  intro X
  rw [Pg_tri]
  have h : ∀ i j k : I, (if SR0 r0 (i, j, k) then y (0, i) * y (1, j) * y (2, k) else 0)
      = (if i = r0 then (if j = r0 then (if k = r0 then 0 else X 0 r0 * X 1 r0 * X 2 k) else 0) else 0)
      + (if i = r0 then (if k = r0 then (if j = r0 then 0 else X 0 r0 * X 2 r0 * X 1 j) else 0) else 0)
      + (if j = r0 then (if k = r0 then (if i = r0 then 0 else X 1 r0 * X 2 r0 * X 0 i) else 0) else 0) := by
    intro i j k; unfold SR0; simp only [X]
    by_cases h1 : i = r0 <;> by_cases h2 : j = r0 <;> by_cases h3 : k = r0 <;>
      simp [h1, h2, h3] <;> ring
  simp only [h, sum_add_distrib]
  have e1 : ∑ i, ∑ j, ∑ k, (if i = r0 then (if j = r0 then
      (if k = r0 then 0 else X 0 r0 * X 1 r0 * X 2 k) else 0) else 0)
      = ∑ k, if k = r0 then 0 else X 0 r0 * X 1 r0 * X 2 k := by
    simp [← sum_comm (s := (univ : Finset I)), sum_ite_irrel]
  have e2 : ∑ i, ∑ j, ∑ k, (if i = r0 then (if k = r0 then
      (if j = r0 then 0 else X 0 r0 * X 2 r0 * X 1 j) else 0) else 0)
      = ∑ k, if k = r0 then 0 else X 0 r0 * X 2 r0 * X 1 k := by
    simp [sum_ite_irrel]
  have e3 : ∑ i, ∑ j, ∑ k, (if j = r0 then (if k = r0 then
      (if i = r0 then 0 else X 1 r0 * X 2 r0 * X 0 i) else 0) else 0)
      = ∑ k, if k = r0 then 0 else X 1 r0 * X 2 r0 * X 0 k := by
    simp [sum_ite_irrel]
  rw [e1, e2, e3, sum_ne, sum_ne, sum_ne]
  simp only [← mul_sum, cls]
  ring

end comp

end MubayiInitialInterval
