import Conjectures.ErdosFaudreeOrdmanDual
import Mathlib.Analysis.LocallyConvex.Separation

/-! Finite profile purchases. Arrays count the two orientations of
each edge. Thus a diagonal entry counts an edge twice. Separating the
closed unit-cost set from the target would give a feasible dual price
that violates the objective bound. -/

namespace ErdosFaudreeOrdmanRectangle.Profiles
open Finset
open scoped Classical
noncomputable section

variable {I C V : Type} [Fintype I] [Fintype V] {S : C → Finset I}

def unit (i j : I) : I → I → ℝ :=
  fun u v => if i = u ∧ j = v then 1 else 0

def edge (S : C → Finset I) (i j : I) :=
  if meet S i j then unit i j + unit j i else 0

def admissible (S : C → Finset I) (f : V → I) :=
  ∀ a b, a ≠ b → meet S (f a) (f b)

def supply (S : C → Finset I) (f : V → I) : I → I → ℝ :=
  (1/2:ℝ) • ∑ a, ∑ b, if a = b then 0 else edge S (f a) (f b)

def demand (S : C → Finset I) (x : I → ℝ) : I → I → ℝ :=
  (1/2:ℝ) • ∑ i, ∑ j, (x i * x j) • edge S i j

omit [Fintype I] in
theorem edge_comm (S : C → Finset I) (i j : I) : edge S i j = edge S j i := by
  have hm : meet S i j ↔ meet S j i := by simp only [meet,and_comm]
  simp only [edge,hm,add_comm]

/-- A derivation consists of finitely many profiles with nonnegative
coefficients, allowing any unused budget. -/
inductive Buys (S : C → Finset I) : (I → I → ℝ) → ℝ → Prop where
  | free {t : ℝ} (ht : 0 ≤ t) : Buys S 0 t
  | one {A : Type} [Fintype A] {f : A → I} (hf : admissible S f) : Buys S (supply S f) 1
  | add {M N : I → I → ℝ} {s t : ℝ} (h : Buys S M s) (k : Buys S N t) :
      Buys S (M+N) (s+t)
  | scale {M : I → I → ℝ} {s t : ℝ} (h : Buys S M s) (ht : 0 ≤ t) :
      Buys S (t • M) (t*s)

omit [Fintype I] in
theorem buy_edge (S : C → Finset I) (i j : I) : Buys S (edge S i j) 1 := by
  by_cases hm : meet S i j
  · have rev : meet S j i := by simpa only [meet,and_comm] using hm
    have ok : admissible S ![i,j] := by
      intro a b hn
      fin_cases a <;> fin_cases b <;> first | exact (hn rfl).elim | exact hm | exact rev
    have he : supply S ![i,j] = edge S i j := by
      simp [supply,Fin.sum_univ_succ,edge_comm S j i]
      ext u v
      simp
      ring
    rw [← he]
    exact Buys.one ok
  · rw [edge,ite_eq_right hm]
    exact Buys.free zero_le_one

omit [Fintype I] in
theorem convex_budget (S : C → Finset I) : Convex ℝ {M | Buys S M 1} := by
  intro M hM N hN a b ha hb hab
  have p : Buys S (a • M + b • N) (a*1 + b*1) :=
    (Buys.scale hM ha).add (Buys.scale hN hb)
  rw [mul_one,mul_one,hab] at p
  exact p

def price (S : C → Finset I) (L : (I → I → ℝ) →ₗ[ℝ] ℝ) (i j : I) : ℝ := L (edge S i j)

omit [Fintype I] in
theorem feasible_price (L : (I → I → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ M, Buys S M 1 → L M ≤ 1) : Dual S (price S L) := by
  refine ⟨fun i j => congrArg L (edge_comm S i j),?_,?_⟩
  · intro i j h
    by_contra hm
    simp [price,edge,hm] at h
  intro A inst f hf
  have bound := hL _ (Buys.one (f:=f) hf)
  rw [supply,map_smul,smul_eq_mul,map_sum] at bound
  have eq (i : A) :
      L (∑ j, if i = j then 0 else edge S (f i) (f j)) =
        (∑ j, price S L (f i) (f j)) - price S L (f i) (f i) := by
    rw [map_sum,← add_sum_erase univ _ (mem_univ i),
      ← add_sum_erase univ (fun j => price S L (f i) (f j)) (mem_univ i),
      add_sub_cancel_left,ite_eq_left rfl,map_zero,zero_add]
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (mem_erase.mp hj).1.symm]
    rfl
  simp_rw [eq] at bound
  linarith

theorem value (S : C → Finset I) (x : I → ℝ) (L : (I → I → ℝ) →ₗ[ℝ] ℝ) :
    L (demand S x) = bilinear x (price S L) x / 2 := by
  simp only [demand,bilinear,price,map_smul,smul_eq_mul,map_sum,mul_sum,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem closed_budget (S : C → Finset I) (x : I → ℝ) {F : ℝ} (hp : 0 < F)
    (bound : ∀ Y, Dual S Y → bilinear x Y x / 2 ≤ F) :
    F⁻¹ • demand S x ∈ closure {M | Buys S M 1} := by
  by_contra hn
  obtain ⟨L,u,hL,hu⟩ := geometric_hahn_banach_closed_point
    (convex_budget S).closure isClosed_closure hn
  have pos : 0 < u := by
    simpa using hL 0 (subset_closure (show Buys S 0 1 from Buys.free zero_le_one))
  let P := u⁻¹ • L.toLinearMap
  have hh : ∀ M, Buys S M 1 → P M ≤ 1 := by
    intro M hM
    change u⁻¹ * L M ≤ 1
    rw [inv_mul_le_iff₀ pos,mul_one]
    exact (hL M (subset_closure hM)).le
  have obj := bound _ (feasible_price P hh)
  rw [← value] at obj
  change u⁻¹ * L (demand S x) ≤ F at obj
  rw [inv_mul_le_iff₀ pos] at obj
  rw [map_smul,smul_eq_mul,lt_inv_mul_iff₀ hp] at hu
  linarith

end
end ErdosFaudreeOrdmanRectangle.Profiles
