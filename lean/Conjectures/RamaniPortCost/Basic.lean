import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Port arrays, their minimum cost and the product bound

Definitions for Problem 10.4 of Ramani (arXiv:2608.16035).  A port array for a graph `J` with `N`
rows is a family of columns `ψ i : Fin N → Fin (a i)` such that adjacent columns jointly separate
the rows.
-/

namespace RamaniPortCost

open Finset

variable {V : Type*} [Fintype V]

/-- The columns `ψ i : Fin N → Fin (a i)` separate every pair of rows along every edge of `J`. -/
def IsPortArray (J : SimpleGraph V) (N : ℕ) (a : V → ℕ) (ψ : ∀ i, Fin N → Fin (a i)) : Prop :=
  ∀ i j, J.Adj i j → Function.Injective fun r => (ψ i r, ψ j r)

/-- The alphabet sizes `a` occur in some port array with `N` rows. -/
def Realizable (J : SimpleGraph V) (N : ℕ) (a : V → ℕ) : Prop :=
  ∃ ψ, IsPortArray J N a ψ

/-- The number of rows in which a column takes the value `x`. -/
def fiberCard {N m : ℕ} (c : Fin N → Fin m) (x : Fin m) : ℕ := (univ.filter fun r => c r = x).card

/-- The fibers of a column have sizes differing by at most one. -/
def EquitableColumn {N m : ℕ} (c : Fin N → Fin m) : Prop :=
  ∀ x y, fiberCard c x ≤ fiberCard c y + 1

/-- The alphabet sizes `a` occur in a port array all of whose columns are equitable. -/
def EquitablyRealizable (J : SimpleGraph V) (N : ℕ) (a : V → ℕ) : Prop :=
  ∃ ψ, IsPortArray J N a ψ ∧ ∀ i, EquitableColumn (ψ i)

/-- Positive integer labels whose product along every edge is at least `N`. -/
def ProductFeasible (J : SimpleGraph V) (N : ℕ) (a : V → ℕ) : Prop :=
  (∀ i, 1 ≤ a i) ∧ ∀ i j, J.Adj i j → N ≤ a i * a j

/-- The total cost of the alphabet sizes `a` at cost `w i` per symbol of column `i`. -/
def cost (w : V → ℝ) (a : V → ℕ) : ℝ := ∑ i, w i * a i

/-- `P_N`, the least cost of a port array with `N` rows. -/
noncomputable def portCost (J : SimpleGraph V) (w : V → ℝ) (N : ℕ) : ℝ :=
  sInf (cost w '' {a | Realizable J N a})

/-- `L_N`, the least cost of labels satisfying the product bound. -/
noncomputable def productCost (J : SimpleGraph V) (w : V → ℝ) (N : ℕ) : ℝ :=
  sInf (cost w '' {a | ProductFeasible J N a})

theorem finite_cost_le {w : V → ℝ} (hw : ∀ i, 0 < w i) (c : ℝ) :
    {a : V → ℕ | cost w a ≤ c}.Finite := by
  classical
  refine (Fintype.piFinset fun i => range (⌊c / w i⌋₊ + 1)).finite_toSet.subset ?_
  intro a ha
  rw [mem_coe, Fintype.mem_piFinset]
  intro i
  rw [mem_range]
  rw [Nat.lt_succ_iff]
  apply Nat.le_floor
  rw [le_div_iff₀ (hw i), mul_comm]
  refine le_trans ?_ ha
  exact single_le_sum (f := fun i => w i * (a i : ℝ))
    (fun j _ => mul_nonneg (hw j).le (Nat.cast_nonneg _)) (mem_univ i)

/-- A nonempty family of label vectors has a member of least cost. -/
theorem exists_least_cost {w : V → ℝ} (hw : ∀ i, 0 < w i) {S : Set (V → ℕ)} (hS : S.Nonempty) :
    IsLeast (cost w '' S) (sInf (cost w '' S)) := by
  obtain ⟨a₀, ha₀⟩ := hS
  have hfin : (S ∩ {a | cost w a ≤ cost w a₀}).Finite := (finite_cost_le hw _).inter_of_right _
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image _ (cost w) hfin ⟨a₀, ha₀, le_refl (cost w a₀)⟩
  have : IsLeast (cost w '' S) (cost w a) := by
    refine ⟨⟨a, ha.1, rfl⟩, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    by_cases h : cost w b ≤ cost w a₀
    · exact hmin b ⟨hb, h⟩
    · exact ha.2.trans (not_le.1 h).le
  rwa [this.csInf_eq]

omit [Fintype V] in
theorem realizable_const (J : SimpleGraph V) (N : ℕ) : Realizable J N fun _ => N :=
  ⟨fun _ r => r, fun _ _ _ _ _ h => (Prod.ext_iff.1 h).1⟩

omit [Fintype V] in
theorem Realizable.productFeasible {J : SimpleGraph V} {N : ℕ} (hN : 1 ≤ N) {a : V → ℕ}
    (h : Realizable J N a) : ProductFeasible J N a := by
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨fun i => (ψ i ⟨0, hN⟩).pos, fun i j hij => ?_⟩
  simpa using Fintype.card_le_of_injective _ (hψ i j hij)

/-- `P_N` is attained. -/
theorem portCost_isLeast (J : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 < w i) (N : ℕ) :
    IsLeast (cost w '' {a | Realizable J N a}) (portCost J w N) :=
  exists_least_cost hw ⟨_, realizable_const J N⟩

omit [Fintype V] in
theorem productFeasible_const (J : SimpleGraph V) {N m : ℕ} (hm : 1 ≤ m) (h : N ≤ m * m) :
    ProductFeasible J N fun _ => m := ⟨fun _ => hm, fun _ _ _ => h⟩

/-- `L_N` is attained. -/
theorem productCost_isLeast (J : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 < w i) {N : ℕ} :
    IsLeast (cost w '' {a | ProductFeasible J N a}) (productCost J w N) :=
  exists_least_cost hw ⟨fun _ => N + 1, productFeasible_const J (by omega) (by nlinarith)⟩

/-- The elementary lower bound `L_N ≤ P_N`. -/
theorem productCost_le_portCost (J : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 < w i) {N : ℕ}
    (hN : 1 ≤ N) : productCost J w N ≤ portCost J w N := by
  obtain ⟨a, ha, h⟩ := (portCost_isLeast J hw N).1
  rw [← h]
  exact (productCost_isLeast J hw).2 ⟨a, Realizable.productFeasible hN ha, rfl⟩

omit [Fintype V] in
/-- Restricting to fewer rows. -/
theorem Realizable.mono {J : SimpleGraph V} {M N : ℕ} (h : M ≤ N) {a : V → ℕ}
    (ha : Realizable J N a) : Realizable J M a := by
  obtain ⟨ψ, hψ⟩ := ha
  refine ⟨fun i r => ψ i (Fin.castLE h r), fun i j hij r s hrs => ?_⟩
  exact Fin.castLE_injective h (hψ i j hij hrs)

theorem portCost_mono (J : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 < w i) :
    Monotone (portCost J w) := by
  intro M N h
  obtain ⟨a, ha, h'⟩ := (portCost_isLeast J hw N).1
  rw [← h']
  exact (portCost_isLeast J hw M).2 ⟨a, Realizable.mono h ha, rfl⟩

omit [Fintype V] in
theorem EquitablyRealizable.realizable {J : SimpleGraph V} {N : ℕ} {a : V → ℕ}
    (h : EquitablyRealizable J N a) : Realizable J N a := let ⟨ψ, h, _⟩ := h; ⟨ψ, h⟩

/-- If a least-cost product-feasible vector is realizable, the two minima agree. -/
theorem portCost_eq_of_realizable (J : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 < w i) {N : ℕ}
    (hN : 1 ≤ N) {a : V → ℕ} (ha : Realizable J N a) (hc : cost w a = productCost J w N) :
    portCost J w N = productCost J w N :=
  le_antisymm (hc ▸ (portCost_isLeast J hw N).2 ⟨a, ha, rfl⟩) (productCost_le_portCost J hw hN)

/-- Every fiber of an equitable column with `m` symbols has at most `b` rows when `N ≤ m * b`. -/
theorem EquitableColumn.fiberCard_le {N m b : ℕ} {c : Fin N → Fin m} (hc : EquitableColumn c)
    (h : N ≤ m * b) (x : Fin m) : fiberCard c x ≤ b := by
  classical
  by_contra hx
  have hsum : ∑ y, fiberCard c y = N := by
    have := card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ) (by simp)
    simpa [fiberCard] using this.symm
  have hlt : ∑ _y : Fin m, b < ∑ y, fiberCard c y := by
    refine sum_lt_sum (fun y _ => ?_) ⟨x, mem_univ x, not_le.1 hx⟩
    have := hc x y
    omega
  simp at hlt
  omega

end RamaniPortCost
