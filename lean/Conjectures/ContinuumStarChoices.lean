import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra

/-!
A homogeneous prefix construction for Erdős–Galvin–Hajnal, Problem 6.
Use functions on finite sets of colors with the eventual order. Any
family indexed by the color type has a strict upper bound, so one cell
of any coloring with these colors is cofinal. We use the same fact at each node of a finite tree.
-/
namespace ContinuumStar
noncomputable section
open Finset Filter
open scoped Classical

universe u
abbrev P (C : Type u) := Finset C → ℕ
abbrev X (C : Type u) := ℕ → P C
variable {C : Type u}

def Below (x y : P C) : Prop := ∀ᶠ k in atTop, x k < y k

theorem Below.trans {x y z : P C} (h : Below x y) (g : Below y z) : Below x z := by
  filter_upwards [h,g] with _ h₁ h₂ using h₁.trans h₂

theorem Below.ne {x y : P C} (h : Below x y) : x ≠ y := by
  rintro rfl
  obtain ⟨_,hx⟩ := h.exists
  exact hx.false

theorem upper (f : C → P C) : ∃ x, ∀ i, Below (f i) x := by
  refine ⟨fun k => (∑ i ∈ k, f i k) + 1, fun i => ?_⟩
  filter_upwards [eventually_ge_atTop ({i} : Finset C)] with k hk
  exact Nat.lt_succ_of_le (single_le_sum (f:=fun i => f i k) (fun _ _ => Nat.zero_le _)
    (hk (mem_singleton_self i)))

theorem bound (x : Bool → X C) (m : ℕ) : ∃ z : P C, ∀ b i, i < m → Below (x b i) z := by
  refine ⟨fun k => (∑ i ∈ range m, (x false i k + x true i k)) + 1, fun b i hi => ?_⟩
  apply Eventually.of_forall
  intro k
  have hh := single_le_sum (f:=fun i => x false i k + x true i k)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  apply Nat.lt_succ_of_le
  cases b <;> omega

theorem cofinal (c : P C → C) : ∃ i, ∀ x : P C, ∃ y, Below x y ∧ c y = i := by
  by_contra! h
  choose f hf using h
  obtain ⟨x,hx⟩ := upper f
  exact hf (c x) x (hx (c x)) rfl

def front (m : ℕ) (c : X C → C) : ℕ → X C → C
  | 0, x => c x
  | k+1, x => (cofinal (fun y => front m c k (Function.update x (m-(k+1)) y))).choose

theorem extend (m : ℕ) (c : X C → C) (x : X C) (k : ℕ) (z : P C) :
    ∃ y, Below z y ∧
      front m c k (Function.update x (m-(k+1)) y) = front m c (k+1) x := by
  rw [front]
  exact (cofinal _).choose_spec z

/-- The two coordinate lists occupy disjoint slots. -/
def slot (s : ℕ) (b : Bool) (i : ℕ) := if b then 2*(i+s)+1 else 2*i
def used (s : ℕ) (t : ℕ) (b : Bool) := if b then t/2-s else (t+1)/2

theorem slot_inj {s i j : ℕ} {b d : Bool} (h : slot s b i = slot s d j) :
    b = d ∧ i = j := by
  cases b <;> cases d <;> simp [slot] at * <;> omega

private theorem advance (m s t : ℕ) (b : Bool) (c : X C → C) (x : X C) (z : P C) :
    ∃ y, front m c (m-used s (t+1) b) y = front m c (m-used s t b) x ∧
      (∀ i < m, slot s b i < t → y i = x i) ∧
      ∀ i < m, slot s b i = t → Below z (y i) := by
  by_cases h : ∃ i < m, slot s b i = t
  · obtain ⟨i,hi,rfl⟩ := h
    let k := m-(i+1)
    have hu : used s (slot s b i) b = i := by cases b <;> simp [used,slot] <;> omega
    have hv : used s (slot s b i+1) b = i+1 := by cases b <;> simp [used,slot] <;> omega
    rw [hu,hv, show m-i = k+1 by unfold k; omega]
    obtain ⟨v,hv,he⟩ := extend m c x k z
    rw [show m-(k+1) = i by unfold k; omega] at he
    refine ⟨_,he,?_,?_⟩
    · intro j _ hj
      exact Function.update_of_ne (show j ≠ i from fun e => (e ▸ hj : slot s b i < slot s b i).false) _ _
    intro j _ hj
    rw [(slot_inj hj).2, Function.update_self]
    exact hv
  have he : m-used s (t+1) b = m-used s t b := by
    by_contra hn
    refine h ⟨used s t b, ?_, ?_⟩ <;>
      cases b <;> simp only [used,slot,Bool.false_eq_true,ite_false,ite_true] at * <;> omega
  exact ⟨x,by rw [he],fun _ _ _ => rfl,fun i hi ht => (h ⟨i,hi,ht⟩).elim⟩

theorem weave (m s : ℕ) (c : X C → C) :
    ∃ x : Bool → X C, c (x false) = c (x true) ∧
      ∀ b d i j, i < m → j < m → slot s b i < slot s d j → Below (x b i) (x d j) := by
  have build (t : ℕ) : ∃ x : Bool → X C,
      front m c (m-used s t false) (x false) = front m c (m-used s t true) (x true) ∧
      ∀ b d i j, i < m → j < m → slot s b i < slot s d j → slot s d j < t →
        Below (x b i) (x d j) := by
    induction t with
    | zero => exact ⟨fun _ _ _ => 0, by simp [used], fun _ _ _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ t ih =>
      obtain ⟨x,hx,ho⟩ := ih
      obtain ⟨z,hz⟩ := bound x m
      choose y hy hold hnew using fun b => advance m s t b c (x b) z
      refine ⟨y, by rw [hy,hy,hx], ?_⟩
      intro b d i j hi hj hij hjt
      rw [hold b i hi (by omega)]
      rcases (show slot s d j < t ∨ slot s d j = t by omega) with h|h
      · rw [hold d j hj h]
        exact ho b d i j hi hj hij h
      exact (hz b i hi).trans (hnew d j hj h)
  obtain ⟨x,hx,ho⟩ := build (2*(m+s)+2)
  have hu (b : Bool) : m-used s (2*(m+s)+2) b = 0 := by cases b <;> simp [used] <;> omega
  rw [hu,hu] at hx
  refine ⟨x,hx,fun b d i j hi hj hij => ho b d i j hi hj hij ?_⟩
  cases d <;> simp [slot] <;> omega

end
end ContinuumStar
