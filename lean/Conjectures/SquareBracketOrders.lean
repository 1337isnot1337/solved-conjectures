import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra

/-! Initial ordinals for the regular-successor square-bracket theorem. -/

namespace SquareBracket
open Cardinal Set
open scoped Classical
noncomputable section

variable {K I : Type} [LinearOrder K]
  [LinearOrder I]

/-- I has regular infinite size and K is its successor. -/
structure Frame (I K : Type) [LinearOrder I] [LinearOrder K] where
  inf : ℵ₀ ≤ #I
  suc : #K = Order.succ #I
  left : ∀ i : I, #(Iic i) < #I
  right : ∀ x : K, #(Iic x) ≤ #I
  boundI : ∀ s : Set I, #s < #I → ∃ i, ∀ j ∈ s, j < i
  boundK : ∀ s : Set K, #s ≤ #I → ∃ i, ∀ j ∈ s, j < i

theorem bound_of_cof {X : Type} [LinearOrder X] {s : Set X} (h : #s < Order.cof X) :
    ∃ i, ∀ j ∈ s, j < i := by
  by_contra! he
  exact h.not_ge (Order.cof_le fun i => he i)

theorem initial (κ : Cardinal.{0}) (h : κ.IsRegular) :
    Frame κ.ord.ToType (Order.succ κ).ord.ToType := by
  have h' := isRegular_succ h.aleph0_le
  refine ⟨by rw [mk_ord_toType];exact h.aleph0_le, by simp,?_,?_,?_,?_⟩
  · intro i
    exact mk_Iic_lt i (by simp) (by simpa using h.aleph0_le)
  · intro x
    have hh := mk_Iic_lt x (by simp) (by simpa using h'.aleph0_le)
    rw [mk_ord_toType] at hh ⊢
    exact Order.lt_succ_iff.mp hh
  · intro s hs
    exact bound_of_cof (by simpa only [Ordinal.cof_toType,h.cof_ord,mk_ord_toType] using hs)
  · intro s hs
    apply bound_of_cof
    rw [Ordinal.cof_toType,h'.cof_ord]
    exact Order.lt_succ_iff.mpr (by simpa using hs)

namespace Frame
variable (d : Frame I K)
include d

theorem more (x : K) : ∃ y, x < y := by
  obtain ⟨y,h⟩ := d.boundK _ (d.right x)
  exact ⟨y,h _ le_rfl⟩

theorem moreI (x : I) : ∃ y, x < y := by
  obtain ⟨y,h⟩ := d.boundI _ (d.left x)
  exact ⟨y,h _ le_rfl⟩

theorem dominate {X : Type} (h : #X ≤ #I) (f : X → K) : ∃ y, ∀ i, f i < y := by
  obtain ⟨y,hy⟩ := d.boundK (range f) (mk_range_le.trans h)
  exact ⟨y,fun i => hy _ (mem_range_self _)⟩

section
variable [OrderBot I]

theorem enumExists : ∃ e : K → K → I, ∀ b, Set.InjOn (e b) (Iic b) := by
  have h : ∀ b : K, Nonempty (Iic b ↪ I) := fun b => (le_def _ _).mp (d.right b)
  let g (b : K) := Classical.choice (h b)
  refine ⟨fun b x => if h : x ≤ b then g b ⟨x,h⟩ else ⊥,?_⟩
  intro b x hx y hy he
  simp only [dite_eq_left (show x ≤ b from hx),dite_eq_left (show y ≤ b from hy)] at he
  exact congrArg Subtype.val ((g b).injective he)

def code := d.enumExists.choose
theorem inj (b : K) : Set.InjOn (d.code b) (Iic b) := d.enumExists.choose_spec b

end

theorem unbounded {A : Set K} (hA : #A = #K) (x : K) : ∃ y ∈ A, x < y := by
  by_contra! h
  have h' := (mk_le_mk_of_subset (show A ⊆ Iic x from fun y hy => h y hy)).trans (d.right x)
  rw [hA,d.suc] at h'
  exact (Order.lt_succ _).not_ge h'

end Frame

end
end SquareBracket
