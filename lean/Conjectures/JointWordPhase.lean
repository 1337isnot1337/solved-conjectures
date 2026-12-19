import Conjectures.JointWordOriented
import Conjectures.JointWordOffsets

/-! The signed phase lemma for fixed circuits. Colors at one uniformly
sampled label are read through the inverses of all application prefixes.
All circuits use the same tuple of independent uniform generators. -/

namespace FerayNonpower.Joint

open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Circuits

variable {I A C V : Type*} {c : Circuits I A} {target : A → Bool}
  (ht : ∀ a, target (c.flip a) = !target a)
  (g : {a // target a = true} → Equiv.Perm V)

/-- Product in application order for the first k signed letters from i. -/
def walk (i : I) : ℕ → Equiv.Perm V
  | 0 => 1
  | k + 1 => follow ht g (c.forward i k) * walk i k

variable [Fintype I] (len : I → ℕ) (s : c.Starts)

/-- The row at v reads every coloring through the matching inverse prefix. -/
def row (colors : I → V → C) (v : V) (i : I) : C :=
  colors (s.base i) ((walk ht g (s.base i) (offset s i)).symm v)

/-- The twist is applied only as the traversal returns to its starting phase. -/
def wrap (R : I → Equiv.Perm C) (i : I) : Equiv.Perm C :=
  if offset s i + 1 = len (s.base i) then R (s.base i) else 1

/-- Only the colorings and twists at chosen starts matter. -/
def Allowed (R : I → Equiv.Perm C) (colors : I → V → C) (B : ℕ) : Prop :=
  ∀ i, ∃ E : Finset V, E.card ≤ B ∧ ∀ v ∉ E,
    colors (s.base i) (walk ht g (s.base i) (len (s.base i)) v) =
      R (s.base i) (colors (s.base i) v)

variable {ht g len s} {R : I → Equiv.Perm C} {colors : I → V → C} {B : ℕ}

theorem Allowed.steps (ha : Allowed ht g len s R colors B) (h : c.Roots len) :
    Follows ht g (wrap len s R) (row ht g s colors) B := by
  intro i
  let P := walk ht g (s.base i) (offset s i)
  let F := follow ht g (c.name i)
  have hw : walk ht g (s.base i) (offset s i + 1) = F * P := by
    rw [walk,forward,reached]
  obtain ⟨E,hE,he⟩ := ha i
  refine ⟨E.map P.toEmbedding,by simpa using hE,?_⟩
  intro v hv
  have hv' : P.symm v ∉ E := fun hv' =>
    hv (mem_map.mpr ⟨P.symm v,hv',P.apply_symm_apply v⟩)
  unfold row wrap
  rw [h.offset_next s,s.fixed]
  by_cases hw' : offset s i + 1 = len (s.base i)
  · rw [ite_eq_left hw',ite_eq_left hw',walk]
    have hh := he (P.symm v) hv'
    rw [← hw',hw,Equiv.Perm.mul_apply,Equiv.apply_symm_apply] at hh
    exact hh
  · rw [ite_eq_right hw',ite_eq_right hw',hw]
    change colors (s.base i) ((F * P).symm (F v)) = colors (s.base i) (P.symm v)
    simp [Equiv.Perm.mul_def]

variable [Fintype C] [Fintype A]

/-- Failure for some choice of the circuit colorings. The choices can
depend on all the random generators and may have exceptional labels. -/
def badColorings (V : Type*) [Fintype V] (ht : ∀ a, target (c.flip a) = !target a)
    (len : I → ℕ) (s : c.Starts) (R : I → Equiv.Perm C) (B : ℕ) (ε : ℝ) : ℝ :=
  fraction (fun g : {a // target a = true} → Equiv.Perm V =>
    ∃ colors, Allowed ht g len s R colors B ∧ ε ≤ distance (empirical (row ht g s colors)))

theorem Roots.coloring_bounds (h : c.Roots len) (V : Type*) [Fintype V]
    (ht : ∀ a, target (c.flip a) = !target a) (s : c.Starts)
    (R : I → Equiv.Perm C) (B : ℕ) (ε : ℝ) :
    0 ≤ badColorings V ht len s R B ε ∧
      badColorings V ht len s R B ε ≤ fails V ht (wrap len s R) B ε := by
  unfold badColorings fails
  refine ⟨fraction_nonneg _, fraction_mono ?_⟩
  rintro g ⟨colors,ha,hfar⟩
  exact ⟨_,ha.steps h,hfar⟩

/-- Simultaneous phase independence in probability for every allowed
coloring, with fixed signed roots, palette twists and error budget. -/
theorem Roots.phase_limit [Nonempty C] (h : c.Roots len)
    (ht : ∀ a, target (c.flip a) = !target a) (s : c.Starts)
    (R : I → Equiv.Perm C) (B : ℕ) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun N => badColorings (Fin N) ht len s R B ε) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.follows_limit ht (wrap len s R) B he)
    (fun N => (h.coloring_bounds (Fin N) ht s R B ε).1)
    (fun N => (h.coloring_bounds (Fin N) ht s R B ε).2)

omit [Fintype A] in
/-- The one-position law really is the empirical color law at that
circuit's start, even though the same label is sampled in all circuits. -/
theorem row_marginal [Fintype V] (ht : ∀ a, target (c.flip a) = !target a)
    (g : {a // target a = true} → Equiv.Perm V) (s : c.Starts)
    (colors : I → V → C) (y : I → C) (i : I) :
    cylinder (empirical (row ht g s colors)) y {i} =
      (∑ v, if colors (s.base i) v = y i then (1 : ℝ) else 0) / Fintype.card V := by
  rw [empirical_cylinder]
  congr 1
  rw [← Equiv.sum_comp (walk ht g (s.base i) (offset s i)).symm
    (fun v => if colors (s.base i) v = y i then (1 : ℝ) else 0)]
  apply sum_congr rfl
  intro v _
  exact if_congr (by simp [row]) rfl rfl
end Circuits

end
end FerayNonpower.Joint
