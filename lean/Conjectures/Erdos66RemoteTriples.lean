module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteTriples.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteVariance

/-! Ordered noncollinear triples. The local expression keeps the
off-line mass visible for the final depth thirteen argument. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Remote

theorem sum_le_big {X : Type*} {s t : Finset X} {f g : X → ℝ}
    (hst : s ⊆ t) (hg : ∀ x, 0 ≤ g x) (h : ∀ x ∈ s, f x ≤ g x) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ t, g x :=
  (sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg hst (fun x _ _ ↦ hg x))

variable {F Y : Type*} [Field F] [Fintype F] {w : Planes F → ℝ}

def line (x y : Planes F) : Finset (Planes F) :=
  univ.image fun t : F ↦ x + t • (y-x)

theorem outside_line {x y z : Planes F} (hz : z ∉ line x y) :
    ∀ t : F, z-x ≠ t • (y-x) := by
  intro t h
  exact hz (mem_image.mpr ⟨t,mem_univ _,by rw [← h,add_sub_cancel]⟩)

def localTriples (w : Planes F → ℝ) (S : Finset (Planes F)) :=
  ∑ x ∈ S, w x * ∑ y ∈ S.erase x, w y * mass w (S \ line x y)

variable [DecidableEq Y]

def triple (w : Planes F → ℝ) (f : Planes F → Y) (x y z : Planes F) : ℝ :=
  if y ≠ x ∧ z ∉ line x y ∧ f y = f x ∧ f z = f x then w x * (w y * w z) else 0

def triples (w : Planes F → ℝ) (f : Planes F → Y) :=
  ∑ x, ∑ y, ∑ z, triple w f x y z

theorem triple_nonneg (hw : ∀ x, 0 ≤ w x) (f : Planes F → Y) (x y z : Planes F) :
    0 ≤ triple w f x y z := by
  unfold triple
  split_ifs
  · exact mul_nonneg (hw x) (mul_nonneg (hw y) (hw z))
  · exact le_rfl

theorem triples_nonneg (hw : ∀ x, 0 ≤ w x) (f : Planes F → Y) :
    0 ≤ triples w f := sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦
  sum_nonneg fun z _ ↦ triple_nonneg hw f x y z

theorem localTriples_le (hw : ∀ x, 0 ≤ w x) (f : Planes F → Y)
    (S : Finset (Planes F)) (h : ∀ x ∈ S, ∀ y ∈ S, f x = f y) :
    localTriples w S ≤ triples w f := by
  unfold triples localTriples mass
  simp only [mul_sum]
  refine sum_le_big (subset_univ _) (fun x ↦ sum_nonneg fun y _ ↦
    sum_nonneg fun z _ ↦ triple_nonneg hw f x y z) fun x hx ↦ ?_
  refine sum_le_big (subset_univ _) (fun y ↦ sum_nonneg fun z _ ↦
    triple_nonneg hw f x y z) fun y hy ↦ ?_
  refine sum_le_big (subset_univ _) (triple_nonneg hw f x y) fun z hz ↦ ?_
  obtain ⟨hy',hy''⟩ := mem_erase.mp hy
  obtain ⟨hz',hz''⟩ := mem_sdiff.mp hz
  simp [triple,hy',hz'',h y hy'' x hx,h z hz' x hx]

variable [Fintype (Endo F)] {l : ℕ}

theorem triple_projection (hl : l ≤ 16) {x y z : Planes F}
    (hy : y ≠ x) (hz : z ∉ line x y) :
    (∑ U : Endo F, if project hl U y = project hl U x ∧ project hl U z = project hl U x
      then uniform (Endo F) U else 0) = 1 / (Fintype.card F : ℝ)^(4*l) := by
  rw [← uniform_two_rows hl (sub_ne_zero.mpr hy) (outside_line hz) 0 0]
  refine sum_congr rfl fun U _ ↦ ?_
  by_cases h₁ : trunc hl (U y) = trunc hl (U x) <;>
    by_cases h₂ : trunc hl (U z) = trunc hl (U x) <;>
    simp [project,map_sub,sub_eq_zero,h₁,h₂]

theorem triple_mean (hl : l ≤ 16) (hw : ∀ x, 0 ≤ w x) (x y z : Planes F) :
    (∑ U : Endo F, uniform (Endo F) U * triple w (project hl U) x y z) ≤
      w x * (w y * w z) / (Fintype.card F : ℝ)^(4*l) := by
  have h0 := div_nonneg (mul_nonneg (hw x) (mul_nonneg (hw y) (hw z)))
    (show (0 : ℝ) ≤ (Fintype.card F : ℝ)^(4*l) by positivity)
  by_cases hy : y = x
  · subst y
    simp [triple,h0]
  by_cases hz : z ∈ line x y
  · simp [triple,hz,h0]
  apply le_of_eq
  calc
    _ = (∑ U : Endo F, if project hl U y = project hl U x ∧ project hl U z = project hl U x
          then uniform (Endo F) U else 0) * (w x * (w y * w z)) := by
        simp only [triple,ne_eq,hy,hz,not_false_eq_true,true_and, sum_mul,mul_ite,ite_mul,
          zero_mul,mul_zero]
    _ = _ := by rw [triple_projection hl hy hz]; ring

theorem triples_mean (hl : l ≤ 16) (hw : ∀ x, 0 ≤ w x) :
    (∑ U : Endo F, uniform (Endo F) U * triples w (project hl U)) ≤
      (∑ x, w x)^3 / (Fintype.card F : ℝ)^(4*l) := by
  simp only [triples,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ x, ∑ y, ∑ z, w x * (w y * w z) / (Fintype.card F : ℝ)^(4*l) := by
      refine sum_le_sum fun x _ ↦ ?_
      rw [sum_comm]
      refine sum_le_sum fun y _ ↦ ?_
      rw [sum_comm]
      exact sum_le_sum fun z _ ↦ triple_mean hl hw x y z
    _ = _ := by simp only [← sum_div,← mul_sum,← sum_mul]; ring

end Erdos66.Remote
