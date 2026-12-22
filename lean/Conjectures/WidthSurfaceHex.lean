import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Int.Order.Basic
import Mathlib.Order.Lattice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# A hexagon in the triangular lattice

Lattice points are pairs of integers. The six unit steps are `(1,0)`, `(0,1)`, `(-1,1)` and their
negatives. The hexagon of side `L` consists of the points with `|x|`, `|y|`, `|x+y|` at most `L`.
-/

namespace WidthSurface

/-- The hexagon of side `L`. -/
def Hex (L : ℤ) (p : ℤ × ℤ) : Prop :=
  -L ≤ p.1 ∧ p.1 ≤ L ∧ -L ≤ p.2 ∧ p.2 ≤ L ∧ -L ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ L

instance (L : ℤ) (p : ℤ × ℤ) : Decidable (Hex L p) := by unfold Hex; infer_instance

/-- The six unit steps. -/
def Unit6 (u : ℤ × ℤ) : Prop :=
  u = (1, 0) ∨ u = (0, 1) ∨ u = (-1, 1) ∨ u = (-1, 0) ∨ u = (0, -1) ∨ u = (1, -1)

/-- Rotation by sixty degrees. -/
def rot (u : ℤ × ℤ) : ℤ × ℤ := (-u.2, u.1 + u.2)

theorem Unit6.rot {u : ℤ × ℤ} (h : Unit6 u) : Unit6 (rot u) := by
  rcases h with h | h | h | h | h | h <;> subst h <;> simp [Unit6, WidthSurface.rot]

theorem Unit6.neg {u : ℤ × ℤ} (h : Unit6 u) : Unit6 (-u) := by
  rcases h with h | h | h | h | h | h <;> subst h <;> simp [Unit6]

theorem Unit6.ne_zero {u : ℤ × ℤ} (h : Unit6 u) : u ≠ 0 := by
  rcases h with h | h | h | h | h | h <;> subst h <;> simp

theorem rot_rot (u : ℤ × ℤ) : rot (rot u) = rot u - u := by
  ext <;> simp [rot, sub_eq_add_neg]

theorem rot_three (u : ℤ × ℤ) : rot (rot (rot u)) = -u := by
  ext <;> simp [rot]

theorem Hex.mono {L M : ℤ} (h : L ≤ M) {p : ℤ × ℤ} (hp : Hex L p) : Hex M p := by
  unfold Hex at *; omega

theorem Hex.add {L M : ℤ} {p q : ℤ × ℤ} (hp : Hex L p) (hq : Hex M q) : Hex (L + M) (p + q) := by
  unfold Hex at *; simp only [Prod.fst_add, Prod.snd_add]; omega

theorem Hex.neg {L : ℤ} {p : ℤ × ℤ} (hp : Hex L p) : Hex L (-p) := by
  unfold Hex at *; simp only [Prod.fst_neg, Prod.snd_neg]; omega

theorem Unit6.hex {u : ℤ × ℤ} (h : Unit6 u) : Hex 1 u := by
  rcases h with h | h | h | h | h | h <;> subst h <;> simp [Hex]

theorem unit6_iff {u : ℤ × ℤ} : Unit6 u ↔ Hex 1 u ∧ u ≠ 0 := by
  refine ⟨fun h => ⟨h.hex, h.ne_zero⟩, ?_⟩
  obtain ⟨x, y⟩ := u
  simp only [Hex, Unit6, Prod.mk.injEq, ne_eq, Prod.mk_eq_zero]
  omega

/-- Close a goal about points given by linear coordinates. -/
macro "pt" : tactic => `(tactic|
  first
    | omega
    | exact Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega)))

/-- The perimeter, traversed in the positive direction from the corner `(0,-L)`. -/
def per (L i : ℤ) : ℤ × ℤ :=
  if i < L then (i, -L) else if i < 2 * L then (L, i - 2 * L)
  else if i < 3 * L then (3 * L - i, i - 2 * L) else if i < 4 * L then (3 * L - i, L)
  else if i < 5 * L then (-L, 5 * L - i) else (i - 6 * L, 5 * L - i)

/-- Points of the hexagon that are not in the next smaller one. -/
def Rim (L : ℤ) (p : ℤ × ℤ) : Prop := Hex L p ∧ ¬ Hex (L - 1) p

theorem per_last (L : ℤ) (hL : 0 < L) : per L (6 * L) = per L 0 := by
  unfold per
  split_ifs <;> pt

theorem per_rim {L i : ℤ} (h0 : 0 ≤ i) (h1 : i < 6 * L) : Rim L (per L i) := by
  unfold per Rim Hex
  split_ifs <;> simp only <;> omega

theorem per_inj {L i j : ℤ} (h0 : 0 ≤ i) (h1 : i < 6 * L) (h2 : 0 ≤ j) (h3 : j < 6 * L)
    (h : per L i = per L j) : i = j := by
  unfold per at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem per_surj {L : ℤ} {p : ℤ × ℤ} (hL : 0 < L) (h : Rim L p) :
    ∃ i, 0 ≤ i ∧ i < 6 * L ∧ per L i = p := by
  obtain ⟨x, y⟩ := p
  unfold Rim Hex at h
  simp only at h
  by_cases h1 : y = -L ∧ x < L
  · refine ⟨x, by omega, by omega, ?_⟩
    unfold per; split_ifs <;> pt
  by_cases h2 : x = L ∧ y < 0
  · refine ⟨y + 2 * L, by omega, by omega, ?_⟩
    unfold per; split_ifs <;> pt
  by_cases h3 : x + y = L ∧ 0 < x
  · refine ⟨y + 2 * L, by omega, by omega, ?_⟩
    unfold per; split_ifs <;> pt
  by_cases h4 : y = L ∧ -L < x
  · refine ⟨3 * L - x, by omega, by omega, ?_⟩
    unfold per; split_ifs <;> pt
  by_cases h5 : x = -L ∧ 0 < y
  · refine ⟨5 * L - y, by omega, by omega, ?_⟩
    unfold per; split_ifs <;> pt
  · refine ⟨x + 6 * L, by omega, by omega, ?_⟩
    unfold per; split_ifs <;> pt

/-- Lattice distance below the side length is realized along the perimeter. -/
theorem per_dist {L D i j : ℤ} (_ : 0 ≤ i) (_ : i ≤ j) (_ : j < 6 * L) (_ : D < L)
    (h : Hex D (per L j - per L i)) : j - i ≤ D ∨ 6 * L - (j - i) ≤ D := by
  unfold per Hex at h
  split_ifs at h <;> simp only [Prod.mk_sub_mk] at h <;> omega

/-- The corners of the hexagon. -/
def Corner (L i : ℤ) : Prop :=
  i = 0 ∨ i = L ∨ i = 2 * L ∨ i = 3 * L ∨ i = 4 * L ∨ i = 5 * L

instance (L i : ℤ) : Decidable (Corner L i) := by unfold Corner; infer_instance

/-- The step from the perimeter point `i` to the next one. -/
def dir (L i : ℤ) : ℤ × ℤ :=
  if i < L then (1, 0) else if i < 2 * L then (0, 1) else if i < 3 * L then (-1, 1)
  else if i < 4 * L then (-1, 0) else if i < 5 * L then (0, -1) else (1, -1)

theorem dir_unit (L i : ℤ) : Unit6 (dir L i) := by
  unfold dir Unit6; split_ifs <;> simp

theorem per_succ {L i : ℤ} (_ : 0 ≤ i) (_ : i < 6 * L) : per L (i + 1) = per L i + dir L i := by
  unfold per dir
  split_ifs <;> simp only [Prod.mk_add_mk] <;> pt

theorem per_in1 {L i : ℤ} (_ : 0 ≤ i) (_ : i < 6 * L) : Hex L (per L i + rot (dir L i)) := by
  unfold per dir Hex rot
  split_ifs <;> simp only [Prod.mk_add_mk] <;> omega

theorem per_in2 {L i : ℤ} (_ : 0 ≤ i) (_ : i < 6 * L) :
    Hex L (per L i + rot (rot (dir L i))) := by
  unfold per dir Hex rot
  split_ifs <;> simp only [Prod.mk_add_mk] <;> omega

theorem per_in3 {L i : ℤ} (_ : 0 ≤ i) (_ : i < 6 * L) :
    Hex L (per L i - dir L i) ↔ ¬ Corner L i := by
  unfold per dir Hex Corner
  split_ifs <;> simp only [Prod.mk_sub_mk] <;> constructor <;> intro h <;> omega

theorem per_only {L i : ℤ} (_ : 0 ≤ i) (_ : i < 6 * L) {e : ℤ × ℤ} (he : Unit6 e)
    (h : Hex L (per L i + e)) :
    e = dir L i ∨ e = rot (dir L i) ∨ e = rot (rot (dir L i)) ∨ e = -dir L i := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := unit6_iff.1 he
  obtain ⟨x, y⟩ := e
  have h8 : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    exact h7 (by rw [h.1, h.2]; rfl)
  clear he h7
  unfold per dir Hex rot at *
  split_ifs at h ⊢ <;> simp only [Prod.mk_add_mk, Prod.mk.injEq, Prod.neg_mk] at * <;> omega

theorem dir_pred {L i : ℤ} (_ : 0 < i) (_ : i < 6 * L) :
    -dir L (i - 1) = if Corner L i then rot (rot (dir L i)) else -dir L i := by
  unfold dir rot Corner
  split_ifs <;> first | omega | rfl

theorem per_pred {L i : ℤ} (h0 : 0 ≤ i) (h1 : i < 6 * L) :
    per L (if i = 0 then 6 * L - 1 else i - 1) =
      per L i + if Corner L i then rot (rot (dir L i)) else -dir L i := by
  split_ifs with h h2 h2
  · subst h
    have e := per_succ (L := L) (i := 6 * L - 1) (by omega) (by omega)
    have e1 : dir L (6 * L - 1) = (1, -1) := by unfold dir; split_ifs <;> first | omega | rfl
    have e2 : dir L 0 = (1, 0) := by unfold dir; split_ifs <;> first | omega | rfl
    rw [sub_add_cancel, per_last L (by omega), e1] at e
    rw [e, e2]
    ext <;> simp [rot]
  · exact absurd (.inl h) h2
  · have e := per_succ (L := L) (i := i - 1) (by omega) (by omega)
    have e1 := dir_pred (L := L) (i := i) (by omega) h1
    rw [ite_eq_left h2] at e1
    rw [sub_add_cancel] at e
    rw [← e1, e]
    ext <;> simp
  · have e := per_succ (L := L) (i := i - 1) (by omega) (by omega)
    have e1 := dir_pred (L := L) (i := i) (by omega) h1
    rw [ite_eq_right h2] at e1
    rw [sub_add_cancel] at e
    rw [← e1, e]
    ext <;> simp

end WidthSurface
