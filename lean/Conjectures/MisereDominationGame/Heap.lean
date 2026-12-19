import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic.CasesM
import Mathlib.Tactic.IntervalCases

namespace MisereDominationGame

/-! ## Summaries of heap positions -/

/-- Summary of a heap position: actual size `S`, number of virtual piles `K`,
virtual weight `W`, and shifted peak `E` (`E = max (2c - t + 4)` over virtual piles). -/
@[ext] structure Sm where
  S : ℕ
  K : ℕ
  W : ℕ
  E : ℕ

instance : Add Sm := ⟨fun a b => ⟨a.S + b.S, a.K + b.K, a.W + b.W, max a.E b.E⟩⟩
instance : Zero Sm := ⟨⟨0, 0, 0, 0⟩⟩

@[simp] theorem Sm.add_S (a b : Sm) : (a + b).S = a.S + b.S := rfl
@[simp] theorem Sm.add_K (a b : Sm) : (a + b).K = a.K + b.K := rfl
@[simp] theorem Sm.add_W (a b : Sm) : (a + b).W = a.W + b.W := rfl
@[simp] theorem Sm.add_E (a b : Sm) : (a + b).E = max a.E b.E := rfl
@[simp] theorem Sm.zero_S : (0 : Sm).S = 0 := rfl
@[simp] theorem Sm.zero_K : (0 : Sm).K = 0 := rfl
@[simp] theorem Sm.zero_W : (0 : Sm).W = 0 := rfl
@[simp] theorem Sm.zero_E : (0 : Sm).E = 0 := rfl

instance : AddCommMonoid Sm where
  add_assoc a b c := by ext <;> simp <;> omega
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> omega
  nsmul := nsmulRec

/-- Heap lengths `0, 1, 4, 5` contribute no virtual pile. -/
def good (h : ℕ) : Prop := h = 0 ∨ h = 1 ∨ h = 4 ∨ h = 5
instance (h : ℕ) : Decidable (good h) := by unfold good; infer_instance

/-- Virtual weight `c(h)`. -/
def cw (h : ℕ) : ℕ := if good h then 0 else if h ≤ 3 then 1 else h / 2 - 2
/-- Number of virtual piles of a heap (0 or 1). -/
def kb (h : ℕ) : ℕ := if good h then 0 else 1
/-- Shifted peak contribution `2c - t + 4` (with `t = 3` for even and `t = 5` for odd heaps). -/
def ew (h : ℕ) : ℕ := if good h then 0 else if h % 2 = 0 then 2 * cw h + 1 else 2 * cw h - 1

/-- Summary of a single heap. -/
def sig (h : ℕ) : Sm := ⟨h, kb h, cw h, ew h⟩

/-- Exhaustive description of a single heap summary by linear facts. -/
def SC (h k w e : ℕ) : Prop :=
  (h ≤ 5 ∧ h % 4 ≤ 1 ∧ k = 0 ∧ w = 0 ∧ e = 0) ∨
  (h = 2 ∧ k = 1 ∧ w = 1 ∧ e = 3) ∨
  (h = 3 ∧ k = 1 ∧ w = 1 ∧ e = 1) ∨
  (h = 2 * w + 4 ∧ k = 1 ∧ 1 ≤ w ∧ e = 2 * w + 1) ∨
  (h = 2 * w + 5 ∧ k = 1 ∧ 1 ≤ w ∧ e + 1 = 2 * w)

theorem sig_SC (h : ℕ) : SC h (sig h).K (sig h).W (sig h).E := by
  simp only [SC, sig, kb, cw, ew, good]
  split_ifs <;> omega

theorem sig_S (h : ℕ) : (sig h).S = h := rfl

theorem sig_zero : sig 0 = 0 := by ext <;> rfl

/-- The P-position test of the written proof (player to move loses), in summary form. -/
def PN (s k w e : ℕ) : Prop :=
  (s % 2 = 1 ∧ k = 0) ∨
  (s % 2 = 0 ∧ k ≠ 0 ∧ (k = 1 ∨ w % 2 = 1) ∧ w % 2 = 1 ∧ w + 4 ≤ e) ∨
  (s % 2 = 0 ∧ 2 ≤ k ∧ w % 2 = 0 ∧ e ≤ w + 1)

/-- Invariant satisfied by every attainable summary. -/
def IN (k w e : ℕ) : Prop :=
  (k = 0 ∧ w = 0 ∧ e = 0) ∨ (1 ≤ k ∧ k ≤ w ∧ 1 ≤ e ∧ e ≤ 2 * w + 1 ∧ e % 2 = 1)

def isP (x : Sm) : Prop := PN x.S x.K x.W x.E
def Inv (x : Sm) : Prop := IN x.K x.W x.E

/-- Generalize the four fields of `sig t`, recording the linear facts about them. -/
macro "gsig " t:term : tactic => `(tactic| (
  have := sig_SC $t; (try simp only [sig_S] at *);
  generalize (sig $t).K = _k at *;
  generalize (sig $t).W = _w at *; generalize (sig $t).E = _e at *))

macro "prep" : tactic => `(tactic| (
  simp only [isP, Inv, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *))

macro "crunch" : tactic => `(tactic| (
  simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega))

theorem Inv_sig (h : ℕ) : Inv (sig h) := by
  unfold Inv; gsig h; simp only [SC, IN] at *; omega

theorem Inv_add {a b : Sm} (ha : Inv a) (hb : Inv b) : Inv (a + b) := by
  prep; simp only [IN] at *; omega

theorem Inv_zero : Inv 0 := by unfold Inv IN; simp

/-! ## No move from a P-position leads to a P-position -/

theorem HA1 (R : Sm) (h : ℕ) (hR : Inv R) (hP : isP (R + sig (h + 1))) :
    ¬ isP (R + sig h) := by
  prep; gsig (h + 1); gsig h; intro hQ; crunch

theorem HA2 (R : Sm) (h : ℕ) (hR : Inv R) (hP : isP (R + sig (h + 2))) :
    ¬ isP (R + sig h) := by
  prep; gsig (h + 2); gsig h; intro hQ; crunch

theorem HA3 (R : Sm) (a b : ℕ) (hR : Inv R) (hP : isP (R + sig (a + b + 3))) :
    ¬ isP (R + (sig a + sig b)) := by
  prep; gsig (a + b + 3); gsig a; gsig b; intro hQ; crunch


/-! ## Moves from an N-position to a P-position (summary level) -/

/-- Summary-level effect of a single heap move: remove one or two tokens,
or remove three tokens and split the remainder into two heaps. -/
def Opt (h : ℕ) (C : Sm) : Prop :=
  (1 ≤ h ∧ C = sig (h - 1)) ∨ (2 ≤ h ∧ C = sig (h - 2)) ∨
  ∃ a b, a + b + 3 = h ∧ C = sig a + sig b

theorem opt1 {h : ℕ} (hh : 1 ≤ h) : Opt h (sig (h - 1)) := Or.inl ⟨hh, rfl⟩
theorem opt2 {h : ℕ} (hh : 2 ≤ h) : Opt h (sig (h - 2)) := Or.inr (Or.inl ⟨hh, rfl⟩)
theorem opt3 {h : ℕ} (a b : ℕ) (hh : a + b + 3 = h) : Opt h (sig a + sig b) :=
  Or.inr (Or.inr ⟨a, b, hh, rfl⟩)

/-- The two P-branches for even actual size. -/
def P2 (x : Sm) : Prop := x.S % 2 = 0 ∧ x.K ≠ 0 ∧ x.W % 2 = 1 ∧ x.W + 4 ≤ x.E
def P3 (x : Sm) : Prop := x.S % 2 = 0 ∧ 2 ≤ x.K ∧ x.W % 2 = 0 ∧ x.E ≤ x.W + 1

theorem isP_of_P2 {x : Sm} (h : P2 x) : isP x := by
  unfold P2 at h; unfold isP PN; omega
theorem isP_of_P3 {x : Sm} (h : P3 x) : isP x := by
  unfold P3 at h; unfold isP PN; omega

macro "prep2" : tactic => `(tactic| (
  simp only [isP, Inv, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *))

/-- Positive form of the even-size reference test used at odd positions. -/
def refP (x : Sm) : Prop :=
  (x.K ≠ 0 ∧ x.W % 2 = 1 ∧ x.W + 4 ≤ x.E) ∨ (2 ≤ x.K ∧ x.W % 2 = 0 ∧ x.E ≤ x.W + 1)

/-! ## Small heaps -/

theorem sig_one : sig 1 = ⟨1, 0, 0, 0⟩ := by ext <;> rfl
theorem sig_two : sig 2 = ⟨2, 1, 1, 3⟩ := by ext <;> rfl
theorem sig_three : sig 3 = ⟨3, 1, 1, 1⟩ := by ext <;> rfl
theorem sig_four : sig 4 = ⟨4, 0, 0, 0⟩ := by ext <;> rfl
theorem sig_five : sig 5 = ⟨5, 0, 0, 0⟩ := by ext <;> rfl
theorem sig_six : sig 6 = ⟨6, 1, 1, 3⟩ := by ext <;> rfl
theorem sig_seven : sig 7 = ⟨7, 1, 1, 1⟩ := by ext <;> rfl
theorem sig_eight : sig 8 = ⟨8, 1, 2, 5⟩ := by ext <;> rfl
theorem sig_nine : sig 9 = ⟨9, 1, 2, 3⟩ := by ext <;> rfl
theorem sig_ten : sig 10 = ⟨10, 1, 3, 7⟩ := by ext <;> rfl
theorem sig_eleven : sig 11 = ⟨11, 1, 3, 5⟩ := by ext <;> rfl
theorem sig_twelve : sig 12 = ⟨12, 1, 4, 9⟩ := by ext <;> rfl
theorem sig_thirteen : sig 13 = ⟨13, 1, 4, 7⟩ := by ext <;> rfl

macro "small" : tactic => `(tactic| (
  simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E,
    sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight,
    sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W,
    Sm.zero_E] at *; omega))

end MisereDominationGame
