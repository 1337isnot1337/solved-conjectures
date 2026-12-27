import GrekosComposeModel

/-!
# Per-occurrence digit probes

Different occurrences, including those with a repeated header, may need
different pin fields at the same digit. A window probe requests one
description per digit and occurrence. The decoded words are restricted
to their union. A missing pin can enlarge the interval.
-/

namespace GrekosCompose
open GrekosVerify Finset

variable {ι : Type*} {k n : ℕ} (D : Model ι k n)

/-- Coordinates address a digit in the window and one versioned slot. -/
abbrev Key {L w : ℕ} (s : Span L w) (k : ℕ) := ↥(Ico s.i s.stop) × Fin k

abbrev Probe (s : Span D.L D.width) := Key s k → Fin D.probes

/-- The interval reported by one description, on precisely its queried bits. -/
def report (j : ℕ) (r : Fin k) (v : ι → Bool) (q : Fin D.probes) : ℤ × ℤ :=
  D.query j r q (bits (D.look j r q) v)

/-- Pointwise hypotheses. Exact descriptions need only exist for
genuine words. They need not be unique or agree across positions. -/
structure Probes (a b : ℕ) : Prop where
  word : ∀ c, (D.inspect c).card ≤ a
  digit : ∀ j < D.L, ∀ r q, (D.look j r q).card ≤ b
  sound : ∀ j < D.L, ∀ r v, Good D r v → ∀ q,
    (report D j r v q).1 ≤ (D.slot j (D.header r) v).1 ∧
    (D.slot j (D.header r) v).2 ≤ (report D j r v q).2
  exactAt : ∀ j < D.L, ∀ r v, Good D r v →
    ∃ q, report D j r v q = D.slot j (D.header r) v

/-- The budget for a word test or one window probe. -/
def budget (a b : ℕ) := max a ((D.width+1)*k*b)

variable [DecidableEq ι] (s : Span D.L D.width)

/-- One common list of bit positions for all the words. -/
def need (q : Probe D s) : Finset ι :=
  univ.biUnion fun t : Key s k => D.look t.1.val t.2 (q t)

private theorem included (q : Probe D s) (t : Key s k) :
    D.look t.1.val t.2 (q t) ⊆ need D s q :=
  fun _ hi => mem_biUnion.mpr ⟨t, mem_univ _, hi⟩

/-- Leave known slots unchanged. Only digits inside the window
participate in the test. -/
def opened (q : Probe D s) (y : Fin k → need D s q → Bool)
    (j : ℕ) : Fin (k+n) → ℤ × ℤ :=
  if hj : j ∈ Ico s.i s.stop then
    Fin.append (fun r =>
      let t : Key s k := (⟨j, hj⟩, r)
      D.query j r (q t) (narrow (included D s q t) (y r))) (D.known j)
  else fun _ => (0, 0)

variable {D} {a b : ℕ}

/-- The union bound is linear in the number of digit-occurrence pairs. -/
theorem need_bound (laws : Probes D a b) (q : Probe D s) :
    (need D s q).card ≤ budget D a b := by
  have small (t : Key s k) : t.1.val < D.L :=
    (mem_Ico.mp t.1.property).2.trans_le s.within
  calc
    (need D s q).card ≤ ∑ t : Key s k, (D.look t.1.val t.2 (q t)).card := card_biUnion_le
    _ ≤ ∑ _t : Key s k, b := sum_le_sum fun t _ => laws.digit _ (small t) _ _
    _ = (s.stop-s.i)*k*b := by simp [Key, Fintype.card_prod]
    _ ≤ (D.width+1)*k*b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by have := s.short; omega))
    _ ≤ budget D a b := le_max_right _ _

private theorem opened_at (q : Probe D s) (x : Fin k → ι → Bool) (j : ℕ)
    (hj : j ∈ Ico s.i s.stop) :
    opened D s q (bits (need D s q) ∘ x) j =
      Fin.append (fun r => report D j r (x r) (q (⟨j, hj⟩, r))) (D.known j) := by
  rw [opened, dite_eq_left hj]
  rfl

/-- The exact carry window passes precisely when every enlarged probe
passes. Choose a sharp description independently at each key for the
reverse implication. -/
theorem probe_iff (laws : Probes D a b) {x : Fin k → ι → Bool}
    (good : ∀ r, Good D r (x r)) :
    feasible D s (row D x) ↔
      ∀ q, feasible D s (opened D s q (bits (need D s q) ∘ x)) := by
  constructor
  · intro test q
    refine GrekosGuard.window_mono test ?_ (fun _ _ _ => rfl)
    intro j lo hi
    let A := opened D s q (bits (need D s q) ∘ x)
    have mem := mem_Ico.mpr ⟨lo, hi⟩
    have sub (r : Fin (k+n)) :
        (A j r).1 ≤ (row D x j r).1 ∧ (row D x j r).2 ≤ (A j r).2 := by
      dsimp only [A]
      rw [opened_at s q x j mem, row]
      cases r using Fin.addCases with
      | left r =>
        rw [Fin.append_left, Fin.append_left]
        exact laws.sound j (hi.trans_le s.within) r _ (good r) _
      | right r => simp only [Fin.append_right, le_refl, and_self]
    exact Set.Icc_subset_Icc (sum_le_sum fun r _ => (sub r).1) (sum_le_sum fun r _ => (sub r).2)
  intro all
  have sharp (t : Key s k) : ∃ q, report D t.1.val t.2 (x t.2) q =
      D.slot t.1.val (D.header t.2) (x t.2) :=
    laws.exactAt _ ((mem_Ico.mp t.1.property).2.trans_le s.within) _ _ (good _)
  obtain ⟨q, hq⟩ := Classical.axiomOfChoice sharp
  refine GrekosGuard.window_mono (all q) ?_ (fun _ _ _ => rfl)
  intro j lo hi
  have mem := mem_Ico.mpr ⟨lo, hi⟩
  have eq : opened D s q (bits (need D s q) ∘ x) j = row D x j := by
    rw [opened_at s q x j mem, row]
    exact congrArg (fun z => Fin.append z (D.known j))
      (funext fun r => hq (⟨j, mem⟩, r))
  dsimp only [aggregate, GrekosGuard.totals]
  rw [eq]

end GrekosCompose
