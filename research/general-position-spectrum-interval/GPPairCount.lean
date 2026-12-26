import GPPairUpper
import GPPairChoice

/-!
# Counting on the path and the fixed side

Write e for the bonus from adjoining the sink q to a maximum set on
W. A set attaining the upper bound either permits the addition of p
to a maximum set when e is zero, or supplies a set compatible with
both p and q separately. These alternatives drive the change of cut.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [DecidableEq V] {U D F : Arcs V} {A B W S : Finset V}
    {p q : V} {r : V → ℕ} {e : ℕ}

def SourceWin (U F : Arcs V) (W : Finset V) (p : V) (e : ℕ) : Prop :=
  e = 0 ∧ ∃ T ⊆ W, General (restricted F W) T ∧ T.card = scoreOn F W ∧
    General (sideWithSource U F W p) (insert p T)

def BothWin (U F : Arcs V) (W : Finset V) (p q : V) (e : ℕ) : Prop :=
  ∃ T ⊆ W, General (restricted F W) T ∧ T.card + 1 = scoreOn F W + e ∧
    General (sideWithSource U F W p) (insert p T) ∧
    General (sideWithSink U F W q) (insert q T)

structure Side (U F : Arcs V) (W : Finset V) (p q : V) (e : ℕ) : Prop where
  o : Orients U F
  small : e ≤ 1
  bonus : e = 1 ↔ ∃ T ⊆ W, General (restricted F W) T ∧ T.card = scoreOn F W ∧
    General (sideWithSink U F W q) (insert q T)
  /-- If two selected vertices lie on the path, the selected part of W
  avoids all vertices reachable from p. Equality requires a replacement set
  that extends separately by the source and by the sink. -/
  avoid : ∀ T ⊆ W, General (restricted F W) T →
    (∀ x ∈ T, ∀ n, ¬ Walk (sideWithSource U F W p) n p x) →
    T.card + 2 ≤ scoreOn F W + e ∧
      (scoreOn F W + e ≤ T.card + 2 → BothWin U F W p q e)

theorem fixed_side (o : Orients U F) (ok : AvoidBound U F W p) (q : V) :
    ∃ e, Side U F W p q e := by
  have avoid (e : ℕ) (T : Finset V) (sub : T ⊆ W) (g : General (restricted F W) T)
      (no : ∀ x ∈ T, ∀ n, ¬ Walk (sideWithSource U F W p) n p x) :
      T.card + 2 ≤ scoreOn F W + e ∧
        (scoreOn F W + e ≤ T.card + 2 → BothWin U F W p q e) := by
    have := ok T sub g no
    exact ⟨by omega, fun _ => by omega⟩
  by_cases h : ∃ T ⊆ W, General (restricted F W) T ∧ T.card = scoreOn F W ∧
      General (sideWithSink U F W q) (insert q T)
  · exact ⟨1, o, le_rfl, iff_of_true rfl h, avoid 1⟩
  exact ⟨0, o, Nat.zero_le _, iff_of_false Nat.zero_ne_one h, avoid 0⟩

private theorem tally (cut : Cut U A B W p q r) (S : Finset V) :
    S.card = (S ∩ A).card + (S ∩ W).card + (S ∩ insert q B).card ∧
    (S ∩ insert q B).card = (S ∩ B).card + if q ∈ S then 1 else 0 := by
  have decomp : S = ((S ∩ A) ∪ (S ∩ W)) ∪ (S ∩ insert q B) := by
    ext x
    have := cut.cover x
    simp only [mem_union, mem_inter, mem_insert]
    tauto
  have dis : Disjoint ((S ∩ A) ∪ (S ∩ W)) (S ∩ insert q B) := by
    apply disjoint_left.mpr
    intro x hx h
    rcases mem_insert.mp (mem_inter.mp h).2 with rfl | xb
    · exact (mem_union.mp hx).elim (fun a => cut.qa (mem_inter.mp a).2)
        (fun w => cut.qw (mem_inter.mp w).2)
    exact (mem_union.mp hx).elim (fun a => disjoint_left.mp cut.ab (mem_inter.mp a).2 xb)
      (fun w => disjoint_left.mp cut.bw xb (mem_inter.mp w).2)
  constructor
  · exact (congrArg card decomp).trans (by
      rw [card_union_of_disjoint dis, card_union_of_disjoint
        (cut.aw.mono inter_subset_right inter_subset_right)])
  by_cases h : q ∈ S
  · have eq : S ∩ insert q B = insert q (S ∩ B) := by ext; simp; grind
    rw [eq, card_insert_of_notMem (by simp [cut.qb]), ite_eq_left h]
  have eq : S ∩ insert q B = S ∩ B := by ext; simp; grind
  rw [eq, ite_eq_right h, add_zero]

/-- The selected part outside the chosen region contributes at most
s+1. Under saturation one of the two extension witnesses exists. -/
theorem bounds (cut : Cut U A B W p q r) (side : Side U F W p q e)
    (st : State U F A B W p q r D) (g : General D S) :
    S.card ≤ (S ∩ region q e B).card + scoreOn F W + 1 ∧
    S.card ≤ B.card + scoreOn F W + e + 1 ∧
    (¬ SourceWin U F W p e → S.card ≤ (S ∩ insert q B).card + scoreOn F W + e) ∧
    (B.card + scoreOn F W + e < S.card → SourceWin U F W p e ∨ BothWin U F W p q e) := by
  obtain ⟨ca, gw, sink, source, avoid⟩ := parts cut st g
  have sw : S ∩ W ⊆ W := inter_subset_right
  have cw := scoreOn_bound F W _ sw gw
  have cb : (S ∩ B).card ≤ B.card := card_le_card inter_subset_right
  obtain ⟨size, ce⟩ := tally cut S
  have small := side.small
  have tw (h : 2 ≤ (S ∩ A).card) := side.avoid _ sw gw (avoid h)
  have capq (h : q ∈ S) : (S ∩ W).card + 1 ≤ scoreOn F W + e := by
    rcases cw.eq_or_lt with eq | lt
    · rw [side.bonus.mpr ⟨_, sw, gw, eq, sink h⟩, eq]
    omega
  have basic : (S ∩ A).card + (S ∩ W).card ≤ scoreOn F W + 1 := by
    by_cases two : 2 ≤ (S ∩ A).card
    · have := (tw two).1; omega
    omega
  have plus : S.card ≤ (S ∩ B).card + scoreOn F W + e + 1 := by
    split at ce
    · rename_i hq
      have := capq hq
      by_cases two : 2 ≤ (S ∩ A).card
      · have := (tw two).1; omega
      omega
    omega
  have strict (no : ¬ SourceWin U F W p e) :
      S.card ≤ (S ∩ insert q B).card + scoreOn F W + e := by
    by_contra bad
    by_cases two : 2 ≤ (S ∩ A).card
    · have := (tw two).1; omega
    exact no ⟨by omega, _, sw, gw, by omega, source (by omega)⟩
  refine ⟨?_, by omega, strict, ?_⟩
  · unfold region
    split <;> omega
  intro big
  apply or_iff_not_imp_left.mpr
  intro no
  have := strict no
  have hq : q ∈ S := by
    by_contra h
    rw [ite_eq_right h] at ce
    omega
  rw [ite_eq_left hq] at ce
  have := capq hq
  by_cases two : 2 ≤ (S ∩ A).card
  · exact (tw two).2 (by omega)
  exact ⟨_, sw, gw, by omega, source (by omega), sink hq⟩

end GPInterval.Rank.Pair
