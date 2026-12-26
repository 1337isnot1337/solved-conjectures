import Definitions.Def_Prove2MeMisereDominationGame
import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
Ported from the solved-conjectures repository,
https://github.com/1337isnot1337/solved-conjectures, commit 63769c62
(directory `lean/Conjectures/`, the 10 modules in the import closure of
`MisereDominationGame.lean`: MisereDominationGame/{Game, Heap, HeapEven, HeapOdd, Positions,
Runs, Arith, Path, Cycle} and MisereDominationGame). Lean formalization committed by
Cinna Davis; written proof in `results/misere-domination-game/PROOF.md`.
This file uses only the imports `Definitions.Def_Prove2MeMisereDominationGame` and `Mathlib`.

Modified for Prove2Me: the modules are concatenated in dependency order, each in its own
`section` (imports and the two `#print axioms` lines removed). One proof is adapted to
Lean 4.33.1: in `sig_SC` (module Heap) `good` is unfolded after `split_ifs`, and `True`/`False`
conjuncts are simplified away before `omega`. The five local tactic macros of modules Heap and
HeapEven (`gsig`, `prep`, `prep2`, `crunch`, `small`) are expanded in place at each use, and the file sets `maxHeartbeats` to 1000000. Otherwise the code is unchanged, and a new section `MisereDominationBridge` (not in the source repository)
identifies the platform's fuelled game `wins` on dominated sets with the source's
`MoverWins` on undominated sets, and `cycleEdge` with `cycleGraph`.

The source code is distributed under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

-- ===== from sc/lean/Conjectures/MisereDominationGame/Game.lean =====
section
/-! # The misère domination game on a finite simple graph

The state is the finite set `U` of still-undominated vertices.  A move chooses a vertex `v`
whose closed neighbourhood meets `U` (so it dominates at least one new vertex); the new state
is `U \ N[v]`.  The game ends when no move is available, and under the misère convention the
player who made the last move loses, i.e. a player who has no move wins. -/

namespace MisereDominationGame

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- Closed neighbourhood `N[v]` of a vertex. -/
noncomputable def closedNbhd (G : SimpleGraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun w => w = v ∨ G.Adj v w)

theorem mem_closedNbhd (G : SimpleGraph V) (v w : V) :
    w ∈ closedNbhd G v ↔ w = v ∨ G.Adj v w := by
  classical
  simp [closedNbhd]

omit [Fintype V] in
theorem card_sdiff_lt {N U : Finset V} (h : (N ∩ U).Nonempty) : (U \ N).card < U.card := by
  apply Finset.card_lt_card
  refine ⟨Finset.sdiff_subset, fun hs => ?_⟩
  obtain ⟨x, hx⟩ := h
  rw [Finset.mem_inter] at hx
  have := hs hx.2
  simp [hx.1] at this

/-- `MoverWins G U`: in the misère domination game on `G` with undominated set `U`, the player
about to move has a winning strategy (the player making the last move loses). -/
noncomputable def MoverWins (G : SimpleGraph V) (U : Finset V) : Prop :=
  (∀ v, ¬ (closedNbhd G v ∩ U).Nonempty) ∨
  ∃ v, ∃ _ : (closedNbhd G v ∩ U).Nonempty, ¬ MoverWins G (U \ closedNbhd G v)
termination_by U.card
decreasing_by exact card_sdiff_lt (by assumption)

theorem moverWins_eq (G : SimpleGraph V) (U : Finset V) : MoverWins G U ↔
    ((∀ v, ¬ (closedNbhd G v ∩ U).Nonempty) ∨
      ∃ v, (closedNbhd G v ∩ U).Nonempty ∧ ¬ MoverWins G (U \ closedNbhd G v)) := by
  rw [MoverWins]
  simp only [exists_prop]

/-- A vertex in `U` always has a legal move at it. -/
theorem legal_self (G : SimpleGraph V) {U : Finset V} {u : V} (hu : u ∈ U) :
    (closedNbhd G u ∩ U).Nonempty :=
  ⟨u, Finset.mem_inter.2 ⟨(mem_closedNbhd G u u).2 (Or.inl rfl), hu⟩⟩

/-- Transfer principle: a predicate `Φ` (meaning "the player to move loses") on an invariant
family `R` of states that satisfies the misère recursion computes the outcome. -/
theorem bisim (G : SimpleGraph V) (R Φ : Finset V → Prop)
    (h1 : ∀ U, R U → Φ U → ∀ v, (closedNbhd G v ∩ U).Nonempty →
      R (U \ closedNbhd G v) ∧ ¬ Φ (U \ closedNbhd G v))
    (h2 : ∀ U, R U → Φ U → ∃ v, (closedNbhd G v ∩ U).Nonempty)
    (h3 : ∀ U, R U → ¬ Φ U → (∃ v, (closedNbhd G v ∩ U).Nonempty) →
      ∃ v, (closedNbhd G v ∩ U).Nonempty ∧ R (U \ closedNbhd G v) ∧ Φ (U \ closedNbhd G v)) :
    ∀ U, R U → (MoverWins G U ↔ ¬ Φ U) := by
  intro U
  induction hc : U.card using Nat.strong_induction_on generalizing U with
  | _ k ih =>
    intro hR
    subst hc
    rw [moverWins_eq]
    by_cases hΦ : Φ U
    · simp only [hΦ, not_true_eq_false, iff_false, not_or, not_forall, not_not, not_exists,
        not_and]
      refine ⟨h2 U hR hΦ, fun v hv => ?_⟩
      obtain ⟨hR', hΦ'⟩ := h1 U hR hΦ v hv
      exact (ih _ (card_sdiff_lt hv) _ rfl hR').2 hΦ'
    · simp only [hΦ, not_false_eq_true, iff_true]
      by_cases hex : ∃ v, (closedNbhd G v ∩ U).Nonempty
      · obtain ⟨v, hv, hR', hΦ'⟩ := h3 U hR hΦ hex
        refine Or.inr ⟨v, hv, fun hw => ?_⟩
        exact ((ih _ (card_sdiff_lt hv) _ rfl hR').1 hw) hΦ'
      · exact Or.inl (fun v hv => hex ⟨v, hv⟩)

/-- Outcomes are invariant under an isomorphism of graphs (given as an equivalence carrying
closed neighbourhoods to closed neighbourhoods). -/
theorem moverWins_map {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph V)
    (G' : SimpleGraph W) (e : V ≃ W)
    (he : ∀ v, (closedNbhd G v).map e.toEmbedding = closedNbhd G' (e v)) :
    ∀ U : Finset V, MoverWins G U ↔ MoverWins G' (U.map e.toEmbedding) := by
  intro U
  induction hc : U.card using Nat.strong_induction_on generalizing U with
  | _ k ih =>
    subst hc
    have hleg : ∀ v, (closedNbhd G' (e v) ∩ U.map e.toEmbedding).Nonempty ↔
        (closedNbhd G v ∩ U).Nonempty := by
      intro v; rw [← he, ← Finset.map_inter, Finset.map_nonempty]
    have hsd : ∀ v, U.map e.toEmbedding \ closedNbhd G' (e v) =
        (U \ closedNbhd G v).map e.toEmbedding := by
      intro v; rw [← he, Finset.map_sdiff]
    rw [moverWins_eq, moverWins_eq]
    constructor
    · rintro (h | ⟨v, hv, hw⟩)
      · left; intro w hw
        have := (hleg (e.symm w)).1; simp only [Equiv.apply_symm_apply] at this
        exact h _ (this hw)
      · right; refine ⟨e v, (hleg v).2 hv, ?_⟩
        rw [hsd, ← ih _ (card_sdiff_lt hv) _ rfl]; exact hw
    · rintro (h | ⟨w, hv, hw⟩)
      · left; intro v hv; exact h (e v) ((hleg v).2 hv)
      · right
        obtain ⟨v, rfl⟩ := e.surjective w
        refine ⟨v, (hleg v).1 hv, ?_⟩
        rw [hsd, ← ih _ (card_sdiff_lt ((hleg v).1 hv)) _ rfl] at hw; exact hw

/-- Two graphs whose closed neighbourhoods agree inside `U₀` have the same outcomes on all
subsets of `U₀`. -/
theorem moverWins_congr (G G' : SimpleGraph V) (U₀ : Finset V)
    (h : ∀ v, closedNbhd G v ∩ U₀ = closedNbhd G' v ∩ U₀) :
    ∀ U ⊆ U₀, (MoverWins G U ↔ MoverWins G' U) := by
  intro U
  induction hc : U.card using Nat.strong_induction_on generalizing U with
  | _ k ih =>
    intro hU
    subst hc
    have hN : ∀ v, closedNbhd G v ∩ U = closedNbhd G' v ∩ U := by
      intro v
      rw [← Finset.inter_eq_right.2 hU, ← Finset.inter_assoc, h, Finset.inter_assoc]
    have hS : ∀ v, U \ closedNbhd G v = U \ closedNbhd G' v := by
      intro v; ext x
      have := congrArg (x ∈ ·) (hN v)
      simp only [Finset.mem_inter, eq_iff_iff] at this
      simp only [Finset.mem_sdiff]; tauto
    rw [moverWins_eq, moverWins_eq]
    simp only [hN, hS]
    constructor
    · rintro (h | ⟨v, hv, hw⟩)
      · exact Or.inl h
      · refine Or.inr ⟨v, hv, ?_⟩
        rwa [← ih _ (card_sdiff_lt hv) _ rfl ((Finset.sdiff_subset).trans hU)]
    · rintro (h | ⟨v, hv, hw⟩)
      · exact Or.inl h
      · refine Or.inr ⟨v, hv, ?_⟩
        rwa [ih _ (card_sdiff_lt hv) _ rfl ((Finset.sdiff_subset).trans hU)]

end MisereDominationGame
end

-- ===== from sc/lean/Conjectures/MisereDominationGame/Heap.lean =====
section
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
  simp only [SC, sig, kb, cw, ew]
  split_ifs <;> simp only [good] at * <;>
    (try simp only [and_true, true_and, and_false, false_and, or_false, false_or]) <;> omega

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




theorem Inv_sig (h : ℕ) : Inv (sig h) := by
  unfold Inv; (have := sig_SC h; (try simp only [sig_S] at *); generalize (sig h).K = _k at *; generalize (sig h).W = _w at *; generalize (sig h).E = _e at *); simp only [SC, IN] at *; omega

theorem Inv_add {a b : Sm} (ha : Inv a) (hb : Inv b) : Inv (a + b) := by
  (simp only [isP, Inv, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); simp only [IN] at *; omega

theorem Inv_zero : Inv 0 := by unfold Inv IN; simp

/-! ## No move from a P-position leads to a P-position -/

theorem HA1 (R : Sm) (h : ℕ) (hR : Inv R) (hP : isP (R + sig (h + 1))) :
    ¬ isP (R + sig h) := by
  (simp only [isP, Inv, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC (h + 1); (try simp only [sig_S] at *); generalize (sig (h + 1)).K = _k at *; generalize (sig (h + 1)).W = _w at *; generalize (sig (h + 1)).E = _e at *); (have := sig_SC h; (try simp only [sig_S] at *); generalize (sig h).K = _k at *; generalize (sig h).W = _w at *; generalize (sig h).E = _e at *); intro hQ; (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)

theorem HA2 (R : Sm) (h : ℕ) (hR : Inv R) (hP : isP (R + sig (h + 2))) :
    ¬ isP (R + sig h) := by
  (simp only [isP, Inv, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC (h + 2); (try simp only [sig_S] at *); generalize (sig (h + 2)).K = _k at *; generalize (sig (h + 2)).W = _w at *; generalize (sig (h + 2)).E = _e at *); (have := sig_SC h; (try simp only [sig_S] at *); generalize (sig h).K = _k at *; generalize (sig h).W = _w at *; generalize (sig h).E = _e at *); intro hQ; (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)

theorem HA3 (R : Sm) (a b : ℕ) (hR : Inv R) (hP : isP (R + sig (a + b + 3))) :
    ¬ isP (R + (sig a + sig b)) := by
  (simp only [isP, Inv, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC (a + b + 3); (try simp only [sig_S] at *); generalize (sig (a + b + 3)).K = _k at *; generalize (sig (a + b + 3)).W = _w at *; generalize (sig (a + b + 3)).E = _e at *); (have := sig_SC a; (try simp only [sig_S] at *); generalize (sig a).K = _k at *; generalize (sig a).W = _w at *; generalize (sig a).E = _e at *); (have := sig_SC b; (try simp only [sig_S] at *); generalize (sig b).K = _k at *; generalize (sig b).W = _w at *; generalize (sig b).E = _e at *); intro hQ; (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)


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


end MisereDominationGame
end

-- ===== from sc/lean/Conjectures/MisereDominationGame/HeapEven.lean =====
section
namespace MisereDominationGame

theorem HB_E2big (R : Sm) (h : ℕ) (hR : Inv R) (hRK : R.K = 0)
    (_h14 : 14 ≤ h) (hS : (R + sig h).S % 2 = 0)
    (hN : ¬ ((sig h).W % 2 = 1 ∧ (sig h).W + 4 ≤ (sig h).E)) :
    P2 (R + sig (h - 2)) := by
  (simp only [isP, Inv, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC h; (try simp only [sig_S] at *); generalize (sig h).K = _k at *; generalize (sig h).W = _w at *; generalize (sig h).E = _e at *); (have := sig_SC (h - 2); (try simp only [sig_S] at *); generalize (sig (h - 2)).K = _k at *; generalize (sig (h - 2)).W = _w at *; generalize (sig (h - 2)).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)

theorem HB_E3a (R : Sm) (p : ℕ) (hR : Inv R) (hS : (R + sig p).S % 2 = 0)
    (hK : 2 ≤ (R + sig p).K) (hW : (R + sig p).W % 2 = 0)
    (hbig : (R + sig p).W + 5 ≤ (sig p).E) : P2 (R + sig (p - 2)) := by
  (simp only [isP, Inv, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC p; (try simp only [sig_S] at *); generalize (sig p).K = _k at *; generalize (sig p).W = _w at *; generalize (sig p).E = _e at *); (have := sig_SC (p - 2); (try simp only [sig_S] at *); generalize (sig (p - 2)).K = _k at *; generalize (sig (p - 2)).W = _w at *; generalize (sig (p - 2)).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)

theorem HB_E3b (R : Sm) (p q : ℕ) (hR : Inv R) (hS : (R + sig p + sig q).S % 2 = 0)
    (hW : (R + sig p + sig q).W % 2 = 0) (hq : (sig q).K = 1)
    (hpE : (sig p).E = (R + sig p + sig q).W + 3) :
    P2 (R + sig p + sig (q - 2)) := by
  (simp only [isP, Inv, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC p; (try simp only [sig_S] at *); generalize (sig p).K = _k at *; generalize (sig p).W = _w at *; generalize (sig p).E = _e at *); (have := sig_SC q; (try simp only [sig_S] at *); generalize (sig q).K = _k at *; generalize (sig q).W = _w at *; generalize (sig q).E = _e at *); (have := sig_SC (q - 2); (try simp only [sig_S] at *); generalize (sig (q - 2)).K = _k at *; generalize (sig (q - 2)).W = _w at *; generalize (sig (q - 2)).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)

theorem HB_E4a (R : Sm) (p : ℕ) (hR : Inv R) (hS : (R + sig p).S % 2 = 0)
    (hK : 2 ≤ (R + sig p).K) (hW : (R + sig p).W % 2 = 1) (hp : (sig p).K = 1)
    (hpE : (sig p).E = (R + sig p).W + 2) :
    P3 (R + sig (p - 2)) := by
  (simp only [isP, Inv, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC p; (try simp only [sig_S] at *); generalize (sig p).K = _k at *; generalize (sig p).W = _w at *; generalize (sig p).E = _e at *); (have := sig_SC (p - 2); (try simp only [sig_S] at *); generalize (sig (p - 2)).K = _k at *; generalize (sig (p - 2)).W = _w at *; generalize (sig (p - 2)).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)

theorem HB_E4b (R : Sm) (q : ℕ) (hR : Inv R) (hS : (R + sig q).S % 2 = 0)
    (hW : (R + sig q).W % 2 = 1) (hq : (sig q).K = 1)
    (hRE : R.E ≤ (R + sig q).W) (hqE : (sig q).E ≤ (R + sig q).W)
    (hc : 2 ≤ (sig q).W ∨ 2 ≤ R.K) :
    P3 (R + sig (q - 2)) := by
  (simp only [isP, Inv, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC q; (try simp only [sig_S] at *); generalize (sig q).K = _k at *; generalize (sig q).W = _w at *; generalize (sig q).E = _e at *); (have := sig_SC (q - 2); (try simp only [sig_S] at *); generalize (sig (q - 2)).K = _k at *; generalize (sig (q - 2)).W = _w at *; generalize (sig (q - 2)).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)

theorem HB_E1 (R : Sm) (h : ℕ) (hRK : R.K = 0) (hk : (sig h).K = 0) (h0 : h ≠ 0)
    (hS : (R + sig h).S % 2 = 0) : ∃ C, Opt h C ∧ isP (R + C) := by
  have hc := sig_SC h
  have : h = 1 ∨ h = 4 ∨ h = 5 := by simp only [SC] at hc; omega
  rcases this with rfl | rfl | rfl
  · exact ⟨sig 0, opt1 (by norm_num), by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)⟩
  · exact ⟨sig 0 + sig 1, opt3 0 1 (by norm_num), by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)⟩
  · exact ⟨sig 4, opt1 (by norm_num), by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)⟩

theorem HB_E2 (R : Sm) (h : ℕ) (hR : Inv R) (hRK : R.K = 0) (hk : (sig h).K = 1)
    (hS : (R + sig h).S % 2 = 0) (hN : ¬ isP (R + sig h)) : ∃ C, Opt h C ∧ isP (R + C) := by
  by_cases h13 : h ≤ 13
  · interval_cases h
    · exfalso; (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)
    · exfalso; (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)
    · exact ⟨sig 1, opt1 (by norm_num), by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)⟩
    · exact ⟨sig 0 + sig 0, opt3 0 0 (by norm_num), by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)⟩
    · exfalso; (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)
    · exfalso; (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)
    · exact ⟨sig 5, opt1 (by norm_num), by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)⟩
    · exact ⟨sig 0 + sig 4, opt3 0 4 (by norm_num), by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)⟩
    · exact ⟨sig 0 + sig 5, opt3 0 5 (by norm_num), by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)⟩
    · exact ⟨sig 1 + sig 5, opt3 1 5 (by norm_num), by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)⟩
    · exfalso; exact hN (by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega))
    · exact ⟨sig 4 + sig 4, opt3 4 4 (by norm_num), by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)⟩
    · exact ⟨sig 4 + sig 5, opt3 4 5 (by norm_num), by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)⟩
    · exact ⟨sig 5 + sig 5, opt3 5 5 (by norm_num), by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)⟩
  · refine ⟨sig (h - 2), opt2 (by omega), isP_of_P2 (HB_E2big R h hR hRK (by omega) hS ?_)⟩
    intro hc; apply hN; apply isP_of_P2
    have := hR; simp only [Inv, IN] at this
    simp only [P2, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at hS ⊢; omega

end MisereDominationGame
end

-- ===== from sc/lean/Conjectures/MisereDominationGame/HeapOdd.lean =====
section
namespace MisereDominationGame

theorem HB_O1a (R : Sm) (g : ℕ) (hg : g = 1 ∨ g = 5) (hS : (R + sig g).S % 2 = 1)
    (href : refP (R + sig g)) : isP (R + sig (g - 1)) := by
  rcases href with href | href
  · apply isP_of_P2; (simp only [isP, Inv, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC g; (try simp only [sig_S] at *); generalize (sig g).K = _k at *; generalize (sig g).W = _w at *; generalize (sig g).E = _e at *); (have := sig_SC (g - 1); (try simp only [sig_S] at *); generalize (sig (g - 1)).K = _k at *; generalize (sig (g - 1)).W = _w at *; generalize (sig (g - 1)).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)
  · apply isP_of_P3; (simp only [isP, Inv, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC g; (try simp only [sig_S] at *); generalize (sig g).K = _k at *; generalize (sig g).W = _w at *; generalize (sig g).E = _e at *); (have := sig_SC (g - 1); (try simp only [sig_S] at *); generalize (sig (g - 1)).K = _k at *; generalize (sig (g - 1)).W = _w at *; generalize (sig (g - 1)).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)

theorem HB_O1b (R : Sm) (h : ℕ) (hR : Inv R) (hodd : h % 2 = 1) (hk : (sig h).K = 1)
    (hS : (R + sig h).S % 2 = 1) (href : refP (R + sig h))
    (hc : (R + sig h).W % 2 = 1 ∨ (sig h).E + 1 ≤ (R + sig h).W) :
    isP (R + sig (h - 1)) := by
  rcases href with href | href
  · apply isP_of_P2; (simp only [isP, Inv, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC h; (try simp only [sig_S] at *); generalize (sig h).K = _k at *; generalize (sig h).W = _w at *; generalize (sig h).E = _e at *); (have := sig_SC (h - 1); (try simp only [sig_S] at *); generalize (sig (h - 1)).K = _k at *; generalize (sig (h - 1)).W = _w at *; generalize (sig (h - 1)).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)
  · apply isP_of_P3; (simp only [isP, Inv, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC h; (try simp only [sig_S] at *); generalize (sig h).K = _k at *; generalize (sig h).W = _w at *; generalize (sig h).E = _e at *); (have := sig_SC (h - 1); (try simp only [sig_S] at *); generalize (sig (h - 1)).K = _k at *; generalize (sig (h - 1)).W = _w at *; generalize (sig (h - 1)).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)

theorem HB_O1c (R : Sm) (h : ℕ) (hR : Inv R) (hodd : h % 2 = 1) (hk : (sig h).K = 1)
    (hS : (R + sig h).S % 2 = 1) (hK : 2 ≤ (R + sig h).K) (_hE : (R + sig h).E ≤ (R + sig h).W + 1)
    (hW : (R + sig h).W % 2 = 0) (he : (sig h).E = (R + sig h).W + 1) :
    4 ≤ h ∧ P3 (R + (sig 1 + sig (h - 4))) := by
  (simp only [isP, Inv, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC h; (try simp only [sig_S] at *); generalize (sig h).K = _k at *; generalize (sig h).W = _w at *; generalize (sig h).E = _e at *); (have := sig_SC 1; (try simp only [sig_S] at *); generalize (sig 1).K = _k at *; generalize (sig 1).W = _w at *; generalize (sig 1).E = _e at *); (have := sig_SC (h - 4); (try simp only [sig_S] at *); generalize (sig (h - 4)).K = _k at *; generalize (sig (h - 4)).W = _w at *; generalize (sig (h - 4)).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)

theorem HB_O2 (R : Sm) (p q : ℕ) (hR : Inv R) (hS : (R + sig p + sig q).S % 2 = 1)
    (hW : (R + sig p + sig q).W % 2 = 0) (hq : (sig q).K = 1)
    (hpE : (R + sig p + sig q).W + 3 ≤ (sig p).E) :
    (q % 2 = 0 → P2 (R + sig p + sig (q - 1))) ∧
    (q % 2 = 1 → 3 ≤ q ∧ P2 (R + sig p + (sig (q - 3) + sig 0))) := by
  constructor
  · intro hq2; (simp only [isP, Inv, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC p; (try simp only [sig_S] at *); generalize (sig p).K = _k at *; generalize (sig p).W = _w at *; generalize (sig p).E = _e at *); (have := sig_SC q; (try simp only [sig_S] at *); generalize (sig q).K = _k at *; generalize (sig q).W = _w at *; generalize (sig q).E = _e at *); (have := sig_SC (q - 1); (try simp only [sig_S] at *); generalize (sig (q - 1)).K = _k at *; generalize (sig (q - 1)).W = _w at *; generalize (sig (q - 1)).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)
  · intro hq2; rw [sig_zero, add_zero]; (simp only [isP, Inv, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC p; (try simp only [sig_S] at *); generalize (sig p).K = _k at *; generalize (sig p).W = _w at *; generalize (sig p).E = _e at *); (have := sig_SC q; (try simp only [sig_S] at *); generalize (sig q).K = _k at *; generalize (sig q).W = _w at *; generalize (sig q).E = _e at *); (have := sig_SC (q - 3); (try simp only [sig_S] at *); generalize (sig (q - 3)).K = _k at *; generalize (sig (q - 3)).W = _w at *; generalize (sig (q - 3)).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)

theorem HB_O3ab (R : Sm) (q : ℕ) (hR : Inv R) (hS : (R + sig q).S % 2 = 1)
    (hW : (R + sig q).W % 2 = 1) (hK : 2 ≤ (R + sig q).K) (hq : (sig q).K = 1)
    (hqE : (sig q).E = (R + sig q).W + 2) :
    (q % 2 = 1 → P2 (R + sig (q - 1))) ∧ (q % 2 = 0 → P3 (R + sig (q - 1))) := by
  constructor
  · intro hq2; (simp only [isP, Inv, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC q; (try simp only [sig_S] at *); generalize (sig q).K = _k at *; generalize (sig q).W = _w at *; generalize (sig q).E = _e at *); (have := sig_SC (q - 1); (try simp only [sig_S] at *); generalize (sig (q - 1)).K = _k at *; generalize (sig (q - 1)).W = _w at *; generalize (sig (q - 1)).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)
  · intro hq2; (simp only [isP, Inv, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC q; (try simp only [sig_S] at *); generalize (sig q).K = _k at *; generalize (sig q).W = _w at *; generalize (sig q).E = _e at *); (have := sig_SC (q - 1); (try simp only [sig_S] at *); generalize (sig (q - 1)).K = _k at *; generalize (sig (q - 1)).W = _w at *; generalize (sig (q - 1)).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)

theorem HB_O3c (R : Sm) (q : ℕ) (hR : Inv R) (hS : (R + sig q).S % 2 = 1)
    (hW : (R + sig q).W % 2 = 1) (hq : (sig q).K = 1)
    (hRE : R.E ≤ (R + sig q).W) (hqE : (sig q).E ≤ (R + sig q).W)
    (hc : 2 ≤ (sig q).W ∨ 2 ≤ R.K) :
    (q % 2 = 0 → P3 (R + sig (q - 1))) ∧
    (q % 2 = 1 → 3 ≤ q ∧ P3 (R + (sig (q - 3) + sig 0))) := by
  constructor
  · intro hq2; (simp only [isP, Inv, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC q; (try simp only [sig_S] at *); generalize (sig q).K = _k at *; generalize (sig q).W = _w at *; generalize (sig q).E = _e at *); (have := sig_SC (q - 1); (try simp only [sig_S] at *); generalize (sig (q - 1)).K = _k at *; generalize (sig (q - 1)).W = _w at *; generalize (sig (q - 1)).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)
  · intro hq2; rw [sig_zero, add_zero]; (simp only [isP, Inv, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC q; (try simp only [sig_S] at *); generalize (sig q).K = _k at *; generalize (sig q).W = _w at *; generalize (sig q).E = _e at *); (have := sig_SC (q - 3); (try simp only [sig_S] at *); generalize (sig (q - 3)).K = _k at *; generalize (sig (q - 3)).W = _w at *; generalize (sig (q - 3)).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)

theorem HB_O4big (R : Sm) (h : ℕ) (hR : Inv R) (hRK : R.K = 0) (h14 : 14 ≤ h)
    (hS : (R + sig h).S % 2 = 1)
    (hN : ¬ ((sig h).W % 2 = 1 ∧ (sig h).W + 4 ≤ (sig h).E)) :
    (h % 2 = 0 → P2 (R + sig (h - 1))) ∧
    (h % 2 = 1 → P2 (R + (sig (h - 3) + sig 0))) := by
  constructor
  · intro hq2; (simp only [isP, Inv, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC h; (try simp only [sig_S] at *); generalize (sig h).K = _k at *; generalize (sig h).W = _w at *; generalize (sig h).E = _e at *); (have := sig_SC (h - 1); (try simp only [sig_S] at *); generalize (sig (h - 1)).K = _k at *; generalize (sig (h - 1)).W = _w at *; generalize (sig (h - 1)).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)
  · intro hq2; rw [sig_zero, add_zero]; (simp only [isP, Inv, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC h; (try simp only [sig_S] at *); generalize (sig h).K = _k at *; generalize (sig h).W = _w at *; generalize (sig h).E = _e at *); (have := sig_SC (h - 3); (try simp only [sig_S] at *); generalize (sig (h - 3)).K = _k at *; generalize (sig (h - 3)).W = _w at *; generalize (sig (h - 3)).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)


theorem HB_O4 (R : Sm) (h : ℕ) (hR : Inv R) (hRK : R.K = 0) (hk : (sig h).K = 1)
    (hS : (R + sig h).S % 2 = 1) (hN : ¬ refP (R + sig h)) : ∃ C, Opt h C ∧ isP (R + C) := by
  by_cases h13 : h ≤ 13
  · interval_cases h
    · exfalso; (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)
    · exfalso; (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)
    · exact ⟨sig 0, opt2 (by norm_num), by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)⟩
    · exact ⟨sig 1, opt2 (by norm_num), by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)⟩
    · exfalso; (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)
    · exfalso; (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)
    · exact ⟨sig 4, opt2 (by norm_num), by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)⟩
    · exact ⟨sig 5, opt2 (by norm_num), by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)⟩
    · exact ⟨sig 2 + sig 3, opt3 2 3 (by norm_num), by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)⟩
    · exact ⟨sig 3 + sig 3, opt3 3 3 (by norm_num), by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)⟩
    · exfalso; exact hN (by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega))
    · exact ⟨sig 10, opt1 (by norm_num), by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)⟩
    · exact ⟨sig 3 + sig 6, opt3 3 6 (by norm_num), by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)⟩
    · exact ⟨sig 10 + sig 0, opt3 10 0 (by norm_num), by (simp only [isP, Inv, PN, IN, refP, P2, P3, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E, sig_zero, sig_one, sig_two, sig_three, sig_four, sig_five, sig_six, sig_seven, sig_eight, sig_nine, sig_ten, sig_eleven, sig_twelve, sig_thirteen, Sm.zero_S, Sm.zero_K, Sm.zero_W, Sm.zero_E] at *; omega)⟩
  · have hN' : ¬ ((sig h).W % 2 = 1 ∧ (sig h).W + 4 ≤ (sig h).E) := by
      intro hc; apply hN
      have := hR; simp only [Inv, IN] at this
      simp only [refP, Sm.add_K, Sm.add_W, Sm.add_E]; omega
    have key := HB_O4big R h hR hRK (by omega) hS hN'
    rcases Nat.mod_two_eq_zero_or_one h with he | ho
    · exact ⟨sig (h - 1), opt1 (by omega), isP_of_P2 (key.1 he)⟩
    · exact ⟨sig (h - 3) + sig 0, opt3 (h - 3) 0 (by omega), isP_of_P2 (key.2 ho)⟩

end MisereDominationGame
end

-- ===== from sc/lean/Conjectures/MisereDominationGame/Positions.lean =====
section
namespace MisereDominationGame

/-! ## Multiset positions -/

/-- Summary of a multiset of heaps. -/
def msum (s : Multiset ℕ) : Sm := (s.map sig).sum

@[simp] theorem msum_cons (h : ℕ) (s : Multiset ℕ) : msum (h ::ₘ s) = sig h + msum s := by
  simp [msum]

@[simp] theorem msum_zero : msum 0 = 0 := by simp [msum]

theorem msum_induct (Q : Sm → Prop) (h0 : Q 0) (hadd : ∀ a b, Q a → Q b → Q (a + b)) :
    ∀ s : Multiset ℕ, (∀ x ∈ s, Q (sig x)) → Q (msum s) := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; simpa using h0
  | cons a s ih =>
    intro hs
    rw [msum_cons]
    exact hadd _ _ (hs a (Multiset.mem_cons_self _ _))
      (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx))

theorem Inv_msum (s : Multiset ℕ) : Inv (msum s) :=
  msum_induct Inv Inv_zero (fun _ _ => Inv_add) s (fun x _ => Inv_sig x)

theorem split_mem {x : ℕ} {s : Multiset ℕ} (h : x ∈ s) : ∃ r, s = x ::ₘ r :=
  ⟨s.erase x, (Multiset.cons_erase h).symm⟩

theorem sig_K_le (x : ℕ) : (sig x).K ≤ 1 ∧ ((sig x).K = 0 → (sig x).W = 0 ∧ (sig x).E = 0) := by
  have := sig_SC x; simp only [SC] at this; omega

theorem E_le_msum {x : ℕ} {s : Multiset ℕ} (h : x ∈ s) : (sig x).E ≤ (msum s).E := by
  obtain ⟨r, rfl⟩ := split_mem h; simp

theorem argmax (s : Multiset ℕ) (hK : (msum s).K ≠ 0) :
    ∃ p ∈ s, (sig p).K = 1 ∧ (sig p).E = (msum s).E := by
  induction s using Multiset.induction_on with
  | empty => simp at hK
  | cons a t ih =>
    have Ia := sig_K_le a
    have It := Inv_msum t
    simp only [Inv, IN] at It
    simp only [msum_cons, Sm.add_K, Sm.add_E] at hK ⊢
    by_cases ha : (sig a).K = 1 ∧ (msum t).E ≤ (sig a).E
    · exact ⟨a, Multiset.mem_cons_self _ _, ha.1, by omega⟩
    · have hKt : (msum t).K ≠ 0 := by
        intro h0
        omega
      obtain ⟨p, hp, h1, h2⟩ := ih hKt
      refine ⟨p, Multiset.mem_cons_of_mem hp, h1, ?_⟩
      omega

theorem exists_odd (s : Multiset ℕ) (h : (msum s).S % 2 = 1) : ∃ x ∈ s, x % 2 = 1 := by
  by_contra hc
  push Not at hc
  have := msum_induct (fun t => t.S % 2 = 0) (by simp) (fun a b ha hb => by simp; omega) s
    (fun x hx => by simp only [sig_S]; have := hc x hx; omega)
  omega

theorem exists_nonzero (s : Multiset ℕ) (h : (msum s).S ≠ 0) : ∃ x ∈ s, x ≠ 0 := by
  by_contra hc
  push Not at hc
  have := msum_induct (fun t => t.S = 0) (by simp) (fun a b ha hb => by simp; omega) s
    (fun x hx => by simp only [sig_S]; exact hc x hx)
  exact h this

theorem W_le_K (s : Multiset ℕ) (h : ∀ x ∈ s, (sig x).W ≤ 1) : (msum s).W ≤ (msum s).K :=
  msum_induct (fun t => t.W ≤ t.K) (by simp) (fun a b ha hb => by simp; omega) s
    (fun x hx => by
      have := sig_SC x; have := h x hx; simp only [SC] at *; omega)

theorem E_bound (s : Multiset ℕ) (b : ℕ) (h : ∀ x ∈ s, (sig x).E ≤ b) : (msum s).E ≤ b :=
  msum_induct (fun t => t.E ≤ b) (by simp) (fun a b ha hb => by simp; omega) s h


theorem msum_cons_swap (p q : ℕ) (t : Multiset ℕ) :
    msum (q ::ₘ p ::ₘ t) = msum t + sig p + sig q := by
  simp only [msum_cons]; rw [add_comm (sig q), add_comm (sig p)]

theorem msum_cons' (h : ℕ) (r : Multiset ℕ) : msum (h ::ₘ r) = msum r + sig h := by
  rw [msum_cons, add_comm]

theorem sig_bad {x : ℕ} (hx : (sig x).K = 1) :
    2 ≤ x ∧ (sig x).E % 2 = 1 ∧ 1 ≤ (sig x).W := by
  have := sig_SC x; simp only [SC] at this; omega

theorem K_erase {p : ℕ} {s : Multiset ℕ} (hp : p ∈ s) :
    (msum s).K = (sig p).K + (msum (s.erase p)).K := by
  conv_lhs => rw [← Multiset.cons_erase hp]
  simp

theorem pick2 {p q : ℕ} {s : Multiset ℕ} (hp : p ∈ s) (hq : q ∈ s.erase p) :
    ∃ t, s = q ::ₘ p ::ₘ t := by
  obtain ⟨t, ht⟩ := split_mem hq
  refine ⟨t, ?_⟩
  rw [← Multiset.cons_erase hp, ht, Multiset.cons_swap]

/-- At odd virtual weight with no heap of peak `W + 2`, every peak is at most `W`. -/
theorem all_le (s : Multiset ℕ) (hE : (msum s).E ≤ (msum s).W + 2)
    (hex : ¬ ∃ q ∈ s, (sig q).K = 1 ∧ (sig q).E = (msum s).W + 2)
    (hW : (msum s).W % 2 = 1) : ∀ x ∈ s, (sig x).E ≤ (msum s).W := by
  intro x hx
  have h1 := E_le_msum hx
  have h2 := sig_K_le x
  by_cases hxk : (sig x).K = 1
  · have h3 := sig_bad hxk
    have : (sig x).E ≠ (msum s).W + 2 := fun h => hex ⟨x, hx, hxk, h⟩
    omega
  · omega

/-- A virtual pile whose decrement keeps at least two virtual piles. -/
theorem choose_q (s : Multiset ℕ) (hK : 2 ≤ (msum s).K) (hW : (msum s).W % 2 = 1) :
    ∃ q ∈ s, (sig q).K = 1 ∧ (2 ≤ (sig q).W ∨ 2 ≤ (msum (s.erase q)).K) := by
  by_cases hex2 : ∃ q ∈ s, 2 ≤ (sig q).W
  · obtain ⟨q, hq, hw⟩ := hex2
    have := sig_SC q
    simp only [SC] at this
    exact ⟨q, hq, by omega, Or.inl hw⟩
  · push Not at hex2
    have hWK := W_le_K s (fun x hx => by have := hex2 x hx; omega)
    have hI := Inv_msum s
    simp only [Inv, IN] at hI
    obtain ⟨q, hq, qk, -⟩ := argmax s (by omega)
    refine ⟨q, hq, qk, Or.inr ?_⟩
    have := K_erase hq
    omega

/-! ## The P/N rule is closed under single heap moves -/

/-- No move from a formula-P position reaches a formula-P position. -/
theorem HA (h : ℕ) (r : Multiset ℕ) (C : Sm) (hP : isP (msum (h ::ₘ r))) (hC : Opt h C) :
    ¬ isP (msum r + C) := by
  rw [msum_cons, add_comm] at hP
  have hR := Inv_msum r
  rcases hC with ⟨h1, rfl⟩ | ⟨h2, rfl⟩ | ⟨a, b, rfl, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    simpa using HA1 _ k hR hP
  · obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
    simpa using HA2 _ k hR hP
  · exact HA3 _ a b hR hP

/-- From a formula-N position with at least one token there is a move to a formula-P position. -/
theorem HB (s : Multiset ℕ) (hN : ¬ isP (msum s)) (hS : (msum s).S ≠ 0) :
    ∃ h r C, s = h ::ₘ r ∧ Opt h C ∧ isP (msum r + C) := by
  have hI := Inv_msum s
  have hN2 : ¬ P2 (msum s) := fun h => hN (isP_of_P2 h)
  have hN3 : ¬ P3 (msum s) := fun h => hN (isP_of_P3 h)
  simp only [Inv, IN] at hI
  simp only [P2, P3] at hN2 hN3
  by_cases hpar : (msum s).S % 2 = 0
  · by_cases hK0 : (msum s).K = 0
    · obtain ⟨h, hm, h0⟩ := exists_nonzero s hS
      obtain ⟨r, rfl⟩ := split_mem hm
      have hk := sig_K_le h
      rw [msum_cons'] at hK0 hpar
      simp only [Sm.add_K] at hK0
      obtain ⟨C, hC, hPC⟩ := HB_E1 (msum r) h (by omega) (by omega) h0 hpar
      exact ⟨h, r, C, rfl, hC, hPC⟩
    by_cases hK1 : (msum s).K = 1
    · obtain ⟨h, hm, hk, -⟩ := argmax s hK0
      obtain ⟨r, rfl⟩ := split_mem hm
      rw [msum_cons'] at hK1 hpar hN
      simp only [Sm.add_K] at hK1
      obtain ⟨C, hC, hPC⟩ := HB_E2 (msum r) h (Inv_msum r) (by omega) hk hpar hN
      exact ⟨h, r, C, rfl, hC, hPC⟩
    by_cases hW : (msum s).W % 2 = 0
    · obtain ⟨p, hp, pk, pe⟩ := argmax s hK0
      have hE : (msum s).W + 3 ≤ (msum s).E := by omega
      have pb := sig_bad pk
      by_cases hbig : (msum s).W + 5 ≤ (sig p).E
      · obtain ⟨r, rfl⟩ := split_mem hp
        rw [msum_cons'] at hpar hK0 hK1 hW hbig
        refine ⟨p, r, _, rfl, opt2 pb.1,
          isP_of_P2 (HB_E3a (msum r) p (Inv_msum r) hpar ?_ hW hbig)⟩
        simp only [Sm.add_K] at hK0 hK1 ⊢; omega
      · have hKr : (msum (s.erase p)).K ≠ 0 := by have := K_erase hp; omega
        obtain ⟨q, hq, qk, -⟩ := argmax _ hKr
        obtain ⟨t, rfl⟩ := pick2 hp hq
        rw [msum_cons_swap] at hpar hW pe hE hbig hI
        refine ⟨q, p ::ₘ t, _, rfl, opt2 (sig_bad qk).1, ?_⟩
        rw [msum_cons, add_comm (sig p)]
        exact isP_of_P2 (HB_E3b (msum t) p q (Inv_msum t) hpar hW qk (by omega))
    · have hE : (msum s).E ≤ (msum s).W + 2 := by omega
      by_cases hex : ∃ p ∈ s, (sig p).K = 1 ∧ (sig p).E = (msum s).W + 2
      · obtain ⟨p, hp, pk, pe⟩ := hex
        obtain ⟨r, rfl⟩ := split_mem hp
        rw [msum_cons'] at hpar hK0 hK1 hW pe
        refine ⟨p, r, _, rfl, opt2 (sig_bad pk).1,
          isP_of_P3 (HB_E4a (msum r) p (Inv_msum r) hpar ?_ (by omega) pk pe)⟩
        simp only [Sm.add_K] at hK0 hK1 ⊢; omega
      · have hall := all_le s hE hex (by omega)
        obtain ⟨q, hq, qk, hc⟩ := choose_q s (by omega) (by omega)
        have hRE : (msum (s.erase q)).E ≤ (msum s).W :=
          E_bound _ _ (fun x hx => hall x (Multiset.mem_of_mem_erase hx))
        have hqE := hall q hq
        obtain ⟨r, rfl⟩ := split_mem hq
        rw [Multiset.erase_cons_head] at hc hRE
        rw [msum_cons'] at hpar hW hRE hqE
        exact ⟨q, r, _, rfl, opt2 (sig_bad qk).1,
          isP_of_P3 (HB_E4b (msum r) q (Inv_msum r) hpar (by omega) qk hRE hqE hc)⟩
  · have hpar' : (msum s).S % 2 = 1 := by omega
    have hK0 : (msum s).K ≠ 0 := by
      intro h; exact hN (by simp only [isP, PN]; omega)
    by_cases href : refP (msum s)
    · by_cases hg : ∃ g ∈ s, g = 1 ∨ g = 5
      · obtain ⟨g, hg, hg15⟩ := hg
        obtain ⟨r, rfl⟩ := split_mem hg
        rw [msum_cons'] at hpar' href
        exact ⟨g, r, _, rfl, opt1 (by omega), HB_O1a (msum r) g hg15 hpar' href⟩
      · push Not at hg
        obtain ⟨h, hm, hodd⟩ := exists_odd s hpar'
        have hk : (sig h).K = 1 := by
          have := sig_SC h; have := hg h hm; simp only [SC] at *; omega
        have hb := sig_bad hk
        have hle : (sig h).E ≤ (msum s).E := E_le_msum hm
        obtain ⟨r, rfl⟩ := split_mem hm
        rw [msum_cons'] at hpar' href hle
        by_cases hx : (msum r + sig h).W % 2 = 0 ∧ (sig h).E = (msum r + sig h).W + 1
        · have hK2 : 2 ≤ (msum r + sig h).K := by simp only [refP] at href; omega
          have hE : (msum r + sig h).E ≤ (msum r + sig h).W + 1 := by
            simp only [refP] at href; omega
          obtain ⟨h4, hP3⟩ := HB_O1c (msum r) h (Inv_msum r) hodd hk hpar' hK2 hE hx.1 hx.2
          exact ⟨h, r, _, rfl, opt3 1 (h - 4) (by omega), isP_of_P3 hP3⟩
        · have hc : (msum r + sig h).W % 2 = 1 ∨ (sig h).E + 1 ≤ (msum r + sig h).W := by
            simp only [refP] at href; omega
          exact ⟨h, r, _, rfl, opt1 (by omega), HB_O1b (msum r) h (Inv_msum r) hodd hk hpar' href hc⟩
    · by_cases hK1 : (msum s).K = 1
      · obtain ⟨h, hm, hk, -⟩ := argmax s hK0
        obtain ⟨r, rfl⟩ := split_mem hm
        rw [msum_cons'] at hK1 hpar' href
        simp only [Sm.add_K] at hK1
        obtain ⟨C, hC, hPC⟩ := HB_O4 (msum r) h (Inv_msum r) (by omega) hk hpar' href
        exact ⟨h, r, C, rfl, hC, hPC⟩
      by_cases hW : (msum s).W % 2 = 0
      · have hE : (msum s).W + 3 ≤ (msum s).E := by simp only [refP] at href; omega
        obtain ⟨p, hp, pk, pe⟩ := argmax s hK0
        have hKr : (msum (s.erase p)).K ≠ 0 := by have := K_erase hp; omega
        obtain ⟨q, hq, qk, -⟩ := argmax _ hKr
        obtain ⟨t, rfl⟩ := pick2 hp hq
        rw [msum_cons_swap] at hpar' hW pe hE
        have key := HB_O2 (msum t) p q (Inv_msum t) hpar' hW qk (by omega)
        have qb := sig_bad qk
        rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
        · refine ⟨q, p ::ₘ t, _, rfl, opt1 (by omega), ?_⟩
          rw [msum_cons, add_comm (sig p)]; exact isP_of_P2 (key.1 hq2)
        · obtain ⟨h3, hP⟩ := key.2 hq2
          refine ⟨q, p ::ₘ t, _, rfl, opt3 (q - 3) 0 (by omega), ?_⟩
          rw [msum_cons, add_comm (sig p)]; exact isP_of_P2 hP
      · have hE : (msum s).E ≤ (msum s).W + 2 := by simp only [refP] at href; omega
        by_cases hex : ∃ q ∈ s, (sig q).K = 1 ∧ (sig q).E = (msum s).W + 2
        · obtain ⟨q, hq, qk, qe⟩ := hex
          obtain ⟨r, rfl⟩ := split_mem hq
          rw [msum_cons'] at hpar' hW qe hK0 hK1
          have hK2 : 2 ≤ (msum r + sig q).K := by
            simp only [Sm.add_K] at hK0 hK1 ⊢; omega
          have key := HB_O3ab (msum r) q (Inv_msum r) hpar' (by omega) hK2 qk qe
          have qb := sig_bad qk
          rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
          · exact ⟨q, r, _, rfl, opt1 (by omega), isP_of_P3 (key.2 hq2)⟩
          · exact ⟨q, r, _, rfl, opt1 (by omega), isP_of_P2 (key.1 hq2)⟩
        · have hall := all_le s hE hex (by omega)
          obtain ⟨q, hq, qk, hc⟩ := choose_q s (by omega) (by omega)
          have hRE : (msum (s.erase q)).E ≤ (msum s).W :=
            E_bound _ _ (fun x hx => hall x (Multiset.mem_of_mem_erase hx))
          have hqE := hall q hq
          obtain ⟨r, rfl⟩ := split_mem hq
          rw [Multiset.erase_cons_head] at hc hRE
          rw [msum_cons'] at hpar' hW hRE hqE
          have key := HB_O3c (msum r) q (Inv_msum r) hpar' (by omega) qk hRE hqE hc
          have qb := sig_bad qk
          rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
          · exact ⟨q, r, _, rfl, opt1 (by omega), isP_of_P3 (key.1 hq2)⟩
          · obtain ⟨h3, hP⟩ := key.2 hq2
            exact ⟨q, r, _, rfl, opt3 (q - 3) 0 (by omega), isP_of_P3 hP⟩

end MisereDominationGame
end

-- ===== from sc/lean/Conjectures/MisereDominationGame/Runs.lean =====
section
/-! # Runs of undominated vertices in a padded path

A padded path state is a Boolean list (`true` = undominated) with an extra dominated
sentinel at each end.  A move clears a window of three consecutive entries. -/

namespace MisereDominationGame

/-- Maximal run lengths of `true` entries (separated by single `false` entries; zeros allowed). -/
def runsAux : List Bool → ℕ → List ℕ
  | [], k => [k]
  | true :: l, k => runsAux l (k + 1)
  | false :: l, k => k :: runsAux l 0

def runs (l : List Bool) : List ℕ := runsAux l 0

/-- Summary of a list of heaps. -/
def lsum (L : List ℕ) : Sm := msum (L : Multiset ℕ)

@[simp] theorem lsum_nil : lsum [] = 0 := by simp [lsum]
@[simp] theorem lsum_cons (a : ℕ) (L : List ℕ) : lsum (a :: L) = sig a + lsum L := by
  simp [lsum, ← Multiset.cons_coe]
@[simp] theorem lsum_append (L M : List ℕ) : lsum (L ++ M) = lsum L + lsum M := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, add_assoc]

/-- Summary of a Boolean path state. -/
def summ (l : List Bool) : Sm := lsum (runs l)

theorem runsAux_append_false (A B : List Bool) (k : ℕ) :
    runsAux (A ++ false :: B) k = runsAux A k ++ runs B := by
  induction A generalizing k with
  | nil => simp [runsAux, runs]
  | cons x A ih => cases x <;> simp [runsAux, ih]

theorem runsAux_replicate (m : ℕ) (B : List Bool) (k : ℕ) :
    runsAux (List.replicate m true ++ B) k = runsAux B (k + m) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, runsAux, ih]; congr 1; omega

theorem runsAux_split (X : List Bool) (k : ℕ) :
    ∃ X₁ α, ∀ Z, runsAux (X ++ Z) k = X₁ ++ runsAux Z α := by
  induction X generalizing k with
  | nil => exact ⟨[], k, fun Z => by simp⟩
  | cons x X ih =>
    cases x
    · obtain ⟨X₁, α, h⟩ := ih 0
      exact ⟨k :: X₁, α, fun Z => by simp [runsAux, h]⟩
    · obtain ⟨X₁, α, h⟩ := ih (k + 1)
      exact ⟨X₁, α, fun Z => by simp [runsAux, h]⟩

theorem runsAux_head (Y : List Bool) : ∃ q Y₁, ∀ m, runsAux Y m = (m + q) :: Y₁ := by
  induction Y with
  | nil => exact ⟨0, [], fun m => by simp [runsAux]⟩
  | cons y Y ih =>
    cases y
    · exact ⟨0, runs Y, fun m => by simp [runsAux, runs]⟩
    · obtain ⟨q, Y₁, h⟩ := ih
      exact ⟨q + 1, Y₁, fun m => by simp [runsAux, h]; omega⟩

theorem summ_append_false (A B : List Bool) : summ (A ++ false :: B) = summ A + summ B := by
  simp [summ, runs, runsAux_append_false]

theorem summ_false_cons (B : List Bool) : summ (false :: B) = summ B := by
  simp [summ, runs, runsAux, sig_zero]

theorem summ_nil : summ [] = 0 := by simp [summ, runs, runsAux, sig_zero]

theorem summ_rep_false (m : ℕ) (B : List Bool) :
    summ (List.replicate m true ++ false :: B) = sig m + summ B := by
  simp [summ, runs, runsAux_replicate, runsAux]

theorem summ_rep (m : ℕ) : summ (List.replicate m true) = sig m := by
  have := runsAux_replicate m [] 0
  simp only [List.append_nil] at this
  simp [summ, runs, this, runsAux]

theorem coe_middle (X Y : List ℕ) (h : ℕ) :
    ((X ++ h :: Y : List ℕ) : Multiset ℕ) = h ::ₘ ((X ++ Y : List ℕ) : Multiset ℕ) := by
  rw [Multiset.cons_coe]; exact Multiset.coe_eq_coe.2 List.perm_middle

theorem lsum_eq_msum (L : List ℕ) : lsum L = msum (L : Multiset ℕ) := rfl

/-! ## Validity of padded states -/

/-- No undominated–dominated–undominated pattern (every gap has length at least two). -/
def NoTFT (p : List Bool) : Prop :=
  ∀ i, ¬ (p[i]? = some true ∧ p[i + 1]? = some false ∧ p[i + 2]? = some true)

/-- Padded path state: no gap of length one, sentinels at both ends, and some real
dominated vertex (so every run is bordered). -/
def Valid (p : List Bool) : Prop :=
  NoTFT p ∧ p.head? = some false ∧ p.getLast? = some false ∧
    ∃ j, 1 ≤ j ∧ j + 2 ≤ p.length ∧ p[j]? = some false

theorem noTFT_contra {U V : List Bool} (h : NoTFT (U ++ [true, false, true] ++ V)) : False := by
  apply h U.length
  simp

theorem clear_get (A B : List Bool) (a b c : Bool) (j : ℕ) :
    (A ++ [false, false, false] ++ B)[j]? =
      if A.length ≤ j ∧ j < A.length + 3 then some false else (A ++ [a, b, c] ++ B)[j]? := by
  split_ifs with hc
  · obtain ⟨d, rfl⟩ : ∃ d, j = A.length + d := ⟨j - A.length, by omega⟩
    have : d < 3 := by omega
    interval_cases d <;> simp
  · by_cases h1 : j < A.length
    · simp [List.append_assoc, List.getElem?_append_left h1]
    · obtain ⟨d, rfl⟩ : ∃ d, j = A.length + 3 + d := ⟨j - A.length - 3, by omega⟩
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      simp [show A.length + 3 + d - A.length = d + 3 by omega]

theorem some_ft : (some false : Option Bool) ≠ some true := by simp

theorem valid_clear' {A B : List Bool} {a b c : Bool} (hT : NoTFT (A ++ [a, b, c] ++ B))
    (hh : (A ++ [a, b, c] ++ B).head? = some false)
    (hl : (A ++ [a, b, c] ++ B).getLast? = some false) :
    Valid (A ++ [false, false, false] ++ B) := by
  have hg := clear_get A B a b c
  have hlen : (A ++ [false, false, false] ++ B).length = (A ++ [a, b, c] ++ B).length := by simp
  refine ⟨?_, ?_, ?_, A.length + 1, by omega, by simp; omega, by rw [hg]; simp⟩
  · intro i ⟨h1, h2, h3⟩
    rw [hg] at h1 h2 h3
    split_ifs at h1 h2 h3 <;> first
      | omega | exact hT i ⟨h1, h2, h3⟩ | exact (some_ft h1).elim | exact (some_ft h3).elim
  · rw [List.head?_eq_getElem?, hg]
    rw [List.head?_eq_getElem?] at hh
    split_ifs <;> simp_all
  · rw [List.getLast?_eq_getElem?, hg, hlen]
    rw [List.getLast?_eq_getElem?] at hl
    split_ifs <;> simp_all

theorem valid_clear {A B : List Bool} {a b c : Bool} (hv : Valid (A ++ [a, b, c] ++ B)) :
    Valid (A ++ [false, false, false] ++ B) :=
  valid_clear' hv.1 hv.2.1 hv.2.2.1

/-! ## A legal window move is a heap move -/

theorem summ_eq_lsum (l : List Bool) : summ l = lsum (runs l) := rfl

theorem finish_move {L : List ℕ} {X Y : List ℕ} {h : ℕ} {C S : Sm} (hL : L = X ++ h :: Y)
    (hC : Opt h C) (hS : S = lsum X + lsum Y + C) :
    ∃ h r C, (L : Multiset ℕ) = h ::ₘ r ∧ Opt h C ∧ S = msum r + C :=
  ⟨h, ((X ++ Y : List ℕ) : Multiset ℕ), C, by rw [hL, coe_middle], hC, by
    rw [hS, ← lsum_eq_msum, lsum_append]⟩

theorem move_heap (A B : List Bool) (a b c : Bool) (hmove : a = true ∨ b = true ∨ c = true)
    (hT : ¬ (a = true ∧ b = false ∧ c = true)) :
    ∃ h r C, ((runs (A ++ [a, b, c] ++ B) : List ℕ) : Multiset ℕ) = h ::ₘ r ∧ Opt h C ∧
      summ (A ++ [false, false, false] ++ B) = msum r + C := by
  obtain ⟨X₁, α, hX⟩ := runsAux_split A 0
  obtain ⟨q, Y₁, hY⟩ := runsAux_head B
  have hB : runsAux B 0 = q :: Y₁ := by simpa using hY 0
  have e1 : runs (A ++ [a, b, c] ++ B) = X₁ ++ runsAux ([a, b, c] ++ B) α := by
    simp only [runs, List.append_assoc]; exact hX _
  have e2 : summ (A ++ [false, false, false] ++ B) =
      lsum X₁ + sig α + (sig q + lsum Y₁) := by
    simp only [summ, runs, List.append_assoc]
    rw [hX]; simp [runsAux, hB, sig_zero, add_assoc]
  rw [e1, e2]
  cases a <;> cases b <;> cases c <;> simp only [List.cons_append, List.nil_append, runsAux, hY]
    <;> simp at hmove hT
  · -- F F T
    refine finish_move (X := X₁ ++ [α, 0]) (h := 1 + q) (Y := Y₁) (by simp)
      (by simpa using opt1 (h := 1 + q) (by omega)) ?_
    simp [sig_zero]; abel
  · -- F T F
    refine finish_move (X := X₁ ++ [α]) (h := 1) (Y := q :: Y₁) (by simp) (opt1 (by omega)) ?_
    simp [sig_zero]
  · -- F T T
    refine finish_move (X := X₁ ++ [α]) (h := 2 + q) (Y := Y₁) (by simp)
      (by simpa using opt2 (h := 2 + q) (by omega)) ?_
    simp; abel
  · -- T F F
    refine finish_move (X := X₁) (h := α + 1) (Y := 0 :: q :: Y₁) (by simp)
      (by simpa using opt1 (h := α + 1) (by omega)) ?_
    simp [sig_zero]; abel
  · -- T T F
    refine finish_move (X := X₁) (h := α + 2) (Y := q :: Y₁) (by simp)
      (by simpa using opt2 (h := α + 2) (by omega)) ?_
    simp; abel
  · -- T T T
    refine finish_move (X := X₁) (h := α + 3 + q) (Y := Y₁) (by simp)
      (opt3 α q (by omega)) ?_
    abel

/-! ## Every heap move is realized by a legal window move -/

theorem runsAux_cons_eq (l : List Bool) (k a : ℕ) (rest : List ℕ) (h : runsAux l k = a :: rest) :
    ∃ j, a = k + j ∧ ((l = List.replicate j true ∧ rest = []) ∨
      ∃ l₀, l = List.replicate j true ++ false :: l₀ ∧ runs l₀ = rest) := by
  induction l generalizing k with
  | nil => simp [runsAux] at h; exact ⟨0, by omega, Or.inl ⟨rfl, h.2⟩⟩
  | cons x l ih =>
    cases x
    · simp [runsAux] at h
      exact ⟨0, by omega, Or.inr ⟨l, by simp, by rw [runs, ← h.2]⟩⟩
    · simp only [runsAux] at h
      obtain ⟨j, hj, hl⟩ := ih (k + 1) h
      refine ⟨j + 1, by omega, ?_⟩
      rcases hl with ⟨rfl, hr⟩ | ⟨l₀, rfl, hr⟩
      · exact Or.inl ⟨by simp [List.replicate_succ], hr⟩
      · exact Or.inr ⟨l₀, by simp [List.replicate_succ], hr⟩

theorem runs_rep_false (m : ℕ) (P : List Bool) :
    runs (List.replicate m true ++ false :: P) = m :: runs P := by
  simp [runs, runsAux_replicate, runsAux]

theorem runs_rep (m : ℕ) : runs (List.replicate m true) = [m] := by
  have := runsAux_replicate m [] 0
  simp only [List.append_nil] at this
  simp [runs, this, runsAux]

theorem decomp (X : List ℕ) (p : List Bool) (h : ℕ) (Y : List ℕ) (hr : runs p = X ++ h :: Y) :
    ∃ P Q, p = P ++ List.replicate h true ++ Q ∧
      ((P = [] ∧ X = []) ∨ ∃ P₀, P = P₀ ++ [false] ∧ runs P₀ = X) ∧
      (Q = [] ∨ ∃ Q₀, Q = false :: Q₀ ∧ runs Q₀ = Y) := by
  induction X generalizing p with
  | nil =>
    obtain ⟨j, hj, hl⟩ := runsAux_cons_eq p 0 h Y (by simpa [runs] using hr)
    simp only [zero_add] at hj; subst hj
    rcases hl with ⟨rfl, -⟩ | ⟨l₀, rfl, hl₀⟩
    · exact ⟨[], [], by simp, Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩
    · exact ⟨[], false :: l₀, by simp, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨l₀, rfl, hl₀⟩⟩
  | cons x X ih =>
    obtain ⟨j, hj, hl⟩ := runsAux_cons_eq p 0 x (X ++ h :: Y) (by simpa [runs] using hr)
    simp only [zero_add] at hj; subst hj
    rcases hl with ⟨-, hnil⟩ | ⟨l₀, rfl, hl₀⟩
    · simp at hnil
    · obtain ⟨P, Q, rfl, hP, hQ⟩ := ih l₀ hl₀
      refine ⟨List.replicate x true ++ false :: P, Q, by simp, Or.inr ?_, hQ⟩
      rcases hP with ⟨rfl, rfl⟩ | ⟨P₀, rfl, hP₀⟩
      · exact ⟨List.replicate x true, by simp, by rw [runs_rep]⟩
      · exact ⟨List.replicate x true ++ false :: P₀, by simp, by rw [runs_rep_false, hP₀]⟩

theorem opt_pos {h : ℕ} {C : Sm} (hC : Opt h C) : 1 ≤ h := by
  rcases hC with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨a, b, rfl, -⟩ <;> omega

theorem realize (p : List Bool) (hv : Valid p) (h : ℕ) (r : Multiset ℕ) (C : Sm)
    (hr : ((runs p : List ℕ) : Multiset ℕ) = h ::ₘ r) (hC : Opt h C) :
    ∃ A a b c B, p = A ++ [a, b, c] ++ B ∧ (a = true ∨ b = true ∨ c = true) ∧
      summ (A ++ [false, false, false] ++ B) = msum r + C := by
  have hmem : h ∈ runs p := by
    have : h ∈ (h ::ₘ r) := Multiset.mem_cons_self _ _
    rw [← hr] at this; exact Multiset.mem_coe.1 this
  obtain ⟨X, Y, hXY⟩ := List.append_of_mem hmem
  have hrXY : r = ((X ++ Y : List ℕ) : Multiset ℕ) := by
    rw [hXY, coe_middle] at hr; exact ((Multiset.cons_inj_right h).1 hr).symm
  have h1 := opt_pos hC
  obtain ⟨P, Q, rfl, hP, hQ⟩ := decomp X p h Y hXY
  obtain ⟨hT, hh, hl, j, hj1, hj2, hj⟩ := hv
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  rcases hP with ⟨rfl, -⟩ | ⟨P₀, rfl, hP₀⟩
  · simp [List.replicate_succ] at hh
  rcases hQ with rfl | ⟨Q₀, rfl, hQ₀⟩
  · have e : P₀ ++ [false] ++ List.replicate (m + 1) true ++ [] =
        (P₀ ++ [false] ++ List.replicate m true) ++ [true] := by simp [List.replicate_succ']
    rw [e, List.getLast?_concat] at hl; simp at hl
  have hmr : msum r = summ P₀ + summ Q₀ := by
    rw [hrXY, ← lsum_eq_msum, lsum_append, summ, summ, hP₀, hQ₀]
  rw [hmr]
  rcases hC with ⟨-, rfl⟩ | ⟨h2, rfl⟩ | ⟨a, b, hab, rfl⟩
  · -- remove one token, using a genuine border
    simp only [Nat.add_sub_cancel]
    rcases Q₀ with _ | ⟨x, Q₁⟩
    · rcases List.eq_nil_or_concat P₀ with rfl | ⟨P₁, x, rfl⟩
      · exfalso
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        simp at hj2
        have : j' < m + 1 := by omega
        rw [List.getElem?_append_left (by simpa using this)] at hj
        simp [this] at hj
      · simp only [List.concat_eq_append] at *
        cases x
        · refine ⟨P₁, false, false, true, List.replicate m true ++ [false], by
            simp [List.replicate_succ], by simp, ?_⟩
          have e : P₁ ++ [false, false, false] ++ (List.replicate m true ++ [false]) =
              P₁ ++ false :: (false :: false :: (List.replicate m true ++ false :: [])) := by simp
          rw [e, summ_append_false, summ_false_cons, summ_false_cons, summ_rep_false, summ_nil,
            summ_append_false, summ_nil]
          simp
        · exfalso; apply noTFT_contra (U := P₁) (V := List.replicate m true ++ [false])
          simpa [List.replicate_succ] using hT
    · cases x
      · refine ⟨P₀ ++ false :: List.replicate m true, true, false, false, Q₁, by
          simp [List.replicate_succ'], by simp, ?_⟩
        have e : P₀ ++ false :: List.replicate m true ++ [false, false, false] ++ Q₁ =
            P₀ ++ false :: (List.replicate m true ++ false :: (false :: false :: Q₁)) := by simp
        rw [e, summ_append_false, summ_rep_false, summ_false_cons, summ_false_cons]
        abel
      · exfalso; apply noTFT_contra (U := P₀ ++ false :: List.replicate m true) (V := Q₁)
        simpa [List.replicate_succ'] using hT
  · -- remove two tokens
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine ⟨P₀ ++ false :: List.replicate k true, true, true, false, Q₀, by
      simp [List.replicate_succ'], by simp, ?_⟩
    have e : P₀ ++ false :: List.replicate k true ++ [false, false, false] ++ Q₀ =
        P₀ ++ false :: (List.replicate k true ++ false :: (false :: false :: Q₀)) := by simp
    rw [e, summ_append_false, summ_rep_false, summ_false_cons, summ_false_cons]
    simp only [show k + 1 + 1 - 2 = k by omega]
    abel
  · -- remove three tokens and split
    refine ⟨P₀ ++ false :: List.replicate a true, true, true, true,
      List.replicate b true ++ false :: Q₀, ?_, by simp, ?_⟩
    · rw [show m + 1 = a + 3 + b by omega]
      simp [List.replicate_add]
    · have e : P₀ ++ false :: List.replicate a true ++ [false, false, false] ++
            (List.replicate b true ++ false :: Q₀) =
          P₀ ++ false :: (List.replicate a true ++ false :: (false :: false ::
            (List.replicate b true ++ false :: Q₀))) := by simp
      rw [e, summ_append_false, summ_rep_false, summ_false_cons, summ_false_cons,
        summ_rep_false]
      abel

end MisereDominationGame
end

-- ===== from sc/lean/Conjectures/MisereDominationGame/Arith.lean =====
section
/-! # Single-heap and two-heap consequences of the outcome rule -/

namespace MisereDominationGame

instance : DecidablePred isP := fun x => by unfold isP PN; infer_instance

/-- A single heap (a bordered run) is a P-position exactly at lengths 1, 5 and the lengths
at least 10 congruent to 2 modulo 4. -/
theorem isP_single (m : ℕ) : isP (sig m) ↔ m = 1 ∨ m = 5 ∨ (10 ≤ m ∧ m % 4 = 2) := by
  constructor
  · intro hP; (simp only [isP, Inv, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC m; (try simp only [sig_S] at *); generalize (sig m).K = _k at *; generalize (sig m).W = _w at *; generalize (sig m).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)
  · intro hm; (simp only [isP, Inv, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC m; (try simp only [sig_S] at *); generalize (sig m).K = _k at *; generalize (sig m).W = _w at *; generalize (sig m).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)

theorem path_no_endpoint (n : ℕ) (hn : n = 1 ∨ n = 5 ∨ n % 4 = 2) : ¬ isP (sig (n - 2)) := by
  (simp only [isP, Inv, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC (n - 2); (try simp only [sig_S] at *); generalize (sig (n - 2)).K = _k at *; generalize (sig (n - 2)).W = _w at *; generalize (sig (n - 2)).E = _e at *); intro hQ; (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)

theorem path_no_split (n a b : ℕ) (hn : n = 1 ∨ n = 5 ∨ n % 4 = 2) (hab : a + b + 3 = n) :
    ¬ isP (sig a + sig b) := by
  (simp only [isP, Inv, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC a; (try simp only [sig_S] at *); generalize (sig a).K = _k at *; generalize (sig a).W = _w at *; generalize (sig a).E = _e at *); (have := sig_SC b; (try simp only [sig_S] at *); generalize (sig b).K = _k at *; generalize (sig b).W = _w at *; generalize (sig b).E = _e at *); intro hQ; (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)

theorem path_witness (n : ℕ) (h1 : 1 ≤ n) (hn : ¬ (n = 1 ∨ n = 5 ∨ n % 4 = 2)) :
    isP (sig (n - 2)) ∨ ∃ a b, a + b + 3 = n ∧ isP (sig a + sig b) := by
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4
  · by_cases h12 : 12 ≤ n
    · left; (simp only [isP, Inv, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC (n - 2); (try simp only [sig_S] at *); generalize (sig (n - 2)).K = _k at *; generalize (sig (n - 2)).W = _w at *; generalize (sig (n - 2)).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)
    · have : n = 4 ∨ n = 8 := by omega
      rcases this with rfl | rfl
      · right; exact ⟨0, 1, rfl, by decide⟩
      · right; exact ⟨0, 5, rfl, by decide⟩
  · by_cases h13 : 13 ≤ n
    · right; refine ⟨0, n - 3, by omega, ?_⟩
      rw [sig_zero, zero_add]; (simp only [isP, Inv, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC (n - 3); (try simp only [sig_S] at *); generalize (sig (n - 3)).K = _k at *; generalize (sig (n - 3)).W = _w at *; generalize (sig (n - 3)).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)
    · have : n = 9 := by omega
      subst this; right; exact ⟨3, 3, rfl, by decide⟩
  · by_cases h15 : 15 ≤ n
    · right; refine ⟨(n - 3) / 2, (n - 3) / 2, by omega, ?_⟩
      (simp only [isP, Inv, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at *); (have := sig_SC ((n - 3) / 2); (try simp only [sig_S] at *); generalize (sig ((n - 3) / 2)).K = _k at *; generalize (sig ((n - 3) / 2)).W = _w at *; generalize (sig ((n - 3) / 2)).E = _e at *); (simp only [SC, PN, IN, not_or] at *; casesm* _ ∨ _ <;> omega)
    · have : n = 3 ∨ n = 7 ∨ n = 11 := by omega
      rcases this with rfl | rfl | rfl
      · left; decide
      · left; decide
      · right; exact ⟨2, 6, rfl, by decide⟩

end MisereDominationGame
end

-- ===== from sc/lean/Conjectures/MisereDominationGame/Path.lean =====
section
/-! # The misère domination game on paths -/

namespace MisereDominationGame

open SimpleGraph

/-- Padded Boolean encoding of an undominated set of the path on `Fin n`:
entry `j` is `true` iff vertex `j - 1` is undominated (entries `0` and `n + 1` are sentinels). -/
def toPad {n : ℕ} (U : Finset (Fin n)) : List Bool :=
  List.ofFn (fun j : Fin (n + 2) => decide (∃ i ∈ U, i.val + 1 = j.val))

theorem toPad_length {n : ℕ} (U : Finset (Fin n)) : (toPad U).length = n + 2 := by
  simp [toPad]

theorem toPad_get {n : ℕ} (U : Finset (Fin n)) (j : ℕ) :
    (toPad U)[j]? = if j < n + 2 then some (decide (∃ i ∈ U, i.val + 1 = j)) else none := by
  simp only [toPad, List.getElem?_ofFn]
  split_ifs <;> rfl

theorem mem_closedNbhd_path {n : ℕ} (v w : Fin n) :
    w ∈ closedNbhd (pathGraph n) v ↔ v.val ≤ w.val + 1 ∧ w.val ≤ v.val + 1 := by
  rw [mem_closedNbhd, pathGraph_adj, Fin.ext_iff]; omega

theorem split3 {α : Type*} (l : List α) (v : ℕ) (h : v + 3 ≤ l.length) :
    ∃ A a b c B, l = A ++ [a, b, c] ++ B ∧ A.length = v := by
  induction v generalizing l with
  | zero =>
    match l, h with
    | a :: b :: c :: B, _ => exact ⟨[], a, b, c, B, rfl, rfl⟩
  | succ v ih =>
    match l, h with
    | x :: l, h =>
      obtain ⟨A, a, b, c, B, rfl, hA⟩ := ih l (by simp at h; omega)
      exact ⟨x :: A, a, b, c, B, rfl, by simp [hA]⟩

theorem entry_of_split {l A B : List Bool} {a b c : Bool} (hp : l = A ++ [a, b, c] ++ B) :
    l[A.length]? = some a ∧ l[A.length + 1]? = some b ∧ l[A.length + 2]? = some c := by
  subst hp; simp

/-- The effect of playing vertex `v` of the path on the padded encoding: it clears the
window of three entries starting at position `v`, and it is legal iff the window has an
undominated entry. -/
theorem key {n : ℕ} (U : Finset (Fin n)) (v : Fin n) (A B : List Bool) (a b c : Bool)
    (hp : toPad U = A ++ [a, b, c] ++ B) (hA : A.length = v.val) :
    toPad (U \ closedNbhd (pathGraph n) v) = A ++ [false, false, false] ++ B ∧
      ((closedNbhd (pathGraph n) v ∩ U).Nonempty ↔ (a = true ∨ b = true ∨ c = true)) := by
  have hlen := congrArg List.length hp
  simp only [toPad_length, List.length_append, List.length_cons, List.length_nil] at hlen
  constructor
  · apply List.ext_getElem?
    intro j
    rw [clear_get A B a b c j, ← hp, toPad_get, toPad_get]
    split_ifs with h1 h2 h2
    · simp only [Option.some.injEq, decide_eq_false_iff_not, not_exists, not_and]
      intro i hi hij
      rw [Finset.mem_sdiff, mem_closedNbhd_path] at hi
      exact hi.2 ⟨by omega, by omega⟩
    · simp only [Option.some.injEq, decide_eq_decide]
      constructor
      · rintro ⟨i, hi, hij⟩; exact ⟨i, (Finset.mem_sdiff.1 hi).1, hij⟩
      · rintro ⟨i, hi, hij⟩
        refine ⟨i, Finset.mem_sdiff.2 ⟨hi, ?_⟩, hij⟩
        rw [mem_closedNbhd_path]; omega
    · omega
    · rfl
  · obtain ⟨ea, eb, ec⟩ := entry_of_split hp
    rw [toPad_get] at ea eb ec
    simp only [show A.length < n + 2 by omega, show A.length + 1 < n + 2 by omega,
      show A.length + 2 < n + 2 by omega, ↓reduceIte, Option.some.injEq] at ea eb ec
    rw [← ea, ← eb, ← ec]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi⟩
      rw [Finset.mem_inter, mem_closedNbhd_path] at hi
      have : i.val + 1 = A.length ∨ i.val + 1 = A.length + 1 ∨ i.val + 1 = A.length + 2 := by
        omega
      rcases this with h | h | h
      · exact Or.inl ⟨i, hi.2, h⟩
      · exact Or.inr (Or.inl ⟨i, hi.2, h⟩)
      · exact Or.inr (Or.inr ⟨i, hi.2, h⟩)
    · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩ | ⟨i, hi, h⟩) <;>
        exact ⟨i, Finset.mem_inter.2 ⟨(mem_closedNbhd_path v i).2 (by omega), hi⟩⟩

/-! ## Token counts -/

theorem lsum_S (L : List ℕ) : (lsum L).S = L.sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, sig_S]

theorem runsAux_sum (l : List Bool) (k : ℕ) : (runsAux l k).sum = k + l.count true := by
  induction l generalizing k with
  | nil => simp [runsAux]
  | cons x l ih => cases x <;> simp [runsAux, ih]; omega

theorem summ_S (l : List Bool) : (summ l).S = l.count true := by
  simp [summ, lsum_S, runs, runsAux_sum]

theorem K_le_S (s : Multiset ℕ) : (msum s).K ≤ (msum s).S :=
  msum_induct (fun t => t.K ≤ t.S) (by simp) (fun a b ha hb => by simp; omega) s
    (fun x _ => by have := sig_SC x; simp only [SC, sig_S] at *; omega)

theorem summ_S_ne {l : List Bool} (h : isP (summ l)) : (summ l).S ≠ 0 := by
  have := K_le_S (runs l : Multiset ℕ)
  simp only [summ, lsum_eq_msum, isP, PN] at h ⊢
  omega

theorem toPad_true {n : ℕ} (U : Finset (Fin n)) : true ∈ toPad U ↔ U.Nonempty := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨j, hj⟩
    rw [toPad_get] at hj
    split_ifs at hj
    simp only [Option.some.injEq, decide_eq_true_eq] at hj
    obtain ⟨i, hi, -⟩ := hj
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨i.val + 1, ?_⟩
    rw [toPad_get]
    simp only [show i.val + 1 < n + 2 by omega, ↓reduceIte, Option.some.injEq, decide_eq_true_eq]
    exact ⟨i, hi, rfl⟩

theorem summ_toPad_S {n : ℕ} (U : Finset (Fin n)) : (summ (toPad U)).S ≠ 0 ↔ U.Nonempty := by
  rw [summ_S, ← toPad_true, ← List.count_pos_iff]; omega

/-! ## Outcome of every reachable path position -/

/-- For every path state whose padded encoding is valid (a disjoint union of bordered runs
separated by gaps of length at least two), the player to move wins exactly when the
heap formula says the position is not a P-position. -/
theorem path_state {n : ℕ} (U : Finset (Fin n)) (hv : Valid (toPad U)) :
    MoverWins (pathGraph n) U ↔ ¬ isP (summ (toPad U)) := by
  refine bisim (pathGraph n) (fun U => Valid (toPad U)) (fun U => isP (summ (toPad U)))
    ?_ ?_ ?_ U hv
  · intro U hR hΦ v hv
    obtain ⟨A, a, b, c, B, hp, hA⟩ := split3 (toPad U) v.val (by rw [toPad_length]; omega)
    obtain ⟨hk, hleg⟩ := key U v A B a b c hp hA
    have hR' := hR
    rw [hp] at hR'
    simp only [hk]
    refine ⟨valid_clear hR', ?_⟩
    have hT : ¬ (a = true ∧ b = false ∧ c = true) := by
      rintro ⟨rfl, rfl, rfl⟩
      exact noTFT_contra hR'.1
    obtain ⟨h, r, C, hr, hC, hS⟩ := move_heap A B a b c (hleg.1 hv) hT
    rw [hS]
    apply HA h r C _ hC
    rw [← hr, ← lsum_eq_msum, ← summ_eq_lsum, ← hp]
    exact hΦ
  · intro U _ hΦ
    obtain ⟨u, hu⟩ := (summ_toPad_S U).1 (summ_S_ne hΦ)
    exact ⟨u, legal_self _ hu⟩
  · rintro U hR hΦ ⟨v, hv⟩
    have hne : U.Nonempty := by
      obtain ⟨x, hx⟩ := hv; exact ⟨x, (Finset.mem_inter.1 hx).2⟩
    have hS := (summ_toPad_S U).2 hne
    rw [summ_eq_lsum, lsum_eq_msum] at hΦ hS
    obtain ⟨h, r, C, hr, hC, hP⟩ := HB _ hΦ hS
    obtain ⟨A, a, b, c, B, hp, hleg, hsum⟩ := realize (toPad U) hR h r C hr hC
    have hlen := congrArg List.length hp
    simp only [toPad_length, List.length_append, List.length_cons, List.length_nil] at hlen
    obtain ⟨hk, hleg'⟩ := key U ⟨A.length, by omega⟩ A B a b c hp rfl
    refine ⟨⟨A.length, by omega⟩, hleg'.2 hleg, ?_, ?_⟩
    · simp only [hk]; rw [hp] at hR; exact valid_clear hR
    · simp only [hk, hsum]; exact hP

/-! ## The untouched path -/

theorem toPad_univ (n : ℕ) :
    toPad (Finset.univ : Finset (Fin n)) = false :: (List.replicate n true ++ [false]) := by
  apply List.ext_getElem?
  intro j
  rw [toPad_get]
  rcases j with _ | j
  · simp
  · simp only [List.getElem?_cons_succ]
    by_cases hj : j < n
    · rw [List.getElem?_append_left (by simpa using hj)]
      simp only [show j + 1 < n + 2 by omega, ↓reduceIte, Finset.mem_univ, true_and,
        List.getElem?_replicate, hj, Option.some.injEq, decide_eq_true_eq]
      exact ⟨⟨j, hj⟩, rfl⟩
    · rw [List.getElem?_append_right (by simpa using hj)]
      by_cases hj' : j = n
      · subst hj'
        simp only [show j + 1 < j + 2 by omega, ↓reduceIte, Finset.mem_univ, true_and,
          List.length_replicate, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
          decide_eq_false_iff_not, not_exists]
        intro i hi; omega
      · simp only [show ¬ j + 1 < n + 2 by omega, ↓reduceIte, List.length_replicate]
        rw [List.getElem?_eq_none (by simp; omega)]

theorem pre_univ (n : ℕ) :
    NoTFT (toPad (Finset.univ : Finset (Fin n))) ∧
      (toPad (Finset.univ : Finset (Fin n))).head? = some false ∧
      (toPad (Finset.univ : Finset (Fin n))).getLast? = some false := by
  refine ⟨?_, by simp [toPad_univ], by rw [toPad_univ, ← List.cons_append, List.getLast?_concat]⟩
  intro i ⟨h1, h2, h3⟩
  rw [toPad_get] at h1 h2 h3
  split_ifs at h1 h2 h3 with c1 c2 c3; simp at h1 h2 h3
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h3
  have := h2 ⟨i, by omega⟩
  simp at this

theorem child_of {n : ℕ} (v : Fin n) (A B : List Bool) (a b c : Bool)
    (hp : toPad (Finset.univ : Finset (Fin n)) = A ++ [a, b, c] ++ B) (hA : A.length = v.val) :
    Valid (toPad (Finset.univ \ closedNbhd (pathGraph n) v)) ∧
      toPad (Finset.univ \ closedNbhd (pathGraph n) v) = A ++ [false, false, false] ++ B := by
  obtain ⟨hk, -⟩ := key Finset.univ v A B a b c hp hA
  obtain ⟨hT, hh, hl⟩ := pre_univ n
  rw [hp] at hT hh hl
  rw [hk]
  exact ⟨valid_clear' hT hh hl, rfl⟩

/-- Summary of the position after the first move at `v` on the untouched path. -/
theorem path_child (n : ℕ) (v : Fin n) :
    (Valid (toPad (Finset.univ \ closedNbhd (pathGraph n) v))) ∧
    summ (toPad (Finset.univ \ closedNbhd (pathGraph n) v)) =
      if v.val = 0 ∨ v.val + 1 = n then sig (n - 2) else sig (v.val - 1) + sig (n - 2 - v.val) := by
  have hv := v.isLt
  by_cases h0 : v.val = 0
  · simp only [show v.val = 0 ∨ v.val + 1 = n from Or.inl h0, ↓reduceIte]
    by_cases h1 : n = 1
    · subst h1
      obtain ⟨hval, heq⟩ := child_of v [] [] false true false (by rw [toPad_univ]; rfl)
        (by simp only [List.length_nil]; omega)
      refine ⟨hval, ?_⟩
      rw [heq]; simp [summ_false_cons, summ_nil, sig_zero]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      obtain ⟨hval, heq⟩ := child_of v [] (List.replicate m true ++ [false]) false true true
        (by rw [toPad_univ]; simp [List.replicate_succ]) (by simp only [List.length_nil]; omega)
      refine ⟨hval, ?_⟩
      rw [heq]
      simp only [List.nil_append, List.cons_append, summ_false_cons, Nat.add_sub_cancel]
      rw [summ_rep_false, summ_nil, add_zero]
  · by_cases hlast : v.val + 1 = n
    · simp only [show v.val = 0 ∨ v.val + 1 = n from Or.inr hlast, ↓reduceIte]
      obtain ⟨k, hk⟩ : ∃ k, v.val = k + 1 := ⟨v.val - 1, by omega⟩
      obtain ⟨hval, heq⟩ := child_of v (false :: List.replicate k true) [] true true false
        (by rw [toPad_univ, ← hlast, hk]; simp [List.replicate_succ'])
        (by simp [hk])
      refine ⟨hval, ?_⟩
      rw [heq]
      have e : false :: List.replicate k true ++ [false, false, false] ++ [] =
          false :: (List.replicate k true ++ false :: [false, false]) := by simp
      rw [e, summ_false_cons, summ_rep_false, summ_false_cons, summ_false_cons, summ_nil,
        add_zero]
      congr 1; omega
    · simp only [show ¬ (v.val = 0 ∨ v.val + 1 = n) by omega, ↓reduceIte]
      obtain ⟨a, ha⟩ : ∃ a, v.val = a + 1 := ⟨v.val - 1, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, n = a + 3 + b := ⟨n - a - 3, by omega⟩
      obtain ⟨hval, heq⟩ := child_of v (false :: List.replicate a true) (List.replicate b true ++ [false])
        true true true (by rw [toPad_univ, hb]; simp [List.replicate_add]) (by simp [ha])
      refine ⟨hval, ?_⟩
      rw [heq]
      have e : false :: List.replicate a true ++ [false, false, false] ++
          (List.replicate b true ++ [false]) =
          false :: (List.replicate a true ++ false :: (false :: false ::
            (List.replicate b true ++ false :: []))) := by simp
      rw [e, summ_false_cons, summ_rep_false, summ_false_cons, summ_false_cons, summ_rep_false,
        summ_nil, add_zero]
      congr 2 <;> omega

theorem child_lose {n : ℕ} (v : Fin n) :
    ¬ MoverWins (pathGraph n) (Finset.univ \ closedNbhd (pathGraph n) v) ↔
      isP (if v.val = 0 ∨ v.val + 1 = n then sig (n - 2)
        else sig (v.val - 1) + sig (n - 2 - v.val)) := by
  obtain ⟨hval, hs⟩ := path_child n v
  rw [path_state _ hval, hs, not_not]

/-- **Paths.** On the path $P_n$ ($n \ge 1$) the first player wins the misère domination game
exactly when $n \ne 1, 5$ and $n \not\equiv 2 \pmod 4$. -/
theorem path_firstPlayerWins_iff (n : ℕ) (hn : 1 ≤ n) :
    MoverWins (pathGraph n) Finset.univ ↔ ¬ (n = 1 ∨ n = 5 ∨ n % 4 = 2) := by
  rw [moverWins_eq]
  constructor
  · rintro (h | ⟨v, -, hw⟩) hbad
    · exact h ⟨0, by omega⟩ (legal_self _ (Finset.mem_univ _))
    · rw [child_lose] at hw
      have hv := v.isLt
      split_ifs at hw with hc
      · exact path_no_endpoint n hbad hw
      · exact path_no_split n (v.val - 1) (n - 2 - v.val) hbad (by omega) hw
  · intro hgood
    right
    rcases path_witness n hn hgood with h | ⟨a, b, hab, h⟩
    · refine ⟨⟨0, by omega⟩, legal_self _ (Finset.mem_univ _), ?_⟩
      rw [child_lose]
      simp only [true_or, ↓reduceIte]
      exact h
    · refine ⟨⟨a + 1, by omega⟩, legal_self _ (Finset.mem_univ _), ?_⟩
      rw [child_lose]
      simp only [show ¬ (a + 1 = 0 ∨ a + 1 + 1 = n) by omega, ↓reduceIte,
        show a + 1 - 1 = a by omega, show n - 2 - (a + 1) = b by omega]
      exact h

end MisereDominationGame
end

-- ===== from sc/lean/Conjectures/MisereDominationGame/Cycle.lean =====
section
/-! # The misère domination game on cycles

After the first move (all first moves are equivalent by rotation) the cycle on `Fin (m + 3)`
becomes the path state `{2, …, m + 1}` of the path on `Fin (m + 3)`, i.e. a single
bordered run of length `m`. -/

namespace MisereDominationGame

open SimpleGraph

theorem mem_closedNbhd_cycle (m : ℕ) (v w : Fin (m + 3)) :
    w ∈ closedNbhd (cycleGraph (m + 3)) v ↔
      (v.val ≤ w.val + 1 ∧ w.val ≤ v.val + 1) ∨ (v.val = 0 ∧ w.val = m + 2) ∨
        (v.val = m + 2 ∧ w.val = 0) := by
  rw [mem_closedNbhd, cycleGraph_adj', Fin.ext_iff]
  have hv := v.isLt
  have hw := w.isLt
  rcases lt_trichotomy w v with h | h | h
  · rw [Fin.coe_sub_iff_le.2 h.le, Fin.coe_sub_iff_lt.2 h]
    have : w.val < v.val := h
    omega
  · subst h
    simp
  · rw [Fin.coe_sub_iff_le.2 h.le, Fin.coe_sub_iff_lt.2 h]
    have : v.val < w.val := h
    omega

/-- Rotation `w ↦ w + v` is an automorphism of the cycle. -/
theorem cycle_rot (m : ℕ) (v w : Fin (m + 3)) :
    (closedNbhd (cycleGraph (m + 3)) w).map (Equiv.addRight v).toEmbedding =
      closedNbhd (cycleGraph (m + 3)) ((Equiv.addRight v) w) := by
  ext x
  rw [Finset.mem_map_equiv, mem_closedNbhd, mem_closedNbhd, cycleGraph_adj', cycleGraph_adj']
  simp only [Equiv.coe_addRight, Equiv.addRight_symm_apply, ← sub_eq_add_neg]
  have e1 : w - (x - v) = w + v - x := by abel
  have e2 : x - v - w = x - (w + v) := by abel
  rw [e1, e2]
  constructor
  · rintro (h | h)
    · left; rw [← h]; abel
    · exact Or.inr h
  · rintro (h | h)
    · left; rw [h]; abel
    · exact Or.inr h

/-- All first moves on the cycle lead to isomorphic positions. -/
theorem cycle_first_move (m : ℕ) (v : Fin (m + 3)) :
    MoverWins (cycleGraph (m + 3)) (Finset.univ \ closedNbhd (cycleGraph (m + 3)) v) ↔
      MoverWins (cycleGraph (m + 3)) (Finset.univ \ closedNbhd (cycleGraph (m + 3)) 0) := by
  rw [moverWins_map (cycleGraph (m + 3)) (cycleGraph (m + 3)) (Equiv.addRight v)
    (cycle_rot m v) (Finset.univ \ closedNbhd (cycleGraph (m + 3)) 0),
    Finset.map_sdiff, Finset.map_univ_equiv, cycle_rot]
  simp only [Equiv.coe_addRight, zero_add]

theorem mem_U0 (m : ℕ) (x : Fin (m + 3)) :
    x ∈ Finset.univ \ closedNbhd (cycleGraph (m + 3)) 0 ↔ 2 ≤ x.val ∧ x.val ≤ m + 1 := by
  rw [Finset.mem_sdiff, mem_closedNbhd_cycle]
  have := x.isLt
  simp only [Finset.mem_univ, true_and, Fin.val_zero]
  omega

/-- Inside the post-move state, cycle and path neighbourhoods agree. -/
theorem cycle_path_agree (m : ℕ) (v : Fin (m + 3)) :
    closedNbhd (cycleGraph (m + 3)) v ∩ (Finset.univ \ closedNbhd (cycleGraph (m + 3)) 0) =
      closedNbhd (pathGraph (m + 3)) v ∩ (Finset.univ \ closedNbhd (cycleGraph (m + 3)) 0) := by
  ext x
  rw [Finset.mem_inter, Finset.mem_inter, mem_U0, mem_closedNbhd_cycle, mem_closedNbhd_path]
  omega

theorem toPad_U0_get (m : ℕ) (j : ℕ) :
    (toPad (Finset.univ \ closedNbhd (cycleGraph (m + 3)) 0))[j]? =
      if j < m + 5 then some (decide (3 ≤ j ∧ j ≤ m + 2)) else none := by
  rw [toPad_get]
  split_ifs with h
  · simp only [Option.some.injEq, decide_eq_decide]
    constructor
    · rintro ⟨i, hi, hij⟩
      rw [mem_U0] at hi
      omega
    · intro hj
      exact ⟨⟨j - 1, by omega⟩, (mem_U0 m _).2 (by simp only; omega), by simp only; omega⟩
  · rfl

theorem toPad_U0 (m : ℕ) :
    toPad (Finset.univ \ closedNbhd (cycleGraph (m + 3)) 0) =
      false :: false :: false :: (List.replicate m true ++ [false, false]) := by
  apply List.ext_getElem?
  intro j
  rw [toPad_U0_get]
  rcases j with _ | _ | _ | j
  · simp
  · simp
  · simp
  · simp only [List.getElem?_cons_succ]
    by_cases hj : j < m
    · rw [List.getElem?_append_left (by simpa using hj)]
      simp only [show j + 1 + 1 + 1 < m + 5 by omega, ↓reduceIte, List.getElem?_replicate, hj,
        Option.some.injEq, decide_eq_true_eq]
      omega
    · rw [List.getElem?_append_right (by simpa using hj), List.length_replicate]
      by_cases hj' : j < m + 2
      · obtain ⟨k, rfl⟩ : ∃ k, j = m + k := ⟨j - m, by omega⟩
        have hk : k = 0 ∨ k = 1 := by omega
        rcases hk with rfl | rfl <;>
          simp [show m + 0 + 1 + 1 + 1 < m + 5 by omega, show m + 1 + 1 + 1 + 1 < m + 5 by omega]
      · simp only [show ¬ j + 1 + 1 + 1 < m + 5 by omega, ↓reduceIte]
        rw [List.getElem?_eq_none (by simp; omega)]

theorem valid_U0 (m : ℕ) : Valid (toPad (Finset.univ \ closedNbhd (cycleGraph (m + 3)) 0)) := by
  refine ⟨?_, ?_, ?_, 1, le_rfl, ?_, ?_⟩
  · intro i ⟨h1, h2, h3⟩
    rw [toPad_U0_get] at h1 h2 h3
    split_ifs at h1 h2 h3; simp at h1 h2 h3; omega
  · rw [List.head?_eq_getElem?, toPad_U0_get]; simp
  · rw [List.getLast?_eq_getElem?, toPad_length, toPad_U0_get]
    simp only [show m + 3 + 2 - 1 < m + 5 by omega, ↓reduceIte, Option.some.injEq,
      decide_eq_false_iff_not]
    omega
  · rw [toPad_length]; omega
  · rw [toPad_U0_get]; simp

theorem summ_U0 (m : ℕ) :
    summ (toPad (Finset.univ \ closedNbhd (cycleGraph (m + 3)) 0)) = sig m := by
  rw [toPad_U0, summ_false_cons, summ_false_cons, summ_false_cons, summ_rep_false,
    summ_false_cons, summ_nil, add_zero]

/-- **Cycles.** On the cycle $C_n$ ($n \ge 3$) the first player wins the misère domination game
exactly when $n = 4$, $n = 8$, or $n \ge 13$ with $n \equiv 1 \pmod 4$. -/
theorem cycle_firstPlayerWins_iff (n : ℕ) (hn : 3 ≤ n) :
    MoverWins (cycleGraph n) Finset.univ ↔ (n = 4 ∨ n = 8 ∨ (13 ≤ n ∧ n % 4 = 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hc : MoverWins (cycleGraph (m + 3)) Finset.univ ↔
      ¬ MoverWins (cycleGraph (m + 3)) (Finset.univ \ closedNbhd (cycleGraph (m + 3)) 0) := by
    rw [moverWins_eq]
    constructor
    · rintro (h | ⟨v, -, hw⟩)
      · exact (h 0 (legal_self _ (Finset.mem_univ _))).elim
      · rwa [cycle_first_move] at hw
    · intro h
      exact Or.inr ⟨0, legal_self _ (Finset.mem_univ _), h⟩
  rw [hc, moverWins_congr _ (pathGraph (m + 3)) _ (cycle_path_agree m) _ subset_rfl,
    path_state _ (valid_U0 m), not_not, summ_U0, isP_single]
  omega

end MisereDominationGame
end

-- ===== from sc/lean/Conjectures/MisereDominationGame.lean =====
section
/-! # Misère domination game on paths and cycles

The game (`MisereDominationGame.MoverWins`) is played on a finite simple graph: players
alternately choose a vertex whose closed neighbourhood contains a still-undominated vertex,
and the player who makes the last move loses. `MoverWins G Finset.univ` says the first player
wins from the start position (all vertices undominated).

This file collects the main theorems: the complete winner classification on every path
`pathGraph n` (`n ≥ 1`) and every cycle `cycleGraph n` (`n ≥ 3`). -/

namespace MisereDominationGame

open SimpleGraph

/-- The first player wins the misère domination game on `G`. -/
abbrev FirstPlayerWins {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  MoverWins G Finset.univ

/-- On the path of order `n ≥ 1`, the second player wins exactly when `n = 1`, `n = 5`
or `n ≡ 2 (mod 4)`. -/
theorem path_secondPlayerWins_iff (n : ℕ) (hn : 1 ≤ n) :
    ¬ FirstPlayerWins (pathGraph n) ↔ (n = 1 ∨ n = 5 ∨ n % 4 = 2) := by
  rw [FirstPlayerWins, path_firstPlayerWins_iff n hn, not_not]

/-- On the cycle of order `n ≥ 3`, the first player wins exactly when `n = 4`, `n = 8`
or `n ≥ 13` with `n ≡ 1 (mod 4)`. -/
theorem cycle_firstPlayerWins_iff' (n : ℕ) (hn : 3 ≤ n) :
    FirstPlayerWins (cycleGraph n) ↔ (n = 4 ∨ n = 8 ∨ (13 ≤ n ∧ n % 4 = 1)) :=
  cycle_firstPlayerWins_iff n hn

/-- **Main theorem** (paths and cycles). -/
theorem misere_domination_paths_and_cycles :
    (∀ n, 1 ≤ n → (¬ FirstPlayerWins (pathGraph n) ↔ (n = 1 ∨ n = 5 ∨ n % 4 = 2))) ∧
    (∀ n, 3 ≤ n → (FirstPlayerWins (cycleGraph n) ↔ (n = 4 ∨ n = 8 ∨ (13 ≤ n ∧ n % 4 = 1)))) :=
  ⟨path_secondPlayerWins_iff, cycle_firstPlayerWins_iff'⟩

end MisereDominationGame
end

/-! ## Bridge to the Prove2Me definitions (new code, not in the source repository) -/

namespace MisereDominationBridge

open SimpleGraph MisereDominationGame

/-- The platform game, played on dominated sets with fuel, agrees with the source game,
played on undominated finsets, whenever the fuel is at least the number of undominated
vertices. -/
theorem wins_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (E : V → V → Prop) (hE : ∀ v u, (u = v ∨ E v u) ↔ u ∈ closedNbhd G v) :
    ∀ (k : ℕ) (U : Finset V), U.card ≤ k →
      (Prove2MeMisereDominationGame.wins k E ((U : Set V)ᶜ) ↔ MoverWins G U) := by
  intro k
  induction k with
  | zero =>
    intro U hU
    have h0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
    subst h0
    rw [moverWins_eq]
    constructor
    · intro _
      left
      intro v hv
      simp at hv
    · intro _
      trivial
  | succ k ih =>
    intro U hU
    have hnext : ∀ v, Prove2MeMisereDominationGame.nextDominated E ((U : Set V)ᶜ) v =
        ((U \ closedNbhd G v : Finset V) : Set V)ᶜ := by
      intro v
      ext x
      simp only [Prove2MeMisereDominationGame.nextDominated, Set.mem_union, Set.mem_compl_iff,
        Finset.mem_coe, Set.mem_setOf_eq, Finset.coe_sdiff, Set.mem_diff]
      rw [← hE v x]
      tauto
    have hss : ∀ v, ((U : Set V)ᶜ ⊂ ((U \ closedNbhd G v : Finset V) : Set V)ᶜ) ↔
        (closedNbhd G v ∩ U).Nonempty := by
      intro v
      have hc : ∀ s t : Set V, sᶜ ⊂ tᶜ ↔ t ⊂ s := fun s t => compl_lt_compl_iff_lt
      rw [hc, Finset.coe_ssubset]
      constructor
      · intro h
        obtain ⟨x, hxU, hx⟩ := Finset.exists_of_ssubset h
        refine ⟨x, Finset.mem_inter.2 ⟨?_, hxU⟩⟩
        by_contra hN
        exact hx (Finset.mem_sdiff.2 ⟨hxU, hN⟩)
      · rintro ⟨x, hx⟩
        rw [Finset.mem_inter] at hx
        exact (Finset.ssubset_iff_of_subset Finset.sdiff_subset).2
          ⟨x, hx.2, fun h => (Finset.mem_sdiff.1 h).2 hx.1⟩
    show ((U : Set V)ᶜ = Set.univ ∨ ∃ v, (U : Set V)ᶜ ⊂
        Prove2MeMisereDominationGame.nextDominated E ((U : Set V)ᶜ) v ∧
        ¬ Prove2MeMisereDominationGame.wins k E
          (Prove2MeMisereDominationGame.nextDominated E ((U : Set V)ᶜ) v)) ↔ _
    rw [moverWins_eq]
    by_cases hU0 : U = ∅
    · subst hU0
      constructor
      · intro _
        left
        intro v hv
        simp at hv
      · intro _
        left
        simp
    · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.2 hU0
      have h1 : ¬ ((U : Set V)ᶜ = Set.univ) := by
        intro h
        have hmem : u ∈ ((U : Set V)ᶜ) := h ▸ Set.mem_univ u
        exact hmem hu
      have h2 : ¬ ∀ v, ¬ (closedNbhd G v ∩ U).Nonempty := fun h => h u (legal_self G hu)
      simp only [h1, h2, false_or]
      apply exists_congr
      intro v
      rw [hnext v, hss v]
      apply and_congr_right
      intro hl
      rw [ih _ (by have := card_sdiff_lt hl; omega)]

theorem cycle_edge_iff (m : ℕ) (v u : Fin (m + 3)) :
    (u = v ∨ Prove2MeMisereDominationGame.cycleEdge (m + 3) v u) ↔
      u ∈ closedNbhd (cycleGraph (m + 3)) v := by
  rw [mem_closedNbhd_cycle]
  simp only [Prove2MeMisereDominationGame.cycleEdge, Prove2MeMisereDominationGame.pathEdge,
    Fin.ext_iff]
  omega

end MisereDominationBridge


open Prove2MeMisereDominationGame

open scoped BigOperators

theorem solution (n : ℕ) (hn : 3 ≤ n) :
    wins n (cycleEdge n) ∅ ↔ n=4 ∨ n=8 ∨ (13 ≤ n ∧ n%4=1) := by 
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h := MisereDominationBridge.wins_iff (SimpleGraph.cycleGraph (m + 3)) (cycleEdge (m + 3))
    (MisereDominationBridge.cycle_edge_iff m) (m + 3) Finset.univ (by simp)
  rw [Finset.coe_univ, Set.compl_univ] at h
  rw [h]
  exact MisereDominationGame.cycle_firstPlayerWins_iff (m + 3) hn
