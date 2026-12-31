import WildExchangePositions
import Mathlib.Data.Fintype.Option

/-!
# Two exchanges on order 33 with a prescribed root

A layout bijects the root position and 33 ordinary positions with the
vertices of the one-factorization. Failure is an unbridged cut after
contracting the triples. Theorems take the local score bounds as inputs.
-/

namespace WildExchange
open Finset WildFour

abbrev Layout (V : Type*) := Option Port ≃ V

variable {V C : Type*} [Fintype C] [DecidableEq C]
variable (F : Factorization V C) (L : Layout V)

def change (P : Layout V) (s : Move) : Layout V :=
  (Equiv.swap (some s.1) (some s.2)).trans P

theorem change_root (s : Move) : change L s none = L none := by
  simp [change, Equiv.swap_apply_def]

theorem undo (s : Move) : change (change L s) s = L := by
  ext p
  simp [change]

def Fails (c : C) : Prop :=
  ∃ U : Finset (Option Block), U.Nonempty ∧ U ≠ univ ∧
    ∀ p : Option Port, p.map Prod.fst ∈ U →
      (L.symm (F.mate c (L p))).map Prod.fst ∈ U

noncomputable def bad : Finset C := by
  classical
  exact univ.filter (Fails F L)

omit [DecidableEq C] in
theorem mem_bad (c : C) : c ∈ bad F L ↔ Fails F L c := by
  classical
  simp [bad]

noncomputable def after (s : Move) := bad F (change L s)

noncomputable def repairs (c : C) (X : Finset Block) :=
  (cross X).filter fun s => c ∉ after F L s

variable {F L} {c d : C} {X : Finset Block} {s t : Move}

theorem repaired (h : s ∈ repairs F L c X) : s ∈ cross X ∧ c ∉ after F L s :=
  mem_filter.mp h

/-- A path starts on P with the sole failure d. Its first move repairs d,
leaving c. The second repairs c and keeps d. -/
def Path (F : Factorization V C) (P : Layout V) (s t : Move) (d c : C) (n : ℕ) : Prop :=
  bad F P = {d} ∧ d ≠ c ∧ bad F (change P s) = {c} ∧
    let final := bad F (change (change P s) t)
    d ∉ final ∧ c ∉ final ∧ final.card = n

theorem path_of_keep {n : ℕ} (start : bad F L = {c}) (hs : s ∈ repairs F L c X)
    (hd : after F L s = {d}) (ht : t ∈ repairs F L c X)
    (ok : d ∉ after F L t) (count : (after F L t).card = n) :
    Path F (change L s) s t d c n := by
  have ne : d ≠ c := by
    intro e
    exact (repaired hs).2 (by rw [hd, e]; exact mem_singleton_self _)
  unfold Path
  rw [undo]
  exact ⟨hd, ne, start, ok, (repaired ht).2, count⟩

/-- On a layout passing the protected test, the second exchange can
be chosen to have cost exactly one as well. -/
theorem two_singles {q : ℕ} (start : bad F L = {c})
    (protectedCount : ∀ e, (hit (repairs F L c X) (after F L) e).card + q ≤
      (cheap (repairs F L c X) (after F L)).card)
    (hs : s ∈ repairs F L c X) (hd : after F L s = {d}) :
    ∃ T : Finset Move, q ≤ T.card ∧ ∀ t ∈ T, Path F (change L s) s t d c 1 := by
  let A := cheap (repairs F L c X) (after F L)
  let B := hit (repairs F L c X) (after F L) d
  have count : B.card + q ≤ A.card := protectedCount d
  refine ⟨A \ B, ?_, ?_⟩
  · exact le_trans (by omega : q ≤ A.card - B.card) (le_card_sdiff _ _)
  intro t ht
  obtain ⟨ha, hb⟩ := mem_sdiff.mp ht
  obtain ⟨hr, hc⟩ := mem_filter.mp ha
  exact path_of_keep start hs hd hr (fun h => hb (mem_filter.mpr ⟨hr, h⟩)) hc

/-- The simultaneous test supplies the central layout. Its cheap moves
can all be reversed and followed by protected moves on different points. -/
theorem separated_paths {a b : ℕ} (start : bad F L = {c})
    (positive : ∀ u ∈ repairs F L c X, 0 < (after F L u).card)
    (budget : Budget (repairs F L c X) (after F L) a b) :
    a ≤ (cheap (repairs F L c X) (after F L)).card ∧
    ∀ u ∈ cheap (repairs F L c X) (after F L), ∃ e : C, ∃ T : Finset Move,
      b ≤ 2 * (T.card + 35) ∧ ∀ v ∈ T, Separate u v ∧
        (Path F (change L u) u v e c 1 ∨ Path F (change L u) u v e c 2) := by
  refine ⟨budget.many positive, ?_⟩
  intro u hu
  obtain ⟨hs, hn⟩ := mem_filter.mp hu
  obtain ⟨e, he⟩ := card_eq_one.mp hn
  let A := keep (repairs F L c X) (after F L) e 2
  have hA : b ≤ 2 * A.card := budget.continuations positive e
  have hx := (repaired hs).1
  refine ⟨e, A \ nearby X u, ?_, ?_⟩
  · have hc := nearby_card hx
    have ht := le_card_sdiff (nearby X u) A
    omega
  intro v hv
  obtain ⟨hk, hfar⟩ := mem_sdiff.mp hv
  obtain ⟨hr, hno, hn⟩ := mem_filter.mp hk
  have hne : v ≠ u := by
    rintro rfl
    exact hno (he.symm ▸ mem_singleton_self e)
  refine ⟨separate_of_not_near hx (repaired hr).1 hne hfar, ?_⟩
  have hp := positive v hr
  rcases (by omega : (after F L v).card = 1 ∨ (after F L v).card = 2) with h | h
  · exact Or.inl (path_of_keep start hs he hr hno h)
  · exact Or.inr (path_of_keep start hs he hr hno h)

/-- If a single-to-single continuation is impossible, the two-failure
endpoints can be reached using disjoint pairs of blocks. -/
theorem disjoint_alternative {a b : ℕ} (start : bad F L = {c})
    (positive : ∀ u ∈ repairs F L c X, 0 < (after F L u).card)
    (budget : Budget (repairs F L c X) (after F L) a b)
    (hs : s ∈ repairs F L c X) (hd : after F L s = {d})
    (noOne : ∀ t, ¬Path F (change L s) s t d c 1) :
    ∃ T : Finset Move, b ≤ T.card + 90 ∧ ∀ t ∈ T,
      Disjoint ({s.1.1, s.2.1} : Finset Block) {t.1.1, t.2.1} ∧
      Path F (change L s) s t d c 2 := by
  let B (n : ℕ) := keep (repairs F L c X) (after F L) d n
  have single (v : Move) (hv : v ∈ B 1) : False := by
    obtain ⟨hr, he, hn⟩ := mem_filter.mp hv
    exact noOne v (path_of_keep start hs hd hr he (by have := positive v hr; omega))
  have h0 : B 1 = ∅ := eq_empty_iff_forall_notMem.mpr single
  have hk : b ≤ (B 1).card + (B 2).card := budget.kept positive d
  rw [h0, card_empty, zero_add] at hk
  have hx := (repaired hs).1
  refine ⟨B 2 \ adjacent X s, ?_, ?_⟩
  · have hc := adjacent_card hx
    have ht := le_card_sdiff (adjacent X s) (B 2)
    omega
  intro u hu
  obtain ⟨hm, hf⟩ := mem_sdiff.mp hu
  obtain ⟨hr, he, hn⟩ := mem_filter.mp hm
  have h1 : ¬(after F L u).card ≤ 1 := fun h => single u (mem_filter.mpr ⟨hr, he, h⟩)
  exact ⟨disjoint_blocks hx (repaired hr).1 hf, path_of_keep start hs hd hr he (by omega)⟩

end WildExchange
