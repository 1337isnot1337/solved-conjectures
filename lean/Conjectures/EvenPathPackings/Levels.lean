import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.Common
import Mathlib.Order.Basic

/-!
# Level sequences

The levels of the vertices of a path in the counterexample form a sequence of integers with steps
`±1`. This file determines all such sequences of length `2 * k + 1`.
-/

namespace EvenPathPackings

/-- The hub levels: `0, 2, 4` and the odd numbers from `7` on. The gaps between consecutive hub
levels are `2, 2, 3, 2, 2, …`. -/
def Hub (L : ℕ) : Prop := L = 0 ∨ L = 2 ∨ L = 4 ∨ (7 ≤ L ∧ L % 2 = 1)

instance : DecidablePred Hub := fun L => by unfold Hub; infer_instance

/-- The properties of the level sequence of a path with `2 * k` edges: all levels are less than
`2 * k`, consecutive levels differ by one, the sequence turns only at hub levels, and it takes
every hub level at most once. -/
structure LevelSeq (k : ℕ) (f : ℕ → ℕ) : Prop where
  lt : ∀ i ≤ 2 * k, f i < 2 * k
  step : ∀ i < 2 * k, f (i + 1) = f i + 1 ∨ f i = f (i + 1) + 1
  turn : ∀ i, i + 2 ≤ 2 * k → f i = f (i + 2) → Hub (f (i + 1))
  uniq : ∀ i j, i ≤ 2 * k → j ≤ 2 * k → f i = f j → Hub (f i) → i = j

variable {k : ℕ} {f : ℕ → ℕ}

lemma Hub.not_succ {c : ℕ} (h : Hub c) : ¬ Hub (c + 1) := by
  unfold Hub at *; omega

lemma Hub.not_pred {c : ℕ} (h : Hub (c + 1)) : ¬ Hub c := fun h' => h'.not_succ h

/-- Below a positive hub level there is another hub level at distance two or three. -/
lemma Hub.below {c : ℕ} (h : Hub (c + 1)) :
    (1 ≤ c ∧ Hub (c - 1)) ∨ (2 ≤ c ∧ ¬ Hub (c - 1) ∧ Hub (c - 2)) := by
  unfold Hub at *; omega

/-- Above a hub level there is another hub level at distance two or three. -/
lemma Hub.above {c : ℕ} (h : Hub c) : Hub (c + 2) ∨ (¬ Hub (c + 2) ∧ Hub (c + 3)) := by
  unfold Hub at *; omega

/-- A sequence passes straight through a level that is not a hub. -/
lemma LevelSeq.straight (h : LevelSeq k f) (i : ℕ) (hi : i + 2 ≤ 2 * k) (hn : ¬ Hub (f (i + 1))) :
    f i + f (i + 2) = 2 * f (i + 1) := by
  have a := h.step i (by omega)
  have b := h.step (i + 1) (by omega)
  have c : f i ≠ f (i + 2) := fun e => hn (h.turn i hi e)
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

/-- There is no turn at the positions `3, …, 2 * k - 3`. -/
lemma LevelSeq.no_turn (h : LevelSeq k f) (t : ℕ) (h2 : t + 6 ≤ 2 * k) :
    f (t + 2) ≠ f (t + 4) := by
  intro he
  have h3 : Hub (f (t + 3)) := h.turn (t + 2) (by omega) he
  have t1 : ¬ Hub (f (t + 2)) → f (t + 1) + f (t + 3) = 2 * f (t + 2) :=
    h.straight (t + 1) (by omega)
  have t0 : ¬ Hub (f (t + 1)) → f t + f (t + 2) = 2 * f (t + 1) := h.straight t (by omega)
  have t3 : ¬ Hub (f (t + 4)) → f (t + 3) + f (t + 5) = 2 * f (t + 4) :=
    h.straight (t + 3) (by omega)
  have t4 : ¬ Hub (f (t + 5)) → f (t + 4) + f (t + 6) = 2 * f (t + 5) :=
    h.straight (t + 4) (by omega)
  have u1 := h.uniq (t + 1) (t + 5) (by omega) (by omega)
  have u0 := h.uniq t (t + 6) (by omega) (by omega)
  have s : f (t + 3) = f (t + 2) + 1 ∨ f (t + 2) = f (t + 3) + 1 := h.step (t + 2) (by omega)
  rcases s with s | s
  · rw [s] at h3 t1 t3
    have n2 := h3.not_pred
    have e1 := t1 n2
    have e5 := t3 (he ▸ n2)
    rcases h3.below with ⟨c1, c2⟩ | ⟨c1, c2, c3⟩
    · have : f (t + 1) = f (t + 2) - 1 := by omega
      have := u1 (by omega) (this ▸ c2)
      omega
    · have a1 : f (t + 1) = f (t + 2) - 1 := by omega
      have a5 : f (t + 5) = f (t + 2) - 1 := by omega
      have b0 := t0 (a1 ▸ c2)
      have b6 := t4 (a5 ▸ c2)
      have a0 : f t = f (t + 2) - 2 := by omega
      have := u0 (by omega) (a0 ▸ c3)
      omega
  · have n2 : ¬ Hub (f (t + 2)) := s ▸ h3.not_succ
    have e1 := t1 n2
    have e5 := t3 (he ▸ n2)
    have a1 : f (t + 1) = f (t + 3) + 2 := by omega
    have a5 : f (t + 5) = f (t + 3) + 2 := by omega
    rcases h3.above with c2 | ⟨c2, c3⟩
    · have := u1 (by omega) (a1 ▸ c2)
      omega
    · have b0 := t0 (a1 ▸ c2)
      have b6 := t4 (a5 ▸ c2)
      have a0 : f t = f (t + 3) + 3 := by omega
      have := u0 (by omega) (a0 ▸ c3)
      omega

lemma LevelSeq.up (h : LevelSeq k f) (h0 : f 3 = f 2 + 1) :
    ∀ s, s + 4 ≤ 2 * k → f (s + 2) = f 2 + s := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
    intro hs
    match s with
    | 0 => rfl
    | 1 => exact h0
    | s + 2 =>
      have a := ih s (by omega) (by omega)
      have b := ih (s + 1) (by omega) (by omega)
      have c := h.no_turn s (by omega)
      have d := h.step (s + 3) (by omega)
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      omega

lemma LevelSeq.down (h : LevelSeq k f) (h0 : f 2 = f 3 + 1) :
    ∀ s, s + 4 ≤ 2 * k → f (s + 2) + s = f 2 := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
    intro hs
    match s with
    | 0 => rfl
    | 1 => exact h0.symm
    | s + 2 =>
      have a := ih s (by omega) (by omega)
      have b := ih (s + 1) (by omega) (by omega)
      have c := h.no_turn s (by omega)
      have d := h.step (s + 3) (by omega)
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      omega

/-- There are four level sequences: up through all levels with one more edge at the end or at the
start, and the reverses of these. -/
lemma LevelSeq.cases (h : LevelSeq k f) (hk : 6 ≤ k) :
    ((∀ i < 2 * k, f i = i) ∧ f (2 * k) = 2 * k - 2) ∨
    (f 0 = 1 ∧ ∀ i < 2 * k, f (i + 1) = i) ∨
    (f 0 = 2 * k - 2 ∧ ∀ i < 2 * k, f (i + 1) = 2 * k - 1 - i) ∨
    ((∀ i < 2 * k, f i = 2 * k - 1 - i) ∧ f (2 * k) = 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  have s0 := h.step 0 (by omega)
  have s1 := h.step 1 (by omega)
  have s2 := h.step 2 (by omega)
  have s4 := h.step (2 * n + 4) (by omega)
  have s5 := h.step (2 * n + 5) (by omega)
  have t0 := h.straight 0 (by omega)
  have t1 := h.straight 1 (by omega)
  have t3 := h.straight (2 * n + 3) (by omega)
  have t4 := h.straight (2 * n + 4) (by omega)
  have u1 := h.uniq 0 4 (by omega) (by omega)
  have u2 := h.uniq (2 * n + 2) (2 * n + 6) (by omega) (by omega)
  have nl : ∀ y, y = 1 ∨ y = 3 → ¬ Hub y := by unfold Hub; intro y; omega
  have nh : ∀ y, y = 2 * n + 4 ∨ y = 2 * n + 2 → ¬ Hub y := by unfold Hub; intro y; omega
  have hl : ∀ y, y = 0 ∨ y = 2 ∨ y = 4 → Hub y := by unfold Hub; intro y; omega
  have hh : ∀ y, y = 2 * n + 1 ∨ y = 2 * n + 3 ∨ y = 2 * n + 5 → Hub y := by
    unfold Hub; intro y; omega
  have l0 := h.lt 0 (by omega)
  have l1 := h.lt 1 (by omega)
  have l2 := h.lt 2 (by omega)
  have l4 := h.lt (2 * n + 4) (by omega)
  have l5 := h.lt (2 * n + 5) (by omega)
  have l6 := h.lt (2 * n + 6) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.zero_add, Nat.mul_add, Nat.reduceMul] at *
  rcases s2 with s2 | s2
  · have g := h.up s2
    have g1 := g 2 (by omega)
    have g2 := g (2 * n) (by omega)
    have g3 := g (2 * n + 1) (by omega)
    have g4 := g (2 * n + 2) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    replace t0 := fun e => t0 (nl _ e)
    replace t1 := fun e => t1 (nl _ e)
    replace t3 := fun e => t3 (nh _ e)
    replace t4 := fun e => t4 (nh _ e)
    replace u1 := fun e e' => u1 e (hl _ e')
    replace u2 := fun e e' => u2 e (hh _ e')
    clear nl nh hl hh
    have e4 : f (2 * n + 4) = f 2 + 2 * n + 2 := by omega
    have e2 : f (2 * n + 2) = f 2 + 2 * n := by omega
    have key : (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2 ∧ f (2 * n + 5) = 2 * n + 5 ∧
        f (2 * n + 6) = 2 * n + 4) ∨ (f 0 = 1 ∧ f 1 = 0 ∧ f 2 = 1 ∧ f (2 * n + 5) = 2 * n + 4 ∧
        f (2 * n + 6) = 2 * n + 5) := by
      clear g g2
      rcases (by omega : f 2 = 0 ∨ f 2 = 1 ∨ f 2 = 2 ∨ f 2 = 3) with x | x | x | x
      · clear t3 t4 u2 s4 s5
        exfalso; rcases s1 with s1 | s1 <;> omega
      · clear t0 u1 t3
        have a1 : f 1 = 0 := by omega
        have a0 : f 0 = 1 := by omega
        clear t1 s0 s1
        have a5 : f (2 * n + 5) = 2 * n + 4 := by
          rcases s4 with s4 | s4
          · omega
          · exfalso; omega
        omega
      · clear t1 t4 u2
        have a1 : f 1 = 1 := by
          rcases s1 with s1 | s1
          · omega
          · exfalso; omega
        have a0 : f 0 = 0 := by omega
        clear t0 u1 s0 s1
        omega
      · clear t0 t1 u1 s0 s1 t3
        exfalso; omega
    rcases key with ⟨a0, a1, a2, a5, a6⟩ | ⟨a0, a1, a2, a5, a6⟩
    · refine Or.inl ⟨fun i hi => ?_, by omega⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 * n + 5 ∨ (2 ≤ i ∧ i ≤ 2 * n + 4)) with
        rfl | rfl | rfl | hs
      · exact a0
      · exact a1
      · exact a5
      · obtain ⟨s, rfl⟩ : ∃ s, i = s + 2 := ⟨i - 2, by omega⟩
        rw [g s (by omega)]; omega
    · refine Or.inr (Or.inl ⟨a0, fun i hi => ?_⟩)
      rcases (by omega : i = 0 ∨ i = 2 * n + 4 ∨ i = 2 * n + 5 ∨ (1 ≤ i ∧ i ≤ 2 * n + 3)) with
        rfl | rfl | rfl | hs
      · exact a1
      · exact a5
      · exact a6
      · obtain ⟨s, rfl⟩ : ∃ s, i = s + 1 := ⟨i - 1, by omega⟩
        have := g s (by omega)
        simp only [Nat.add_assoc, Nat.reduceAdd]; omega
  · have g := h.down s2
    have g1 := g 2 (by omega)
    have g2 := g (2 * n) (by omega)
    have g3 := g (2 * n + 1) (by omega)
    have g4 := g (2 * n + 2) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    replace t0 := fun e => t0 (nh _ e)
    replace t1 := fun e => t1 (nh _ e)
    replace t3 := fun e => t3 (nl _ e)
    replace t4 := fun e => t4 (nl _ e)
    replace u1 := fun e e' => u1 e (hh _ e')
    replace u2 := fun e e' => u2 e (hl _ e')
    clear nl nh hl hh
    have e4 : f 2 = f (2 * n + 4) + 2 * n + 2 := by omega
    have e2 : f 2 = f (2 * n + 2) + 2 * n := by omega
    have key : (f 0 = 2 * n + 4 ∧ f 1 = 2 * n + 5 ∧ f 2 = 2 * n + 4 ∧ f (2 * n + 5) = 1 ∧
        f (2 * n + 6) = 0) ∨ (f 0 = 2 * n + 5 ∧ f 1 = 2 * n + 4 ∧ f 2 = 2 * n + 3 ∧
        f (2 * n + 5) = 0 ∧ f (2 * n + 6) = 1) := by
      clear g g2
      rcases (by omega : f (2 * n + 4) = 0 ∨ f (2 * n + 4) = 1 ∨ f (2 * n + 4) = 2 ∨
        f (2 * n + 4) = 3) with x | x | x | x
      · clear t0 t1 u1 s0 s1
        exfalso; rcases s4 with s4 | s4 <;> omega
      · clear t4 u2 t1
        have a5 : f (2 * n + 5) = 0 := by omega
        have a6 : f (2 * n + 6) = 1 := by omega
        clear t3 s4 s5
        have a1 : f 1 = 2 * n + 4 := by
          rcases s1 with s1 | s1
          · exfalso; omega
          · omega
        omega
      · clear t3 t0 u1
        have a5 : f (2 * n + 5) = 1 := by
          rcases s4 with s4 | s4
          · exfalso; omega
          · omega
        have a6 : f (2 * n + 6) = 0 := by omega
        clear t4 u2 s4 s5
        omega
      · clear t3 t4 u2 s4 s5 t1
        exfalso; omega
    rcases key with ⟨a0, a1, a2, a5, a6⟩ | ⟨a0, a1, a2, a5, a6⟩
    · refine Or.inr (Or.inr (Or.inl ⟨by omega, fun i hi => ?_⟩))
      rcases (by omega : i = 0 ∨ i = 2 * n + 4 ∨ i = 2 * n + 5 ∨ (1 ≤ i ∧ i ≤ 2 * n + 3)) with
        rfl | rfl | rfl | hs
      · simp only [Nat.zero_add]; omega
      · simp only [Nat.add_assoc, Nat.reduceAdd]; omega
      · simp only [Nat.add_assoc, Nat.reduceAdd]; omega
      · obtain ⟨s, rfl⟩ : ∃ s, i = s + 1 := ⟨i - 1, by omega⟩
        have := g s (by omega)
        simp only [Nat.add_assoc, Nat.reduceAdd]; omega
    · refine Or.inr (Or.inr (Or.inr ⟨fun i hi => ?_, a6⟩))
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 * n + 5 ∨ (2 ≤ i ∧ i ≤ 2 * n + 4)) with
        rfl | rfl | rfl | hs
      · omega
      · omega
      · omega
      · obtain ⟨s, rfl⟩ : ∃ s, i = s + 2 := ⟨i - 2, by omega⟩
        have := g s (by omega)
        omega

/-- Identifies the levels `5` and `6`, which are the two levels inside the links of length three,
and fixes all other levels. -/
def block (L : ℕ) : ℕ := if L = 6 then 5 else L

/-- At most two positions of a level sequence have the level `L`, where the levels `5` and `6` are
identified. -/
lemma LevelSeq.two_positions (h : LevelSeq k f) (hk : 6 ≤ k) (L : ℕ) (hL : L < 2 * k) :
    ∃ a b, a ≤ 2 * k ∧ b ≤ 2 * k ∧ ∀ i ≤ 2 * k, block (f i) = L → i = a ∨ i = b := by
  unfold block
  by_cases h5 : L = 5
  · subst h5
    rcases h.cases hk with ⟨hf, hl⟩ | ⟨hf, hl⟩ | ⟨hf, hl⟩ | ⟨hf, hl⟩
    · refine ⟨5, 6, by omega, by omega, fun i hi hb => ?_⟩
      have := hf i
      rcases Nat.lt_or_eq_of_le hi with h1 | rfl <;> split_ifs at hb <;> omega
    · refine ⟨6, 7, by omega, by omega, fun i hi hb => ?_⟩
      cases i with
      | zero => split_ifs at hb <;> omega
      | succ i => have := hl i (by omega); split_ifs at hb <;> omega
    · refine ⟨2 * k - 5, 2 * k - 6, by omega, by omega, fun i hi hb => ?_⟩
      cases i with
      | zero => split_ifs at hb <;> omega
      | succ i => have := hl i (by omega); split_ifs at hb <;> omega
    · refine ⟨2 * k - 6, 2 * k - 7, by omega, by omega, fun i hi hb => ?_⟩
      have := hf i
      rcases Nat.lt_or_eq_of_le hi with h1 | rfl <;> split_ifs at hb <;> omega
  · rcases h.cases hk with ⟨hf, hl⟩ | ⟨hf, hl⟩ | ⟨hf, hl⟩ | ⟨hf, hl⟩
    · refine ⟨L, 2 * k, by omega, by omega, fun i hi hb => ?_⟩
      have := hf i
      rcases Nat.lt_or_eq_of_le hi with h1 | rfl <;> split_ifs at hb <;> omega
    · refine ⟨L + 1, 0, by omega, by omega, fun i hi hb => ?_⟩
      cases i with
      | zero => omega
      | succ i => have := hl i (by omega); split_ifs at hb <;> omega
    · refine ⟨2 * k - L, 0, by omega, by omega, fun i hi hb => ?_⟩
      cases i with
      | zero => omega
      | succ i => have := hl i (by omega); split_ifs at hb <;> omega
    · refine ⟨2 * k - 1 - L, 2 * k, by omega, by omega, fun i hi hb => ?_⟩
      have := hf i
      rcases Nat.lt_or_eq_of_le hi with h1 | rfl <;> split_ifs at hb <;> omega

/-- Exactly one end of the sequence is at one of the two extreme levels. -/
lemma LevelSeq.ends (h : LevelSeq k f) (hk : 6 ≤ k) :
    ((f 0 = 0 ∨ f 0 = 2 * k - 1) ∧ f (2 * k) ≠ 0 ∧ f (2 * k) ≠ 2 * k - 1) ∨
    ((f (2 * k) = 0 ∨ f (2 * k) = 2 * k - 1) ∧ f 0 ≠ 0 ∧ f 0 ≠ 2 * k - 1) := by
  have e : 2 * k - 1 + 1 = 2 * k := by omega
  rcases h.cases hk with ⟨hf, hl⟩ | ⟨hf, hl⟩ | ⟨hf, hl⟩ | ⟨hf, hl⟩
  · have := hf 0 (by omega); omega
  · have := hl (2 * k - 1) (by omega); rw [e] at this; omega
  · have := hl (2 * k - 1) (by omega); rw [e] at this; omega
  · have := hf 0 (by omega); omega

end EvenPathPackings
