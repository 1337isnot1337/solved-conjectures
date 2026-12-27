import WildFourDefs

/-!
# Completeness of the three-stage selection rule with a terminal test

Stars are ordered by their first positive weight, with arbitrary tie breaking.
A search state records the current target and the chosen stars. The candidate
set is the suffix of the exposed groups that passes the pair and budget tests.
Since a branch can stop before exhausting a witness, the witness must
justify the terminal test for each subset. The pool, weights, pair tests
and terminal test are parameters of the search.
-/

namespace WildFour

open Finset

/-- Weights are nonnegative on the retained pool. The six-double search
can use zero for both trailing targets and false for the missing flag. -/
structure Search (α : Type*) where
  pool : Finset α
  w : α → Fin 3 → ℕ
  target : Fin 3 → ℕ
  ok : α → α → Prop
  missing : α → Prop
  exceptional : α → Prop
  limit : ℕ
  guard : Finset α → Prop

namespace Search

variable {α : Type*} (P : Search α)

/-- Number of chosen stars that lack the missing colour. -/
noncomputable def absent (s : Finset α) : ℕ := by
  classical
  exact (s.filter P.missing).card

/-- Number of exceptional centres already chosen. -/
noncomputable def exceptions (s : Finset α) : ℕ := by
  classical
  exact (s.filter P.exceptional).card

/-- The two budgets are separate, so a star may count against both. -/
def Budget (s : Finset α) : Prop := P.absent s ≤ 2 ∧ P.exceptions s ≤ P.limit

/-- A witness need not include every star in the candidate pool. -/
structure Feasible (s : Finset α) : Prop where
  sub : s ⊆ P.pool
  size : s.card ≤ 9
  compatible : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → P.ok x y
  missing_le : P.absent s ≤ 2
  exceptions_le : P.exceptions s ≤ P.limit
  quota : ∀ i, P.target i ≤ ∑ x ∈ s, P.w x i
  terminal : ∀ t ⊆ s, P.guard t

def total (i : Fin 3) (s : Finset α) : ℕ := ∑ x ∈ s, P.w x i

/-- Stage i exposes all stars contributing to any of the first i+1 targets. -/
def ready (i : Fin 3) (x : α) : Prop := ∃ j ≤ i, 0 < P.w x j

private theorem budget_subset {t s : Finset α} (h : t ⊆ s) (hs : P.Budget s) :
    P.Budget t := by
  classical
  unfold Budget absent exceptions at *
  exact ⟨(card_le_card (filter_subset_filter _ h)).trans hs.1,
    (card_le_card (filter_subset_filter _ h)).trans hs.2⟩

variable [LinearOrder α]

/-- At every stage, the exposed groups form an initial segment. -/
def Ordered : Prop :=
  ∀ i, ∀ x ∈ P.pool, ∀ y ∈ P.pool, x ≤ y → P.ready i y → P.ready i x

noncomputable def candidates (i : Fin 3) (t : Finset α) : Finset α := by
  classical
  exact P.pool.filter fun x =>
    P.ready i x ∧ (∀ y ∈ t, y < x ∧ P.ok y x) ∧ P.Budget (insert x t)

theorem mem_candidates {i : Fin 3} {t : Finset α} {x : α} :
    x ∈ P.candidates i t ↔ x ∈ P.pool ∧ P.ready i x ∧
      (∀ y ∈ t, y < x ∧ P.ok y x) ∧ P.Budget (insert x t) := by
  classical
  simp only [candidates, mem_filter]

/-- A successful search branch. Advancing takes precedence over choosing.
A choice must pass the upper bound using the total weight of its remaining
compatible suffix, even before the search is allowed to continue. -/
inductive Success : Fin 3 → Finset α → Prop
  | done {t} (met : P.target 2 ≤ P.total 2 t) (passed : P.guard t) : Success 2 t
  | advance {i j : Fin 3} {t} (next : i.val + 1 = j.val)
      (met : P.target i ≤ P.total i t) (tail : Success j t) : Success i t
  | choose {i t x} (need : P.total i t < P.target i) (room : t.card < 9)
      (available : x ∈ P.candidates i t)
      (bound : P.target i ≤ P.total i (insert x t) + P.total i (P.candidates i (insert x t)))
      (tail : Success i (insert x t)) : Success i t

/-- At the empty prefix, only the first group is exposed. -/
theorem mem_initial {x : α} (admissible : x ∈ P.pool → P.exceptional x → 0 < P.limit) :
    x ∈ P.candidates 0 ∅ ↔ x ∈ P.pool ∧ 0 < P.w x 0 := by
  rw [P.mem_candidates]
  constructor
  · rintro ⟨hx, ⟨j, hj, hp⟩, _, _⟩
    rw [show j = 0 by omega] at hp
    exact ⟨hx, hp⟩
  · rintro ⟨hx, hp⟩
    refine ⟨hx, ⟨0, le_rfl, hp⟩, by simp, ?_⟩
    classical
    unfold Budget absent exceptions
    constructor
    · exact (card_filter_le _ _).trans (by simp)
    · by_cases he : P.exceptional x
      · exact (card_filter_le _ _).trans (by simp; exact admissible hx he)
      · simp [filter_singleton, he]

/-- After a choice, filter its later suffix by the pair test and the
updated budgets for exceptional stars and stars lacking the missing colour. -/
theorem mem_after_choice {i : Fin 3} {t : Finset α} {x y : α} :
    y ∈ P.candidates i (insert x t) ↔ y ∈ P.candidates i t ∧ x < y ∧
      P.ok x y ∧ P.Budget (insert y (insert x t)) := by
  rw [P.mem_candidates, P.mem_candidates]
  constructor
  · rintro ⟨hy, ready, compatible, budget⟩
    have hsub : insert y t ⊆ insert y (insert x t) :=
      insert_subset_insert y (subset_insert x t)
    exact ⟨⟨hy, ready, fun z hz => compatible z (mem_insert_of_mem hz),
      P.budget_subset hsub budget⟩, (compatible x (mem_insert_self ..)).1,
      (compatible x (mem_insert_self ..)).2, budget⟩
  · rintro ⟨⟨hy, ready, compatible, _⟩, lt, ok, budget⟩
    refine ⟨hy, ready, ?_, budget⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨lt, ok⟩
    · exact compatible z hz

/-- Advancing a stage retains all current candidates and adds precisely
the newly exposed stars that pass the same pair and budget tests. -/
theorem mem_advance {i j : Fin 3} (hij : i ≤ j) {t : Finset α} {x : α} :
    x ∈ P.candidates j t ↔ x ∈ P.candidates i t ∨
      x ∈ P.pool ∧ ¬ P.ready i x ∧ P.ready j x ∧
      (∀ y ∈ t, y < x ∧ P.ok y x) ∧ P.Budget (insert x t) := by
  rw [P.mem_candidates, P.mem_candidates]
  constructor
  · rintro ⟨hx, ready, rest⟩
    by_cases hr : P.ready i x
    · exact Or.inl ⟨hx, hr, rest⟩
    · exact Or.inr ⟨hx, hr, ready, rest⟩
  · rintro (⟨hx, ⟨k, hk, hp⟩, rest⟩ | ⟨hx, _, rest⟩)
    · exact ⟨hx, ⟨k, hk.trans hij, hp⟩, rest⟩
    · exact ⟨hx, rest⟩

/-- The added stars can be appended after the retained suffix. -/
theorem old_before_new (ordered : P.Ordered) {i j : Fin 3} {t : Finset α} {x y : α}
    (hx : x ∈ P.candidates i t) (hy : y ∈ P.candidates j t)
    (fresh : y ∉ P.candidates i t) : x < y := by
  obtain ⟨hxp, ready, _⟩ := P.mem_candidates.mp hx
  obtain ⟨hyp, _, rest⟩ := P.mem_candidates.mp hy
  exact lt_of_not_ge fun le => fresh
    (P.mem_candidates.mpr ⟨hyp, ordered i y hyp x hxp le ready, rest⟩)

private def Prefix (t s : Finset α) : Prop :=
  t ⊆ s ∧ ∀ x ∈ t, ∀ y ∈ s, y ∉ t → x < y

private theorem available {s t : Finset α} (good : P.Feasible s) (pre : Prefix t s)
    {i : Fin 3} {x : α} (hx : x ∈ s \ t) (ready : P.ready i x) :
    x ∈ P.candidates i t := by
  obtain ⟨hs, ht⟩ := mem_sdiff.mp hx
  refine P.mem_candidates.mpr ⟨good.sub hs, ready, ?_, ?_⟩
  · intro y hy
    have hlt := pre.2 y hy x hs ht
    exact ⟨hlt, good.compatible y (pre.1 hy) x hs hlt.ne⟩
  · exact P.budget_subset (insert_subset hs pre.1) ⟨good.missing_le, good.exceptions_le⟩

/- Every star left in the witness with nonzero current weight survives the
suffix tests. Thus the upper-bound check cannot discard this prefix. -/
private theorem bound {s t : Finset α} (good : P.Feasible s) (pre : Prefix t s) (i : Fin 3) :
    P.target i ≤ P.total i t + P.total i (P.candidates i t) := by
  apply (good.quota i).trans
  rw [← sum_sdiff pre.1, add_comm]
  apply Nat.add_le_add_left
  apply sum_le_sum_of_ne_zero
  intro x hx hp
  exact P.available good pre hx ⟨i, le_rfl, Nat.pos_of_ne_zero hp⟩

private theorem continue_prefix (ordered : P.Ordered) {s : Finset α} (good : P.Feasible s)
    (i : Fin 3) (t : Finset α) (pre : Prefix t s) : P.Success i t := by
  by_cases met : P.target i ≤ P.total i t
  · by_cases last : i = 2
    · subst i
      exact .done met (good.terminal t pre.1)
    let j : Fin 3 := ⟨i.val + 1, by omega⟩
    exact .advance (j := j) rfl met (continue_prefix ordered good j t pre)
  have need := lt_of_not_ge met
  have split : (∑ y ∈ s \ t, P.w y i) + P.total i t = ∑ y ∈ s, P.w y i :=
    sum_sdiff pre.1
  have quota := good.quota i
  obtain ⟨y, hy, hp⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ y ∈ s \ t, P.w y i) ≠ 0 by omega)
  -- The least unused witness star is exposed, even if its own contribution
  -- to this target vanishes, since the contributing star y is exposed.
  have ne : (s \ t).Nonempty := ⟨y, hy⟩
  let x := (s \ t).min' ne
  have hx : x ∈ s \ t := min'_mem _ _
  obtain ⟨hs, ht⟩ := mem_sdiff.mp hx
  have ready : P.ready i x :=
    ordered i x (good.sub hs) y (good.sub (mem_sdiff.mp hy).1)
      (min'_le _ y hy) ⟨i, le_rfl, Nat.pos_of_ne_zero hp⟩
  have next : Prefix (insert x t) s := by
    refine ⟨insert_subset hs pre.1, ?_⟩
    intro z hz u hu hout
    have hut : u ∉ t := fun h => hout (mem_insert_of_mem h)
    rcases mem_insert.mp hz with rfl | h
    · exact lt_of_le_of_ne (min'_le _ u (mem_sdiff.mpr ⟨hu, hut⟩))
        (fun he => hout (mem_insert.mpr (Or.inl he.symm)))
    · exact pre.2 z h u hu hut
  have hlt := card_lt_card ((ssubset_iff_of_subset pre.1).mpr ⟨x, hs, ht⟩)
  exact .choose need (hlt.trans_le good.size) (P.available good pre hx ready)
    (P.bound good next i) (continue_prefix ordered good i (insert x t) next)
termination_by (2 - i.val) + (s.card - t.card)
decreasing_by
  · omega
  · rw [card_insert_of_notMem ht]
    omega

/-- A feasible set forces a successful branch from the empty selection for
every order respecting the three groups. -/
theorem complete_of_feasible (ordered : P.Ordered) {s : Finset α} (good : P.Feasible s) :
    P.Success 0 ∅ :=
  P.continue_prefix ordered good 0 ∅ ⟨empty_subset _, by simp⟩

end Search
end WildFour
