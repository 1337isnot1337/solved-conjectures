import GrekosComposeTests

/-!
# Reading the monomial counts from the signed target

At a reserved digit each word displays either zero or 1000h according to
the requested monomial. Search over the k+1 count values and bounded
outgoing carries. A solution forces the search result. This eliminates
any assumed table of readings from the bounded refutation theorem.
-/

namespace GrekosCompose
open GrekosBinary GrekosVerify Finset

variable {ι : Type*} {k n : ℕ} (D : Model ι k n)

/-- Contributions of slots with no word at a reading position. -/
def offset (j : ℕ) := ∑ r, (D.known j r).1

/-- A squarefree binary monomial multiplied by the display spacing. -/
def display (s : ℤ) (U : Finset ι) (v : ι → Bool) : ℤ :=
  if ∀ i ∈ U, v i = true then s else 0

/-- At each reserved position, all slots are nonfree. Only nonempty
monomials through degree k need a position. -/
structure Displays (place : Finset ι → ℕ) : Prop where
  room : 1000*(D.h : ℤ)*k + 200*D.h < D.Q
  within : ∀ U, U.Nonempty → U.card ≤ k → place U < D.L
  live : ∀ U, U.Nonempty → U.card ≤ k → ∀ r v, Good D r v →
    D.slot (place U) (D.header r) v =
      (display (1000*D.h) U v, display (1000*D.h) U v)
  known : ∀ U, U.Nonempty → U.card ≤ k → ∀ r,
    (D.known (place U) r).1 = (D.known (place U) r).2

/-- Search at a single digit, including the fixed signed contribution. -/
def counts (j : ℕ) : Finset ℕ :=
  (range (k+1)).filter fun t =>
    ∃ c : ↥(Icc (-(100*(D.h : ℤ))) (100*D.h)),
      |1000*(D.h : ℤ)*t + offset D j - D.e j - D.Q*c.val| ≤ 100*D.h

/-- The count at the empty set is prescribed. Use zero as a default
when the finite search at a nonempty monomial has no result. -/
def table (place : Finset ι → ℕ) (U : Finset ι) : ℕ :=
  if U.Nonempty then ∑ t ∈ counts D (place U), t else k

variable {D} {place : Finset ι → ℕ} {x : Fin k → ι → Bool}

private theorem display_sum (s : ℤ) (U : Finset ι) (x : Fin k → ι → Bool) :
    (∑ r, display s U (x r)) = s * reading (bag x) U := by
  induction k with
  | zero => simp [reading, bag]
  | succ k ih =>
    have cons : bag x = x 0 ::ₘ bag (fun i : Fin k => x i.succ) := by
      simp [bag, List.ofFn_succ]
    rw [Fin.sum_univ_succ, ih (fun i : Fin k => x i.succ), cons]
    simp only [reading, Multiset.filter_cons, Multiset.card_add, Nat.cast_add, mul_add]
    by_cases h : ∀ i ∈ U, x 0 i = true
    · simp [display, ite_eq_left h]
    · simp [display, h]

private theorem reading_digit (d : Displays D place) (good : ∀ r, Good D r (x r))
    (U : Finset ι) (ne : U.Nonempty) (size : U.card ≤ k) :
    aggregate (row D x) (place U) =
      {1000*(D.h : ℤ)*reading (bag x) U + offset D (place U)} := by
  have showAt (r : Fin k) := d.live U ne size r _ (good r)
  dsimp only [aggregate, GrekosGuard.totals]
  rw [Fin.sum_univ_add, Fin.sum_univ_add (fun r => (row D x (place U) r).2)]
  simp only [row, Fin.append_left, Fin.append_right, showAt, ← d.known U ne size]
  rw [Set.Icc_self, display_sum]
  rfl

/-- Every true solution forces the exact result of the search at
each of its monomial digits. -/
theorem forced_count (bd : Bounds D) (d : Displays D place)
    (good : ∀ r, Good D r (x r)) (eq : Equation D x)
    (U : Finset ι) (ne : U.Nonempty) (size : U.card ≤ k) :
    counts D (place U) = {reading (bag x) U} := by
  let j := place U
  have lt : j < D.L := d.within U ne size
  let s : Span D.L D.width := ⟨j, j+1, by omega, lt, by omega⟩
  obtain ⟨c, bound, step, _, _⟩ := (equation_iff bd good).mp eq s
  have hit := step j le_rfl (Nat.lt_succ_self _)
  rw [show j = place U from rfl, reading_digit d good U ne size, Set.mem_singleton_iff] at hit
  have cap : reading (bag x) U ≤ k := by
    apply le_trans (Multiset.card_le_card (Multiset.filter_le _ _))
    simp [bag]
  have err : |1000*(D.h : ℤ)*reading (bag x) U + offset D j - D.e j - D.Q*c (j+1)| ≤
      100*D.h := by
    rw [show j = place U from rfl, ← hit]
    have prior : |c (place U)| ≤ 100*D.h := bound j le_rfl (Nat.le_succ _)
    exact abs_le.mpr (by have := abs_le.mp prior; omega)
  refine eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨mem_range_succ_iff.mpr cap,
    ⟨c (j+1), mem_Icc.mpr (abs_le.mp (bound (j+1) (Nat.le_succ _) le_rfl))⟩, err⟩, ?_⟩
  intro t ht
  obtain ⟨ht, c', hit'⟩ := mem_filter.mp ht
  have le := mem_range_succ_iff.mp ht
  have few := bd.few
  exact (reading_unique (p := k) (by omega) (by have := d.room; omega)
    (by omega) (by omega) hit' err).1

/-- The target digits determine all readings needed for decoding.
This holds also for zero versioned occurrences. -/
theorem forced_table (bd : Bounds D) (d : Displays D place)
    (good : ∀ r, Good D r (x r)) (eq : Equation D x) :
    ∀ U : Finset ι, U.card ≤ k → reading (bag x) U = table D place U := by
  intro U size
  by_cases ne : U.Nonempty
  · rw [table, ite_eq_left ne, forced_count bd d good eq U ne size, sum_singleton]
  rw [not_nonempty_iff_eq_empty.mp ne]
  simp [table, reading_empty, bag]

variable [DecidableEq ι]

/-- No reading hypothesis on a solution is necessary. Its own digit
equations force all the measurements used by the tests. -/
theorem solution_iff (bd : Bounds D) (d : Displays D place) :
    Solution D ↔ Candidate (tests D) D.header (table D place) := by
  rw [decoded_iff bd]
  constructor
  · rintro ⟨x, good, eq⟩
    exact ⟨x, good, forced_table bd d good eq, eq⟩
  · rintro ⟨x, good, _, eq⟩
    exact ⟨x, good, eq⟩

/-- A signed candidate equation has no solution in genuine words and
legal digits exactly when a bounded refutation exists. Even when a
reading digit admits no count, defaulting to zero is harmless because
every solution forces a singleton search result there. -/
theorem absent_iff {a b : ℕ} (bd : Bounds D) (d : Displays D place)
    (laws : Probes D a b) :
    ¬ Solution D ↔ Refuted (tests D) D.header (table D place) (budget D a b) := by
  rw [solution_iff bd d]
  exact GrekosVerify.absent_iff (valid laws) (by simp [table])

end GrekosCompose
