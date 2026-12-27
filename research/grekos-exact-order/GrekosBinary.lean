import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Multiset.Filter

/-!
# Binary readings and reconstruction

A reading counts occurrences, with multiplicity, that have a one at
every specified coordinate. Splitting at a nonconstant coordinate
lowers both the number of words and the degree of the needed readings.
The coordinate type need not be finite. For gluing, each small
set of coordinates can have its own witness. Projected uniqueness
ensures that the reconstructed words give all the same restrictions.
-/

namespace GrekosBinary

variable {ι : Type*}

/-- Count all occurrences with every bit in S equal to one. -/
def reading (U : Multiset (ι → Bool)) (S : Finset ι) : ℕ :=
  (U.filter fun w => ∀ i ∈ S, w i = true).card

theorem reading_empty (U : Multiset (ι → Bool)) : reading U ∅ = U.card := by
  simp [reading]

private def yes (U : Multiset (ι → Bool)) (i : ι) :=
  U.filter (fun w => w i = true)

private def no (U : Multiset (ι → Bool)) (i : ι) :=
  U.filter (fun w => ¬ w i = true)

private theorem partition (U : Multiset (ι → Bool)) (i : ι) :
    yes U i + no U i = U :=
  Multiset.filter_add_not (fun w : ι → Bool => w i = true) U

private theorem reading_add (U V : Multiset (ι → Bool)) (S : Finset ι) :
    reading (U + V) S = reading U S + reading V S := by
  unfold reading
  rw [Multiset.filter_add, Multiset.card_add]

private theorem reading_yes [DecidableEq ι] (U : Multiset (ι → Bool))
    (i : ι) (S : Finset ι) : reading (yes U i) S = reading U (insert i S) := by
  unfold reading yes
  rw [Multiset.filter_filter]
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro w _
  simp [and_comm]

private theorem reading_no [DecidableEq ι] (U : Multiset (ι → Bool))
    (i : ι) (S : Finset ι) : reading (no U i) S =
      reading U S - reading U (insert i S) := by
  have eq := reading_add (yes U i) (no U i) S
  rw [partition, reading_yes] at eq
  omega

private theorem card_yes (U : Multiset (ι → Bool)) (i : ι) :
    (yes U i).card = reading U {i} := by
  simp [reading, yes]

private theorem card_no (U : Multiset (ι → Bool)) (i : ι) :
    (no U i).card = U.card - reading U {i} := by
  have eq := Multiset.card_add (yes U i) (no U i)
  rw [partition, card_yes] at eq
  omega

private theorem fixed_bit {U : Multiset (ι → Bool)} {i : ι}
    (fixed : ¬(0 < reading U {i} ∧ reading U {i} < U.card))
    (w : ι → Bool) (hw : w ∈ U) : w i = decide (0 < reading U {i}) := by
  by_cases h : 0 < reading U {i}
  · have eq : no U i = 0 := Multiset.card_eq_zero.mp (by rw [card_no]; omega)
    have e := Multiset.filter_eq_nil.mp eq w hw
    simpa [h] using e
  · have eq : yes U i = 0 := Multiset.card_eq_zero.mp (by rw [card_yes]; omega)
    have e := Multiset.filter_eq_nil.mp eq w hw
    simpa [h] using e

/-- Degree at most k, including degree zero, recovers the entire
multiset of at most k binary words. -/
theorem unique {k : ℕ} {U V : Multiset (ι → Bool)} (size : U.card ≤ k)
    (agree : ∀ S : Finset ι, S.card ≤ k → reading U S = reading V S) :
    U = V := by
  classical
  have card : U.card = V.card := by
    simpa only [reading_empty] using agree ∅ (by simp)
  induction k generalizing U V with
  | zero =>
    rw [Multiset.card_eq_zero.mp (by omega : U.card = 0),
      Multiset.card_eq_zero.mp (by omega : V.card = 0)]
  | succ k ih =>
    by_cases split : ∃ i, 0 < reading U {i} ∧ reading U {i} < U.card
    · obtain ⟨i, pos, lt⟩ := split
      have posEq : yes U i = yes V i := by
        apply ih (by rw [card_yes]; omega)
        · intro S hs
          rw [reading_yes, reading_yes]
          exact agree _ ((Finset.card_insert_le i S).trans (by omega))
        · rw [card_yes, card_yes, agree {i} (by simp)]
      have negEq : no U i = no V i := by
        apply ih (by rw [card_no]; omega)
        · intro S hs
          rw [reading_no, reading_no, agree S (by omega),
            agree _ ((Finset.card_insert_le i S).trans (by omega))]
        · rw [card_no, card_no, agree {i} (by simp), card]
      exact (partition U i).symm.trans ((congrArg₂ (· + ·) posEq negEq).trans (partition V i))
    · have fixed (i : ι) : ¬ (0 < reading U {i} ∧ reading U {i} < U.card) :=
        fun h => split ⟨i, h⟩
      let w : ι → Bool := fun i => decide (0 < reading U {i})
      have hu : U = Multiset.replicate U.card w :=
        Multiset.eq_replicate_of_mem fun u h => funext fun i => fixed_bit (fixed i) u h
      refine hu.trans (Multiset.eq_replicate.mpr ⟨card.symm, ?_⟩).symm
      intro v hv
      funext i
      have e := agree {i} (by simp)
      change v i = decide (0 < reading U {i})
      rw [e]
      apply fixed_bit _ v hv
      rw [← e, ← card]
      exact fixed i

/-- Restriction keeps multiplicities, including when previously
different words agree on the chosen coordinates. -/
def project (U : Multiset (ι → Bool)) (S : Finset ι) : Multiset (S → Bool) :=
  U.map fun w (i : S) => w i

private theorem reading_project [DecidableEq ι] (U : Multiset (ι → Bool)) (S : Finset ι)
    (T : Finset S) :
    reading (project U S) T = reading U (T.image Subtype.val) := by
  unfold reading project
  rw [Multiset.filter_map, Multiset.card_map]
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro w _
  simp

/-- On any finite window, counts up to degree k determine the full
multiset of restrictions, even on windows larger than k. -/
theorem project_unique {k : ℕ} {U V : Multiset (ι → Bool)} {S : Finset ι}
    (size : U.card ≤ k)
    (agree : ∀ T ⊆ S, T.card ≤ k → reading U T = reading V T) :
    project U S = project V S := by
  classical
  apply unique (k := k) (by simpa [project] using size)
  intro T hT
  rw [reading_project, reading_project]
  exact agree _ (Finset.image_subset_iff.mpr fun i _ => i.property)
    (Finset.card_image_le.trans hT)

private theorem top_reading {U V : Multiset (ι → Bool)} {S : Finset ι}
    (same : project U S = project V S) : reading U S = reading V S := by
  classical
  have attach : S.attach.image Subtype.val = S := by
    ext i
    simp
  have e := congrArg (fun W => reading W S.attach) same
  simpa only [reading_project, attach] using e

/-- A multiset fits the specified readings through degree k on S. -/
def Fits (f : Finset ι → ℕ) (k : ℕ) (S : Finset ι) (U : Multiset (ι → Bool)) : Prop :=
  ∀ T ⊆ S, T.card ≤ k → reading U T = f T

private theorem fits_card {f : Finset ι → ℕ} {k : ℕ} {S : Finset ι}
    {U : Multiset (ι → Bool)} (ok : Fits f k S U) : U.card = f ∅ := by
  simpa only [reading_empty] using ok ∅ (Finset.empty_subset _) (by simp)

private theorem fits_yes [DecidableEq ι] {f : Finset ι → ℕ} {k : ℕ}
    {i : ι} {S : Finset ι} {U : Multiset (ι → Bool)}
    (ok : Fits f (k + 1) (insert i S) U) :
    Fits (fun T => f (insert i T)) k S (yes U i) := by
  intro T sub hT
  rw [reading_yes]
  exact ok _ (Finset.insert_subset_insert i sub) ((Finset.card_insert_le i T).trans (by omega))

private theorem fits_no [DecidableEq ι] {f : Finset ι → ℕ} {k : ℕ}
    {i : ι} {S : Finset ι} {U : Multiset (ι → Bool)}
    (ok : Fits f (k + 1) (insert i S) U) :
    Fits (fun T => f T - f (insert i T)) k S (no U i) := by
  intro T sub hT
  rw [reading_no, ok _ (sub.trans (Finset.subset_insert i S)) (by omega),
    ok _ (Finset.insert_subset_insert i sub) ((Finset.card_insert_le i T).trans (by omega))]

private theorem fixed_window {f : Finset ι → ℕ} {k : ℕ} {S : Finset ι}
    {U : Multiset (ι → Bool)} (ok : Fits f (k + 1) S U)
    (fixed : ¬ ∃ i : ι, 0 < f {i} ∧ f {i} < f ∅) :
    project U S = project (Multiset.replicate (f ∅) (fun i => decide (0 < f {i}))) S := by
  unfold project
  rw [Multiset.map_replicate]
  apply Multiset.eq_replicate.mpr
  refine ⟨by rw [Multiset.card_map, fits_card ok], ?_⟩
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hw
  funext i
  have e := ok {i.val} (Finset.singleton_subset_iff.mpr i.property) (by simp)
  change v i.val = decide (0 < f {i.val})
  rw [← e]
  apply fixed_bit _ v hv
  rw [e, fits_card ok]
  exact fun h => fixed ⟨i.val, h⟩

private theorem same_reading {f : Finset ι → ℕ} {k : ℕ} {S : Finset ι}
    {U V : Multiset (ι → Bool)} (size : f ∅ ≤ k)
    (ok : Fits f k S U) (allS : ∀ T : Finset ι, T.card ≤ k → reading V T = f T) :
    reading V S = reading U S := by
  apply top_reading
  have card : V.card = f ∅ := by simpa only [reading_empty] using allS ∅ (by simp)
  apply project_unique (card.le.trans size)
  intro T sub hT
  exact (allS T hT).trans (ok T sub hT).symm

/-- Degree k readings on all windows of size at most k + 1 glue to a
single multiset. At degree zero or one, windows of size k suffice.
At a splitting coordinate one lower degree on each fibre suffices
to compare it to the corresponding part of a local witness. -/
theorem glue_small {k : ℕ} {f : Finset ι → ℕ} (size : f ∅ ≤ k)
    (loc : ∀ S : Finset ι, S.card ≤ (if k ≤ 1 then k else k + 1) →
      ∃ U, Fits f k S U) :
    ∃ W, ∀ S : Finset ι, S.card ≤ k → reading W S = f S := by
  classical
  induction k generalizing f with
  | zero =>
    obtain ⟨U, hU⟩ := loc ∅ (by simp)
    refine ⟨U, fun S hs => ?_⟩
    obtain rfl := Finset.card_eq_zero.mp (by omega : S.card = 0)
    exact hU ∅ (Finset.empty_subset _) hs
  | succ k ih =>
    by_cases split : ∃ i : ι, 0 < f {i} ∧ f {i} < f ∅
    · obtain ⟨i, pos, lt⟩ := split
      let g : Finset ι → ℕ := fun S => f (insert i S)
      let h : Finset ι → ℕ := fun S => f S - f (insert i S)
      have gs : g ∅ ≤ k := by
        change f {i} ≤ k
        omega
      have hs : h ∅ ≤ k := by
        change f ∅ - f {i} ≤ k
        omega
      -- A genuine split forces at least two words. We can afford one
      -- extra coordinate for the splitting bit.
      have extend (S : Finset ι) (hS : S.card ≤ k + 1) :
          ∃ U, Fits f (k + 1) (insert i S) U := by
        apply loc
        have := Finset.card_insert_le i S
        split <;> omega
      obtain ⟨Y, hy⟩ := ih gs (by
        intro S hS
        obtain ⟨U, ok⟩ := extend S (by split at hS <;> omega)
        exact ⟨yes U i, fits_yes ok⟩)
      obtain ⟨N, hn⟩ := ih hs (by
        intro S hS
        obtain ⟨U, ok⟩ := extend S (by split at hS <;> omega)
        exact ⟨no U i, fits_no ok⟩)
      -- The two reconstructed fibres agree with the restrictions of
      -- one local witness, even on a top-degree set.
      refine ⟨Y + N, fun S hS => ?_⟩
      obtain ⟨U, ok⟩ := extend S hS
      rw [reading_add, same_reading gs (fits_yes ok) hy,
        same_reading hs (fits_no ok) hn, ← reading_add, partition]
      exact ok _ (Finset.subset_insert i S) hS
    · refine ⟨Multiset.replicate (f ∅) (fun i => decide (0 < f {i})), ?_⟩
      intro S hS
      obtain ⟨U, ok⟩ := loc S (by split <;> omega)
      exact (top_reading (fixed_window ok split).symm).trans (ok _ (Finset.Subset.refl _) hS)

/-- For n ≥ k it suffices to solve every window of at most n + k − 1
coordinates using only the readings of degree at most k. The resulting
global multiset agrees, with multiplicity, with every local solution
on its entire window, in particular on all windows of size at most n. -/
theorem glue {k n : ℕ} {f : Finset ι → ℕ} (kn : k ≤ n) (size : f ∅ ≤ k)
    (loc : ∀ S : Finset ι, S.card ≤ n + k - 1 → ∃ U, Fits f k S U) :
    ∃ W, W.card = f ∅ ∧
      (∀ T : Finset ι, T.card ≤ k → reading W T = f T) ∧
      ∀ S : Finset ι, ∀ U, Fits f k S U → project W S = project U S := by
  obtain ⟨W, good⟩ := glue_small size (fun S hs => loc S (by split at hs <;> omega))
  have card : W.card = f ∅ := by simpa only [reading_empty] using good ∅ (by simp)
  refine ⟨W, card, good, ?_⟩
  intro S U ok
  apply project_unique (card.le.trans size)
  intro T sub hT
  exact (good T hT).trans (ok T sub hT).symm

end GrekosBinary
