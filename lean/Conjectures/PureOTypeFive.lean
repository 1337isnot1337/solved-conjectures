import Conjectures.PureOTypeFive.MonomialAlgebra
import Conjectures.PureOTypeFive.Weiss
import Mathlib.Order.Bounds.Defs

/-!
# Pure O-sequences of type five in three variables

A pure O-sequence of type `t` counts, degree by degree, the members of a finite order ideal of
monomials with exactly `t` maximal members, all of the same degree. Boij, Migliore, Miró-Roig, Nagel
and Zanello ask in Question 9.1(b) whether the largest type that forces unimodality in codimension
three is the same for pure O-sequences and for all Artinian level algebras.

* `type_five_unimodal` (in `PureOTypeFive.Sequence`): every pure O-sequence of type five in at most
  three variables is unimodal. `type_le_five_unimodal` includes the smaller types.
* `not_levelForces`: over every infinite field and for every `t ≥ 5` some level algebra of
  codimension three and type `t` has a non-unimodal Hilbert function.
* `question_9_1_b` and `question_9_1_b_initial`: no number is the largest type for both classes,
  whether "largest type" refers to the types that force unimodality or to the initial range of types
  that do. This is Corollary 2.
* `outsideIdeal_isLevelAlgebra` (in `PureOTypeFive.MonomialAlgebra`): pure O-sequences are Hilbert
  functions of level algebras.

The inequality that the written proof quotes from the theorem on level Hilbert functions is proved
here for order ideals of monomials (`fall_rise_bound`), and Weiss's algebras are constructed
(`exists_level`). No published theorem is assumed.
-/

namespace PureOTypeFive

open MvPolynomial ZanelloLevelInterval

/-- **Theorem 1** for all types up to five. -/
theorem type_le_five_unimodal {n t : ℕ} (hn : n ≤ 3) (ht : t ≤ 5) {h : ℕ → ℕ}
    (hh : IsPureOSequence n t h) : Unimodal h := by
  obtain ⟨Γ, e, h1, h2⟩ := hh
  rw [funext h2]
  exact count_unimodal hn h1 ht

/-- Type `t` forces unimodality for pure O-sequences of codimension three. -/
def PureForces (t : ℕ) : Prop :=
  ∀ h : ℕ → ℕ, IsPureOSequence 3 t h → h 1 = 3 → Unimodal h

/-- Type `t` forces unimodality for Hilbert functions of level algebras of codimension three over
`K`. -/
def LevelForces (K : Type*) [Field K] (t : ℕ) : Prop :=
  ∀ (I : Ideal (MvPolynomial (Fin 3) K)) (e : ℕ), IsLevelAlgebra I e → hilbertFunction I 1 = 3 →
    hilbertFunction I e = t → Unimodal (hilbertFunction I)

theorem pureForces_of_le {t : ℕ} (ht : t ≤ 5) : PureForces t :=
  fun _ hh _ => type_le_five_unimodal le_rfl ht hh

/-- No type `t ≥ 5` forces unimodality for level algebras of codimension three. -/
theorem not_levelForces (K : Type*) [Field K] [Infinite K] {t : ℕ} (ht : 5 ≤ t) :
    ¬ LevelForces K t := by
  intro hK
  obtain ⟨I, e, h1, h2, h3, a, h4, h5⟩ := exists_level (K := K) ht
  exact absurd ((hK I e h1 h2 h3).le_of_lt (Nat.le_succ a) (by omega : a + 1 ≤ a + 3) h4)
    (not_le.2 h5)

/-- A type that forces unimodality for level algebras forces it for pure O-sequences. -/
theorem LevelForces.pureForces {K : Type*} [Field K] {t : ℕ} (hK : LevelForces K t) :
    PureForces t := by
  rintro h ⟨Γ, e, h1, h2⟩ h3
  have hne : Γ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [h2] at h3
    simp [count] at h3
  obtain ⟨h4, h5⟩ := outsideIdeal_isLevelAlgebra (K := K) h1 hne
  have h6 : hilbertFunction (outsideIdeal K Γ) = h := funext fun l => by rw [h5, h2]
  rw [← h6]
  exact hK _ e h4 (by rw [h6, h3]) (by rw [h5, count_top h1])

/-- **Corollary 2.** The answer to Question 9.1(b) is no: over an infinite field no number is both
the largest type that forces unimodality for pure O-sequences of codimension three and the largest
type that forces it for level algebras of codimension three. -/
theorem question_9_1_b (K : Type*) [Field K] [Infinite K] :
    ¬ ∃ t, IsGreatest {t | PureForces t} t ∧ IsGreatest {t | LevelForces K t} t := by
  rintro ⟨t, h1, h2⟩
  exact not_levelForces K (h1.2 (pureForces_of_le le_rfl)) h2.1

/-- Corollary 2 for the reading in which the largest type is the end of the initial range of types
that force unimodality. -/
theorem question_9_1_b_initial (K : Type*) [Field K] [Infinite K] :
    ¬ ∃ t, IsGreatest {t | ∀ u ≤ t, PureForces u} t ∧
      IsGreatest {t | ∀ u ≤ t, LevelForces K u} t := by
  rintro ⟨t, h1, h2⟩
  exact not_levelForces K (h1.2 fun u hu => pureForces_of_le hu) (h2.1 t le_rfl)

/-- For level algebras a largest type that forces unimodality exists and is at most four, while type
five forces unimodality for pure O-sequences. (Type zero forces it vacuously.) -/
theorem exists_greatest_levelForces (K : Type*) [Field K] [Infinite K] :
    ∃ t ≤ 4, IsGreatest {t | LevelForces K t} t ∧ PureForces 5 := by
  classical
  have h0 : LevelForces K 0 := by
    intro I e h1 _ h3
    have := h1.artinian
    exact absurd (Submodule.finrank_eq_zero.1 h3) h1.top_ne_bot
  have hle : ∀ t, LevelForces K t → t ≤ 4 := fun t ht => by
    by_contra h
    exact not_levelForces K (by omega) ht
  exact ⟨Nat.findGreatest (LevelForces K) 4, Nat.findGreatest_le 4,
    ⟨Nat.findGreatest_spec (P := LevelForces K) (Nat.zero_le 4) h0,
      fun t ht => Nat.le_findGreatest (hle t ht) ht⟩, pureForces_of_le le_rfl⟩

/-- The divisors of `x²`, `y²`, `z²`, `xy` and `xz`. -/
def exampleIdeal : Finset (Fin 3 → ℕ) :=
  {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![2, 0, 0], ![0, 2, 0], ![0, 0, 2],
    ![1, 1, 0], ![1, 0, 1]}

/-- Type five occurs in codimension three, so `PureForces 5` is not vacuous. -/
theorem exists_type_five : ∃ h : ℕ → ℕ, IsPureOSequence 3 5 h ∧ h 1 = 3 := by
  have key : ∀ v ∈ exampleIdeal, ∑ i, v i ≠ 2 → ∃ w ∈ exampleIdeal, v ≤ w ∧ ¬ w ≤ v := by decide
  have hdeg : ∀ v, Maximal (· ∈ exampleIdeal) v → ∑ i, v i = 2 := fun v hv => by
    by_contra h
    obtain ⟨w, h1, h2, h3⟩ := key v hv.1 h
    exact h3 (hv.2 h1 h2)
  have htop : ∀ v ∈ exampleIdeal, ∑ i, v i = 2 → ∀ w ∈ exampleIdeal, v ≤ w → w ≤ v := by decide
  refine ⟨count exampleIdeal, ⟨exampleIdeal, 2, ⟨?_, hdeg, ?_⟩, fun _ => rfl⟩, by decide⟩
  · intro v u huv hv
    have hb : ∀ v ∈ exampleIdeal, ∀ a ≤ v 0, ∀ b ≤ v 1, ∀ c ≤ v 2, ![a, b, c] ∈ exampleIdeal := by
      decide
    have := hb v hv _ (huv 0) _ (huv 1) _ (huv 2)
    have hu : ![u 0, u 1, u 2] = u := by
      ext i
      fin_cases i <;> rfl
    rwa [hu] at this
  · have : {v | Maximal (· ∈ exampleIdeal) v} =
        ((exampleIdeal.filter fun v => ∑ i, v i = 2 : Finset _) : Set (Fin 3 → ℕ)) := by
      ext v
      simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨fun hv => ⟨hv.1, hdeg v hv⟩, fun hv => ⟨hv.1, fun w hw => htop v hv.1 hv.2 w hw⟩⟩
    rw [this, Set.ncard_coe_finset]
    decide

end PureOTypeFive
