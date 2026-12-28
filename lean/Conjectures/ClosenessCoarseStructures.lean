import Conjectures.ClosenessCoarseStructures.Cuts
import Conjectures.ClosenessCoarseStructures.Cellular

/-!
# Coarse structures that are not determined by closeness

T. Banakh and I. Protasov ask for finitary coarse structures on `ω` with the same pairs of close
sets whether the two structures are equal (Problem 2.11 of *Set-Theoretical Problems in
Asymptology*) and whether one is metrizable if the other one is (Problem 2.14). Both answers are no.
The usual metric structure on `ℕ` has the same close pairs as `2 ^ 𝔠` smaller finitary coarse
structures, and none of these is metrizable.

I. Protasov asks whether a finitary coarse structure with a countable base that is not cellular can
have the same close pairs as a cellular structure contained in it. It cannot.

* `ClosenessCoarseStructures.Basic`: definitions; metrizable means countable base.
* `ClosenessCoarseStructures.Cuts`: the structures `𝓔_p` for ultrafilters `p` on `ℕ`.
* `ClosenessCoarseStructures.Cellular`: the theorem on cellular structures.
-/

open Set Filter Cardinal

namespace ClosenessCoarseStructures

open CoarseStructure

/-- **Lemma 3.** There is a nonprincipal ultrafilter `p` on `ℕ` such that for every `Z ∈ p` and
every `m` there are `i, j > m` with `Z - i ∈ p` and `Z + j ∈ p`. -/
theorem exists_nonprincipal_returning :
    ∃ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ cofinite ∧ Returning p := by
  obtain ⟨p, hp, hR⟩ := exists_returning_le (q := hyperfilter ℕ) hyperfilter_le_cofinite
  exact ⟨p, hp.trans (coreFilter_le_cofinite hyperfilter_le_cofinite), hR⟩

/-- **Theorem 1.** There is a finitary coarse structure on `ℕ` that is strictly smaller than the
coarse structure of the usual metric, has the same close pairs and is not metrizable. -/
theorem exists_nonmetrizable_deltaEquiv_usual :
    ∃ 𝓔 : CoarseStructure ℕ, 𝓔.entourages ⊂ usual.entourages ∧ 𝓔.IsFinitary ∧
      𝓔.DeltaEquiv usual ∧ ¬ 𝓔.IsMetrizable := by
  obtain ⟨p, hp, hR⟩ := exists_nonprincipal_returning
  exact ⟨cutStructure p hp, cutStructure_ssubset, cutStructure_finitary,
    cutStructure_deltaEquiv hR, cutStructure_not_isMetrizable⟩

/-- The answer to Problem 2.14 is no: a finitary coarse structure on `ℕ` with the same close pairs
as a metrizable finitary one need not be metrizable. -/
theorem problem_2_14 : ¬ ∀ 𝓔 𝓔' : CoarseStructure ℕ, 𝓔.IsFinitary → 𝓔'.IsFinitary →
    𝓔.DeltaEquiv 𝓔' → 𝓔'.IsMetrizable → 𝓔.IsMetrizable := by
  intro h
  obtain ⟨𝓔, -, h1, h2, h3⟩ := exists_nonmetrizable_deltaEquiv_usual
  exact h3 (h 𝓔 usual h1 usual_finitary h2 usual_isMetrizable)

/-- The answer to Problem 2.11 is no: two finitary coarse structures on `ℕ` with the same close
pairs need not be equal. -/
theorem problem_2_11 : ¬ ∀ 𝓔 𝓔' : CoarseStructure ℕ, 𝓔.IsFinitary → 𝓔'.IsFinitary →
    𝓔.DeltaEquiv 𝓔' → 𝓔 = 𝓔' := by
  intro h
  obtain ⟨𝓔, -, h1, h2, h3⟩ := exists_nonmetrizable_deltaEquiv_usual
  exact h3 (h 𝓔 usual h1 usual_finitary h2 ▸ usual_isMetrizable)

/-- The answer to Question 1 of Protasov and Protasova is no: a metrizable coarse structure is in
general not determined by its close pairs, not even on `ℕ`. -/
theorem metrizable_not_deltaRigid : ¬ ∀ 𝓔' : CoarseStructure ℕ, 𝓔'.IsMetrizable →
    ∀ 𝓔 : CoarseStructure ℕ, 𝓔.DeltaEquiv 𝓔' → 𝓔 = 𝓔' := by
  intro h
  obtain ⟨𝓔, -, -, h2, h3⟩ := exists_nonmetrizable_deltaEquiv_usual
  exact h3 (h usual usual_isMetrizable 𝓔 h2 ▸ usual_isMetrizable)

/-- Remark 1: there are exactly `2 ^ 𝔠` finitary coarse structures on `ℕ` with the same close pairs
as the usual one. By `mk_smaller` this is also the number of those that are smaller than the usual
one and not metrizable. -/
theorem mk_finitary_deltaEquiv_usual :
    #{𝓔 : CoarseStructure ℕ | 𝓔.IsFinitary ∧ 𝓔.DeltaEquiv usual} = 2 ^ 𝔠 := by
  refine le_antisymm ((mk_set_le _).trans mk_coarseStructure_le) ?_
  rw [← mk_smaller]
  exact mk_le_mk_of_subset fun 𝓔 h => ⟨h.2.1, h.2.2.1⟩

/-- Remark 2: for some nonprincipal ultrafilter `p` the structure `𝓔_p` does not have the same close
pairs as the usual one. -/
theorem exists_nonprincipal_not_deltaEquiv : ∃ (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ cofinite),
    ¬ (cutStructure p hp).DeltaEquiv usual := by
  let c : ℕ → ℕ := fun n => (n + 1) ^ 2
  have hgap : ∀ n, c (n + 1) = c n + (2 * n + 3) := fun n => by simp only [c]; ring
  have hc : StrictMono c := strictMono_nat_of_lt_succ fun n => by rw [hgap]; omega
  have hp : ((hyperfilter ℕ).map c : Filter ℕ) ≤ cofinite :=
    (hc.injective.tendsto_cofinite).mono_left hyperfilter_le_cofinite
  have h := not_close_of_sparse (p := (hyperfilter ℕ).map c) (hp := hp) (c := c) (by simp [c]) hc
    (tendsto_atTop_mono (fun n => by rw [hgap, id]; omega) tendsto_id)
    (Ultrafilter.mem_map.2 (mem_of_superset univ_mem fun n _ => ⟨n, rfl⟩))
  exact ⟨_, hp, fun hd => h.2 ((hd _ _).2 h.1)⟩

/-- The answer to the question in *Finitary approximations of coarse structures* is no: on no set is
there a finitary coarse structure with a countable base that is not cellular and has the same close
pairs as a cellular coarse structure contained in it. This is `isCellular_of_deltaEquiv`. -/
theorem no_noncellular_example (X : Type*) : ¬ ∃ 𝓔 𝓔₀ : CoarseStructure X, 𝓔.IsFinitary ∧
    𝓔.HasCountableBase ∧ ¬ 𝓔.IsCellular ∧ 𝓔₀.entourages ⊆ 𝓔.entourages ∧ 𝓔₀.IsCellular ∧
    𝓔₀.DeltaEquiv 𝓔 :=
  fun ⟨_, _, h1, h2, h3, h4, h5, h6⟩ => h3 (isCellular_of_deltaEquiv h1 h2 h4 h5 h6)

/-! ### Remark 3: a metrizable structure is the largest one with its close pairs -/

/-- Remark 3, first part (Theorem 6 of Protasov and Protasova): a metrizable coarse structure
contains every coarse structure with the same close pairs. -/
theorem subset_of_deltaEquiv_of_isMetrizable {X : Type*} {𝓔 𝓔' : CoarseStructure X}
    (h' : 𝓔'.IsMetrizable) (hδ : 𝓔.DeltaEquiv 𝓔') : 𝓔.entourages ⊆ 𝓔'.entourages := by
  classical
  obtain ⟨m, rfl⟩ := h'
  intro E hE
  by_contra hnot
  have hE0 := 𝓔.refl_mem E hE
  -- pairs of `E` at arbitrarily large distance
  have hfar : ∀ r : ℝ, ∃ x y, (x, y) ∈ E ∧ r < dist x y := by
    intro r
    by_contra! h
    exact hnot ⟨hE0, r, h⟩
  -- a family of pairs of `E` whose two projections are close in the metric structure
  have hclose : ∀ S ⊆ E, ∃ r : ℝ, ∀ e ∈ S, ∃ e' ∈ S, dist e.1 e'.2 ≤ r := by
    intro S hS
    obtain ⟨G, ⟨-, r, hr⟩, h1, -⟩ := (hδ (Prod.fst '' S) (Prod.snd '' S)).1
      ⟨E.inv ∪ E, union_mem (𝓔.inv_mem E hE) hE, by
        rintro _ ⟨e, he, rfl⟩
        exact ⟨e.2, ⟨e, he, rfl⟩, Or.inl (hS he)⟩, by
        rintro _ ⟨e, he, rfl⟩
        exact ⟨e.1, ⟨e, he, rfl⟩, Or.inr (hS he)⟩⟩
    refine ⟨r, fun e he => ?_⟩
    obtain ⟨_, ⟨e', he', rfl⟩, h⟩ := h1 ⟨e, he, rfl⟩
    exact ⟨e', he', by rw [dist_comm]; exact hr _ _ h⟩
  have hclose' : ∀ S ⊆ E, ∃ r : ℝ, ∀ e ∈ S, ∃ e' ∈ S, dist e.2 e'.1 ≤ r := by
    intro S hS
    obtain ⟨G, ⟨-, r, hr⟩, -, h1⟩ := (hδ (Prod.fst '' S) (Prod.snd '' S)).1
      ⟨E.inv ∪ E, union_mem (𝓔.inv_mem E hE) hE, by
        rintro _ ⟨e, he, rfl⟩
        exact ⟨e.2, ⟨e, he, rfl⟩, Or.inl (hS he)⟩, by
        rintro _ ⟨e, he, rfl⟩
        exact ⟨e.1, ⟨e, he, rfl⟩, Or.inr (hS he)⟩⟩
    refine ⟨r, fun e he => ?_⟩
    obtain ⟨_, ⟨e', he', rfl⟩, h⟩ := h1 ⟨e, he, rfl⟩
    exact ⟨e', he', by rw [dist_comm]; exact hr _ _ h⟩
  obtain ⟨x₀, -, -, -⟩ := hfar 0
  -- far pairs cannot keep one end in a ball
  have hb1 : ∀ R : ℝ, ∃ r : ℝ, ∀ x y, (x, y) ∈ E → dist x x₀ ≤ R → dist x y ≤ r := by
    intro R
    obtain ⟨r, hr⟩ := hclose' {e | e ∈ E ∧ dist e.1 x₀ ≤ R} fun e he => he.1
    refine ⟨r + R + R, fun x y hxy hx => ?_⟩
    obtain ⟨e', ⟨-, h2⟩, h3⟩ := hr (x, y) ⟨hxy, hx⟩
    simp only at h3
    linarith [dist_triangle4 y e'.1 x₀ x, dist_comm x y, dist_comm x x₀]
  have hb2 : ∀ R : ℝ, ∃ r : ℝ, ∀ x y, (x, y) ∈ E → dist y x₀ ≤ R → dist x y ≤ r := by
    intro R
    obtain ⟨r, hr⟩ := hclose {e | e ∈ E ∧ dist e.2 x₀ ≤ R} fun e he => he.1
    refine ⟨r + R + R, fun x y hxy hy => ?_⟩
    obtain ⟨e', ⟨-, h2⟩, h3⟩ := hr (x, y) ⟨hxy, hy⟩
    simp only at h3
    linarith [dist_triangle4 x e'.2 x₀ y, dist_comm y x₀]
  -- a far pair with both ends outside a given ball
  have hstep : ∀ R : ℝ, ∃ e ∈ E, R < dist e.1 e.2 ∧ R < dist e.1 x₀ ∧ R < dist e.2 x₀ := by
    intro R
    obtain ⟨r₁, h1⟩ := hb1 R
    obtain ⟨r₂, h2⟩ := hb2 R
    obtain ⟨x, y, hxy, h⟩ := hfar (max R (max r₁ r₂))
    rw [max_lt_iff, max_lt_iff] at h
    exact ⟨(x, y), hxy, h.1, not_le.1 fun hx => (h1 x y hxy hx).not_gt h.2.1,
      not_le.1 fun hy => (h2 x y hxy hy).not_gt h.2.2⟩
  choose f hfE hf using hstep
  let size : X × X → ℝ := fun e => max (dist e.1 x₀) (dist e.2 x₀)
  let g : ℕ → X × X := fun n => Nat.rec (f 0) (fun n e => f (size e + n + 1)) n
  have hgs : ∀ n, g (n + 1) = f (size (g n) + n + 1) := fun n => rfl
  have hgE : ∀ n, g n ∈ E := fun n => by cases n <;> exact hfE _
  have hs0 : ∀ e, 0 ≤ size e := fun e => dist_nonneg.trans (le_max_left _ _)
  have hgap : ∀ n, size (g n) + n + 1 < dist (g (n + 1)).1 (g (n + 1)).2 ∧
      size (g n) + n + 1 < dist (g (n + 1)).1 x₀ ∧ size (g n) + n + 1 < dist (g (n + 1)).2 x₀ :=
    fun n => by rw [hgs]; exact hf _
  have hmono : Monotone fun n => size (g n) := monotone_nat_of_le_succ fun n => by
    have h1 := (hgap n).2.1
    have h2 : dist (g (n + 1)).1 x₀ ≤ size (g (n + 1)) := le_max_left _ _
    have h3 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  -- the first point of a late pair is far from the second points of all pairs
  obtain ⟨r, hr⟩ := hclose (range g) (by rintro _ ⟨n, rfl⟩; exact hgE n)
  obtain ⟨N, hN⟩ := exists_nat_ge r
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hr _ ⟨N + 1, rfl⟩
  have hgN := hgap N
  have hN0 := hs0 (g N)
  rcases lt_trichotomy k (N + 1) with h | rfl | h
  · have h1 : size (g k) ≤ size (g N) := hmono (Nat.le_of_lt_succ h)
    have h2 : dist (g k).2 x₀ ≤ size (g k) := le_max_right _ _
    linarith [dist_triangle (g (N + 1)).1 (g k).2 x₀]
  · linarith
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 : size (g (N + 1)) ≤ size (g j) := hmono (by omega : N + 1 ≤ j)
    have h2 : dist (g (N + 1)).1 x₀ ≤ size (g (N + 1)) := le_max_left _ _
    have h3 := (hgap j).2.2
    have h4 : (N : ℝ) ≤ j := Nat.cast_le.2 (by omega)
    linarith [dist_triangle_left (g (j + 1)).2 x₀ (g (N + 1)).1]

/-- Remark 3, second part: two metrizable coarse structures with the same close pairs are equal. -/
theorem eq_of_deltaEquiv_of_isMetrizable {X : Type*} {𝓔 𝓔' : CoarseStructure X}
    (h : 𝓔.IsMetrizable) (h' : 𝓔'.IsMetrizable) (hδ : 𝓔.DeltaEquiv 𝓔') : 𝓔 = 𝓔' :=
  CoarseStructure.ext (Subset.antisymm (subset_of_deltaEquiv_of_isMetrizable h' hδ)
    (subset_of_deltaEquiv_of_isMetrizable h fun A B => (hδ A B).symm))

end ClosenessCoarseStructures
