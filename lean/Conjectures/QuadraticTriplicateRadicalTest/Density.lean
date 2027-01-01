import Conjectures.QuadraticTriplicate.Radicals
import Mathlib.Algebra.Order.Field.Basic

/-!
# The pair density bound

The density form of `neighbour_bound` stated in `results/quadratic-triplicate-functions/README.md`:
if one of the two conjectured properties fails, the proportion of compatible pairs among the
ordered pairs of distinct nonzero fibres is at most `(19Q/192 - 1) / ((Q - 1)/3 - 1)`.
-/

set_option linter.unusedSectionVars false

namespace QuadraticTriplicateRadicalTest

open Finset Conjectures.QuadraticTriplicate

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

/-- The fibre of `F` over `t`. -/
def fib (F : V → W) (t : W) : Finset V := univ.filter fun y => F y = t

open Classical in
/-- The ordered pairs of distinct nonzero values whose fibres are compatible. -/
noncomputable def compatPairs (F : V → W) : Finset (W × W) :=
  (T F ×ˢ T F).filter fun p => p.1 ≠ p.2 ∧ FibresCompat F (fib F p.1) (fib F p.2)

namespace RadTest

variable {F : V → W} {m : ℕ} (hF : Triplicate F m)
include hF

/-- The fibre of `F (u 0)` is enumerated by `u`. -/
lemma mem_fib_iff {u : ZMod 3 → V} (hu : IsFibre F u) (y : V) :
    y ∈ fib F (F (u 0)) ↔ ∃ i, y = u i := by
  simp only [fib, mem_filter, mem_univ, true_and]
  constructor
  · intro hy; exact hF.exists_of_isFibre hu hy
  · rintro ⟨i, rfl⟩; exact hu.2.2 i 0

/-- A value whose fibre is compatible with that of `u` is a neighbour of `u`. -/
lemma mem_nbrs_of_compat {t : W} {u : ZMod 3 → V} (hu : IsFibre F u) (ht : t ∈ T F)
    (hne : F (u 0) ≠ t) (hc : FibresCompat F (fib F (F (u 0))) (fib F t)) : t ∈ nbrs F u := by
  classical
  obtain ⟨u', x', hu', hx', hcomp, hA, hB⟩ := hc
  have hrange : ∀ y, (∃ i, y = u' i) ↔ ∃ i, y = u i := fun y => by
    rw [← hA, mem_fib_iff hF hu]
  obtain ⟨x'', hx'', hc'', hr''⟩ := compat_reindex hu' hx' hrange hcomp
  have hx0 : F (x'' 0) = t := by
    have : x'' 0 ∈ fib F t := (hB _).2 ((hr'' _).1 ⟨0, rfl⟩)
    simpa [fib] using this
  simp only [nbrs, mem_filter]
  exact ⟨ht, fun h => hne h.symm, x'', hx'', hx0, hc''⟩

/-- The values compatible with a fixed value are neighbours of any enumeration of its fibre. -/
lemma slice_subset_nbrs {s : W} {u : ZMod 3 → V} (hu : IsFibre F u) (hus : F (u 0) = s) :
    ((compatPairs F).filter fun p => p.1 = s).image Prod.snd ⊆ nbrs F u := by
  classical
  intro t ht
  obtain ⟨⟨s', t'⟩, hp, rfl⟩ := mem_image.1 ht
  simp only [compatPairs, mem_filter, mem_product] at hp
  obtain ⟨⟨⟨-, ht'⟩, hne, hc⟩, rfl⟩ := hp
  subst hus
  exact mem_nbrs_of_compat hF hu ht' hne hc

/-- If both conjectured properties hold, every other value is a neighbour of each fibre. -/
theorem card_nbrs_of_both (hboth : Triplicate.BothProperties F) {u : ZMod 3 → V}
    (hu : IsFibre F u) : (T F).card ≤ (nbrs F u).card + 1 := by
  have hsub : (T F).erase (F (u 0)) ⊆ nbrs F u := by
    intro t ht
    obtain ⟨hne, ht⟩ := mem_erase.1 ht
    obtain ⟨x, hx, hxt⟩ := hF.exists_isFibre ht
    have hA : IsFibreSet F (fib F (F (u 0))) := ⟨u, hu, mem_fib_iff hF hu⟩
    have hB : IsFibreSet F (fib F t) := ⟨x, hx, fun y => by rw [← hxt]; exact mem_fib_iff hF hx y⟩
    have hAB : fib F (F (u 0)) ≠ fib F t := by
      intro h
      have : u 0 ∈ fib F t := by rw [← h]; exact (mem_fib_iff hF hu _).2 ⟨0, rfl⟩
      simp only [fib, mem_filter, mem_univ, true_and] at this
      exact hne this.symm
    exact mem_nbrs_of_compat hF hu ht (Ne.symm hne) (hboth.2 _ _ hA hB hAB)
  have h1 := card_le_card hsub
  rw [card_erase_of_mem (hF.map_mem_T (hu.2.1 0))] at h1
  omega

/-- **Pair density bound, counting form.** If one of the two conjectured properties fails,
`192 · #compatible ordered pairs ≤ |T| (19 Q - 192)`. -/
theorem compatPairs_le (hm : 3 ≤ m) (hbad : ¬ Triplicate.BothProperties F) :
    192 * (compatPairs F).card ≤ (T F).card * (19 * 4 ^ m - 192) := by
  classical
  have hsum := card_eq_sum_card_fiberwise (s := compatPairs F) (t := T F) (f := Prod.fst)
    (fun p hp => by
      simp only [compatPairs, coe_filter, mem_product, Set.mem_ofPred_eq] at hp
      exact hp.1.1)
  have hslice : ∀ s ∈ T F, 192 * ((compatPairs F).filter fun p => p.1 = s).card
      ≤ 19 * 4 ^ m - 192 := by
    intro s hs
    obtain ⟨u, hu, hus⟩ := hF.exists_isFibre hs
    have h1 : ((compatPairs F).filter fun p => p.1 = s).card
        = (((compatPairs F).filter fun p => p.1 = s).image Prod.snd).card := by
      symm
      apply card_image_of_injOn
      intro p hp q hq h
      simp only [coe_filter, Set.mem_ofPred_eq] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) h
    have h2 := card_le_card (slice_subset_nbrs hF hu hus)
    have h3 := neighbour_bound hF hm hbad hu
    omega
  rw [hsum, mul_sum]
  calc ∑ s ∈ T F, 192 * ((compatPairs F).filter fun p => p.1 = s).card
      ≤ ∑ s ∈ T F, (19 * 4 ^ m - 192) := sum_le_sum hslice
    _ = (T F).card * (19 * 4 ^ m - 192) := by rw [sum_const, smul_eq_mul]

/-- **Pair density bound** (README): if one of the two conjectured properties fails, the
proportion of compatible pairs among the ordered pairs of distinct nonzero fibres is at most
`(19 Q / 192 - 1) / ((Q - 1) / 3 - 1)`. -/
theorem pair_density (hm : 3 ≤ m) (hbad : ¬ Triplicate.BothProperties F) :
    ((compatPairs F).card : ℚ) / ((T F).card * ((T F).card - 1))
      ≤ (19 * 4 ^ m / 192 - 1) / ((4 ^ m - 1) / 3 - 1) := by
  have h1 := compatPairs_le hF hm hbad
  have hT := hF.card_T
  have h64 : 64 ≤ 4 ^ m := by
    calc 64 = 4 ^ 3 := by norm_num
      _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hTq : ((T F).card : ℚ) = (4 ^ m - 1) / 3 := by
    have : (3 * (T F).card + 1 : ℚ) = 4 ^ m := by exact_mod_cast hT
    linarith
  have hT2 : (2 : ℚ) ≤ (T F).card := by
    have : 21 ≤ (T F).card := by omega
    exact_mod_cast this.trans' (by norm_num)
  have h1' : 192 * ((compatPairs F).card : ℚ) ≤ (T F).card * (19 * 4 ^ m - 192) := by
    have h192 : 192 ≤ 19 * 4 ^ m := by omega
    have : ((192 * (compatPairs F).card : ℕ) : ℚ) ≤ (((T F).card * (19 * 4 ^ m - 192) : ℕ) : ℚ) :=
      by exact_mod_cast h1
    push_cast [Nat.cast_sub h192] at this
    linarith
  rw [← hTq]
  have hpos1 : (0 : ℚ) < (T F).card - 1 := by linarith
  have hpos2 : (0 : ℚ) < (T F).card * ((T F).card - 1) := by positivity
  rw [div_le_div_iff₀ hpos2 hpos1]
  have : ((compatPairs F).card : ℚ) * ((T F).card - 1)
      ≤ (19 * 4 ^ m / 192 - 1) * ((T F).card * ((T F).card - 1)) := by
    have e : (19 * 4 ^ m / 192 - 1 : ℚ) * (((T F).card : ℚ) * ((T F).card - 1))
        = (((T F).card : ℚ) * (19 * 4 ^ m - 192) / 192) * ((T F).card - 1) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) hpos1.le
  exact this

end RadTest

end QuadraticTriplicateRadicalTest
