import Conjectures.CillerueloQuasiSidon.TauAvoid

/-!
# The choice of `τ` from the neighbour bound (joins.md, end of "Choosing shifts")

For one pair of principal labels, the inputs of the old stage with level `n ≥ ⌈W/2⌉` are processed
in order of increasing level, and `τ` of an input avoids the closed intervals of radius
`10^{-8} 2^{-m}` about the values of the earlier conflicting inputs at levels `m`. joins.md bounds
the total length by two facts:

* each neighbouring word gives at most one conflicting input (`transition_one_conflict`);
* the number of neighbouring words in each level `I_m` is at most `100 (4^m / 2^W + W)`
  (`exists_shifts`).

`exists_tau_of_word_bound` combines these two facts, stated as hypotheses, with `exists_tau` and
`avoid_budget`.
-/

open Finset

namespace CillerueloQuasiSidon

/-- **Choice of `τ`.** Inputs `0, …, n-1` have words `word j` and levels
`lev j ∈ [⌈W/2⌉, W)`. (In joins.md they are in order of increasing level; this is not assumed
here.) Suppose that for every input `i` the earlier conflicting inputs have
pairwise distinct words (one conflicting input per word), and that for each level `m` they have at
most `100 (4^m / 2^W + W)` distinct words of level `m`. Then there are values `τ i ∈ [1/4, 1/2]`
with `|τ i - τ j| > 10^{-8} 2^{-lev j}` whenever `j < i < n` and `j` conflicts with `i`. -/
theorem exists_tau_of_word_bound (W n : ℕ) (conf : ℕ → ℕ → Prop) [DecidableRel conf]
    (word lev : ℕ → ℕ) (hlev : ∀ j < n, (W + 1) / 2 ≤ lev j ∧ lev j < W)
    (hinj : ∀ i < n, Set.InjOn word ↑((range i).filter (conf i)))
    (hbound : ∀ i < n, ∀ m,
      (((((range i).filter (conf i)).filter fun j => lev j = m).image word).card : ℝ) ≤
        100 * ((4 : ℝ) ^ m / 2 ^ W + W)) :
    ∃ τ : ℕ → ℝ, (∀ i < n, 1 / 4 ≤ τ i ∧ τ i ≤ 1 / 2) ∧
      ∀ i < n, ∀ j < i, conf i j → 1 / 10 ^ 8 * (1 / 2 : ℝ) ^ lev j < |τ i - τ j| := by
  apply exists_tau n conf (fun j => 1 / 10 ^ 8 * (1 / 2 : ℝ) ^ lev j) (fun j => by positivity)
  intro i hi
  set S := (range i).filter (conf i)
  have hmaps : ∀ j ∈ S, lev j ∈ Ico ((W + 1) / 2) W := by
    intro j hj
    have hj' : j < n := (Finset.mem_range.1 (Finset.mem_filter.1 hj).1).trans hi
    exact Finset.mem_Ico.2 (hlev j hj')
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ m ∈ Ico ((W + 1) / 2) W,
      ∑ j ∈ S.filter (fun j => lev j = m), 1 / 10 ^ 8 * (1 / 2 : ℝ) ^ lev j ≤
        1 / 10 ^ 8 * (100 * ((4 : ℝ) ^ m / 2 ^ W + W) * (1 / 2) ^ m) := by
    intro m _
    rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2],
      Finset.sum_const, nsmul_eq_mul]
    have hc : ((S.filter fun j => lev j = m).card : ℝ) =
        (((S.filter fun j => lev j = m).image word).card : ℝ) := by
      rw [Finset.card_image_of_injOn ((hinj i hi).mono (by
        intro j hj; exact (Finset.mem_filter.1 hj).1))]
    rw [hc]
    have := hbound i hi m
    have hp : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this hp]
  calc ∑ m ∈ Ico ((W + 1) / 2) W, ∑ j ∈ S.filter (fun j => lev j = m),
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ lev j
      ≤ ∑ m ∈ Ico ((W + 1) / 2) W, 1 / 10 ^ 8 * (100 * ((4 : ℝ) ^ m / 2 ^ W + W) * (1 / 2) ^ m) :=
        Finset.sum_le_sum hfib
    _ = 1 / 2 * (2 / 10 ^ 8 * ∑ m ∈ Ico ((W + 1) / 2) W,
          100 * ((4 : ℝ) ^ m / 2 ^ W + W) * (1 / 2) ^ m) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
    _ < 1 / 8 := by linarith [avoid_budget W]

end CillerueloQuasiSidon
