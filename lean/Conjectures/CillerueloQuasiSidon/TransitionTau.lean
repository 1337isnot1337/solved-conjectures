import Conjectures.CillerueloQuasiSidon.TauChoice
import Conjectures.CillerueloQuasiSidon.RandomShifts
import Conjectures.CillerueloQuasiSidon.Transition

/-!
# The numbers `τ` of one pair of labels at a transition (joins.md)

This file supplies the two hypotheses of `exists_tau_of_word_bound` from the arithmetic of a
transition, as at the end of joins.md.

Fix one old principal label with step `a` and one new principal label with modulus `Q` and line
set `S`. The inputs of the old stage are pairs `(w, x)` of a word and a progression index. After
the new word and its shift are removed, the observation of an input with line parameter `r ∈ S`
is `g(w) + c_w + a x + r` modulo `Q` (`obs`). Two inputs *conflict* when some observations of
them coincide.

`exists_tau_of_neighbors`: let the inputs `0, …, n-1` be pairwise distinct, with levels in
`[⌈W/2⌉, W)` that do not decrease along the enumeration, words in the level sets `I m` and
indices below `X ≤ A`. Let the step be invertible modulo `Q` and separated for `D - D`,
`D = S - S`, and let the shifts satisfy the neighbour bound of `exists_shifts`. Then there are
`τ i ∈ [1/4, 1/2]` such that any two distinct conflicting inputs `i, j` have
`|τ i - τ j| > 10^{-8} 2^{-min(lev i, lev j)}`.

The two hypotheses of `exists_tau_of_word_bound` come from `transition_one_conflict` (two earlier
conflicting inputs with the same word are equal) and from `transition_same_word` with the
neighbour bound (an earlier conflicting input has a different word, which is a neighbour).
-/

open Finset
open scoped Classical

namespace CillerueloQuasiSidon

/-- The observation of the input `(w, x)` with line parameter `r` at a transition. -/
def obs (Q a : ℕ) (g : ℕ → ℤ) (c : ℕ → ℕ) (w x : ℕ) (r : ℤ) : ZMod Q :=
  ((g w + c w : ℤ) : ZMod Q) + (a : ZMod Q) * (x : ZMod Q) + (r : ZMod Q)

/-- **The numbers `τ` at a transition.** See the module docstring. -/
theorem exists_tau_of_neighbors (W n Q a A X : ℕ) (S : Finset ℤ) (g : ℕ → ℤ) (c : ℕ → ℕ)
    (I : ℕ → Finset ℕ) (word idx lev : ℕ → ℕ)
    (ha : IsUnit (a : ZMod Q)) (hsep : Separated Q a A (diffSet (diffSet S)))
    (hXA : X ≤ A) (hXQ : X ≤ Q) (hS : ∀ r ∈ S, 0 ≤ r ∧ r < Q)
    (hlev : ∀ j < n, (W + 1) / 2 ≤ lev j ∧ lev j < W)
    (hmono : ∀ j i, j < i → i < n → lev j ≤ lev i)
    (hword : ∀ j < n, word j ∈ I (lev j)) (hidx : ∀ j < n, idx j < X)
    (hdistinct : ∀ i < n, ∀ j < n, word i = word j → idx i = idx j → i = j)
    (hnb : ∀ i < n, ∀ m < W,
      (((I m).filter fun v => v ≠ word i ∧ Neighbor Q a X (diffSet S) g c (word i) v).card : ℝ) ≤
        100 * ((4 : ℝ) ^ m / 2 ^ W + W)) :
    ∃ τ : ℕ → ℝ, (∀ i < n, 1 / 4 ≤ τ i ∧ τ i ≤ 1 / 2) ∧
      ∀ i < n, ∀ j < n, i ≠ j →
        (∃ r ∈ S, ∃ r' ∈ S, obs Q a g c (word i) (idx i) r = obs Q a g c (word j) (idx j) r') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (lev i) (lev j) < |τ i - τ j| := by
  set conf : ℕ → ℕ → Prop := fun i j =>
    ∃ r ∈ S, ∃ r' ∈ S, obs Q a g c (word i) (idx i) r = obs Q a g c (word j) (idx j) r'
  have hconf_symm : ∀ i j, conf i j → conf j i := by
    rintro i j ⟨r, hr, r', hr', h⟩
    exact ⟨r', hr', r, hr, h.symm⟩
  -- an earlier conflicting input has a different word
  have hdiffword : ∀ i < n, ∀ j < i, conf i j → word j ≠ word i := by
    intro i hi j hji hc hw
    obtain ⟨r, hr, r', hr', h⟩ := hc
    unfold obs at h
    rw [hw] at h
    have := transition_same_word hsep ha hXA hXQ hS ((g (word i) + c (word i) : ℤ) : ZMod Q)
      (hidx i hi) (hidx j (by omega)) hr hr' h
    have := hdistinct i hi j (by omega) hw.symm this.1
    omega
  -- one conflicting input per word
  have hinj : ∀ i < n, Set.InjOn word ↑((range i).filter (conf i)) := by
    intro i hi j hj j' hj' hw
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hj hj'
    obtain ⟨r₁, hr₁, s₁, hs₁, h₁⟩ := hj.2
    obtain ⟨r₂, hr₂, s₂, hs₂, h₂⟩ := hj'.2
    unfold obs at h₁ h₂
    rw [hw] at h₁
    have := transition_one_conflict hsep ha hXA hXQ ((g (word i) + c (word i) : ℤ) : ZMod Q)
      ((g (word j') + c (word j') : ℤ) : ZMod Q) (idx i) (hidx j (by omega))
      (hidx j' (by omega)) hr₁ hr₂ hs₁ hs₂ h₁ h₂
    exact hdistinct j (by omega) j' (by omega) hw this
  -- the words of the earlier conflicting inputs are neighbours
  have hbound : ∀ i < n, ∀ m,
      (((((range i).filter (conf i)).filter fun j => lev j = m).image word).card : ℝ) ≤
        100 * ((4 : ℝ) ^ m / 2 ^ W + W) := by
    intro i hi m
    rcases Nat.lt_or_ge m W with hm | hm
    · refine le_trans ?_ (hnb i hi m hm)
      have hsub : (((range i).filter (conf i)).filter fun j => lev j = m).image word ⊆
          (I m).filter fun v => v ≠ word i ∧ Neighbor Q a X (diffSet S) g c (word i) v := by
        intro v hv
        simp only [mem_image, mem_filter, mem_range] at hv
        obtain ⟨j, ⟨⟨hji, hc⟩, hjm⟩, rfl⟩ := hv
        have hcj := hc
        obtain ⟨r, hr, r', hr', h⟩ := hc
        refine mem_filter.2 ⟨hjm ▸ hword j (by omega), hdiffword i hi j hji hcj, ?_⟩
        refine ⟨idx i, hidx i hi, idx j, hidx j (by omega), r' - r,
          mem_diffSet.2 ⟨r', hr', r, hr, rfl⟩, ?_⟩
        unfold obs at h
        push_cast at h ⊢
        linear_combination h
      exact_mod_cast card_le_card hsub
    · have hempty : (((range i).filter (conf i)).filter fun j => lev j = m) = ∅ := by
        apply filter_eq_empty_iff.2
        intro j hj
        simp only [mem_filter, mem_range] at hj
        have := (hlev j (by omega)).2
        omega
      rw [hempty]
      simp only [image_empty, card_empty, Nat.cast_zero]
      positivity
  obtain ⟨τ, hτ, hsep'⟩ := exists_tau_of_word_bound W n conf word lev hlev hinj hbound
  refine ⟨τ, hτ, fun i hi j hj hij hc => ?_⟩
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have := hsep' j hj i h (hconf_symm i j hc)
    rw [min_eq_left (hmono i j h hj), abs_sub_comm]
    exact this
  · have := hsep' i hi j h hc
    rw [min_eq_right (hmono j i h hi)]
    exact this

end CillerueloQuasiSidon
