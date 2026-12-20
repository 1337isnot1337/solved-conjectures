import Conjectures.Erdos789SimultaneousCongruences.Basic

/-!
# Erdős 789: an admissible set in `[1, n]` has at most `√(6n)` elements

Section 4 of `results/erdos-789-simultaneous-congruences/PROOF.md`: the `r`-element
sub-selections have at least `r(m-r)+1` distinct sums, the sets of sums are disjoint across
sizes by admissibility, and their total size is at most `mn+1`.
-/

namespace Erdos789SimultaneousCongruences

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- The set of sums of `r`-element sub-selections. -/
def sumsOfCard (w : ι → ℕ) (S : Finset ι) (r : ℕ) : Finset ℕ :=
  (S.powersetCard r).image (fun A => ∑ i ∈ A, w i)

omit [DecidableEq ι] in
theorem sumsOfCard_nonempty (w : ι → ℕ) (S : Finset ι) (r : ℕ) (hr : r ≤ S.card) :
    (sumsOfCard w S r).Nonempty := by
  unfold sumsOfCard
  exact (Finset.powersetCard_nonempty.2 hr).image _

/-- At least `r(m-r)+1` distinct sums of `r`-element sub-selections. -/
theorem card_sumsOfCard (w : ι → ℕ) (S : Finset ι) (hw : Set.InjOn w S) (r : ℕ)
    (hr : r ≤ S.card) : r * (S.card - r) + 1 ≤ (sumsOfCard w S r).card := by
  induction S using Finset.induction_on_max_value w generalizing r with
  | empty =>
    simp at hr; subst hr; simp [sumsOfCard]
  | insert a s has hmax ih =>
    have hws : Set.InjOn w s := hw.mono (by simp [Set.subset_def]; tauto)
    have hlt : ∀ x ∈ s, w x < w a := by
      intro x hx
      refine lt_of_le_of_ne (hmax x hx) fun h => has ?_
      have := hw (by simp [hx]) (by simp) h
      exact this ▸ hx
    rw [Finset.card_insert_of_notMem has] at hr ⊢
    rcases Nat.eq_or_lt_of_le hr with h | h
    · subst h; simp only [Nat.sub_self, mul_zero, zero_add]
      exact Finset.card_pos.2 (sumsOfCard_nonempty w _ _ (by rw [Finset.card_insert_of_notMem has]))
    have hrs : r ≤ s.card := by omega
    have ih' := ih hws r hrs
    rcases Nat.eq_zero_or_pos r with h0 | hr0
    · subst h0; simp only [zero_mul, zero_add]
      exact Finset.card_pos.2 (sumsOfCard_nonempty w _ _ (Nat.zero_le _))
    -- a maximizer of the r-sum in s
    obtain ⟨T, hT, hTmax⟩ := Finset.exists_max_image (s.powersetCard r)
      (fun A => ∑ i ∈ A, w i) (Finset.powersetCard_nonempty.2 hrs)
    rw [Finset.mem_powersetCard] at hT
    set M := ∑ i ∈ T, w i with hM
    let g : ι → ℕ := fun u => w a + ∑ i ∈ T.erase u, w i
    have hgM : ∀ u ∈ T, M < g u := by
      intro u hu
      have := Finset.add_sum_erase T w hu
      have := hlt u (hT.1 hu)
      simp only [g]; omega
    have hginj : Set.InjOn g T := by
      intro u hu u' hu' h
      simp only [g] at h
      have h1 := Finset.add_sum_erase T w hu
      have h2 := Finset.add_sum_erase T w hu'
      have : w u = w u' := by omega
      exact hws (hT.1 hu) (hT.1 hu') this
    have hsub1 : sumsOfCard w s r ⊆ sumsOfCard w (insert a s) r := by
      unfold sumsOfCard
      exact Finset.image_subset_image (Finset.powersetCard_mono (Finset.subset_insert _ _))
    have hsub2 : T.image g ⊆ sumsOfCard w (insert a s) r := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      unfold sumsOfCard
      rw [Finset.mem_image]
      refine ⟨insert a (T.erase u), ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        constructor
        · exact Finset.insert_subset_insert _ ((Finset.erase_subset _ _).trans hT.1)
        · rw [Finset.card_insert_of_notMem (fun h => has (hT.1 (Finset.mem_of_mem_erase h))),
            Finset.card_erase_of_mem hu, hT.2]; omega
      · rw [Finset.sum_insert (fun h => has (hT.1 (Finset.mem_of_mem_erase h)))]
    have hdisj : Disjoint (sumsOfCard w s r) (T.image g) := by
      rw [Finset.disjoint_left]
      intro z hz hz2
      unfold sumsOfCard at hz
      rw [Finset.mem_image] at hz hz2
      obtain ⟨A, hA, rfl⟩ := hz
      obtain ⟨u, hu, hgu⟩ := hz2
      have := hTmax A hA
      have := hgM u hu
      omega
    have hcard := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hginj, hT.2] at hcard
    have e : r * (s.card + 1 - r) = r * (s.card - r) + r := by
      rw [show s.card + 1 - r = (s.card - r) + 1 by omega]; ring
    rw [e]; omega

theorem sum_range_mul_sub (m : ℕ) :
    6 * ∑ r ∈ range (m + 1), r * (m - r) + m = m ^ 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, mul_zero, add_zero]
    have h1 : ∑ r ∈ range (m + 1), r * (m + 1 - r) =
        ∑ r ∈ range (m + 1), r * (m - r) + ∑ r ∈ range (m + 1), r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [show m + 1 - r = (m - r) + 1 by omega]; ring
    have hs := Finset.sum_range_id_mul_two (m + 1)
    simp only [Nat.add_sub_cancel] at hs
    rw [h1]
    nlinarith [ih, hs]

/-- **Admissible sets are small.** If `S` carries injective weights `w i ≤ n` and
sub-selections with equal weight sums have equal sizes, then `|S|² ≤ 6n`. -/
theorem card_sq_le_of_admissible (w : ι → ℕ) (S : Finset ι) (hw : Set.InjOn w S) (n : ℕ)
    (hn : ∀ i ∈ S, w i ≤ n)
    (hadm : ∀ A ⊆ S, ∀ B ⊆ S, ∑ i ∈ A, w i = ∑ i ∈ B, w i → A.card = B.card) :
    S.card ^ 2 ≤ 6 * n := by
  set m := S.card with hm
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · rw [h0]; simp
  have hdisj : Set.PairwiseDisjoint (range (m + 1) : Set ℕ) (sumsOfCard w S) := by
    intro r _ r' _ hrr'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz hz'
    unfold sumsOfCard at hz hz'
    rw [Finset.mem_image] at hz hz'
    obtain ⟨A, hA, rfl⟩ := hz
    obtain ⟨B, hB, hAB⟩ := hz'
    rw [Finset.mem_powersetCard] at hA hB
    exact hrr' (hA.2 ▸ hB.2 ▸ (hadm B hB.1 A hA.1 hAB).symm)
  have hsub : (range (m + 1)).biUnion (sumsOfCard w S) ⊆ range (m * n + 1) := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨r, hr, hz⟩ := hz
    unfold sumsOfCard at hz
    rw [Finset.mem_image] at hz
    obtain ⟨A, hA, rfl⟩ := hz
    rw [Finset.mem_powersetCard] at hA
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc ∑ i ∈ A, w i ≤ ∑ _i ∈ A, n := Finset.sum_le_sum fun i hi => hn i (hA.1 hi)
      _ = A.card * n := by simp
      _ ≤ m * n := Nat.mul_le_mul_right _ (hm ▸ Finset.card_le_card hA.1)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.card_range] at h1
  have h2 : ∑ r ∈ range (m + 1), (r * (m - r) + 1) ≤
      ∑ r ∈ range (m + 1), (sumsOfCard w S r).card :=
    Finset.sum_le_sum fun r hr => card_sumsOfCard w S hw r (by
      rw [Finset.mem_range] at hr; omega)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h2
  have h3 := sum_range_mul_sub m
  -- 6 * (Σ r(m-r)) + 6 (m+1) ≤ 6 (m n + 1)
  have h5 : m ^ 3 + 5 * m ≤ 6 * m * n := by nlinarith [h1, h2, h3]
  have h6 : m * (m ^ 2) ≤ m * (6 * n) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h6 hpos

/-- At most `n/s + 1` elements of `[0, n]` can be pairwise congruent modulo `s`. -/
theorem card_le_of_pairwise_modEq (Z : Finset ℕ) (n s : ℕ)
    (hn : ∀ z ∈ Z, z ≤ n) (hcong : ∀ z ∈ Z, ∀ z' ∈ Z, z % s = z' % s) :
    Z.card ≤ n / s + 1 := by
  have hinj : Set.InjOn (fun z => z / s) Z := by
    intro z hz z' hz' h
    simp only at h
    have := hcong z hz z' hz'
    have e1 := Nat.div_add_mod z s
    have e2 := Nat.div_add_mod z' s
    rw [← e1, ← e2, h, this]
  have hsub : Z.image (fun z => z / s) ⊆ range (n / s + 1) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (hn z hz)
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at this

end Erdos789SimultaneousCongruences
